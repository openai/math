module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Join
public import OAI.NumberTheory.Langlands.BlochKato.Price.Pre.Control

import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# External product: splitting offers

Active positions p with overlap b. Main lemma `Loom.riff`: splitting a
restriction yields two sets of pencils on b (local arrays, here tapes)
whose entries come from the two respective rooms. The proof:

* A `Port` is a finite product of label sets over b. Convenient to specify
  the factors over all I (trivial off b). `run_expand` expands sums of
  local commands into sum over a port of executions.
* For each input summand and signal (= element of a port), execute local
  commands picked out by the signal. This gives a pencil over coupons
  indexed by the port (`Pre.riff`). In the original room with identity
  environment this is no more expensive than the input: one simultaneous
  restriction fans out across all signals.
* To split a given restriction, first signal how to split local operations
  into pure terms; then additionally signal projections at the overlap
  sites of side one (`Pre.echo`). Matching both signals and summing over
  the former recovers the output with projections applied (array identity
  in the joint coupon space, used in lemma `block` after linear evaluation).
* Evaluate the two pencils at any environments of a pre-room over b.
  Their product supplies a partially contracted expression (`Pre.matching`):
  contraction matches all open labels and leaves just the second signal.
  Here we work in the room's AC supply quotient jointly at summand level.
  Summed over the inputs, this expression recovers the output, by the array
  identity.
* This yields the paper's central bilinear inequality (at pre-room level).
  Key point: the outputs in that inequality still have the original output
  labels at all active sites of their own side.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical
open Function
variable {O k I : Type} [CommRing O] [CommRing k] [Algebra O k] {s : Set I} {t : Set I}
open TensorProduct
namespace Exchange

structure Port (b : Finset I) where
  A : Type
  [finA : Fintype A]
  L : I → Type
  [finL : ∀ i, Fintype (L i)]
  blank : ∀ i ∉ b, Unique (L i)
  read : A ≃ ∀ i, L i
  code : ∀ i, L i → ℕ
  inj : ∀ i, Injective (code i)
  dark : ∀ i ∉ b, ∀ x, code i x = 0

attribute [instance] Port.finA Port.finL

namespace Port
variable {b : Finset I} (P : Port b)

def mark (a : P.A) : Mark I :=
  Finsupp.onFinset b (fun i => P.code i (P.read a i))
    (by intro i h; exact by_contra fun hi => h (P.dark i hi _))

lemma mark_on (a : P.A) : (P.mark a).On b := by
  intro i hi
  by_contra h
  exact Finsupp.mem_support_iff.mp hi (P.dark i h _)

lemma mark_inj : Injective P.mark :=
  fun _ _ h => P.read.injective (funext fun i => P.inj i (congrArg (· i) h))

def prod (Q : Port b) : Port b where
  A := P.A × Q.A
  L i := P.L i × Q.L i
  blank i hi := by
    letI := P.blank i hi
    letI := Q.blank i hi
    exact ⟨⟨default⟩, fun _ => Prod.ext (Subsingleton.elim ..) (Subsingleton.elim ..)⟩
  read := (P.read.prodCongr Q.read).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm
  code i x := Nat.pair (P.code i x.1) (Q.code i x.2)
  inj i _ _ h := Prod.ext (P.inj i (Nat.pair_eq_pair.mp h).1) (Q.inj i (Nat.pair_eq_pair.mp h).2)
  dark i hi x := by rw [P.dark i hi, Q.dark i hi]; rfl

def small (L : I → Type) (h : ∀ i ∉ b, Unique (L i)) : (∀ i, L i) ≃ ∀ i : b, L i :=
  letI : ∀ i : {i // i ∉ b}, Unique (L i) := fun i => h _ i.property
  (Equiv.piEquivPiSubtypeProd (· ∈ b) L).trans (Equiv.prodUnique _ _)

def slots (n : I → ℕ) (h : ∀ i ∉ b, n i = 1) : Port b where
  A := ∀ i : b, Fin (n i)
  L i := Fin (n i)
  blank i hi := by rw [h i hi]; infer_instance
  read := (small (b := b) (fun i => Fin (n i)) (by intro i hi; rw [h i hi]; infer_instance)).symm
  code _ := Fin.val
  inj _ := Fin.val_injective
  dark i hi x := by have := h i hi; omega

lemma echo (b : Finset I) (m : ℕ) :
    ∃ P : Port b, ∀ j : Fin m, ∃ a : P.A, P.mark a = Mark.tag b j := by
  let P : Port b := slots (fun i => if i ∈ b then m else 1) (by simp_all)
  refine ⟨P, fun j => ?_⟩
  let v : ∀ i, P.L i := fun i => ⟨if i ∈ b then j.val else 0, by by_cases hi : i ∈ b <;> simp [hi]⟩
  obtain ⟨a, h⟩ := P.read.surjective v
  refine ⟨a, Finsupp.ext fun i => ?_⟩
  change P.code i (P.read a i) = _
  rw [h]
  rfl

end Port
end Exchange

namespace Base
variable (C : Base O k s)
variable {p b : Finset I}

private def mix (a : C.Drive) (m : ∀ i : b, C.Handle i) : C.Drive :=
  fun i => if hi : i ∈ b then m ⟨_, hi⟩ else a i

private lemma mix_update (hb : b ⊆ p) (hs : (b : Set I) ⊆ s) (a : C.Drive)
    [DecidableEq (↥b)] (m : ∀ i : b, C.Handle i) (i : b) (x : C.Handle i) :
    C.run p (C.mix a (update m i x)) = C.act ⟨i, hs i.property⟩ (x ⟨hs i.property⟩) *
      C.run (p.erase i) (C.mix a m) := by
  conv_lhs => rw [← Finset.insert_erase (hb i.property)]
  rw [C.run_insert (p.notMem_erase _)]
  congr 1
  · simp [turn, hs i.property, mix, i.property]
  · refine C.run_congr fun j hj => ?_
    simp only [mix]
    split
    next h => exact update_of_ne (fun e => (Finset.mem_erase.mp hj).1 (congrArg Subtype.val e)) _ _
    next => rfl

private def expand (hb : b ⊆ p) (hs : (b : Set I) ⊆ s) (a : C.Drive) :
    MultilinearMap ℕ (fun i : b => C.Handle i) (Module.End k C.V) where
  toFun m := C.run p (C.mix a m)
  map_update_add' := by intros; simp [C.mix_update hb hs, add_mul]
  map_update_smul' := by
    intros; simp only [C.mix_update hb hs, Pi.smul_apply, map_nsmul, smul_mul_assoc]

lemma run_expand (hb : b ⊆ p) (hs : (b : Set I) ⊆ s) (P : Exchange.Port b)
    (g : ∀ i, P.L i → C.Handle i) (x : C.V) :
    C.run p (fun i => ∑ j, g i j) x =
      ∑ l, C.run p (fun i => g i (P.read l i)) x := by
  let a : C.Drive := fun i => ∑ j, g i j
  have e : C.run p a = C.expand hb hs a (fun i => ∑ j, g i j) := by
    apply C.run_congr
    intro i _
    unfold mix; split <;> rfl
  change C.run p a x = _
  rw [e, MultilinearMap.map_sum, LinearMap.sum_apply]
  symm
  refine Fintype.sum_equiv (P.read.trans (Exchange.Port.small _ P.blank)) _ _ fun l => ?_
  change C.run p _ x = C.run p (C.mix a (fun i => g i (P.read l i))) x
  congr 2
  funext i
  unfold mix; split
  · rfl
  next h =>
    let := P.blank i h
    rw [Subsingleton.elim (P.read l i) default]
    exact (Fintype.sum_unique _).symm

end Base

variable {α : Type} {p b : Finset I}

namespace Exchange

structure Tape (b : Finset I) (α V : Type) where
  label : α → Mark I
  location : ∀ i, (label i).On b
  entry : α → V

def Tape.read {V : Type} [AddCommGroup V] [Module k V] [Fintype α]
    (P : Tape b α V) (R : Pre O k s) (f : V →ₗ[k] R.V) : R.V :=
  ∑ i, R.label (P.label i) (f (P.entry i))

end Exchange
open Exchange

namespace Pre
variable (C : Pre O k s)

def mast (m : Mark I) : C.Drive :=
  fun i => C.cc i (m i)

lemma mark_run {m} (h : Mark.On m p) : C.mark m = C.run p (C.mast m) C.u :=
  C.mark_eq _ fun i hi => Mark.on_iff.mp h i (fun g => hi (C.mem_part.mpr g))

def Keys (P : Port b) := ∀ i, P.L i → C.Handle i

def chord {P : Port b} (w : C.Keys P) (a : P.A) : C.Drive :=
  fun i => w i (P.read a i)

def riff (p : Finset I) {P : Port b} (w : C.Keys P) (x : C.V) : Tape b P.A C.V where
  label := P.mark
  location := P.mark_on
  entry a := C.run p (C.chord w a) x

/-- First coupon lives in p and doesn't cost more. -/
def Affordable (p : Finset I) (y x : C.V) : Prop :=
  C.Lives p y ∧ C.bill y ≤ C.bill x

lemma affordable_riff (hp : b ⊆ p) (hs : (b : Set I) ⊆ s)
    {P : Port b} (w : C.Keys P) {x} (hx : C.Lives p x) :
    C.Affordable p ((C.riff p w x).read C .id) x := by
  let keys i (u : P.L i) := C.tt (C.cc i (P.code i u)) (w i u)
  have eq : (C.riff p w x).read C .id =
      C.run p (fun i => ∑ u, keys i u) (C.t C.u x) := by
    rw [C.run_expand hp hs P]
    refine Finset.sum_congr rfl fun a _ => ?_
    change C.t (C.mark (P.mark a)) (C.run _ _ _) = _
    rw [C.mark_run (p := p) (fun i hi => hp (P.mark_on a hi))]
    exact (C.op_nat C.valid.nat ..).symm
  rw [eq]
  constructor
  · have h : C.Here p (C.t C.u x) := (C.valid.on_u _).prod hx C.valid
    exact Base.On.op h (fun i hi => C.mem_part.mp hi) _
  · apply le_trans (b := C.bill (C.t C.u x))
    · exact bill_le_iff.mpr ⟨_, fun i _ => i.property, _, fun _ => rfl⟩
    · simp

/-- The tags on p let us project and read across b. -/
lemma echo (hp : b ⊆ p) (hs : (b : Set I) ⊆ s) (P : Port b)
    {m : ℕ} (y : Fin m → C.V) :
    ∃ w : C.Keys P, ∀ a (j : Fin m),
      C.run p (C.chord w a) (C.tag p j (y j)) =
      if P.mark a = Mark.tag b j then C.tag p j (y j) else 0 := by
  suffices h : ∀ i, ∃ w : P.L i → C.Handle i, ∀ a (j : Fin m),
      C.turn i (w (P.read a i)) (C.tag p j (y j)) =
      if P.mark a i = Mark.tag b j i then C.tag p j (y j) else 0 by
    choose w hw using h
    refine ⟨w, fun a j => ?_⟩
    split
    next e =>
      refine C.run_fix fun i hi => ?_
      simpa only [Base.turn, dite_eq_left i.property, e, ite_true] using! hw i a j
    next ne =>
      obtain ⟨i, hi⟩ : ∃ i, P.mark a i ≠ Mark.tag b j i := by
        by_contra! g; exact ne (Finsupp.ext g)
      have hb : i ∈ b := by
        by_contra g
        exact hi ((P.dark i g _).trans (by simp [g]))
      refine C.op_zero_of_apply (i := ⟨i, hs hb⟩) (C.mem_part.mpr (hp hb)) ?_
      simpa only [Base.turn, dite_eq_left (hs hb), ite_eq_right hi] using! hw i a j

  intro i
  by_cases hi : i ∈ b
  · let l : s := ⟨i, hs hi⟩
    obtain ⟨q, _, hq⟩ := C.seat C.valid.support l y
    let r k := (C.S l).t ((C.frame l).c k * (C.frame l).r k) q
    refine ⟨fun u _ => r (P.code i u), fun a j => ?_⟩
    rw [Base.turn, dite_eq_left (hs hi)]
    change C.act l (r (P.mark a i)) (C.label _ _) = _
    rw [C.act_label_slot, hq]
    simp only [l, Mark.tag_apply, ite_eq_left hi, ite_eq_left (hp hi)]
    rfl
  · obtain ⟨v, _, hv⟩ := C.handle_seat C.valid i (fun j : Fin m => C.tag p j (y j))
    refine ⟨fun _ => v, fun a j => ?_⟩
    rw [hv, ite_eq_left]
    exact (P.dark i hi _).trans (by simp [hi])

end Pre

/-- Match the two sets of input keys and keep one set of coarser labels. -/
lemma Pre.matching [Fintype α] (C : Pre O k s) (m r : α → Mark I)
    (sep : ∀ a b, (∀ i : s, m a i = m b i) → a = b)
    (det : ∀ (i : s) a b, m a i = m b i → r a i = r b i)
    (x y : α → C.V) :
    C.bill (∑ a, C.label (r a) (C.t (x a) (y a))) ≤
      C.bill (∑ a, C.label (m a) (x a)) * C.bill (∑ a, C.label (m a) (y a)) := by
  have h : C.note (fun a : α × α =>
        if a.1 = a.2 then C.label (r a.1) (C.t (x a.1) (y a.2)) else 0) ≤
      C.note (fun a => C.t (C.label (m a.1) (x a.1)) (C.label (m a.2) (y a.2))) := by
    let p (a : α × α) := (m a.1).zip (m a.2)
    have test (a : α × α) : a.1 = a.2 ↔ ∀ i : s,
        (Nat.unpair (p a i)).1 = (Nat.unpair (p a i)).2 := by
      simp only [p, Mark.zip_apply, Nat.unpair_pair]
      exact ⟨fun h i => by rw [h], sep _ _⟩
    refine (C.note_mask p (fun _ j => j.unpair.1 = j.unpair.2) (fun a => a.1 = a.2) test
      (fun a => C.label (r a.1) (C.t (x a.1) (y a.2)))).trans (le_of_eq ?_)
    simp only [C.note_label, C.note_t]

    have drop : C.note (fun a => C.mark ((p a).zip (r a.1))) =
        C.note (fun a => C.mark (p a)) := by
      apply C.note_mark_eq
      intro i j l
      simp only [p, Mark.zip_apply, Nat.pair_eq_pair]
      exact and_iff_left_of_imp (fun h => det i _ _ h.1)
    rw [← mul_assoc, ← C.note_mark_zip, drop]
    unfold p; rw [C.note_mark_zip]
    exact mul_mul_mul_comm ..
  rw [← C.bill_t]
  refine Pre.bill_lin_le h ?_
  intro _ _ _ f g e
  rw [map_sum, map_sum C.t, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, map_sum]
  have e' (b) := (e (a, b)).symm
  simp [e', apply_ite f]

namespace Exchange.Loom
variable {C : Pre O k s} {D : Pre O k t} (E : Loom C D)

/-- Expansion of a patch restriction across rectangular lists of pairs. -/
lemma expand (hb : ∀ i, i ∈ b ↔ i ∈ p ∧ i ∈ s ∧ i ∈ t) (r : E.base.Drive) :
    ∃ (P : Port b) (u : C.Keys P) (v : D.Keys P), ∀ x y,
      E.base.run p r (E.sew x y) =
        ∑ a, E.sew (C.run p (C.chord u a) x) (D.run p (D.chord v a) y) := by
  have step (i : I) : ∃ (n : ℕ) (u : Fin n → C.Handle i) (v : Fin n → D.Handle i),
      (i ∉ b → n = 1) ∧
      (i ∈ p → r i = ∑ j, E.wrap i (u j) (v j)) := by
    by_cases h : i ∈ p ∧ i ∈ s ∪ t
    · obtain ⟨n, u, v, g, e⟩ := (E.site ⟨i, h.2⟩).span (r i ⟨h.2⟩)
      refine ⟨n, u, v, fun hi => g (fun z => hi ((hb i).mpr ⟨h.1, z⟩)), fun _ => funext fun _ => ?_⟩
      simpa only [Finset.sum_apply] using! e.symm
    · exact ⟨1, 0, 0, fun _ => rfl, fun hi => funext fun g => (h ⟨hi, g.down⟩).elim⟩
  choose n u v h e using step
  let P := Port.slots n h
  refine ⟨P, u, v, fun x y => ?_⟩
  have hp : b ⊆ p := fun i hi => ((hb i).mp hi).1
  have hs : (b : Set I) ⊆ s ∪ t := fun i hi => .inl ((hb i).mp hi).2.1
  rw [E.base.run_congr e]
  refine (E.base.run_expand hp hs P (fun i j => E.wrap i (u i j) (v i j)) _).trans ?_
  exact Finset.sum_congr rfl fun a _ => E.run_pair ..

def stitch (R : Pre O k (b : Set I)) (f : C.V →ₗ[k] R.V) (g : D.V →ₗ[k] R.V) :
    E.base.V →ₗ[k] R.V :=
  TensorProduct.lift ((((R.t.comp f).flip).comp g).flip)

lemma stitch_sew (R : Pre O k (b : Set I)) (f : C.V →ₗ[k] R.V) (g : D.V →ₗ[k] R.V) (x y) :
    E.stitch R f g (E.sew x y) = R.t (f x) (g y) := rfl

lemma riff {n m : ℕ} {p b : Finset I}
    (hb : ∀ i, i ∈ b ↔ i ∈ p ∧ i ∈ s ∧ i ∈ t)
    (a : Fin n → C.V) (a' : Fin n → D.V) (y : Fin m → C.V) (y' : Fin m → D.V)
    (ha : ∀ i, C.Lives p (a i)) (ha' : ∀ i, D.Lives p (a' i))
    (r)
    (h : E.base.run p r (∑ i, E.sew (a i) (a' i)) =
      ∑ j : Fin m, E.sew (C.tag p j (y j)) (D.tag p j (y' j))) :
    ∃ (α : Type) (_ : Fintype α)
      (u : Fin n → Tape b α C.V) (v : Fin n → Tape b α D.V),
      (∀ i, C.Affordable p ((u i).read C .id) (a i)) ∧
      (∀ i, D.Affordable p ((v i).read D .id) (a' i)) ∧
      ∀ (R : Pre O k (b : Set I)) (f : C.V →ₗ[k] R.V) (g : D.V →ₗ[k] R.V),
        ∃ w : Fin n → R.V,
          (∀ i, R.bill (w i) ≤ R.bill ((u i).read R f) * R.bill ((v i).read R g)) ∧
          ∑ i, w i = ∑ j : Fin m, R.tag b j (R.t (f (C.tag p j (y j))) (g (D.tag p j (y' j)))) := by

  have hp : b ⊆ p := fun i hi => ((hb i).mp hi).1
  have hs : (b : Set I) ⊆ s := fun i hi => ((hb i).mp hi).2.1
  have ht : (b : Set I) ⊆ t := fun i hi => ((hb i).mp hi).2.2
  obtain ⟨P, ep⟩ := Port.echo b m
  obtain ⟨proj, hproj⟩ := C.echo hp hs P y
  obtain ⟨Q, x, x', hex⟩ := E.expand hb r
  let W := P.prod Q
  let w : C.Keys W := fun i l => proj i l.1 * x i l.2
  let w' : D.Keys W := fun i l => x' i l.2
  let u i := C.riff p w (a i)
  let v i := D.riff p w' (a' i)
  refine ⟨_, _, u, v, fun i => C.affordable_riff hp hs w (ha i),
    fun i => D.affordable_riff hp ht w' (ha' i), ?_⟩
  intro R f g
  let term i z := R.t (f ((u i).entry z)) (g ((v i).entry z))
  refine ⟨fun i => ∑ z : W.A, R.label (P.mark z.1) (term i z), fun i => ?_, ?_⟩
  · refine R.matching W.mark (fun z => P.mark z.1) ?_ ?_
      (fun z => f ((u i).entry z)) (fun z => g ((v i).entry z))
    · intro a₁ a₂ he
      apply W.mark_inj
      ext j
      by_cases hj : j ∈ b
      · exact he ⟨j, hj⟩
      · exact (W.dark j hj _).trans (W.dark j hj _).symm
    · intro i _ _ e; exact (Nat.pair_eq_pair.mp e).1
  let out (j : Fin m) := R.t (f (C.tag p j (y j))) (g (D.tag p j (y' j)))
  have block (z : P.A) :
      ∑ i, ∑ l : Q.A, term i (z, l) =
        ∑ j : Fin m, if P.mark z = Mark.tag b j then out j else 0 := by
    let glue := E.stitch R (f.comp (C.run p (C.chord proj z))) g
    refine Eq.trans ?_ ((congrArg glue h).trans ?_)
    · rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hex, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      unfold glue
      rw [E.stitch_sew, LinearMap.comp_apply, C.run_run]
      rfl
    · rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold glue
      rw [E.stitch_sew, LinearMap.comp_apply, hproj]
      split
      · rfl
      · simp
  change (∑ i, ∑ z : P.A × Q.A, R.label (P.mark z.1) (term i z)) = _
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp_rw [← map_sum, block]

  simp_rw [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨z, hz⟩ := ep j
  rw [Finset.sum_eq_single z]
  · rw [hz, ite_eq_left rfl]; rfl
  · intro z' _ hne
    rw [← hz, ite_eq_right (P.mark_inj.ne hne), map_zero]
  · simp

lemma mark (m) : E.pre.mark m = E.sew (C.mark m) (D.mark m) := by
  have h : Mark.On m m.support := fun _ e => e
  rw [E.pre.mark_run h, C.mark_run h, D.mark_run h, ← E.run_pair]
  have e : E.pair (C.mast m) (D.mast m) = E.pre.mast m :=
    funext fun _ => funext fun _ => Cell.col ..
  rw [e]
  rfl

lemma tag (x y j) : E.pre.tag p j (E.sew x y) =
    E.sew (C.tag p j x) (D.tag p j y) := by
  unfold Pre.tag Pre.label
  rw [E.mark]
  exact E.prod ..

end Exchange.Loom

namespace Pre
variable (C : Pre O k s)

/-- Read many coupons from one via commands at a single position. -/
lemma bundle (i : s) (hi : i.val ∈ p) {n : ℕ} (x : Fin n → C.V)
    (hx : ∀ j, C.Lives p (x j)) :
    ∃ (y : C.V) (r : Fin n → (C.S i).R), C.Lives p y ∧ ∀ j, C.act i (r j) y = x j := by
  obtain ⟨a, ha, h⟩ := C.seat C.valid.support i x
  let S := C.S i
  let F := C.frame i
  let inj (j : Fin n) := S.t (F.c j) a * S.Linv a
  let proj (j : Fin n) := S.L a * S.t (F.r j) a
  have proj_inj (j k) : proj j * inj k = if j = k then a else 0 := by
    unfold proj inj
    rw [← mul_assoc, mul_assoc (S.L a), S.tt, S.idem ha, F.rc]
    by_cases hj : j = k
    · rw [ite_eq_left (congrArg Fin.val hj), ite_eq_left hj, S.left.fr a a, S.idem ha, S.left.fg, S.idem ha]
      rfl
    · rw [ite_eq_right (Fin.val_injective.ne hj), ite_eq_right hj, map_zero, LinearMap.zero_apply,
        mul_zero, zero_mul]
  refine ⟨∑ j, C.act i (inj j) (x j), proj, ?_, fun j => ?_⟩
  · exact (C.fixed _).sum_mem fun j _ => Base.On.act (hx j) hi _
  · rw [map_sum, Finset.sum_eq_single j]
    · rw [C.act_act, proj_inj, ite_eq_left rfl, h]
    · intro k _ hk
      rw [C.act_act, proj_inj, ite_eq_right (Ne.symm hk), map_zero, LinearMap.zero_apply]
    · simp

end Pre

namespace Exchange.Loom
variable {C : Pre O k s} {D : Pre O k t} (E : Loom C D)

lemma cover {z} (h : E.pre.Lives p z) {i : I} (hp : i ∈ p) (hs : i ∈ s) (ht : i ∈ t) :
    ∃ a b, C.Lives p a ∧ D.Lives p b ∧
      ∃ r, E.base.act ⟨i, .inl hs⟩ r (E.sew a b) = z := by
  obtain ⟨n, x, y, hx, hy, rfl⟩ := E.split_here h
  obtain ⟨a, f, ha, hf⟩ := C.bundle ⟨i, hs⟩ hp x hx
  obtain ⟨b, g, hb, hg⟩ := D.bundle ⟨i, ht⟩ hp y hy
  refine ⟨a, b, ha, hb, ∑ j, (E.site ⟨i, .inl hs⟩).w (fun _ => f j) (fun _ => g j), ?_⟩
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [E.act]
  simp only [Base.turn, dite_eq_left hs, dite_eq_left ht, hf, hg]

end Exchange.Loom
end OAI.NumberTheory.Langlands.BlochKato.Price
