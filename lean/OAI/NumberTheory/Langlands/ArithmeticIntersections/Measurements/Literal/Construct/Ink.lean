module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct.Env.Bare
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Bins

/-!
# Executable row paints

A paint uses a finite tag to record some row information, charging an
arbitrary price. The recording gate (a tagged identity) must itself be
executable and, ignoring the price charged, free. Approximate true scores
arbitrarily closely, simultaneously at all rows.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct

open OC Filter

open scoped Ac Classical
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed (Ports)
variable {s : Scale} {F : Type} [CommRing F]
variable {R : Ac.{0}} [Tensor R] {g : R → Prop}
variable {N L : Type} {T U : Tag N}
variable {A B A' B' C : Bundle s}
variable (e : Env s F N R g)
open Tensor (Format)

structure Ink (N : Type) (A : Bundle s) where
  tag : Tag N
  ink : ∀ n, A.Row n → tag.Val

namespace Ink

variable (p : Ink N A)

abbrev raw : Tag N := { p.tag with score := 0, ok := .const _ }

abbrev fee (n) (x) := p.tag.score (p.ink n x)

abbrev gate (F : Type) [CommRing F] (i : p.tag.Val) : Block F A A :=
  fun n y x => if x = y ∧ p.ink n x = i then 1 else 0

structure Permit (p : Ink N A) : Prop where
  on : ∀ w, A.On w → p.tag.fmt.On w
  runs : ∀ i, Runs e.p A A (p.gate F i)
  free : e.bare A A p.raw (fun _ : Unit => p.gate F) ≤ 1

def Low := ∀ᶠ n in s.U, ∀ x, p.fee n x ≤ A.score n x
def Gap (δ : ℝ) := ∀ᶠ n in s.U, ∀ x, A.score n x ≤ p.fee n x + δ

structure Fine (p : Ink N A) (δ : ℝ) : Prop extends Permit e p where
  low : p.Low
  gap : p.Gap δ

variable {p e}

lemma Permit.valid (h : p.Permit e) :
    Valid e.p A A p.raw (fun _ : L => p.gate F) :=
  ⟨rfl, fun _ => h.runs⟩


lemma Permit.cheap [Finite L] (h : p.Permit e) :
    e.bare A A p.raw (fun _ : L => p.gate F) ≤ 1 := by
  have t := Probe.pull_mono (fun _ : L => ()) h.free
  rwa [← e.pull h.valid, Probe.pull_one] at t

abbrev pair (p : Ink N A) (q : Ink N B) : Ink N (A ⊗ᵦ B) :=
  ⟨p.tag ⊗ₜₛ q.tag, fun n x => (p.ink n x.1,q.ink n x.2)⟩

abbrev add (p q : Ink N A) : Ink N A :=
  ⟨p.tag ⊗ₜₛ q.tag, fun n x => (p.ink n x,q.ink n x)⟩

lemma permit_of {M : Tag N} {f : Entries F Unit A A M}
    (on : ∀ w, A.On w → p.tag.fmt.On w)
    (hf : Valid e.p A A M f) (k : e.bare A A M f ≤ 1)
    (d : M.Val ≃ p.tag.Val)
    (t : ∀ x i j, p.tag.fmt.eqAt x (d i) (d j) ↔ M.fmt.eqAt x i j)
    (s : ∀ i, 0 = M.score i)
    (w : ∀ i n y x, p.gate F (d i) n y x = f () i n y x) :
    p.Permit e where
  on := on
  runs i := by
    obtain ⟨i,rfl⟩ := d.surjective i
    rw [funext fun n => funext fun y => funext (w i n y)]
    exact hf.runs () i
  free := (e.reindex hf (U := p.raw) d t s (fun _ => w)).trans_le k


lemma Permit.pair {q : Ink N B} (h : p.Permit e) (k : q.Permit e) :
    (p.pair q).Permit e := by
  refine permit_of ?_ (h.valid.tensor k.valid) ((e.tensor h.valid k.valid).trans_le
    ((mul_le_mul' h.free k.free).trans_eq (one_mul _))) (.refl _) (fun _ _ _ => .rfl)
    (fun _ => (zero_add _).symm) ?_
  · exact fun w hw _ u _ _ =>
      ⟨h.on w (fun i => hw (.inl i)) u _ _, k.on w (fun i => hw (.inr i)) u _ _⟩
  · rintro ⟨_,_⟩ n ⟨_,_⟩ ⟨_,_⟩
    simp [gate,Ink.pair]
    split_ifs <;> first | rfl | exfalso; tauto

lemma Permit.add {q : Ink N A} (h : p.Permit e) (k : q.Permit e) :
    (p.add q).Permit e := by
  obtain ⟨u,v⟩ := e.seq (L := Unit) h.valid k.valid (fun _ _ _ _ _ => rfl)
  refine permit_of ?_ u (v.trans ((mul_le_mul' h.free k.free).trans_eq (one_mul _)))
    (.refl _) (fun _ _ _ => .rfl) (fun _ => (zero_add _).symm) ?_
  · exact fun w hw _ r _ _ => ⟨h.on w hw r _ _,k.on w hw r _ _⟩
  · rintro ⟨i,j⟩ n y x
    rw [finsum_eq_single _ x]
    · simp [gate,Ink.add]
      split_ifs <;> first | rfl | exfalso; tauto
    · exact fun _ z => mul_eq_zero_of_right _ (ite_eq_right (fun a => z a.1.symm))


lemma transport {q : Ink N B} (k : q.Permit e)
    (i : Route A B) (hinj : ∀ n, Function.Injective (i.row n))
    (d : q.tag.Val ≃ p.tag.Val)
    (t : ∀ x i j, p.tag.fmt.eqAt x (d i) (d j) ↔ q.tag.fmt.eqAt x i j)
    (val : ∀ n x, d (q.ink n (i.row n x)) = p.ink n x) :
    p.Permit e := by
  refine permit_of ?_ (k.valid.route i i) ((e.route k.valid i i).trans k.free) d t
    (fun _ => rfl) ?_
  · intro w a x u y z
    obtain ⟨y,rfl⟩ := d.surjective y
    obtain ⟨z,rfl⟩ := d.surjective z
    refine (t ..).mpr (k.on w (fun j => ?_) u _ _)
    rw [← i.time]
    apply a
  · intro j n y x
    rw [gate, gate, ← val, d.injective.eq_iff, (hinj n).eq_iff]

lemma permit_instant (t : ℝ) (a : A.At t)
    (k : p.tag.fmt.On {(0,t)}) (on : ∀ w, A.On w → p.tag.fmt.On w) :
    p.Permit e := by
  have v : Valid e.p A A p.raw (fun _ : Unit => p.gate F) :=
    .forward rfl (fun i j => le_of_eq ((a i).trans (a j).symm))
      (fun _ _ => .of_bool rfl (by intros; unfold gate; split <;> simp))
  have u : A.On (N := N) {(0,t)} := fun i => by simp [a i]
  refine ⟨on,v.runs (),Probe.le_iff_unit.mpr ?_⟩
  rw [Probe.price_unit_one, ← EReal.coe_zero]

  refine e.instant u u (T := p.raw) k v _ fun d hd i => .of_forall fun n y x => ?_
  change e.p.le n (if _ then _ else _) (d - 0)
  rw [sub_zero]
  split
  · exact e.p.le_mono (e.p.le_one _) hd.le
  · exact e.p.le_zero _ _

abbrev blank (A : Bundle s) : Ink N A := ⟨.one, fun _ _ => ()⟩

lemma blank_permit (A : Bundle s) : (blank A).Permit e := by
  induction A using Bundle.fold with
  | one =>
    exact permit_instant 0 (fun i => nomatch i) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ => trivial)
  | leaf _ t =>
    exact permit_instant t (fun _ => rfl) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ => trivial)
  | pair _ _ u v =>
    exact transport (u.pair v) (.refl _) (fun _ => Function.injective_id)
      (Equiv.prodPUnit _) (fun _ _ _ => ⟨fun _ => ⟨trivial,trivial⟩,fun _ => trivial⟩)
      (fun _ _ => rfl)
  | iso _ _ i u =>
    exact transport u i.route (fun n => (i.row n).injective) (.refl _)
      (fun _ _ _ => .rfl) (fun _ _ => rfl)


variable {I : Type} [Finite I]

abbrev slot (A : Bundle s) (i : A.Slot) (v : I → ℝ)
    (j : ∀ n, (A.wire i).basis n → I) : Ink N A :=
  ⟨.single (0,A.time i) v, fun n x => j n (A.tuple n x i)⟩

lemma slot_permit (i : A.Slot) (v : I → ℝ)
    (j : ∀ n, (A.wire i).basis n → I) :
    (slot A i v j).Permit e := by
  let p : Ink N (.leaf (A.wire i) (A.time i) (A.scores i)) := ⟨.single (0,A.time i) v,j⟩
  have k : p.Permit e := by
    have h w (hw : (0,A.time i) ∈ w) : p.tag.fmt.On w :=
      fun _ hx _ _ => (Tags.single_eqAt ..).mpr fun r => False.elim (hx (r.symm ▸ hw))
    exact permit_instant _ (fun _ => rfl) (h _ (by simp)) (fun w g => h w (g ()))
  let r := Iso.extract A i
  refine transport (k.pair (blank_permit _)) r.route (fun n => (r.row n).injective)
    (Equiv.prodPUnit _) (fun _ _ _ => ⟨fun a => ⟨a,trivial⟩,fun b => b.1⟩)
    (fun n x => congrArg (j n) ?_)
  exact r.reads n x (.inl ())


variable {δ δ' : ℝ}

lemma Fine.pair {q : Ink N B} (h : p.Fine e δ) (k : q.Fine e δ') :
    (p.pair q).Fine e (δ + δ') where
  toPermit := h.toPermit.pair k.toPermit
  low := by
    filter_upwards [h.low,k.low] with n hp hq x
    rw [Bundle.score_pair]
    exact add_le_add (hp _) (hq _)
  gap := by
    filter_upwards [h.gap,k.gap] with n hp hq x
    rw [Bundle.score_pair]
    exact (add_le_add (hp _) (hq _)).trans_eq (add_add_add_comm ..)

lemma blank_fine (h : ∀ n x, A.score n x = 0) (hδ : 0 ≤ δ) :
    (blank A).Fine e δ :=
  ⟨blank_permit _, .of_forall fun _ _ => (h ..).ge,
    .of_forall fun _ _ => (h ..).trans_le (add_nonneg le_rfl hδ)⟩

lemma exists_fine (e : Env s F N R g) (A : Bundle s) (hδ : 0 < δ) :
    ∃ p : Ink N A, p.Fine e δ := by
  induction A using Bundle.fold generalizing δ with
  | one => exact ⟨_,blank_fine (by simp) hδ.le⟩
  | leaf x t c =>
    obtain ⟨b⟩ := exists_bins (fun _ : Unit => c) hδ
    refine ⟨_,slot_permit () (b.lo ()) b.color, ?_,?_⟩
    · filter_upwards [b.good ()] with n h x
      rw [Bundle.score_leaf]
      exact (h x).1
    · filter_upwards [b.good ()] with n h x
      rw [Bundle.score_leaf]
      exact (h x).2
  | pair A B ih jh =>
    obtain ⟨_,a⟩ := ih (half_pos hδ)
    obtain ⟨_,b⟩ := jh (half_pos hδ)
    rw [← add_halves δ]
    exact ⟨_,a.pair b⟩
  | iso _ _ i ih =>
    obtain ⟨p,h⟩ := ih hδ
    refine ⟨⟨p.tag, fun n x => p.ink n (i.row n x)⟩, transport h.toPermit i.route
      (fun n => (i.row n).injective) (.refl _) (fun _ _ _ => .rfl) (fun _ _ => rfl), ?_,?_⟩
    · exact h.low.mono fun n a x => (a _).trans_eq (i.score n x)
    · exact h.gap.mono fun n a x => (i.score n x).symm.trans_le (a _)

end Ink

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct
