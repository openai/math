module

public import OAI.NumberTheory.Langlands.AG.Higher.Temper
public import OAI.NumberTheory.Langlands.AG.Higher.Weft

/-!
# Monomial parameter space and affine charts

Parameters: ray scalars y, vertex variables v, simplex point x.
Compatibility is obtained by setting x equal to v times monomials
in y. A lens prescribes some y identically 1 and some identically
0, with a pivot vertex omitted by all active rays. Its multiplier
is then 1 and we can solve for v there. The compatible parameters
in such a chart thus form an affine space.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher
open _root_.CategoryTheory Space

open simplex
variable {k : Type} [Field k] {t : ℕ} {F : Set (Chord (Fin (t+1)))}

abbrev Mandrel (k : Type) [Field k] (b : Band F) :=
  (plane k b.J ×ₛ plane k (Fin (t+1))) ×ₛ simplex k (t+1)

namespace Mandrel
variable {b : Band F} {A : CommAlgCat.{0} k}

abbrev y : Mandrel k b ⟶ plane k b.J := prod.fst ≫ prod.fst
abbrev v : Mandrel k b ⟶ plane k (Fin (t+1)) := prod.fst ≫ prod.snd
abbrev x : Mandrel k b ⟶ simplex k (t+1) := prod.snd

def note (i : Fin (t+1)) : Ray (Fin (t+1)) →+ ℕ where
  toFun w := w i
  map_zero' := rfl
  map_add' _ _ := rfl

def matchAt (p : Mandrel k b A) : Prop :=
  ∀ i, (v.app p) i * glaze b (y.app p) (note i) = (x.app p).val i

variable {X Y : Space k} (u : X ⟶ Mandrel k b)

def Compatible : Prop := ∀ ⦃A⦄ (z : X A), matchAt (u.app z)

def active : Set b.J := {j | ¬ ∀ ⦃A⦄ (z : X A), y.app (u.app z) j = 1}
def muted : Set b.J := {j | ∀ ⦃A⦄ (z : X A), y.app (u.app z) j = 0}

structure Tuned (S Z : Set b.J) : Prop where
  compat : Compatible u
  active : active u ⊆ S
  muted : Z ⊆ muted u

variable {u} {S Z : Set b.J} {j : b.J}

lemma idle (h : j ∉ active u) (z : X A) : y.app (u.app z) j = 1 :=
  not_not.mp h z

lemma Tuned.pre (h : Tuned u S Z) (g : Y ⟶ X) : Tuned (g ≫ u) S Z :=
  ⟨fun _ z => h.compat (g.app z),
    fun _ hj => h.active (fun r => hj (fun _ z => r (g.app z))),
    fun _ hj _ z => h.muted hj (g.app z)⟩

lemma silence (u : X ⟶ Mandrel k b)
    (h : ∀ (A) (_ : X A), Subsingleton A) :
    Compatible u ∧ muted u = Set.univ ∧ active u = ∅ :=
  ⟨fun _ z _ => (h _ z).allEq _ _,
    Set.eq_univ_of_forall fun _ _ z => (h _ z).allEq _ _,
    Set.eq_empty_of_forall_notMem fun _ hj => hj (fun _ z => (h _ z).allEq _ _)⟩

lemma quiet (q : Sig (Mandrel k b) 0) :
    Compatible q ∧ muted q = Set.univ ∧ active q = ∅ :=
  silence q fun _ z => subsingleton_of_zero_eq_one (by simpa using z.prop)

lemma mute_pair (u : X ⟶ Mandrel k b) :
    muted u ⊆ active u ∨ muted u = Set.univ ∧ active u = ∅ := by
  by_cases h : muted u ⊆ active u
  · exact .inl h
  obtain ⟨_,m,a⟩ := Set.not_subset.mp h
  exact .inr (silence u fun _ z => subsingleton_of_zero_eq_one ((m z).symm.trans (idle a z))).2

lemma Compatible.zero (h : Compatible u) (m : j ∈ muted u)
    {i : Fin (t+1)} (hi : i ∈ b.charge j) (z : X A) :
    ((u ≫ x).app z).val i = 0 := by
  erw [comp_app,← h z i,glaze,Finset.prod_eq_zero (Finset.mem_univ j),mul_zero]
  rw [m z,zero_pow]
  exact (show 0 < _ from hi).ne'

structure Lens (b : Band F) where
  S : Set b.J
  Z : Set b.J
  sub : Z ⊆ S
  tone : b.Tone S
  i : Fin (t+1)
  away : ∀ j ∈ S, i ∉ b.charge j

namespace Lens
variable (c : Lens b)

def free : Set b.J := c.S \ c.Z
abbrev index := c.free ⊕ Fin t
abbrev seat (k : Type) [Field k] (c : Lens b) := plane k c.index

abbrev freeMap : seat k c ⟶ plane k c.free :=
  plane.lift fun j => plane.eval (.inl j)

open Classical in
def scale : plane k c.free ⟶ plane k b.J where
  app a j := if h : j ∈ c.free then a ⟨j,h⟩ else if j ∈ c.Z then 0 else 1
  naturality f a := funext fun _ => by
    erw [plane.map_apply]
    split <;> simp [apply_ite f]

lemma scale_free (a : plane k c.free A) (j : c.free) :
    c.scale.app a j = a j := by simp [scale,j.prop]

lemma scale_idle (a : plane k c.free A) (h : j ∉ c.S) :
    c.scale.app a j = 1 := by simp [scale,free,h,show j ∉ c.Z from fun g => h (c.sub g)]

lemma scale_zero (a : plane k c.free A) (h : j ∈ c.Z) :
    c.scale.app a j = 0 := by simp [scale,free,h]

lemma phase_one (a : plane k c.free A) : glaze b (c.scale.app a) (note c.i) = 1 :=
  Finset.prod_eq_one fun j _ => by
    by_cases h : j ∈ c.S
    · have e : note c.i (b.val j) = 0 := Nat.eq_zero_of_not_pos (c.away _ h)
      rw [e,pow_zero]
    · rw [scale_idle _ _ h,one_pow]

def cooked : seat k c ⟶ plane k (Fin t) where
  app p j := p (.inr j) * glaze b ((c.freeMap ≫ c.scale).app p) (note (c.i.succAbove j))
  naturality f p := funext fun _ => by
    erw [plane.map_apply, plane.map_apply, map_mul,map_glaze,Hom.naturality]
    rfl

def base := c.cooked (k:=k) ≫ inv (drop c.i)

def raw : seat k c ⟶ plane k (Fin (t+1)) :=
  plane.lift (c.i.insertNth (c.base ≫ simplex.coord c.i) (fun j => plane.eval (.inr j)))

def seatMap : seat k c ⟶ Mandrel k b :=
  prod.lift (prod.lift (c.freeMap ≫ c.scale) c.raw) c.base

lemma raw_out (p : seat k c A) (j : Fin t) :
    v.app (c.seatMap.app p) (c.i.succAbove j) = p (.inr j) := by
  change c.raw.app p _ = _
  simp [raw]

lemma base_out (p : seat k c A) (j : Fin t) :
    (x.app (c.seatMap.app p)).val (c.i.succAbove j) =
      p (.inr j) * glaze b (c.scale.app (c.freeMap.app p)) (note (c.i.succAbove j)) :=
  congrArg (fun f => f.app p j) (show c.base (k:=k) ≫ drop c.i = c.cooked by simp [base])

lemma tuned : Tuned (c.seatMap (k:=k)) c.S c.Z where
  compat {A} p i := by
    rcases c.i.eq_self_or_eq_succAbove i with rfl | ⟨j,rfl⟩
    · change c.raw.app p _ * glaze b (c.scale.app _) _ = (c.base.app p).val _
      simp [phase_one,raw]
    · rw [raw_out,base_out]; rfl
  active := by
    intro j hj
    by_contra h; exact hj (fun _ _ => c.scale_idle _ h)
  muted _ hj _ _ := c.scale_zero _ hj

def read : Mandrel k b ⟶ seat k c :=
  plane.lift (Sum.elim (fun j => y ≫ plane.eval j.val) (fun j => v ≫ plane.eval (c.i.succAbove j)))

lemma lift (h : Tuned u c.S c.Z) : (u ≫ c.read) ≫ c.seatMap = u := by
  refine Space.hom_ext fun A z => ?_
  let p := c.read.app (u.app z)
  have e : c.scale.app (c.freeMap.app p) = y.app (u.app z) := by
    ext j
    by_cases a : j ∈ c.S
    · by_cases d : j ∈ c.Z
      · exact (c.scale_zero _ d).trans (h.muted d z).symm
      · exact c.scale_free (c.freeMap.app p) ⟨j,a,d⟩
    · exact (c.scale_idle _ a).trans (idle (u:=u) (fun g => a (h.active g)) z).symm
  have g : x.app (c.seatMap.app p) = x.app (u.app z) := by
    apply drop_inj c.i
    ext j
    rw [drop_app,drop_app,base_out,e,← h.compat z _]
    rfl
  refine Prod.ext (Prod.ext e (funext fun i => ?_)) g
  change v.app (c.seatMap.app p) i = v.app (u.app z) i
  rcases c.i.eq_self_or_eq_succAbove i with rfl | ⟨j,rfl⟩
  · have w := c.tuned.compat p c.i
    rw [g,← h.compat z _,← e] at w
    change _ * glaze b (c.scale.app _) _ = _ at w
    simpa [phase_one] using w
  · rw [raw_out]; rfl
