module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror.Cross
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormScales
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricTensor
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Form tags

Adjoin as symbols over a bundle wire the equivalence classes of balanced
modifications over that wire tensored with some pad (rank-one neutral
spectator). Different representatives may use different pads.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror

open scoped Ac

variable {R : Arith}

open scoped ENNReal

/-- A spectator, also carrying its form to get convenient definitional equalities. -/
structure Pad (R : Arith) where
  obj : R.Bundle
  neutral : obj.Neutral
  rank : obj.rank = 1
  form : Form obj.gen
  eqn : obj.form = form

namespace Pad

abbrev X (H : Pad R) := H.obj.gen

theorem pos (H : Pad R) : 0 < R.rank H.X :=
  show 0 < H.obj.rank from H.rank.symm ▸ zero_lt_one

theorem test [FormScales R] (H : Pad R) : Test H.form :=
  fun h => (Form.integral_tRight_iff H.pos ..).mp h

variable [NeutralTensor R]

@[instance_reducible] def unit (R : Arith) [NeutralTensor R] : Pad R :=
  ⟨R.unit, NeutralTensor.unit, R.rank_unit, _, rfl⟩

@[instance_reducible] def tensor (H K : Pad R) : Pad R where
  obj := H.obj.tensor K.obj
  neutral := H.neutral.tensor K.neutral
  rank := (R.rank_tensor ..).trans
    (show H.obj.rank * K.obj.rank = 1 by rw [H.rank, K.rank, one_mul])
  form := H.form.tensor K.form
  eqn := by rw [← H.eqn, ← K.eqn]; exact (Bundle.tensor_form ..).symm

end Pad

variable {H K J : Pad R}

def Link {X : R.G} (H : Pad R) (M : Form (X ⊗ₒ H.X)) (K : Pad R)
    (N : Form (X ⊗ₒ K.X)) : Prop :=
  Meet H.form M K.form N (.refl X)

/-- An equivalence class for `Link`, as a predicate. -/
@[ext (iff := false)] structure Tag (A : R.Bundle) where
  Has (H : Pad R) (M : Form (A.gen ⊗ₒ H.X)) : Prop
  rep : ∃ H M, Has H M
  closure {H M} (h : Has H M) {K N} : Has K N ↔ Link H M K N
  nearby {H M} (h : Has H M) : edist M (A.form.tensor H.form) < ∞

namespace Link

variable {X : R.G} {M : Form (X ⊗ₒ H.X)} {N : Form (X ⊗ₒ K.X)}
  {P : Form (X ⊗ₒ J.X)}

theorem cross (h : Link H M K N) : Cross H.form M K.form N (aid X) := h.1

theorem refl (m : Fair H.form M) : Link H M H M := ⟨m,m⟩

theorem symm (h : Link H M K N) : Link K N H M := ⟨h.2,h.1⟩

theorem fits (h : Link H M K N) :
    Fits (M.tensor K.form) (N.tensor H.form) (spectatorSwap _ _ _) := by
  apply (Form.reframe_eq_iff ..).mpr
  constructor
  · apply along h.cross.go
    rw [tMap_aid, tMap_aid, Mor.aid_seq]
  · apply along h.symm.cross.go
    unfold spectatorSwap
    strings

variable [FormScales R]

theorem trans (h : Link H M K N) (g : Link K N J P) : Link H M J P := by
  change Cross _ _ _ _ (aid X) ∧ Cross _ _ _ _ (aid X)
  rw [← Mor.seq_aid (aid X)]
  exact ⟨h.cross.seq K.test g.cross, g.symm.cross.seq K.test h.symm.cross⟩

theorem nearby (h : Link H M K N) {L : Form X}
    (hm : edist M (L.tensor H.form) < ∞) : edist N (L.tensor K.form) < ∞ := by
  apply (Form.finite_tRight_iff H.pos _ _ H.form).mp
  have f := h.fits
  have g := sw L H.form K.form
  unfold Fits at f g
  rw [← f, ← g, Form.edist_reframe]
  exact (Form.finite_tRight_iff K.pos ..).mpr hm

end Link

namespace Tag

variable {A B C : R.Bundle} {x : Tag A} {y : Tag B} {z : Tag C}
variable {M : Form (A.gen ⊗ₒ H.X)} {M' : Form (A.gen ⊗ₒ K.X)}

theorem Has.link (h : x.Has H M) (k : x.Has K M') : Link H M K M' :=
  (x.closure h).mp k

theorem Has.fair (h : x.Has H M) : Fair H.form M := (h.link h).cross

theorem Has.near (h : x.Has H M) : edist M (A.form.tensor H.form) < ∞ :=
  x.nearby h

theorem Has.via (h : x.Has H M) (t : Link H M K M') : x.Has K M' :=
  (x.closure h).mpr t

theorem Has.eq {x' : Tag A} (h : x.Has H M) (g : x'.Has H M) : x = x' := by
  apply Tag.ext
  funext K M'
  exact propext ((x.closure h).trans (x'.closure g).symm)

theorem exists_tag [FormScales R] (m : Fair H.form M)
    (hm : edist M (A.form.tensor H.form) < ∞) :
    ∃ x : Tag A, x.Has H M :=
  ⟨{ Has := Link H M
     rep := ⟨_, _, Link.refl m⟩
     closure := fun l => ⟨l.symm.trans, l.trans⟩
     nearby := fun l => l.nearby hm }, Link.refl m⟩

/-- Integrality of the arrow between tags. -/
structure Pass (x : Tag A) (y : Tag B) (f : Mor A.gen B.gen) : Prop where
  cross : ∀ {H M K N}, x.Has H M → y.Has K N → Cross H.form M K.form N f

/-- Isometry between tags. -/
def Carries (x : Tag A) (y : Tag B) (e : IsoA A.gen B.gen) : Prop :=
  Pass x y e.hom ∧ Pass y x e.inv

variable {N : Form (B.gen ⊗ₒ K.X)} {f : Mor A.gen B.gen} {e : IsoA A.gen B.gen}

theorem id (x : Tag A) : Pass x x (aid _) :=
  ⟨fun h k => (h.link k).cross⟩

theorem Pass.add (h : Pass x y f) {g : Mor A.gen B.gen} (k : Pass x y g) :
    Pass x y (f + g) :=
  ⟨fun m n => (h.cross m n).add (k.cross m n)⟩

theorem Pass.along (h : Pass x y f) {g : Mor A.gen B.gen} (p : f = g) :
    Pass x y g := p ▸ h

theorem carries_id (x : Tag A) : Carries x x (.refl _) := ⟨x.id,x.id⟩

theorem Carries.symm (h : Carries x y e) : Carries y x e.symm := ⟨h.2,h.1⟩

theorem Carries.eq {x' : Tag A} (h : Carries x x' (.refl _)) : x = x' := by
  obtain ⟨H,M,m⟩ := x.rep
  obtain ⟨K,N,n⟩ := x'.rep
  exact (m.via ⟨h.1.cross m n,h.2.cross n m⟩).eq n

section
variable [FormScales R]

theorem Pass.seq (h : Pass x y f) {g : Mor B.gen C.gen} (k : Pass y z g) :
    Pass x z (f ≫ₐ g) := by
  obtain ⟨K,N,n⟩ := y.rep
  exact ⟨fun m q => (h.cross m n).seq K.test (k.cross n q)⟩

theorem Carries.trans (h : Carries x y e) {d} (k : Carries y z d) :
    Carries x z (e.trans d) := ⟨h.1.seq k.1,k.2.seq h.2⟩

/-- Can test on just a single pair of representatives. -/
theorem pass (m : x.Has H M) (n : y.Has K N)
    (c : Cross H.form M K.form N f) : Pass x y f := by
  refine ⟨fun p q => ?_⟩
  simpa only [Mor.aid_seq, Mor.seq_aid] using
    (p.link m).cross.seq H.test (c.seq K.test (n.link q).cross)

theorem carries (m : x.Has H M) (n : y.Has K N)
    (c : Meet H.form M K.form N e) : Carries x y e :=
  ⟨pass m n c.1, pass n m c.2⟩

variable {P : Form (B.gen ⊗ₒ H.X)}

/-- Can test by ordinary integrality at a common pad. -/
theorem pass_iff (m : x.Has H M) (p : y.Has H P) :
    Pass x y f ↔ M.Integral P (f ⊗ₐ aid H.X) :=
  ⟨fun h => (h.cross m p).same H.test p.fair,
    fun h => pass m p (cross_left m.fair h)⟩

theorem carries_iff (m : x.Has H M) (p : y.Has H P) :
    Carries x y e ↔ Fits M P (e.tensor (.refl H.X)) := by
  rw [Carries, pass_iff m p, pass_iff p m, Fits, Form.reframe_eq_iff]
  rfl

theorem Has.unique {L : Form (A.gen ⊗ₒ H.X)} (m : x.Has H M)
    (p : x.Has H L) : M = L := by
  have h := (carries_iff m p).mp x.carries_id
  replace h := h.along (d := .refl _) (IsoA.ext (tMap_aid ..))
  exact (M.reframe_refl).symm.trans h
end

variable [NeutralTensor R]

theorem Has.grow (m : x.Has H M) (K : Pad R) :
    x.Has (H.tensor K) (grow M K.form) :=
  m.via (m.fair.grows _)

/-- Always a common pad. -/
theorem common (x : Tag A) (y : Tag B) :
    ∃ H M N, x.Has H M ∧ y.Has H N := by
  obtain ⟨H,M,m⟩ := x.rep
  obtain ⟨K,N,n⟩ := y.rep
  refine ⟨H.tensor K, _, (grow N H.form).reframe
    ((IsoA.refl _).tensor (tBraid _ _)), m.grow K, ?_⟩
  exact (n.grow H).via ((n.grow H).fair.rename (spin K.form H.form) rfl)

variable [FormScales R]

theorem exists_base (A : R.Bundle) :
    ∃ x : Tag A, ∀ H : Pad R, x.Has H (A.form.tensor H.form) := by
  obtain ⟨x,m⟩ := exists_tag (A := A) (H := Pad.unit R)
    (fair_old A.form _) (by rw [edist_self]; exact ENNReal.coe_lt_top)
  exact ⟨x, fun H => m.via
    ⟨cross_old _ _ A.form.integral_aid, cross_old _ _ A.form.integral_aid⟩⟩

def base (A : R.Bundle) : Tag A := (exists_base A).choose

theorem has_base (A : R.Bundle) (H : Pad R) :
    (base A).Has H (A.form.tensor H.form) := (exists_base A).choose_spec H

theorem base_pass (h : A.form.Integral B.form f) :
    Pass (base A) (base B) f :=
  pass (has_base A (Pad.unit R)) (has_base B (Pad.unit R)) (cross_old _ _ h)

end Tag

/-! Tensor products on independent pads. -/

namespace Tag

variable {A B C D : R.Bundle} {x : Tag A} {y : Tag B} {z : Tag C} {w : Tag D}
variable [NeutralTensor R] [FormScales R]

theorem exists_tensor (x : Tag A) (y : Tag B) :
    ∃ z : Tag (A.tensor B), ∀ {H M K N}, x.Has H M → y.Has K N →
      z.Has (H.tensor K) (mix M N) := by
  obtain ⟨H,M,m⟩ := x.rep
  obtain ⟨K,N,n⟩ := y.rep
  have near := Form.finite_tensor_scale m.near n.near
  rw [← Form.edist_reframe _ _ (weave ..)] at near
  change edist (mix M N) (mix _ _) < _ at near
  rw [mix_old, Bundle.tensor_form] at near
  obtain ⟨z,q⟩ := exists_tag (A := A.tensor B) (H := H.tensor K)
    (m.fair.tensor n.fair) near
  refine ⟨z, fun p r => q.via ?_⟩
  have f := (m.link p).cross.tensor (n.link r).cross
  have g := (p.link m).cross.tensor (r.link n).cross
  rw [tMap_aid] at f g
  exact ⟨f,g⟩

def tensor (x : Tag A) (y : Tag B) : Tag (A.tensor B) :=
  (exists_tensor x y).choose

variable {H K : Pad R} {M : Form (A.gen ⊗ₒ H.X)} {N : Form (B.gen ⊗ₒ K.X)}

theorem Has.tensor (m : x.Has H M) (n : y.Has K N) :
    (x.tensor y).Has (H.tensor K) (mix M N) :=
  (exists_tensor x y).choose_spec m n

theorem tensor_base (A B : R.Bundle) :
    (base A).tensor (base B) = base (A.tensor B) := by
  let H := Pad.unit R
  have h := (has_base A H).tensor (has_base B H)
  rw [mix_old, Bundle.tensor_form] at h
  exact h.eq (has_base ..)

theorem Pass.tensor {f} (h : Pass x y f) {g} (k : Pass z w g) :
    Pass (x.tensor z) (y.tensor w) (f ⊗ₐ g) := by
  obtain ⟨_,_,m⟩ := x.rep
  obtain ⟨_,_,n⟩ := y.rep
  obtain ⟨_,_,p⟩ := z.rep
  obtain ⟨_,_,q⟩ := w.rep
  exact pass (m.tensor p) (n.tensor q) ((h.cross m n).tensor (k.cross p q))

theorem Carries.tensor {e} (h : Carries x y e) {d} (k : Carries z w d) :
    Carries (x.tensor z) (y.tensor w) (e.tensor d) := ⟨h.1.tensor k.1,h.2.tensor k.2⟩

theorem braid (x : Tag A) (y : Tag B) :
    Carries (x.tensor y) (y.tensor x) (tBraid A.gen B.gen) := by
  obtain ⟨H,M,m⟩ := x.rep
  obtain ⟨K,N,n⟩ := y.rep
  refine carries (m.tensor n) (n.tensor m)
    ((m.tensor n).fair.rename (spin H.form K.form) ?_)
  apply ((mixing M N).symm.trans <| (spin ..).trans (mixing ..)).along
  unfold weave spectatorSwap
  strings

theorem associate (x : Tag A) (y : Tag B) (z : Tag C) :
    Carries ((x.tensor y).tensor z) (x.tensor (y.tensor z))
      (tAssoc A.gen B.gen C.gen) := by
  obtain ⟨H,M,m⟩ := x.rep
  obtain ⟨K,N,n⟩ := y.rep
  obtain ⟨J,P,p⟩ := z.rep
  have u := (m.tensor n).tensor p
  refine carries u (m.tensor (n.tensor p))
    (u.fair.rename (roll H.form K.form J.form) ?_)
  apply ((mixing (mix M N) P).symm.trans <|
    ((mixing M N).symm.tensor (.refl P)).trans <|
    (roll ..).trans <|
    ((Fits.refl M).tensor (mixing N P)).trans (mixing ..)).along
  unfold weave spectatorSwap
  strings

theorem left (x : Tag A) :
    Carries ((base R.unit).tensor x) x (tLUnit A.gen) := by
  obtain ⟨H,M,m⟩ := x.rep
  have u := (has_base R.unit (Pad.unit R)).tensor m
  refine carries u m (u.fair.rename (lunit H.form) ?_)
  apply ((mixing (R.unit.form.tensor R.unit.form) M).symm.trans <|
    ((lunit R.unit.form).tensor (.refl M)).trans (lunit M)).along
  unfold weave spectatorSwap
  strings

theorem right (x : Tag A) :
    Carries (x.tensor (base R.unit)) x (tRUnit A.gen) := by
  have e := (braid x (base R.unit)).trans (left x)
  rwa [show (tBraid A.gen R.unit.gen).trans (tLUnit A.gen) = tRUnit A.gen by strings] at e

/-- Tensoring with the pad: recovers the balanced form itself. -/
theorem Has.recovers (m : x.Has H M) :
    (x.tensor (base H.obj)).Has H (M.tensor H.form) := by
  have u := m.tensor (has_base H.obj (Pad.unit R))
  rw [H.eqn] at u
  refine u.via (u.fair.rename (runit H.form) ?_)
  apply ((mixing M (H.form.tensor R.unit.form)).symm.trans <|
    ((Fits.refl M).tensor (runit H.form)).trans m.fair.swap).along
  unfold weave spectatorSwap
  strings

end Tag
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror
