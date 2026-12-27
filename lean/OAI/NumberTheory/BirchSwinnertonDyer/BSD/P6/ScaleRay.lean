module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MotionScale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TTb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Atlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlaceAtlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TMap.Aligned
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TMap2

/-!
# Nominal scaling and ray charts

The actual slot charts are restricted to nominal twists along `Scale.actual`.
Thus Γ is definitionally the same at these twists. In a chamber, this
restriction is high-for-high and compatible with localization; a PMat
is still a PMat.

The reindex and glue transactions are restricted to nominal twists too;
no high-for-high needed there.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open P2 P4 SharedCat Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I J I' J' : Type}
variable {u : I → ℝ} {v : J → ℝ}

namespace Motion

variable (s : Finset ℝ)

abbrev nominalRays (u : I → ℝ) (s : Finset ℝ) :
    RayData ↥s (Ctrl u ℝ) (NT u s) :=
  (atlas (Ctrl u Pole)).rays ↥s (Ctrl u Seam)

variable {b : Budget J}

abbrev Actual (b : Budget J) (s : Finset ℝ) := TTb b ↥s

abbrev actualRays (b : Budget J) (s : Finset ℝ) :
    RayData ↥s (Ctrl b.u ℝ) (Actual b s) :=
  LegTwist.rays (nominalRays b.u s) (ClosedLeg b)

/-- Inclusion of ordinary twists. -/
def plain (b : Budget J) (s : Finset ℝ) :
    TMap (NT b.u s) (Actual b s) := TMap.ofHom LegTwist.plain

@[simp] lemma plain_apply (x : NT b.u s) : plain b s x = LegTwist.plain x := rfl

@[simp] lemma plain_lin : (plain b s).lin = LegTwist.plain := rfl

lemma aligned_plain :
    (plain b s).Aligned (nominalRays b.u s) (actualRays b s) :=
  ⟨.id _,fun _ => ⟨_,le_rfl⟩,fun _ _ _ => rfl⟩

namespace Scale

section

variable (S : Scale u v) (R : Realization)
variable {s}

lemma sc_ray (b) (w : Ctrl u ℝ) :
    S.sc ((atlas (Ctrl u Pole)).ray b w) =
      (atlas (Ctrl v Pole)).ray b (S.sc w) := by
  apply Ctrl.ext
  funext j
  exact (mul_smul (S.place j).len (w (S.idx j))
    (Pole.atBase (RefinesPole.place b))).symm

lemma lin_ray (a : ↥s) (b) (w : Ctrl u ℝ) :
    (S.tau R s).lin ((nominalRays u s).ray a b w) =
      (nominalRays v s).ray a b (S.sc w) := by
  change (S.tau R s).lin (.unary a ((atlas _).ray b w)) = _
  rw [lin_unary,sc_ray]
  rfl

lemma rays_tau :
    (S.tau R s).Rays (nominalRays u s) (nominalRays v s) := by
  intro a x y
  exact ⟨a, ⟨S.sc x,map_nonneg _ x.2⟩, ⟨S.sc y,map_nonneg _ y.2⟩,
    Subtype.ext (lin_ray ..),Subtype.ext (lin_ray ..)⟩

variable {S}

lemma Proper.aligned_tau (h : S.Proper) :
    (S.tau R s).Aligned (nominalRays u s) (nominalRays v s) :=
  ⟨S.sc,h.cofinal,S.lin_ray R⟩

end

def actual (S : Scale u b.u) (R : Realization) (s : Finset ℝ) :
    TMap (NT u s) (Actual b s) :=
  (S.tau R s).trans (plain b s)

variable (S : Scale u b.u) (R : Realization)
variable {s}

lemma actual_apply (x : NT u s) :
    S.actual R s x = LegTwist.plain (S.tau R s x) := rfl

lemma actual_lin (x : NT u s) :
    (S.actual R s).lin x = LegTwist.plain ((S.tau R s).lin x) := rfl

lemma rays_actual :
    (S.actual R s).Rays (nominalRays u s) (actualRays b s) :=
  (S.rays_tau R).trans (aligned_plain s).rays

variable {S}

lemma Proper.aligned_actual (h : S.Proper) :
    (S.actual R s).Aligned (nominalRays u s) (actualRays b s) :=
  (h.aligned_tau R).trans (aligned_plain s)

variable {u' : I' → ℝ} {b' : Budget J'}

lemma Lift.actual_reindex {T : Scale u' b'.u} {n : I' → I} {p : J' → J}
    (h : S.Lift T n p) (hp : (b.comp p).LinLe b') (x : NT u s) :
    (S.actual R s x).reindex p hp =
      T.actual R s (x.reindex n h.nominal) := by
  rw [actual_apply,actual_apply,← h.tau R]
  rfl

end Scale

section

variable (r : J → I) (hr : Lin v (u ∘ r))

def reindexNT : TMap (NT u s) (NT v s) := TMap.ofHom (Twist.reindexHom r hr)

@[simp] lemma reindexNT_apply (x : NT u s) : reindexNT s r hr x = x.reindex r hr := rfl
@[simp] lemma reindexNT_lin (x : NT u s) : (reindexNT s r hr).lin x = x.reindex r hr := rfl

lemma rays_reindexNT :
    (reindexNT s r hr).Rays (nominalRays u s) (nominalRays v s) := by
  intro a x y
  have e (b : Bool) (w : Ctrl u ℝ) :
      (reindexNT s r hr).lin ((nominalRays u s).ray a b w) =
        (nominalRays v s).ray a b (Ctrl.reindex r hr w) := by
    change (Twist.unary a ((atlas _).ray b w)).reindex r hr = _
    rw [Twist.reindex_unary]
    rfl
  exact ⟨a, ⟨Ctrl.reindex r hr x,fun _ => x.2 _⟩, ⟨Ctrl.reindex r hr y,fun _ => y.2 _⟩,
    Subtype.ext (e ..),Subtype.ext (e ..)⟩

end

end Motion

namespace SplitZone
open Motion

variable {s t w : Finset ℝ} (h : SplitZone s t w)

/-- Nominal external sum of twisting parameters. -/
def stackNT (u : I → ℝ) : TMap₂ (NT u s) (NT u t) (NT u w) where
  toFun := h.glue
  lin₁ := Twist.extendHom (incZone h.sub_left)
  lin₂ := Twist.extendHom (incZone h.sub_right)
  add₁ _ _ _ := by
    rw [glue,Twist.extend_add,add_right_comm]
    rfl
  add₂ _ _ _ := by
    rw [glue,Twist.extend_add,← add_assoc]
    rfl

@[simp] lemma stackNT_apply (x : NT u s) (y : NT u t) :
    h.stackNT u x y = h.glue x y := rfl

@[simp] lemma stackNT_lin₁ (x : NT u s) :
    (h.stackNT u).lin₁ x = x.extend (incZone h.sub_left) := rfl

@[simp] lemma stackNT_lin₂ (y : NT u t) :
    (h.stackNT u).lin₂ y = y.extend (incZone h.sub_right) := rfl

lemma stackNT_flip : (h.stackNT u).flip = h.symm.stackNT u :=
  TMap₂.ext (fun _ _ => h.glue_comm ..)

lemma rays_stackNT_left (x : NT u s) :
    ((h.stackNT u).left x).Rays (nominalRays u t) (nominalRays u w) := by
  intro a l r
  exact ⟨incZone h.sub_right a, l, r,
    Subtype.ext (Twist.extend_unary ..),Subtype.ext (Twist.extend_unary ..)⟩

lemma rays_stackNT_right (y : NT u t) :
    ((h.stackNT u).right y).Rays (nominalRays u s) (nominalRays u w) := by
  rw [← TMap₂.flip_left,stackNT_flip]
  exact h.symm.rays_stackNT_left y

end SplitZone
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
