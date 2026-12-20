module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Spec

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


/-! Marked points and sections; line on D. -/

namespace BFlag

abbrev Mark (d : ℕ) := Side × Fin d

variable {X S : Scheme.{0}}

abbrev HD (F : BFlag X) (m : ℕ) : (F.D m).Line := (F.ι m).lineMap F.H

namespace Split

variable {d m n : ℕ} {F : BFlag X} {π : X ⟶ S} (h : F.Split π d)

def σ (b : Mark d) : S ⟶ X :=
  (h.split b.1 b.2).choose

@[reassoc (attr := simp)]
theorem σ_comp (b : Mark d) : h.σ b ≫ π = 𝟙 S :=
  (h.split b.1 b.2).choose_spec.1

theorem σ_x (b : Mark d) : (h.σ b).rawMap F.x = 0 :=
  (h.split b.1 b.2).choose_spec.2.1

theorem σ_axis (b : Mark d) : (h.σ b).rawMap (F.axis b.1) = 0 :=
  (h.split b.1 b.2).choose_spec.2.2.1

theorem σ_mark (b : Mark d) (j : Fin d) :
    (h.σ b).rawMap (F.mark b.1 j) = if b.2 = j then 1 else 0 :=
  (h.split b.1 b.2).choose_spec.2.2.2 j

def σD (hm : 0 < m) (b : Mark d) : S ⟶ F.D m :=
  X.cutLift (h.σ b) (by rw [map_pow, σ_x, zero_pow hm.ne'])

@[reassoc (attr := simp)]
theorem σD_ι (hm : 0 < m) (b : Mark d) : h.σD hm b ≫ F.ι m = h.σ b :=
  X.cutLift_ι ..

def σK (hm : 0 < m) (hn : 0 < n) (b : Mark d) : S ⟶ F.K b.1 m n :=
  (F.D m).cutLift (h.σD hm b) (by
    rw [map_pow, axisD, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, σD_ι, σ_axis,
      zero_pow hn.ne'])

@[reassoc (attr := simp)]
theorem σK_κι (hm : 0 < m) (hn : 0 < n) (b : Mark d) :
    h.σK hm hn b ≫ F.κι b.1 m n = h.σD hm b :=
  (F.D m).cutLift_ι ..

abbrev point (b : Mark d) (s : S) : X := h.σ b s

abbrev pointD (hm : 0 < m) (b : Mark d) (s : S) : F.D m := h.σD hm b s

abbrev pointK (hm : 0 < m) (hn : 0 < n) (b : Mark d) (s : S) : F.K b.1 m n :=
  h.σK hm hn b s

@[simp]
theorem ι_pointD (hm : 0 < m) (b : Mark d) (s : S) :
    F.ι m (h.pointD hm b s) = h.point b s := by
  rw [pointD, point, ← Scheme.Hom.comp_apply, σD_ι]

@[simp]
theorem κι_pointK (hm : 0 < m) (hn : 0 < n) (b : Mark d) (s : S) :
    F.κι b.1 m n (h.pointK hm hn b s) = h.pointD hm b s := by
  rw [pointK, pointD, ← Scheme.Hom.comp_apply, σK_κι]

end Split
end BFlag

namespace Panel

open BFlag

variable {k : Type} [Field k] {d m n : ℕ} (P : Panel k d)

abbrev HD := P.F.HD

theorem split : P.F.Split P.π d := P.surface.toSplit

abbrev point (b : Mark d) : P.X := P.split.point b (IsLocalRing.closedPoint k)

abbrev pointD (hm : 0 < m) (b : Mark d) : P.D m :=
  P.split.pointD hm b (IsLocalRing.closedPoint k)

abbrev pointK (hm : 0 < m) (hn : 0 < n) (b : Mark d) : P.K b.1 m n :=
  P.split.pointK hm hn b (IsLocalRing.closedPoint k)

@[simp]
theorem ι_pointD (hm : 0 < m) (b : Mark d) : P.ι m (P.pointD hm b) = P.point b :=
  P.split.ι_pointD ..

@[simp]
theorem κι_pointK (hm : 0 < m) (hn : 0 < n) (b : Mark d) :
    P.κι b.1 m n (P.pointK hm hn b) = P.pointD hm b :=
  P.split.κι_pointK ..

end Panel

end OAI.AlgebraicGeometry.FunctionFieldBSD
