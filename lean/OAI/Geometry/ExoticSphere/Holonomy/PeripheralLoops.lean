import OAI.Geometry.ExoticSphere.Holonomy.PuncturedPlane

/-!
The peripheral loops on the twice punctured plane represent the two free generators and the inverse
of their ordered product.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Holonomy
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Pages.PlanarCurves
open Set Function Filter _root_.Topology

open OAI.AlgebraicTopology.GroupoidVanKampen Path.Homotopic.Quotient
open scoped PathOrder unitInterval

namespace HeightDecomposition
variable {S : Manifold.Collars.OrientedManifold 2} (b : HeightDecomposition S) (pt : b.Seam → S.X)
    (ok : ∀ i, pt i ∈ b.M i) (o : b.Seam)

lemma circuit_self : b.circuit pt ok o o = Path.Homotopic.Quotient.refl _ := by
  rw [circuit, viaL, viaR, diskPath_refl, diskPath_refl, trans_refl]

omit b in
lemma split_diskPath (A B : Manifold.Collars.OrientedEmbedding Disk S) {x y : S.X} (q : Path x y)
    (t : I)
    (fst : ∀ s ≤ t, q s ∈ range A.f) (snd : ∀ s, t ≤ s → q s ∈ range B.f)
    (hx : x ∈ range A.f) (hy : y ∈ range B.f) :
    Path.Homotopic.Quotient.mk q = diskPath A hx (fst t le_rfl) ◇> diskPath B
      (snd t le_rfl) hy := by
  let p := (q.subpath 0 t).cast q.source.symm rfl
  let r := (q.subpath t 1).cast rfl q.target.symm
  rw [diskPath_eq_pathClass _ _ _ p, diskPath_eq_pathClass _ _ _ r, ← mk_trans]
  · have g := Path.Homotopy.subpathTransSubpath q 0 t 1
    rw [Path.subpath_zero_one] at g
    symm
    exact Quotient.sound ⟨g.pathCast q.source.symm q.target.symm⟩
  · intro s
    have h := mem_range_self (f := q.subpath t 1) s
    rw [Path.range_subpath_of_le _ _ _ (by exact t.prop.2)] at h
    obtain ⟨u, e, h⟩ := h
    exact h ▸ snd u e.1
  · intro s
    have h := mem_range_self (f := q.subpath 0 t) s
    rw [Path.range_subpath_of_le _ _ _ (by exact t.prop.1)] at h
    obtain ⟨u, e, h⟩ := h
    exact h ▸ fst u e.2

def leftPath {x : S.X} (hx : x ∈ b.L) : PathClass (pt o) x :=
  diskPath b.left (b.ml o (ok o)) hx

private def orbit {x : S.X} {i} (hx : x ∈ b.M i) : PathClass (pt o) x :=
  diskPath b.right (b.mr o (ok o)) (b.mr i hx)

private lemma orbit_eq_circuit_comp {x : S.X} {i} (hx : x ∈ b.M i) :
    b.orbit pt ok o hx = b.circuit pt ok o i ◇> b.leftPath pt ok o (b.ml i hx) := by
  rw [circuit, viaR, viaL, leftPath, trans_assoc, diskPath_trans,
    ← diskPath_mono (b.ml i) (ok i) hx, diskPath_mono (b.mr i), diskPath_trans]
  rfl

lemma pass {x y : S.X} {i j} (hx : x ∈ b.M i) (hy : y ∈ b.M j) :
    b.leftPath pt ok o (b.ml i hx) ◇> diskPath b.right (b.mr i hx) (b.mr j hy) =
      (b.circuit pt ok o i).symm ◇> b.circuit pt ok o j ◇> b.leftPath pt ok o (b.ml j hy) := by
  calc _
    _ = (b.circuit pt ok o i).symm ◇>
        (b.orbit pt ok o hx ◇> diskPath b.right (b.mr i hx) (b.mr j hy)) := by
          rw [← trans_assoc, orbit_eq_circuit_comp, pathClass_symm_cancel_left]
    _ = _ := by rw [orbit, diskPath_trans, trans_assoc, ← b.orbit_eq_circuit_comp pt ok o hy]; rfl

lemma leftPath_comp {x y : S.X} (hx : x ∈ b.L) (hy : y ∈ b.L) :
    b.leftPath pt ok o hx ◇> diskPath b.left hx hy = b.leftPath pt ok o hy := diskPath_trans ..

lemma left_to_right {x : S.X} (q : Path x x) (t : I)
    (fst : ∀ s ≤ t, q s ∈ b.L) (snd : ∀ s, t ≤ s → q s ∈ b.R)
    {i j} (hx : x ∈ b.M i) (hy : q t ∈ b.M j) :
    b.leftPath pt ok o (b.ml i hx) ◇> Path.Homotopic.Quotient.mk q =
      (b.circuit pt ok o j).symm ◇> b.circuit pt ok o i ◇> b.leftPath pt ok o (b.ml i hx) := by
  rw [split_diskPath _ _ q t fst snd (b.ml i hx) (b.mr i hx),
    ← trans_assoc, leftPath_comp]
  exact b.pass pt ok o hy hx

lemma right_to_left {x : S.X} (q : Path x x) (t : I)
    (fst : ∀ s ≤ t, q s ∈ b.R) (snd : ∀ s, t ≤ s → q s ∈ b.L)
    {i j} (hx : x ∈ b.M i) (hy : q t ∈ b.M j) :
    b.leftPath pt ok o (b.ml i hx) ◇> Path.Homotopic.Quotient.mk q =
      (b.circuit pt ok o i).symm ◇> b.circuit pt ok o j ◇> b.leftPath pt ok o (b.ml i hx) := by
  rw [split_diskPath _ _ q t fst snd (b.mr i hx) (b.ml i hx),
    ← trans_assoc, b.pass pt ok o hx hy, trans_assoc, leftPath_comp]

end HeightDecomposition

lemma FreeLoops.flip {X : Type} [TopologicalSpace X] {E : Type}
    {x : X} {g : E → PathClass x x} (h : FreeLoops x g)
    (c : E → Prop) [DecidablePred c] :
    FreeLoops x (fun i => if c i then (g i).symm else g i) := by
  intro G _ dye
  obtain ⟨f, ⟨gen, u, m⟩, uniq⟩ :=
    h G (fun i => if c i then (dye i)⁻¹ else dye i)
  refine ⟨f, ⟨fun i => ?_, u, m⟩, ?_⟩
  · dsimp only
    split_ifs with a
    · have k := m (g i).symm (g i)
      rw [symm_trans, u, gen, ite_eq_left a] at k
      exact mul_inv_eq_one.mp k.symm
    · rw [gen, ite_eq_right a]
  · rintro f' ⟨v, t, s⟩
    refine uniq _ ⟨fun i => ?_, t, s⟩
    split_ifs with a
    · specialize v i
      dsimp only at v
      rw [ite_eq_left a] at v
      have k := s (g i) (g i).symm
      rw [trans_symm, t, v] at k
      exact eq_inv_of_mul_eq_one_left k.symm
    · specialize v i
      dsimp only at v
      rwa [ite_eq_right a] at v

namespace PeripheralLoops
open BandIntervals

abbrev seam := Fin 3

abbrev pt (i : seam) := (pageTwoHeightDecomposition.middle i).f (0, 0)

abbrev mark := pt 1

lemma ok (i : seam) : pt i ∈ pageTwoHeightDecomposition.M i := ⟨_, rfl⟩

abbrev seamLoop (i : seam) : PathClass mark mark :=
  pageTwoHeightDecomposition.circuit pt ok (1 : seam) i

abbrev p := (seamLoop 0).symm

abbrev q := seamLoop 2

abbrev gen : Fin 2 → PathClass mark mark := ![p, q]

def spots : Fin 2 ≃ {i : seam // i ≠ 1} where
  toFun := ![⟨0, by decide⟩, ⟨2, by decide⟩]
  invFun i := ![0, 0, 1] i.val
  left_inv i := by fin_cases i <;> rfl
  right_inv := by rintro ⟨i,e⟩; fin_cases i <;> first | rfl | exact (e rfl).elim

theorem free : FreeLoops mark gen := by
  refine ((pageTwoHeightDecomposition.free pt ok (1 : seam)).flip (fun i => i.val =
        (0 : seam))).reindex spots ?_
  intro i
  fin_cases i <;> rfl

abbrev Tip := Option (Fin 2)

def boundaryLoop : Tip → PathClass mark mark
  | none => (p ◇> q).symm
  | some i => gen i

variable (i : Tip) (d : ℝ) (hd : d ∈ Ioc (0 : ℝ) 8)

open Real

def ccw : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * π * t.val)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

include hd in
lemma continuous_cuffLoop : Continuous (fun z => cuff i (z, d)) :=
  continuous_iff_continuousAt.mpr fun _ =>
    (positiveAt_cuff (by decide) i hd).regular.contMDiffAt.continuousAt.comp
      (continuous_id.prodMk continuous_const).continuousAt

def cuffLoop (hd : d ∈ Ioc (0 : ℝ) 8) : Path (cuff i (1, d)) (cuff i (1, d)) :=
  ccw.map (continuous_cuffLoop i d hd)

open BandIntervals.HeightProfile

lemma cuffLoop_some_apply (j : Fin 2) (t : I) :
    (cuffLoop (some j) d hd t).val =
      ⟨(j.val : ℝ) + (d/32)*cos (2*π*t.val), (d/32)*sin (2*π*t.val)⟩ := by
  rw [cuffLoop, Path.map_coe, comp_apply, cuff_val (by decide) _ hd, collarMap_some]
  change (j.val : ℂ) + (d/32) • (Circle.exp (2*π*t.val) : ℂ) = _
  rw [Circle.coe_exp]
  apply Complex.ext
  · rw [Complex.add_re, Complex.smul_re, Complex.exp_ofReal_mul_I_re]; simp
  · rw [Complex.add_im, Complex.smul_im, Complex.exp_ofReal_mul_I_im]; simp

lemma cuffLoop_none_apply (t : I) :
    (cuffLoop none d hd t).val =
      ⟨32/d * cos (2*π*t.val), -(32/d * sin (2*π*t.val))⟩ := by
  rw [cuffLoop, Path.map_coe, comp_apply, cuff_val (by decide) _ hd, collarMap_none]
  change ((d/32) • (Circle.exp (2*π*t.val) : ℂ))⁻¹ = _
  rw [Complex.real_smul, mul_inv, ← Circle.coe_inv, ← Circle.exp_neg,
    ← Complex.ofReal_inv, inv_div, ← Complex.real_smul, Circle.coe_exp]
  apply Complex.ext
  · rw [Complex.smul_re, Complex.exp_ofReal_mul_I_re, cos_neg]; rfl
  · rw [Complex.smul_im, Complex.exp_ofReal_mul_I_im, sin_neg]; simp

lemma in_left {z} (h : 0 ≤ Y z) : z ∈ pageTwoHeightDecomposition.L := by
  apply (two.left_iff z).mpr
  rcases h.eq_or_lt with h|h
  · have w := (two.mem ..).mp z.prop h.symm
    change 0 < two.w (X z) at w
    linarith
  · linarith [two.noneg (X z)]

lemma in_right {z} (h : Y z ≤ 0) : z ∈ pageTwoHeightDecomposition.R := by
  apply (two.right_iff z).mpr
  rcases h.eq_or_lt with h|h
  · have w := (two.mem ..).mp z.prop h
    change 0 < two.w (X z) at w
    linarith
  · linarith [two.noneg (X z)]

def initialSeam : Tip → seam
  | none => 2
  | some i => ![1,2] i

def midpoint : Tip → seam
  | none => 0
  | some i => ![0,1] i

private abbrev middle : I := ⟨1/2, by constructor <;> norm_num⟩

private lemma on_ray (j : seam) (z) (h : Y z = 0)
    (g : X z ∈ range (two.bandEmbedding j).f) : z ∈ pageTwoHeightDecomposition.M j :=
  (two.middle_iff ..).mpr ⟨g, by rw [h, abs_zero]; exact (two.arcs ..).mpr ⟨j, g⟩⟩

lemma initial_mem (hd : d ∈ Ioc (0 : ℝ) 8) :
    cuff i (1, d) ∈ pageTwoHeightDecomposition.M (initialSeam i) := by
  rw [← (cuffLoop i d hd).source]
  cases i with
  | none =>
    apply on_ray
    · rw [Y, cuffLoop_none_apply]; simp
    rw [X, cuffLoop_none_apply]
    apply (mem_top _).mpr
    simpa using show 1 < 32/d from (lt_div_iff₀ hd.1).mpr (by linarith [hd.2])
  | some i =>
    apply on_ray
    · rw [Y, cuffLoop_some_apply]; simp
    rw [X, cuffLoop_some_apply]
    fin_cases i
    · apply (mem_core _).mpr
      constructor <;> simp <;> linarith [hd.1, hd.2]
    · apply (mem_top _).mpr
      simp; linarith [hd.1]

private lemma terminal_mem :
    cuffLoop i d hd PeripheralLoops.middle ∈ pageTwoHeightDecomposition.M (midpoint i) := by
  have e : 2 * π * PeripheralLoops.middle.val = π := by dsimp [PeripheralLoops.middle]; ring
  cases i with
  | none =>
    apply on_ray
    · rw [Y, cuffLoop_none_apply, e]; simp
    rw [X, cuffLoop_none_apply, e]
    apply (mem_down _).mpr
    have := hd.1
    simpa using show 0 < 32/d by positivity
  | some i =>
    apply on_ray
    · rw [Y, cuffLoop_some_apply, e]; simp
    rw [X, cuffLoop_some_apply, e]
    fin_cases i
    · apply (mem_down _).mpr
      simp; linarith [hd.1]
    · apply (mem_core _).mpr
      constructor <;> simp <;> linarith [hd.1, hd.2]

private lemma day {s : I} (h : s ≤ PeripheralLoops.middle) : 0 ≤ sin (2*π*s.val) := by
  change s.val ≤ 1/2 at h
  exact sin_nonneg_of_nonneg_of_le_pi (by nlinarith [s.prop.1, pi_pos])
    (by nlinarith [pi_pos])

private lemma reflections {s : I} (h : PeripheralLoops.middle ≤ s) : sin (2*π*s.val) ≤ 0 := by
  change 1/2 ≤ s.val at h
  rw [show 2*π*s.val = (2*π*s.val - π) + π by ring, sin_add_pi]
  exact neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos])
    (by nlinarith [pi_pos,s.prop.2]))

def approach (hd : d ∈ Ioc (0 : ℝ) 8) : PathClass mark (cuff i (1, d)) :=
  pageTwoHeightDecomposition.leftPath pt ok (1 : seam) (pageTwoHeightDecomposition.ml _
      (initial_mem i d hd))

private lemma finite_leg (j : Fin 2) :
    (seamLoop (midpoint j)).symm ◇> seamLoop (initialSeam j) = boundaryLoop j := by
  have e : seamLoop 1 = Path.Homotopic.Quotient.refl mark :=
    pageTwoHeightDecomposition.circuit_self ..
  fin_cases j
  · change p ◇> seamLoop 1 = p
    rw [e, trans_refl]
  · change (seamLoop 1).symm ◇> q = q
    rw [e, pathClass_symm_refl, refl_trans]

private lemma infinite_leg :
    (seamLoop (initialSeam none)).symm ◇> seamLoop (midpoint none) = boundaryLoop none := by
  change q.symm ◇> seamLoop 0 = ((seamLoop 0).symm ◇> q).symm
  rw [pathClass_trans_symm, pathClass_symm_symm]

theorem conjugacy :
    approach i d hd ◇> mk (cuffLoop i d hd) = boundaryLoop i ◇> approach i d hd := by
  have hz := hd.1
  cases i with
  | some j =>
    rw [← finite_leg]
    exact pageTwoHeightDecomposition.left_to_right pt ok (1 : seam)
      (cuffLoop _ d hd) PeripheralLoops.middle
      (fun s h => in_left <| by rw [Y,cuffLoop_some_apply]; exact mul_nonneg (by positivity) (day h))
      (fun s h => in_right <| by
        rw [Y,cuffLoop_some_apply]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (reflections h))
      (initial_mem _ d hd) (terminal_mem _ d hd)
  | none =>
    rw [← infinite_leg]
    exact pageTwoHeightDecomposition.right_to_left pt ok (1 : seam)
      (cuffLoop _ d hd) PeripheralLoops.middle
      (fun s h => in_right <| by
        rw [Y,cuffLoop_none_apply]; exact neg_nonpos.mpr (mul_nonneg (by positivity) (day h)))
      (fun s h => in_left <| by
        rw [Y, cuffLoop_none_apply]
        exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (reflections h)))
      (initial_mem _ d hd) (terminal_mem _ d hd)

end PeripheralLoops
end Holonomy

end

end OAI.Geometry.ExoticSphere
