import OAI.Geometry.Skein.FramedFamily.TubularCoordinates
import OAI.Geometry.Skein.FramingClass

/-!
An oriented tangent and a normal framing determine compatible local orientations under reversal.
-/

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Skein TangleCategory OAI.Topology.HermitianLine SeparatingCut.Phases

def flipUnit : Skein.Euclidean 2 ≃L[ℝ] Skein.Euclidean 2 :=
  zip2.symm.trans
    (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (.neg ℝ)).trans zip2)

lemma flip_fst (v) : flipUnit v 0 = v 0 := rfl

lemma flip_snd (v) : flipUnit v 1 = - v 1 := rfl

lemma flip_plane (v) :
    inPlane (flipUnit v) = starRingEnd ℂ (inPlane v) := by
  apply Complex.ext <;> simp [inPlane, flip_fst, flip_snd]

lemma flip_norm (v) : ‖flipUnit v‖ = ‖v‖ := by
  rw [← inPlane.norm_map, flip_plane, Complex.norm_conj, inPlane.norm_map]

lemma flip_direction (v) : unitDirection (flipUnit v) = (unitDirection v)⁻¹ := by
  by_cases h : v = 0
  · simp [h, unitDirection]
  apply Subtype.ext
  rw [Circle.coe_inv_eq_conj, unitDirection, unitDirection, dite_eq_right
      (map_ne_zero_iff _ flipUnit.injective |>.mpr h), dite_eq_right h]
  dsimp only; rw [flip_norm, flip_plane]
  simp [Complex.real_smul]

variable {m n k : ℕ} {M : OpenManifold m} {N : OpenManifold n}

/-- Reflect second normal coordinate. -/
def reverse (w : Frame M) : Frame M :=
  fun x => flipUnit.toContinuousLinearMap.comp (w x)

lemma reverse_apply (w : Frame M) (x v) : reverse w x v = flipUnit (w x v) := rfl

lemma reverse_back (w : Frame N) (f : M.X → N.X) :
    reverse (pullFrame M f w) = pullFrame M f (reverse w) := rfl

lemma supp_reverse (w : Frame M) : TangleCategory.support (reverse w) = TangleCategory.support w := by
  ext x; apply not_congr; constructor
  · intro h; apply DFunLike.ext; intro v
    apply flipUnit.injective
    rw [← reverse_apply, h]
    exact (map_zero _).symm
  intro h; apply DFunLike.ext; intro v; rw [reverse_apply, h]; exact map_zero _

variable {P : OpenManifold k} {s : Set P.X} {a : P.X → Frame M}
variable {z : P.X × M.X} {w : Frame M}

lemma reverse_cuts {f} (h : DefinesFamilyAt P M s a f z) :
    DefinesFamilyAt P M s (reverse ∘ a) (flipUnit ∘ f) z := by
  refine ⟨h.1.post _ flipUnit.contDiff _, ?_⟩
  filter_upwards [h.1.near, h.2] with y r q m
  have e : (reverse ∘ a) y.1 y.2 ≠ 0 ↔ a y.1 y.2 ≠ 0 :=
    Set.ext_iff.mp (supp_reverse _) y.2
  rw [e]
  change SmoothAt (P.prod M) (TangleCategory.Euclidean 2) f y at r
  refine ⟨(map_eq_zero_iff flipUnit flipUnit.injective).trans (q m).1, fun hy => ?_⟩
  obtain ⟨b, e⟩ := (q m).2 hy
  refine ⟨flipUnit.surjective.comp b, ?_⟩
  exact (r.slice.d_post flipUnit.toContinuousLinearMap (TangleCategory.Euclidean 2).atlas.dim).trans
    (congrArg flipUnit.toContinuousLinearMap.comp e)

lemma reverse_frameRegularityAt (h : RegularFamilyAt P M s a z) :
    RegularFamilyAt P M s (reverse ∘ a) z :=
  let ⟨_, k⟩ := h; ⟨_, reverse_cuts k⟩

lemma reverse_frameRegularity {x} (h : RegularFrameAt M w x) : RegularFrameAt M (reverse w) x :=
  let k : RegularFamilyAt R M univ (fun _ => w) (0, x) := h.family
  (reverse_frameRegularityAt k).slice trivial

lemma reverse_loop (h : RegularFamily P M s a) :
    (familyPhaseLine P M s (reverse ∘ a)).EqOn (familyPhaseLine P M s a)⁻¹ (Prod.fst ⁻¹' s) := by
  intro y m
  obtain ⟨f, k⟩ := h y m
  have p := (reverse_cuts k).phase m
  rw [show unitDirection ∘ (flipUnit ∘ f) = (unitDirection ∘ f)⁻¹ from funext
      fun _ => flip_direction _] at p
  exact p.symm.trans (k.phase m).inv

lemma reverse_normalMap (h : ∀ x, RegularFrameAt M w x) :
    phaseLine M (reverse w) = (phaseLine M w)⁻¹ := by
  have e := reverse_loop (P := R) (s := univ) (a := fun _ => w)
    (fun _ _ => (h _).family)
  have t : Continuous (Prod.mk (0 : ℝ) : M.X → ℝ × M.X) :=
    continuous_const.prodMk continuous_id
  rw [phaseLine, phaseLine, ← Line.pull_inv t]
  exact Line.eqOn_univ.mp (e.pull t.continuousOn (fun _ _ => trivial))

lemma CompactFraming.reverse (h : CompactFraming M w) : CompactFraming M (reverse w) :=
  ⟨fun _ => reverse_frameRegularity (h.frameRegularity _), by rw [supp_reverse]; exact h.compact⟩

lemma reverse_family (h : CompactFamily P M s a) :
    CompactFamily P M s (reverse ∘ a) :=
  let ⟨K, c, q⟩ := h.2
  ⟨fun _ m => reverse_frameRegularityAt (h.1 _ m), K, c, fun t m => by
    rw [comp_apply, supp_reverse]; exact q t m⟩

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

open Manifold.TangentOrientation Manifold.Cutting Skein Module

variable {A B : OpenManifold 1} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Wind on axis × normal plane. -/
abbrev tubular (u : Orientation.Field A) :=
  Manifold.Orientation.leftFirst u (Manifold.Collars.euclidean 2).orientation

/-- The sequence `axis --L--> E --w--> plane` is short exact and induces the specified axis
orientation. -/
structure PositiveNormalForm (u : Orientation.Field A) (t : A.X) (p : ModelOrientation E 3)
    (L : ModelSpace A →L[ℝ] E) (w : E →L[ℝ] Skein.Euclidean 2) : Prop where
  kill (x) : w (L x) = 0
  some : ∃ c : E →L[ℝ] ModelSpace A, LeftInverse c L ∧
    OrientedIso p ((tubular u).field (t, 0)) (c.prod w)

namespace PositiveNormalForm
variable {u : Orientation.Field A} {v : Orientation.Field B} {t : A.X} {r : B.X}
  {p : ModelOrientation E 3} {q : ModelOrientation F 3} {L : ModelSpace A →L[ℝ] E}
    {w : E →L[ℝ] Skein.Euclidean 2}

lemma inj (h : PositiveNormalForm u t p L w) : Injective L :=
  let ⟨_, i, _⟩ := h.some; i.injective

lemma surj (h : PositiveNormalForm u t p L w) : Surjective w := by
  obtain ⟨_, _, j⟩ := h.some
  intro y; obtain ⟨x, e⟩ := j.bij.2 (0, y)
  exact ⟨x, congrArg Prod.snd e⟩

lemma neg (h : PositiveNormalForm u t p L w) : PositiveNormalForm u.neg t (-p) L w := by
  obtain ⟨c, i, j⟩ := h.some
  exact ⟨h.kill, c, i, by unfold tubular; rw [Manifold.Orientation.leftFirst_neg_left]; exact j.neg⟩

lemma negL (h : PositiveNormalForm u t (-p) L w) : PositiveNormalForm u.neg t p L w := by
  rw [← neg_neg p]; exact h.neg

section
variable [FiniteDimensional ℝ E]

lemma orientation_prod (h : PositiveNormalForm u t p L w) (dim : finrank ℝ E = 3)
    {c : E →L[ℝ] ModelSpace A} (i : LeftInverse c L) :
    OrientedIso p ((tubular u).field (t, 0)) (c.prod w) := by
  obtain ⟨b, k, j⟩ := h.some
  obtain ⟨e⟩ : Nonempty (ModelSpace A ≃L[ℝ] ℝ) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
      (A.atlas.dim.trans (finrank_self ℝ).symm)
  refine (j.pivot dim (e.toContinuousLinearMap.comp (c-b)) (L (e.symm 1)) ?_).1.mpr ?_
  · intro y
    apply Prod.ext
    · change c y = b y + e (c y - b y) • b (L _)
      apply e.injective
      rw [map_add, k, map_smul, e.apply_symm_apply, smul_eq_mul, mul_one, map_sub]; abel
    · change w y = w y + e (c y - b y) • w (L _)
      rw [h.kill, smul_zero, add_zero]
  · change 0 < 1 + e (c (L _) - b (L _))
    rw [i, k, sub_self, map_zero, add_zero]; exact one_pos

lemma excl (h : PositiveNormalForm u t p L w) (dim : finrank ℝ E = 3)
    (k : PositiveNormalForm u.neg t p L w) : False := by
  obtain ⟨c, i, e, rfl', w⟩ := k.some
  have j := h.orientation_prod dim i
  rw [rfl'] at j
  unfold tubular at w
  rw [j.shift_eq, Manifold.Orientation.leftFirst_neg_left] at w
  exact Ray.ne_neg_self _ w

lemma leftInverse_bij (dim : finrank ℝ E = 3) (kill : ∀ x, w (L x) = 0)
    (sur : Surjective w) {c : E →L[ℝ] ModelSpace A} (i : LeftInverse c L) :
    Bijective (c.prod w) := by
  have j : Surjective (c.prod w) := by
    rintro ⟨x, y⟩
    obtain ⟨z, rfl⟩ := sur y
    refine ⟨z + L (x - c z), Prod.ext ?_ ?_⟩
    · change c (_ + _) = x
      rw [map_add, i]; abel
    · change w (_ + _) = w z
      rw [map_add, kill, add_zero]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (c.prod w).toLinearMap)
    (dim.trans (A.prod (Manifold.Collars.euclidean 2).toOpenManifold).atlas.dim.symm)).mpr j, j⟩

lemma cases (u : Orientation.Field A) (t : A.X) (p : ModelOrientation E 3) (dim : finrank ℝ E = 3)
    (kill : ∀ x, w (L x) = 0) (inj : Injective L) (sur : Surjective w) :
    PositiveNormalForm u t p L w ∨ PositiveNormalForm u.neg t p L w := by
  obtain ⟨c, g⟩ := L.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr inj)
  have i : LeftInverse c.toContinuousLinearMap L := DFunLike.congr_fun g
  rcases OrientedIso.cases dim p ((tubular u).field (t,0)) (leftInverse_bij dim kill sur i) with j|j
  · exact .inl ⟨kill, _, i, j⟩
  exact .inr (negL ⟨kill, _, i, j⟩)

end

lemma standard (u : Orientation.Field A) (t : A.X) :
    PositiveNormalForm u t ((tubular u).field (t, 0))
      (.inl ℝ (ModelSpace A) (Skein.Euclidean 2)) (.snd ..) :=
  ⟨fun _ => rfl, .fst .., fun _ => rfl, OrientedIso.id⟩

lemma post_iff {α : E →L[ℝ] F} (i : OrientedIso p q α)
    (w : F →L[ℝ] Skein.Euclidean 2) :
    PositiveNormalForm u t q (α.comp L) w ↔ PositiveNormalForm u t p L (w.comp α) := by
  constructor
  · intro h
    obtain ⟨c, l, j⟩ := h.some
    exact ⟨h.kill, c.comp α, l, j.comp i⟩
  intro h
  obtain ⟨c, l, j⟩ := h.some
  obtain ⟨a, rfl, r⟩ := i
  have i : OrientedIso p q a := ⟨a, rfl, r⟩
  let b := a.symm.toContinuousLinearMap
  refine ⟨h.kill, c.comp b, fun x => ?_, ?_⟩
  · show c (a.symm (a (L x))) = x
    rw [a.symm_apply_apply, l]
  have k := j.comp (i.left (K := b) a.symm_apply_apply)
  refine (show (c.prod (w.comp a.toContinuousLinearMap)).comp b = (c.comp b).prod w from
    ContinuousLinearMap.ext fun _ => Prod.ext rfl (congrArg w (a.apply_symm_apply _))) ▸ k

lemma tubular_val (u : Orientation.Field A) (t : A.X) (z : Skein.Euclidean 2) :
    (tubular u).field (t, z) =
      Manifold.Orientation.RightFirst.mul A.atlas.dim (Manifold.Collars.euclidean 2).atlas.dim
        (u.field t) ((Manifold.Collars.euclidean 2).orientation.field 0) := by
  rw [tubular, Manifold.Orientation.leftFirst, Manifold.Orientation.withSign_yes _ (by decide), Manifold.Orientation.rightFirst_val]; rfl

lemma pre (h : PositiveNormalForm u t p L w) {α : ModelSpace B →L[ℝ] ModelSpace A}
    (i : OrientedIso (v.field r) (u.field t) α) :
    PositiveNormalForm v r p (L.comp α) w := by
  obtain ⟨a, rfl, k⟩ := i
  obtain ⟨c, l, j⟩ := h.some
  let b := a.symm.prodCongr (.refl ℝ (Skein.Euclidean 2))
  have wb :
      OrientedIso ((tubular u).field (t, 0)) ((tubular v).field (r, 0))
        b.toContinuousLinearMap := by
    refine ⟨b, rfl, ?_⟩
    unfold b
    rw [tubular_val, tubular_val]
    refine (Manifold.Orientation.RightFirst.natural A.atlas.dim
        (Manifold.Collars.euclidean 2).atlas.dim B.atlas.dim
        (Manifold.Collars.euclidean 2).atlas.dim
      a.symm (.refl ..) _ _).trans ?_
    rw [← k, map_symm, Equiv.symm_apply_apply, Manifold.TangentOrientation.map_id]
  refine ⟨fun _ => h.kill _, a.symm.toContinuousLinearMap.comp c, fun x => ?_, wb.comp j⟩
  show a.symm (c (L _)) = x
  rw [l]; exact a.symm_apply_apply _

private lemma normal (h : PositiveNormalForm u t p L w)
    {N : Skein.Euclidean 2 →L[ℝ] Skein.Euclidean 2} {u' : Orientation.Field A} {o}
    (i : OrientedIso ((Manifold.Collars.euclidean 2).orientation.field 0) o N)
    (e : Manifold.Orientation.RightFirst.mul A.atlas.dim (Manifold.Collars.euclidean 2).atlas.dim
        (u.field t) o =
      (tubular u').field (t, 0)) :
    PositiveNormalForm u' t p L (N.comp w) := by
  obtain ⟨a, rfl, k⟩ := i
  obtain ⟨c, l, j⟩ := h.some
  have r : OrientedIso ((tubular u).field (t, 0)) ((tubular u').field (t, 0))
      (ContinuousLinearEquiv.prodCongr (.refl ℝ (ModelSpace A)) a).toContinuousLinearMap := by
    refine ⟨_, rfl, ?_⟩
    rw [tubular_val]
    refine (Manifold.Orientation.RightFirst.natural A.atlas.dim
        (Manifold.Collars.euclidean 2).atlas.dim A.atlas.dim
        (Manifold.Collars.euclidean 2).atlas.dim
      (.refl ..) a _ _).trans ?_
    rw [Manifold.TangentOrientation.map_id]; subst o; exact e
  refine ⟨fun x => ?_, c, l, r.comp j⟩
  rw [ContinuousLinearMap.comp_apply, h.kill, map_zero]

lemma adjust (h : PositiveNormalForm u t p L w)
    {N : Skein.Euclidean 2 →L[ℝ] Skein.Euclidean 2} (i : 0 < N.det) :
    PositiveNormalForm u t p L (N.comp w) :=
  h.normal ((OrientedIso.iff_pos (Manifold.Collars.euclidean 2).atlas.dim).mpr i)
    (tubular_val ..).symm

lemma adjust_neg (h : PositiveNormalForm u t p L w)
    {N : Skein.Euclidean 2 →L[ℝ] Skein.Euclidean 2} (i : N.det < 0) :
    PositiveNormalForm u.neg t p L (N.comp w) := by
  apply h.normal ((OrientedIso.iff_neg (Manifold.Collars.euclidean 2).atlas.dim).mpr i)
  rw [Manifold.Orientation.RightFirst.mul_neg, ← tubular_val (z := 0), tubular, tubular, Manifold.Orientation.leftFirst_neg_left]; rfl

lemma std (u : Orientation.Field A) (t : A.X) (z : Skein.Euclidean 2) :
    PositiveNormalForm u t ((tubular u).field (t, z))
      (.inl ℝ (ModelSpace A) (Skein.Euclidean 2)) (.snd ..) := by
  rw [tubular_val, ← tubular_val (z := 0)]
  exact standard ..

end PositiveNormalForm

end

end OAI.Geometry.Skein.FramedCurve
