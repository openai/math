import OAI.Geometry.FramedLink.Families

/-!
An isolated transverse double point admits oriented coordinates adapted to the two intersecting
branches.
-/

namespace OAI.Geometry.FramedLink

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory
open scoped ContDiff
open Manifold.Surface (smoothCircle)

abbrev doublePointDomain (A : Manifold.Collars.OrientedManifold 1) :=
  R.prod (A.toOpenManifold.prod A.toOpenManifold)

structure UniqueDoublePoint {X Y : Type*} (f : X → Y) (x y : X) : Prop where
  eq : f x = f y
  ne : x ≠ y
  only : ∀ a b, f a = f b → a ≠ b →
    a = x ∧ b = y ∨ a = y ∧ b = x

structure IsolatedCrossing (A : Manifold.Collars.OrientedManifold 1)
    (M : Manifold.Collars.OrientedManifold 3) (J : ℝ → A.X → M.X)
    (t : ℝ) (x y : A.X) : Prop extends ImmersionFamily R A M J t,
      UniqueDoublePoint (J t) x y where
  isolatedCrossing : ∃ (B : OpenManifold 3) (d : M.X × M.X → B.X) (o : B.X),
    (∀ v, d (v, v) = o) ∧
    SmoothAt (M.toOpenManifold.prod M.toOpenManifold) B d (J t x, J t y) ∧
    LocalDiffeoAt (doublePointDomain A) B (fun z => d (J z.1 z.2.1, J z.1 z.2.2)) (t, x, y)

variable {A : Manifold.Collars.OrientedManifold 1} {M : Manifold.Collars.OrientedManifold 3}
  {J : ℝ → A.X → M.X} {t : ℝ} {x y : A.X}

lemma ImmersionFamily.pull {k l : ℕ} {P : OpenManifold k} {Q : OpenManifold l}
    {F : P.X → A.X → M.X} {j : Q.X → P.X} {q}
    (s : ImmersionFamily P A M F (j q)) (h : SmoothAt Q P j q) :
    ImmersionFamily Q A M (F ∘ j) q :=
  ⟨fun x => (((smoothAt_fst (A := Q) (B := A.toOpenManifold)
      (z := (q, x))).comp_smoothMap h).pair smoothAt_snd).comp_smoothMap (s.smooth x), s.imm⟩

variable [CompactSpace A.X]

/-- In a deformation of the movie, bad times near the event lie on a single graph. -/
lemma IsolatedCrossing.bad {s : ℝ} {H : ℝ × ℝ → A.X → M.X}
    (w : IsolatedCrossing A M (fun u => H (s, u)) t x y)
    (film : ImmersionFamily (R.prod R) A M H (s, t)) :
    ∃ φ : ℝ → ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t),
      p.2 ≠ φ p.1 → Injective (H p) := by
  obtain ⟨B, d, o, diag, sm, tr⟩ := w.isolatedCrossing
  let L := R.prod (doublePointDomain A)
  let D (z : L.X) :=
    d (H (z.1, z.2.1) z.2.2.1, H (z.1, z.2.1) z.2.2.2)
  let pt : L.X := (s, t, x, y)
  have v := smoothAt_snd (A := R) (B := doublePointDomain A) (z := pt)
  have u := smoothAt_fst.pair v.fst
  have hh : LocalDiffeoAt L (R.prod B) («over» D) pt :=
    ((((u.pair v.snd.fst).comp_smoothMap (film.smooth x)).pair
      ((u.pair v.snd.snd).comp_smoothMap (film.smooth y))).comp_smoothMap sm).localDiffeoAt_over tr
  let φ (a : ℝ) := (hh.inv (a, o)).2.1
  have k : ∀ᶠ z : L.X in 𝓝 pt, H (z.1, z.2.1) z.2.2.1 = H (z.1, z.2.1) z.2.2.2 →
      z.2.1 = φ z.1 := by
    filter_upwards [hh.left] with z hz eq
    have e : «over» D z = (z.1,o) := by simp [«over»,D,eq,diag]
    rw [comp_apply, e] at hz
    exact congrArg (fun z : L.X => z.2.1) hz.symm
  refine ⟨φ, (film.pairs (fun p _ _ => p.2 = φ p.1) ?_).mono
    (fun _ m ne a b eq => not_ne_iff.mp fun h => ne (m _ _ h eq))⟩
  intro a b eq ne
  rcases w.only a b eq ne with ⟨ha,hb⟩|⟨ha,hb⟩ <;> subst a <;> subst b
  · have c : Tendsto (fun z : (ℝ × ℝ) × A.X × A.X =>
        (z.1.1, z.1.2, z.2)) (𝓝 ((s, t), x, y)) (𝓝 pt) :=
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)).continuousAt
    exact c.eventually k
  · have c : Tendsto (fun z : (ℝ × ℝ) × A.X × A.X =>
        (z.1.1, z.1.2, z.2.2, z.2.1)) (𝓝 ((s, t), y, x)) (𝓝 pt) :=
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk
        (continuous_snd.snd.prodMk continuous_snd.fst))).continuousAt
    exact (c.eventually k).mono fun z hz e => hz e.symm

lemma IsolatedCrossing.punctured (w : IsolatedCrossing A M J t x y) :
    ∀ᶠ u in 𝓝 t, u ≠ t → Injective (J u) := by
  obtain ⟨φ, h⟩ := w.bad (s := 0) (H := J ∘ Prod.snd) (w.toImmersionFamily.pull smoothAt_snd)
  have k : t = φ 0 := not_ne_iff.mp fun ne => w.ne (h.self_of_nhds ne w.eq)
  have c : Tendsto (fun u : ℝ => ((0 : ℝ), u)) (𝓝 t) (𝓝 (0, t)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  exact (c.eventually h).mono fun u hu ne => hu (show u ≠ φ 0 by rwa [← k])

/-- Square smooth as a germ, exactly both axes (even outside the germ). -/
lemma ImmersionFamily.square {K : ℝ → A.X → M.X} {a b : ℝ}
    (j : ImmersionFamily R A M J a) (k : ImmersionFamily R A M K b) (e : J a = K b) :
    ∃ H, ImmersionFamily (R.prod R) A M H (a, b) ∧
      (∀ s : ℝ, H (s, b) = J s) ∧ (fun t : ℝ => H (a, t)) = K := by
  classical
  cases isEmpty_or_nonempty M.X
  · exact ⟨fun _ => J a, ⟨fun x => isEmptyElim (J a x), j.imm⟩,
      fun _ => funext fun x => isEmptyElim (J a x),
      funext fun _ => funext fun x => isEmptyElim (J a x)⟩
  obtain ⟨v⟩ := EuclideanRetraction.exists_euclideanRetraction (M := M.toOpenManifold)
    (isCompact_range (continuous_iff_continuousAt.mpr fun x => (j.imm x).continuous))
  let U := (R.prod R).prod A.toOpenManifold
  let g (z : U.X) := J z.1.1 z.2
  let h (z : U.X) := K z.1.2 z.2
  let C (z : U.X) := v.drop (v.lift (g z) - v.lift (J a z.2) + v.lift (h z))
  let H (p : ℝ × ℝ) := if p.2 = b then J p.1 else if p.1 = a then K p.2
    else fun x => C (p, x)
  have l (s) : H (s, b) = J s := ite_eq_left rfl
  have r (t) : H (a, t) = K t := by
    by_cases m : t = b
    · rw [m, l, e]
    exact (ite_eq_right m).trans (ite_eq_left rfl)
  refine ⟨H, ⟨?_, by rw [l]; exact j.imm⟩, l, funext r⟩
  intro x
  have z := smoothAt_id (A := U) (x := ((a, b), x))
  have sg : SmoothAt U M.toOpenManifold g ((a, b), x) :=
    (z.fst.fst.pair z.snd).comp_smoothMap (j.smooth x)
  have sh : SmoothAt U M.toOpenManifold h ((a, b), x) :=
    (z.fst.snd.pair z.snd).comp_smoothMap (k.smooth x)
  have sc : SmoothAt U M.toOpenManifold C ((a, b), x) := by
    refine (((sg.comp_smoothMap (v.smooth_lift _)).sub
      ((z.snd.comp_smoothMap (j.imm x).smoothAt).comp_smoothMap (v.smooth_lift _))).add
      (sh.comp_smoothMap (v.smooth_lift _))).comp_smoothMap ?_
    dsimp [g, h]
    rw [← e, sub_add_cancel]
    exact v.smooth_drop _ (mem_range_self x)
  refine sc.congr ?_
  filter_upwards [sg.continuous.eventually (v.round _ (mem_range_self x)),
    sh.continuous.eventually (v.round _ (show K b x ∈ range (J a) by rw [← e]; exact mem_range_self x))]
    with ⟨⟨s, t⟩, y⟩ hg hh
  change C ((s, t), y) = H (s, t) y
  by_cases n : t = b
  · subst t
    dsimp [C, g, h]
    rw [← e, sub_add_cancel, l]
    exact hg
  by_cases m : s = a
  · subst s
    dsimp [C, g, h]
    rw [sub_self, zero_add, r]
    exact hh
  simp only [H, n, m,↓reduceIte]

variable {p : CrossingModel} {Z : Type*} {I : Frame M.toOpenManifold → Z}

/-- Suppose at a singular slice we can cross by a different transverse movie K in which the
invariant sees no difference between the two sides. Then already the invariant is locally
constant on embedded slices of J there. No choice or sign of sides matters. -/
lemma InvarianceLaws.locally_constant_at_crossing (te : InvarianceLaws M univ p I)
    (r : CoveredByCircles A)
    (j : ImmersionFamily R A M J t) {K : ℝ → A.X → M.X}
    (k : IsolatedCrossing A M K 0 x y) (e : J t = K 0)
    (anchors : ∃ᶠ d in 𝓝 (0 : ℝ), 0 < d ∧ value I A (K d) = value I A (K (-d))) :
    ∃ z, ∀ᶠ s in 𝓝 t, Injective (J s) → value I A (J s) = z := by
  obtain ⟨H, h, l, eq⟩ := j.square k.toImmersionFamily e
  subst K
  obtain ⟨φ, bad⟩ := k.bad h
  have φ0 : 0 = φ t := not_ne_iff.mp fun ne => k.ne (bad.self_of_nhds ne k.eq)
  rw [nhds_prod_eq] at bad
  have smooth := h.near
  rw [nhds_prod_eq] at smooth
  obtain ⟨u, hu, v, hv, fieldOn⟩ := mem_prod_iff.mp (smooth.and bad)
  obtain ⟨δ, pos, small⟩ := Metric.mem_nhds_iff.mp (show v ∈ 𝓝 (0 : ℝ) from hv)
  obtain ⟨d, ⟨dp, de⟩, dm⟩ := (anchors.and_eventually (eventually_lt_nhds pos)).exists
  have min (a : ℝ) (ab : |a| ≤ d) : a ∈ v :=
    small (by simpa [Metric.mem_ball] using ab.trans_lt dm)
  have row (a : ℝ) (ab : |a| = d) :
      ∀ᶠ s in 𝓝 t, value I A (H (s, a)) = value I A (H (t, a)) := by
    have pt := fieldOn (show (t, a) ∈ u ×ˢ v from ⟨mem_of_mem_nhds hu, min _ ab.le⟩)
    exact te.localEq r (J := fun s => H (s, a))
      (pt.1.pull (F := H) (Q := R) (q := t) (smoothAt_id.pair (smoothAt_const (A := R) (B := R) a)))
      (pt.2 (show a ≠ φ t by rw [← φ0]; exact abs_pos.mp (ab.symm ▸ dp)))
  refine ⟨value I A (H (t, d)), ?_⟩
  filter_upwards [row d (abs_of_pos dp), row (-d) (by rw [abs_neg, abs_of_pos dp]),
    hu] with s pd nd su
  rw [← l s]
  intro inj
  have col (a : ℝ) (B : Set ℝ) (conn : IsPreconnected B) (z : 0 ∈ B)
      (aB : a ∈ B) (bd : ∀ b ∈ B, |b| ≤ d)
      (safe : φ s ∈ B → φ s = 0) :
      value I A (H (s, 0)) = value I A (H (s, a)) := by
    have pt (b : ℝ) (bB : b ∈ B) :=
      fieldOn (show (s, b) ∈ u ×ˢ v from ⟨su, min _ (bd b bB)⟩)
    refine te.slide r (J := fun b => H (s, b)) conn
      (fun b hb => (pt b hb).1.pull (F := H) (Q := R) (q := b) ((smoothAt_const (A := R) (B := R) s).pair smoothAt_id))
      (fun b hb => ?_) z aB
    by_cases eq : b = φ s
    · rw [eq] at hb ⊢
      rw [safe hb]
      exact inj
    exact (pt b hb).2 eq
  rcases le_total (φ s) 0 with n|n
  · exact (col d (Icc 0 d) isPreconnected_Icc ⟨le_rfl, dp.le⟩ ⟨dp.le, le_rfl⟩
      (fun b h => (abs_of_nonneg h.1).symm ▸ h.2)
      (fun h => n.antisymm h.1)).trans pd
  · exact (col (-d) (Icc (-d) 0) isPreconnected_Icc
      ⟨neg_nonpos.mpr dp.le, le_rfl⟩ ⟨le_rfl, neg_nonpos.mpr dp.le⟩
      (fun b h => abs_le.mpr ⟨h.1, h.2.trans dp.le⟩)
      (fun h => h.2.antisymm n)).trans (nd.trans de.symm)

section
omit [CompactSpace A.X]

open Skein

structure TransverseCrossing (A : Manifold.Collars.OrientedManifold 1)
    (M : Manifold.Collars.OrientedManifold 3) (J : ℝ → A.X → M.X)
    (t : ℝ) (x y : A.X) : Prop extends ImmersionFamily R A M J t,
      UniqueDoublePoint (J t) x y where
  trans : Surjective ⇑(
    derivAt (doublePointDomain A) M.toOpenManifold (fun z => J z.1 z.2.1) (t, x, y) -
    derivAt (doublePointDomain A) M.toOpenManifold (fun z => J z.1 z.2.2) (t, x, y))

private lemma d_then {i j k : ℕ} {X : OpenManifold i} {Y : OpenManifold j} {Z : OpenManifold k}
    {f : X.X → Y.X} {x : X.X} (s : SmoothAt X Y f x)
    {g : Y.X → Z.X} (t : SmoothAt Y Z g (f x)) :
    derivAt X Z (g ∘ f) x = (derivAt Y Z g (f x)).comp (derivAt X Y f x) := t.d_comp s

lemma TransverseCrossing.read (e : TransverseCrossing A M J t x y) {c : M.X → Skein.Euclidean 3}
    (h : LocalDiffeoAt M.toOpenManifold (TangleCategory.Euclidean 3) c (J t x)) :
    LocalDiffeoAt (doublePointDomain A) (TangleCategory.Euclidean 3) (fun z => c (J z.1 z.2.1) -
        c (J z.1 z.2.2)) (t, x, y) := by
  have v := smoothAt_id (A := doublePointDomain A) (x := (t, x, y))
  have l := (v.fst.pair v.snd.fst).comp_smoothMap (e.smooth x)
  have r := (v.fst.pair v.snd.snd).comp_smoothMap (e.smooth y)
  have h₁ := h.smoothAt
  have h₂ := e.eq ▸ h₁
  have sur : Surjective (derivAt (doublePointDomain A) (TangleCategory.Euclidean 3)
      (fun z => c (J z.1 z.2.1) - c (J z.1 z.2.2)) (t,x,y)) := by
    erw [(l.comp_smoothMap h₁).d_sub (r.comp_smoothMap h₂), d_then l h₁, d_then r h₂]
    dsimp [uncurry]
    rw [← e.eq]
    intro z
    obtain ⟨w, rfl⟩ := h.bij.2 z
    obtain ⟨v, rfl⟩ := e.trans w
    exact ⟨v, (map_sub (derivAt M.toOpenManifold (TangleCategory.Euclidean 3) c (J t x)) _ _).symm⟩
  exact ((l.comp_smoothMap h₁).sub (r.comp_smoothMap h₂)).localDiffeoAt
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (derivAt (doublePointDomain A) (TangleCategory.Euclidean 3)
        (fun z => c (J z.1 z.2.1) - c (J z.1 z.2.2)) (t, x, y)).toLinearMap)
      ((doublePointDomain A).atlas.dim.trans (TangleCategory.Euclidean 3).atlas.dim.symm)).mpr sur, sur⟩

lemma TransverseCrossing.isolatedCrossing (e : TransverseCrossing A M J t x y) :
    IsolatedCrossing A M J t x y := by
  obtain ⟨c, b⟩ :
      ∃ c : PartialDiffeo M.toOpenManifold (TangleCategory.Euclidean 3), J t x ∈ c.source :=
    M.toOpenManifold.atlas.exists_euclidean_chart _
  have h := localDiffeoAt_partialDiffeo c b
  have v := smoothAt_id (A := M.toOpenManifold.prod M.toOpenManifold) (x := (J t x, J t y))
  have k := e.eq ▸ h
  exact ⟨e.toImmersionFamily, e.toUniqueDoublePoint, _, fun z => (c z.1 : Skein.Euclidean 3) -
      c z.2, (0 : Skein.Euclidean 3),
    fun _ => sub_self _, (v.fst.comp_smoothMap h.smoothAt).sub (v.snd.comp_smoothMap k.smoothAt), e.read h⟩

/-- If D local diffeo and P idempotent retraction, reflecting D through its restriction to P is
still a local diffeo at fixed points. -/
lemma mirror_here {n : ℕ} {X : OpenManifold n} {x : X.X} {D : X.X → Skein.Euclidean n}
    (h : LocalDiffeoAt X (TangleCategory.Euclidean n) D x) {P : X.X → X.X} (s : SmoothAt X X P x)
    (idemp : P ∘ P = P) (fixed : P x = x)
    (p : Skein.Euclidean n) :
    LocalDiffeoAt X (TangleCategory.Euclidean n) (fun z => D (P z) - D z + D (P z) + p) x := by
  have k : SmoothAt X (TangleCategory.Euclidean n) D (P x) := fixed.symm ▸ h.smoothAt
  have c := smoothAt_const (A := X) (B := TangleCategory.Euclidean n) (x := x) p
  have DP := s.comp_smoothMap k
  have d₁ := DP.sub h.smoothAt
  apply ((d₁.add DP).add c).localDiffeoAt_inj _ rfl
  erw [(d₁.add DP).d_add c, d_const, add_zero, d₁.d_add DP, DP.d_sub h.smoothAt,
    d_then s k, fixed]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  let q := derivAt X X P x
  have e : q v - v + q v = 0 := h.bij.1 (by rw [map_add, map_sub, map_zero]; exact hv)
  have j : q v = q (q v) := by
    have w := d_then s (show SmoothAt X X P (P x) by rw [fixed]; exact s)
    rw [idemp, fixed] at w
    exact DFunLike.congr_fun w v
  have b := congrArg q e
  rw [map_add, map_sub, ← j, map_zero, sub_self, zero_add] at b
  simpa [b] using e

lemma TransverseCrossing.axis (e : TransverseCrossing A M J t x y) :
    ∃ K, LocalDiffeoAt (doublePointDomain A) M.toOpenManifold K (t, x, y) ∧
      (∀ᶠ a in 𝓝 x, K (t, a, y) = J t a) ∧
      (∀ᶠ b in 𝓝 y, K (t, x, b) = J t b) := by
  obtain ⟨c, b⟩ :
      ∃ c : PartialDiffeo M.toOpenManifold (TangleCategory.Euclidean 3), J t x ∈ c.source :=
    M.toOpenManifold.atlas.exists_euclidean_chart _
  have h := localDiffeoAt_partialDiffeo c b
  let p : Skein.Euclidean 3 := c (J t x)
  let D (z : (doublePointDomain A).X) : Skein.Euclidean 3 := c (J z.1 z.2.1) - c (J z.1 z.2.2)
  let P (z : (doublePointDomain A).X) := (z.1, z.2.1, y)
  let L z := D (P z) - D z + D (P z) + p
  have v := smoothAt_id (A := doublePointDomain A) (x := (t, x, y))
  have s : SmoothAt (doublePointDomain A) (doublePointDomain A) P (t, x, y) :=
    v.fst.pair (v.snd.fst.pair (smoothAt_const y))
  have r : LocalDiffeoAt (doublePointDomain A) (TangleCategory.Euclidean 3) L (t, x, y) :=
    mirror_here (e.read h) s rfl rfl p
  have dx (a) : L (t, a, y) = c (J t a) := by
    dsimp [L, p, P, D]; rw [← e.eq]; abel
  have dy (b) : L (t, x, b) = c (J t b) := by
    dsimp [L, p, P, D]; rw [← e.eq]; abel
  have j : LocalDiffeoAt (TangleCategory.Euclidean 3) M.toOpenManifold h.inv (L (t, x, y)) := by
    rw [dx]; exact h.localDiffeoAt_inv
  refine ⟨h.inv ∘ L, j.comp r, ?_, ?_⟩
  · exact ((e.imm x).continuous.eventually h.left).mono fun a k =>
      (congrArg h.inv (dx a)).trans k
  · have q := e.imm y
    have w : Tendsto (J t) (𝓝 y) (𝓝 (J t x)) := by rw [e.eq]; exact q.continuous
    exact (w.eventually h.left).mono fun b k => (congrArg h.inv (dy b)).trans k

lemma exists_interval_chart {s : Set ℝ} (h : s ∈ 𝓝 t) :
    ∃ i : ℝ → ℝ, Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation i ∧ Injective i ∧
      i 0 = t ∧ ∀ z, i z ∈ s := by
  obtain ⟨d, pos, sub⟩ := Metric.mem_nhds_iff.mp h
  have q : 0 < d/2 := half_pos pos
  let i (z : ℝ) := d/2 * Real.arctan z + t
  have p :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation i :=
    Manifold.Orientation.positive_real ((contDiff_const.mul Real.contDiff_arctan).add contDiff_const)
      fun z => by
        rw [(((Real.hasDerivAt_arctan z).const_mul _).add_const _).deriv]
        positivity
  refine ⟨i, p, fun _ _ e => Real.arctan_strictMono.injective
    (mul_left_cancel₀ q.ne' (add_right_cancel e)),by simp [i],fun z => sub ?_⟩
  have k : |Real.arctan z| < 2 := abs_lt.mpr
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan z,Real.pi_le_four],
     by linarith [Real.arctan_lt_pi_div_two z,Real.pi_le_four]⟩
  rw [Metric.mem_ball, Real.dist_eq]
  unfold i
  rw [add_sub_cancel_right, abs_mul, abs_of_pos q]
  nlinarith

lemma CoveredByCircles.exists_oriented_chart (r : CoveredByCircles A) {s : Set A.X} (h : s ∈ 𝓝 x) :
    ∃ i : ℝ → A.X, Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      A.orientation i ∧ Injective i ∧
      i 0 = x ∧ ∀ z, i z ∈ s := by
  obtain ⟨j, pj, ij, w, rfl⟩ := r x
  obtain ⟨k, pk, ik, rfl⟩ := exists_circle_chart w
  have g : LocalDiffeoAt R A.toOpenManifold (j ∘ k) (0 : ℝ) :=
    ((pk.comp pj).pointwise 0).regular
  obtain ⟨i, pi, ii, c, into⟩ := exists_interval_chart (g.continuous.tendsto h)
  exact ⟨(j ∘ k) ∘ i, pi.comp (pk.comp pj), (ij.comp ik).comp ii,
    congrArg (j ∘ k) c, into⟩

abbrev triple := R.prod (R.prod R)

structure CrossingCoordinates (A : Manifold.Collars.OrientedManifold 1)
    (M : Manifold.Collars.OrientedManifold 3) (f : A.X → M.X)
    (F : ℝ × ℝ × ℝ → M.X) (i j : ℝ → A.X) : Prop where
  localDiffeoAt (z) : LocalDiffeoAt triple M.toOpenManifold F z
  inj : Injective F
  ipos : Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation A.orientation i
  jpos : Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation A.orientation j
  ii : Injective i
  ij : Injective j
  sep (a b) : i a ≠ j b
  left (a) : F (0, a, 0) = f (i a)
  right (b) : F (0, 0, b) = f (j b)
  hit (z a) : F z = f a → a ∈ range i ∪ range j

end

lemma TransverseCrossing.crossingCoordinates (e : TransverseCrossing A M J t x y)
    (r : CoveredByCircles A) :
    ∃ F i j, CrossingCoordinates A M (J t) F i j ∧ i 0 = x ∧ j 0 = y := by
  obtain ⟨K, h, l, q⟩ := e.axis
  let W := (doublePointDomain A).X
  let pt : W := (t, x, y)
  obtain ⟨w, hw, inj⟩ := h.inj
  have hit : ∀ᶠ z : W in 𝓝 pt, ∀ a ∈ univ, K z = J t a →
      z.2.1 = a ∨ z.2.2 = a := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro a _
    have u : Tendsto Prod.fst (𝓝 (pt, a)) (𝓝 pt) := continuous_fst.continuousAt
    have v : Tendsto Prod.snd (𝓝 (pt, a)) (𝓝 a) := continuous_snd.continuousAt
    by_cases left : a = x
    · subst a
      have c : Tendsto (fun b => (t, b, y)) (𝓝 x) (𝓝 pt) :=
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousAt
      filter_upwards [v.eventually l, u hw, (c.comp v) hw] with p e₁ h₀ h₁ eq
      exact Or.inl (congrArg (fun z : W => z.2.1)
        (inj h₀ h₁ (eq.trans e₁.symm)))
    by_cases right : a = y
    · subst a
      have c : Tendsto (fun b => (t, x, b)) (𝓝 y) (𝓝 pt) :=
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
      filter_upwards [v.eventually q, u hw, (c.comp v) hw] with p e₁ h₀ h₁ eq
      exact Or.inr (congrArg (fun z : W => z.2.2)
        (inj h₀ h₁ (eq.trans e₁.symm)))
    have no : K pt ≠ J t a := by
      rw [show K pt = J t x from l.self_of_nhds]
      intro eq
      exact (e.only _ _ eq.symm left).elim (fun h => left h.1)
        (fun h => right h.1)
    filter_upwards [((h.continuous.tendsto.comp u).prodMk_nhds
          ((e.imm a).continuous.tendsto.comp v))
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds no)] with p n eq
    exact (n eq).elim
  have good := (h.near.and hit).and (eventually_mem_set.mpr hw)
  rw [nhds_prod_eq, nhds_prod_eq] at good
  obtain ⟨s, hs, d, hd, g⟩ := mem_prod_iff.mp good
  obtain ⟨X, hx, Y, hy, sub⟩ := mem_prod_iff.mp hd
  obtain ⟨u, v, hu, hv, dis⟩ := t2_separation_nhds e.ne
  obtain ⟨f, pf, ff, cf, mf⟩ := exists_interval_chart hs
  obtain ⟨i, pi, ii, ci, mi⟩ := r.exists_oriented_chart (inter_mem hx (inter_mem hu l))
  obtain ⟨j, pj, ij, cj, mj⟩ := r.exists_oriented_chart (inter_mem hy (inter_mem hv q))
  let L (z : ℝ × ℝ × ℝ) : W := (f z.1, i z.2.1, j z.2.2)
  have into (z) : L z ∈ s ×ˢ d :=
    ⟨mf _, sub ⟨(mi _).1, (mj _).1⟩⟩
  refine ⟨K ∘ L, i, j, ⟨?_, ?_, pi, pj, ii, ij, ?_, ?_, ?_, ?_⟩, ci, cj⟩
  · intro z
    have hf : LocalDiffeoAt R R f z.1 := (pf.pointwise _).regular
    have hi : LocalDiffeoAt R A.toOpenManifold i z.2.1 := (pi.pointwise _).regular
    have hj : LocalDiffeoAt R A.toOpenManifold j z.2.2 := (pj.pointwise _).regular
    exact (g (into z)).1.1.comp (hf.prod (hi.prod hj))
  · intro z z' eq
    have k := inj (g (into z)).2 (g (into z')).2 eq
    exact Prod.ext (ff (congrArg Prod.fst k))
      (Prod.ext (ii (congrArg Prod.fst (congrArg Prod.snd k)))
        (ij (congrArg Prod.snd (congrArg Prod.snd k))))
  · intro a b eq
    exact disjoint_left.mp dis (mi a).2.1 (eq.symm ▸ (mj b).2.1)
  · intro a
    dsimp [L]
    rw [cf, cj]
    exact (mi a).2.2
  · intro b
    dsimp [L]
    rw [cf, ci]
    exact (mj b).2.2
  · intro z a eq
    exact ((g (into z)).1.2 a trivial eq).imp
      (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)

end

end OAI.Geometry.FramedLink
