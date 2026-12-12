import OAI.Geometry.Skein.FramedFamily.TransverseVelocity
import OAI.Geometry.Skein.TransverseSlice.Regularity

/-!
Small vertical isotopies make height slices locally finite. Polynomial perturbations control the
jets along each curve.
-/

/-! Perturb to finite slicing by vertical ambient isotopy (`perturb`). -/

namespace OAI.Geometry.Skein.TransverseSlice

/-! Scalar height jets along curves. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

section
open Manifold.Gluing Set Function Filter _root_.Topology
open Skein TangleCategory FramedFamily

variable {k N : ℕ} {M : OpenManifold k} {x : M.X}
  {f : ℝ → ℝ} {t : ℝ} {g : M.X × ℝ → ℝ}

private abbrev velocity {X : Type} (g : X × ℝ → ℝ) (x : X × ℝ) :=
  deriv (fun u => g (x.1, u)) x.2

private abbrev iteratedDerivInTime {X : Type} (g : X × ℝ → ℝ) (n : ℕ) (x : X × ℝ) :=
  iteratedDeriv n (fun u => g (x.1, u)) x.2

lemma smooth_deriv (h : SmoothAt (M.prod R) R g (x, t)) :
    SmoothAt (M.prod R) R (velocity g) (x, t) := by
  let k := fun z : (M.X × ℝ) × ℝ => (z.1.1, z.1.2 + z.2)
  have a : SmoothAt ((M.prod R).prod R) (M.prod R) k ((x, t), 0) :=
    smoothAt_fst.fst.pair (smoothAt_fst.snd.add smoothAt_snd)
  apply ((a.comp_smoothMap (C := R) (g := g) (by simpa [k] using h)).speed_vec).congr
  refine Eventually.of_forall fun (y : M.X × ℝ) => ?_
  unfold speed velocity
  erw [d_self]
  change deriv (fun u => g (y.1, y.2 + u)) 0 = _
  rw [deriv_comp_const_add (fun u => g (y.1, u)), add_zero]

lemma smooth_iteratedDerivInTime (h : SmoothAt (M.prod R) R g (x, t)) (n : ℕ) :
    SmoothAt (M.prod R) R (iteratedDerivInTime g n) (x, t) := by

  unfold iteratedDerivInTime
  induction n with
  | zero => simpa using h
  | succ n ih => simp_rw [iteratedDeriv_succ]; exact smooth_deriv ih

private lemma deriv_smooth (h : SmoothAt R R f t) : SmoothAt R R (show ℝ → ℝ from deriv f) t := by
  have a : SmoothAt (R.prod R) R (f ∘ Prod.snd) ((0 : ℝ), t) :=
    smoothAt_snd.comp_smoothMap h
  exact (smooth_deriv a).slice

abbrev JetSpace (N : ℕ) : OpenManifold N :=
  OpenManifold.self (Fin N → ℝ) (by simp)

/-- Derivatives 1 through N. -/
def jet (N : ℕ) (f : ℝ → ℝ) (t : ℝ) (i : Fin N) : ℝ :=
  iteratedDeriv (i.val + 1) f t

def jetAt (N : ℕ) {X : Type} (g : X × ℝ → ℝ) (clock : X → ℝ) (x : X) : Fin N → ℝ :=
  jet N (fun u => g (x, u)) (clock x)

variable {clock : M.X → ℝ}

private lemma smooth_pi {g : M.X → Fin N → ℝ} (h : ∀ i, SmoothAt M R (fun y => g y i) x) :
    SmoothAt M (JetSpace N) g x := by
  have hall : ∀ᶠ y in 𝓝 x, ∀ i, SmoothAt M R (fun z => g z i) y :=
    eventually_all.mpr fun i => (h i).near
  exact hall.mono fun _ a => contMDiffAt_pi_space.mpr fun i => (a i).atPoint

lemma jet_smooth (N : ℕ) (hg : SmoothAt (M.prod R) R g (x, clock x))
    (h : SmoothAt M R clock x) :
    SmoothAt M (JetSpace N) (jetAt N g clock) x :=
  smooth_pi fun i => (smoothAt_id.pair h).comp_smoothMap (smooth_iteratedDerivInTime hg (i.val + 1))

private lemma iso_rolle (hf : SmoothAt R R f t)
    (h : ∀ᶠ u in 𝓝 t, u ≠ t → deriv f u ≠ 0) :
    ∀ᶠ u in 𝓝 t, u ≠ t → f u ≠ f t := by
  obtain ⟨l, r, ht, H⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.and hf.near)
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu ne e
  rcases ne.lt_or_gt with lt|gt
  · have s : Icc u t ⊆ Ioo l r :=
      fun _ h => ⟨hu.1.trans_le h.1, h.2.trans_lt ht.2⟩
    obtain ⟨z, hz, d⟩ := exists_deriv_eq_zero lt
      (fun _ h => (H (s h)).2.continuous.continuousWithinAt) e
    exact (H (s ⟨hz.1.le, hz.2.le⟩)).1 hz.2.ne d
  · have s : Icc t u ⊆ Ioo l r :=
      fun _ h => ⟨ht.1.trans_le h.1, h.2.trans_lt hu.2⟩
    obtain ⟨z, hz, d⟩ := exists_deriv_eq_zero gt
      (fun _ h => (H (s h)).2.continuous.continuousWithinAt) e.symm
    exact (H (s ⟨hz.1.le, hz.2.le⟩)).1 hz.1.ne' d

private lemma iso_deriv (hf : SmoothAt R R f t) (n : ℕ)
    (h : iteratedDeriv n f t ≠ 0) :
    ∀ᶠ u in 𝓝 t, u ≠ t → f u ≠ 0 := by
  induction n generalizing f with
  | zero =>
    rw [iteratedDeriv_zero] at h
    exact ((show ContinuousAt f t from hf.continuous).eventually_ne h).mono fun _ a _ => a
  | succ n ih =>
    by_cases he : f t = 0
    · rw [iteratedDeriv_succ'] at h
      rw [← he]
      exact iso_rolle hf (ih (deriv_smooth hf) h)
    exact ((show ContinuousAt f t from hf.continuous).eventually_ne he).mono fun _ a _ => a

lemma jet_iso (hf : SmoothAt R R f t) (h : jet N f t ≠ 0) :
    ∀ᶠ u in 𝓝 t, u ≠ t → f u ≠ f t ∧ deriv f u ≠ 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp (mt funext h)
  change iteratedDeriv (i.val + 1) f t ≠ 0 at hi
  rw [iteratedDeriv_succ'] at hi
  have a := iso_deriv (deriv_smooth hf) _ hi
  exact ((iso_rolle hf a).and a).mono fun _ h ne => ⟨h.1 ne, h.2 ne⟩

lemma LocalParametrization.finite_jet {Y : OpenManifold 2} {w : Frame (Cylinder Y)}
    {c : ℝ → Y.X × ℝ}
    (h : LocalParametrization Y w c t) (n : RegularFrameAt (Cylinder Y) w (c t))
      (ne : jet N (Prod.snd ∘ c) t ≠ 0) :
    LocallyFiniteSlice Y w (c t) :=
  h.finite n (jet_iso h.smooth.snd ne)

/-! Variation against monomials. -/

private lemma triangular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] (Fin N → ℝ))
    (h : ∀ i, ∃ v : E, L v i ≠ 0 ∧ ∀ j < i, L v j = 0) :
    Surjective L := by
  intro w
  suffices a : ∀ n ≤ N, ∃ v, ∀ i, i.val < n → L v i = w i from
    let ⟨v, hv⟩ := a N le_rfl
    ⟨v, funext fun i => hv i i.isLt⟩
  intro n hn
  induction n with
  | zero => exact ⟨0,fun i h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih (Nat.le_of_succ_le hn)
    let i : Fin N := ⟨n, hn⟩
    obtain ⟨u, ne, off⟩ := h i
    refine ⟨v + ((w i - L v i) / L u i) • u, fun j hj => ?_⟩
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases lt_or_eq_of_le (show j ≤ i from Nat.lt_succ_iff.mp hj) with lt|rfl
    · rw [off j lt, mul_zero, add_zero, hv j lt]
    · rw [div_mul_cancel₀ _ ne, add_sub_cancel]

private lemma cd (hf : SmoothAt R R f t) (n : ℕ) : ContDiffAt ℝ n f t :=
  ((smoothAt_self_iff _ _ _ _).mp hf).self_of_nhds.of_le (WithTop.coe_le_coe.mpr le_top)

private lemma iteratedDerivInTime_pow {m n : ℕ} (le : n ≤ m) (hf : SmoothAt R R f t) :
    iteratedDeriv n (fun u => (u-t)^m * f u) t =
      (if n = m then (m.factorial : ℝ) else 0) * f t := by
  have e (i : ℕ) : iteratedDeriv i (fun u => (u-t)^m) t =
      if i = m then (m.factorial : ℝ) else 0 := by
    rw [iteratedDeriv_comp_sub_const i (·^m)]
    dsimp only
    rw [sub_self, iteratedDeriv_fun_pow_zero]
    split <;> simp
  have b : ContDiffAt ℝ n (fun u => (u-t)^m) t := (contDiffAt_id.sub contDiffAt_const).pow _
  rw [iteratedDeriv_fun_mul b (cd hf n), Finset.sum_eq_single_of_mem n (by simp)]
  · rw [e, Nat.choose_self, Nat.sub_self, iteratedDeriv_zero, Nat.cast_one, one_mul]
  intro i hi ne
  rw [Finset.mem_range] at hi
  rw [e, ite_eq_right (by omega), mul_zero, zero_mul]

private lemma jet_line {φ : ℝ → ℝ} (hf : SmoothAt R R f t) (m : ℕ)
    (s : ℝ) {η : ℝ → ℝ} (h : SmoothAt R R η t)
    (e : φ =ᶠ[𝓝 t] fun u => f u + s * ((u-t)^m * η u)) :
    jet N φ t = jet N f t + s • jet N (fun u => (u-t)^m * η u) t := by
  funext i
  unfold jet
  rw [e.iteratedDeriv_eq, iteratedDeriv_fun_add (cd hf _), iteratedDeriv_const_mul_field]
  · rfl
  · exact contDiffAt_const.mul (((contDiffAt_id.sub contDiffAt_const).pow _).mul (cd h _))

private lemma path_step {b : M.X → Fin N → ℝ} {path : ℝ → M.X} (zero : path 0 = x)
    (hb : SmoothAt M (JetSpace N) b x) (hp : SmoothAt R M path 0)
    (v : Fin N → ℝ) (e : ∀ t : ℝ, b (path t) = b x + t • v) :
    ∃ u, derivAt M (JetSpace N) b x u = v := by
  subst x
  refine ⟨derivAt R M path 0 (1 : ℝ), (DFunLike.congr_fun (hb.d_comp hp).symm (1 : ℝ)).trans ?_⟩
  rw [show b ∘ path = _ from funext e]
  erw [d_self]
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  exact (DFunLike.congr_fun (L.hasFDerivAt.const_add _).fderiv (1 : ℝ)).trans (one_smul ℝ _)

/-- Suffices to vary by monomials multiplied by a nonvanishing smooth function. This gives jet
surjectivity at the differential level by a triangular matrix. -/
lemma jet_surj
    (hg : SmoothAt (M.prod R) R g (x, clock x)) (hc : SmoothAt M R clock x)
    (η : ℝ → ℝ) (h : SmoothAt R R η (clock x)) (ne : η (clock x) ≠ 0)
    (test : ∀ i : Fin N, ∃ path : ℝ → M.X,
      SmoothAt R M path 0 ∧ path 0 = x ∧ (∀ t, clock (path t) = clock x) ∧
        ∀ t, ∀ᶠ u in 𝓝 (clock x),
          g (path t, u) = g (x, u) + t * ((u-clock x)^(i.val+1) * η u)) :
    Surjective (derivAt M (JetSpace N) (jetAt N g clock) x) := by
  apply triangular
  intro i
  obtain ⟨path, hp, zero, eq, test⟩ := test i
  let v := jet N (fun u => (u-clock x)^(i.val+1) * η u) (clock x)
  have e (t : ℝ) : jetAt N g clock (path t) = jetAt N g clock x + t • v := by
    rw [jetAt, eq]
    exact jet_line hg.slice _ t h (test t)
  obtain ⟨u, hu⟩ := path_step zero (jet_smooth N hg hc) hp v e
  refine ⟨u, ?_⟩
  erw [hu]
  unfold v jet
  constructor
  · rw [iteratedDerivInTime_pow le_rfl h, ite_eq_left rfl]
    exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) ne
  intro j hj
  have lt : j.val+1 < i.val+1 := Nat.succ_lt_succ hj
  rw [iteratedDerivInTime_pow lt.le h, ite_eq_right lt.ne, zero_mul]

/-! A compactly supported deformation gives an isotopy after restricting time. -/

variable {Y : OpenManifold 2} {ε : ℝ}

private lemma smoothAt_global (he : 0 < ε) (h : ∀ t, LocalDiffeoAt R R f t)
    (cost : ∀ t, |f t - t| < ε) :
    StrictMono f ∧ Surjective f := by
  have ct : Continuous f := continuous_iff_continuousAt.mpr fun t => (h t).continuous
  have lo t : f (t-ε) ≤ t := by linarith [(abs_lt.mp (cost (t-ε))).2]
  have hi t : t ≤ f (t+ε) := by linarith [(abs_lt.mp (cost (t+ε))).1]
  refine ⟨fun a b lt => ?_, fun t => ?_⟩
  · by_contra! bad
    have le : b ≤ f a + ε := by linarith [(abs_lt.mp (cost b)).1]
    obtain ⟨c, hc, eq⟩ := intermediate_value_Icc le ct.continuousOn ⟨bad, hi (f a)⟩
    obtain ⟨u, _, zero⟩ := exists_deriv_eq_zero (lt.trans_le hc.1) ct.continuousOn eq.symm
    have e : derivAt R R f u (1:ℝ) = 0 := by erw [d_self]; exact zero
    have e' : (1 : ℝ) = 0 := (h u).bij.1 (e.trans (map_zero _).symm)
    exact one_ne_zero e'
  obtain ⟨u, _, e⟩ := intermediate_value_Icc (show t-ε ≤ t+ε by linarith)
    ct.continuousOn ⟨lo t, hi t⟩
  exact ⟨u, e⟩

private lemma exists_shear (he : 0 < ε) (g : Y.X × ℝ → Y.X × ℝ)
    (hg : ∀ z, LocalDiffeoAt (Cylinder Y) (Cylinder Y) g z)
    (base : ∀ z, (g z).1 = z.1)
    (cost : ∀ z, |(g z).2 - z.2| < ε) :
    ∃ f : Shear Y, f.run = g := by
  have sl (y : Y.X) := smoothAt_global he (f := fun t => (g (y, t)).2)
    (fun t => localDiffeoAt_slice (A := Y) (B := R) (C := R) (f := Prod.snd ∘ g)
      (p := y) ((hg (y, t)).congr (Eventually.of_forall fun z => Prod.ext (base z) rfl)))
    (fun t => cost (y, t))
  refine ⟨⟨g, ⟨?_, ?_⟩, hg, base, fun y => (sl y).1⟩, rfl⟩
  · rintro ⟨y, t⟩ ⟨q, u⟩ e
    obtain rfl : y = q := (base _).symm.trans ((congrArg Prod.fst e).trans (base _))
    exact Prod.ext rfl ((sl y).1.injective (congrArg Prod.snd e))
  rintro ⟨y, t⟩
  obtain ⟨u, h⟩ := (sl y).2 t
  exact ⟨(y, u), Prod.ext (base _) h⟩

private lemma compress {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0 : ℝ), p t) :
    ∃ α : ℝ → ℝ, (∀ t, SmoothAt R R α t) ∧ (∀ t, α t = 0 ↔ t = 0) ∧ (∀ t, p (α t)) := by
  obtain ⟨δ, d, sub⟩ := Metric.eventually_nhds_iff.mp h
  have pos (t : ℝ) : 0 < 1 + t^2 := by positivity
  refine ⟨fun t => δ * (t / (1 + t^2)), fun t =>
    (smoothAt_self_iff _ _ _ _).mpr (Eventually.of_forall fun u =>
      contDiffAt_const.mul (contDiffAt_id.div (g := fun t : ℝ => 1 + t^2) (contDiffAt_const.add (contDiffAt_id.pow _)) (pos u).ne')),
    fun t => ?_, fun t => sub ?_⟩
  · simp [d.ne', (pos t).ne']
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos d]
  have b : |t / (1+t^2)| < 1 := by
    rw [abs_div, abs_of_pos (pos t), div_lt_one (pos t), abs_lt]
    constructor <;> nlinarith [sq_nonneg (t+1/2), sq_nonneg (t-1/2)]
  nlinarith

lemma shearIsotopy_small {U : Set (M.X × (Y.X × ℝ))}
    (hc : IsCompact (closure U)) (he : 0 < ε)
    (g : (M.X × ℝ) × (Y.X × ℝ) → Y.X × ℝ)
    (hg : ∀ z, SmoothAt ((M.prod R).prod (Cylinder Y)) (Cylinder Y) g z)
    (base : ∀ z, (g z).1 = z.2.1) (start : ∀ p x, g ((p, 0), x) = x)
    (off : ∀ p t x, (p, x) ∉ U → g ((p, t), x) = x ∧
      derivAt (Cylinder Y) (Cylinder Y) (fun y => g ((p, t), y)) x = .id ℝ _) :
    ∃ F, ShearIsotopy M Y U ε F ∧
      ∀ p t, t ≠ 0 → ∃ r ≠ 0, ∀ x, (F (p, t)).run x = g ((p, r), x) := by
  let ok := fun (q : M.X × ℝ) (x : Y.X × ℝ) =>
    LocalDiffeoAt (Cylinder Y) (Cylinder Y) (fun y => g (q,y)) x ∧ |(g (q,x)).2 - x.2| < ε
  have localize : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ closure U, ok (z.1, t) z.2 := by
    refine hc.eventually_forall_of_forall_eventually ?_
    rintro ⟨p, x⟩ -
    have a : ∀ᶠ z in 𝓝 ((p, (0 : ℝ)), x), ok z.1 z.2 := by
      refine (localDiffeoAt_slice_near (hg _) (localDiffeoAt_id.congr
            (Eventually.of_forall fun y => (start p y).symm))).and ?_
      have b : ContinuousAt (fun z => |(g z).2 - z.2.2|) ((p,0),x) :=
        ((hg _).continuous.snd.sub continuous_snd.snd.continuousAt).abs
      exact b.tendsto.eventually (gt_mem_nhds (by simpa [start] using he))
    exact (((continuous_snd.fst.prodMk continuous_fst).prodMk
      continuous_snd.snd).continuousAt (x := ((0 : ℝ), p, x))).eventually a
  obtain ⟨α, ha, eq, inside⟩ := compress localize
  have all (z : M.X × ℝ) (x) : ok (z.1, α z.2) x := by
    by_cases h : (z.1, x) ∈ U
    · exact inside z.2 _ (subset_closure h)
    obtain ⟨e, d⟩ := off z.1 (α z.2) x h
    refine ⟨(hg _).slice.localDiffeoAt ?_, by rw [e, sub_self, abs_zero]; exact he⟩
    erw [d]
    exact bijective_id
  have step (z : M.X × ℝ) := exists_shear he (fun x => g ((z.1, α z.2), x))
    (fun x => (all z x).1) (fun _ => base _) (fun x => (all z x).2)
  choose F hF using step
  refine ⟨F, ⟨?_, ?_, ?_, ?_, ?_⟩, fun p t h => ⟨α t, (eq t).not.mpr h, congrFun (hF (p, t))⟩⟩
  · intro z
    have b : SmoothAt ((M.prod R).prod (Cylinder Y)) R (fun y => α y.1.2) z :=
      smoothAt_fst.snd.comp_smoothMap (ha _)
    exact (((smoothAt_fst.fst.pair b).pair smoothAt_snd).comp_smoothMap (hg _)).congr
      (Eventually.of_forall fun y => (congrFun (hF y.1) y.2).symm)
  · intro p
    refine Shear.ext ((hF _).trans (funext fun x => ?_))
    change g ((p, α 0), x) = x
    rw [(eq _).mpr rfl, start]
  · intro p t x h
    rw [hF]
    exact (off _ _ _ h).1
  · intro p t x h
    rw [hF]
    exact (off _ _ _ h).2
  intro z x
  rw [hF]
  exact (all z x).2

/-- Double-zero displacement fixes the differential. -/
lemma slope_double_zero {a b : Y.X × ℝ → ℝ} {u : Y.X × ℝ}
    (ha : SmoothAt (Cylinder Y) R a u) (hb : SmoothAt (Cylinder Y) R b u)
    (za : a u = 0) (zb : b u = 0) :
    derivAt (Cylinder Y) (Cylinder Y) (fun (y : Y.X × ℝ) => (y.1, y.2 + a y * b y)) u =
      .id ℝ _ := by
  have z : derivAt (Cylinder Y) R (fun y => a y * b y) u = 0 := by
    refine (ha.d_smul hb).trans ?_
    rw [za, zb, zero_smul, zero_add]
    exact ContinuousLinearMap.ext fun v => mul_zero (show ℝ from derivAt (Cylinder Y) R a u v)
  erw [smoothAt_fst.d_pair (smoothAt_snd.add (ha.mul hb)), smoothAt_snd.d_add (ha.mul hb), z,
    add_zero, d_fst, d_snd]
  rfl

end

open Manifold.Gluing Set Function Filter _root_.Topology
open Skein TangleCategory FramedFamily

variable {k : ℕ} {P : OpenManifold k} {Y : OpenManifold 2} {U : Set (P.X × (Y.X × ℝ))}

structure PerturbationBasis (P : OpenManifold k) (Y : OpenManifold 2)
    (U : Set (P.X × (Y.X × ℝ))) where
  χ : (P.X × (Y.X × ℝ)) → ℝ
  smooth_cutoff (z) : SmoothAt (P.prod (Cylinder Y)) R χ z
  cutoff_zero_iff (z) : χ z = 0 ↔ z ∉ U
  n : ℕ
  coord : Fin n → Y.X × ℝ → ℝ
  reg (j x) : SmoothAt (Cylinder Y) R (coord j) x

  dimensionBound : ℕ := k
  enough : k ≤ dimensionBound
  detects {p x} : (p, x) ∈ U → ∀ u ≠ 0, ∃ j, derivAt (Cylinder Y) R (coord j) x u ≠ 0

private lemma perturbationBasis_exists
    [T2Space P.X] [SecondCountableTopology P.X] [T2Space Y.X] [SecondCountableTopology Y.X]
    (ho : IsOpen U) (hc : IsCompact (closure U)) {K} (hk : k ≤ K) :
    ∃ r : PerturbationBasis P Y U, r.dimensionBound = K := by

  let : T2Space (Cylinder Y).X := inferInstanceAs (T2Space (Y.X × ℝ))
  let : SecondCountableTopology (Cylinder Y).X :=
    inferInstanceAs (SecondCountableTopology (Y.X × ℝ))
  let : T2Space (P.prod (Cylinder Y)).X := inferInstanceAs (T2Space (P.X × (Y.X × ℝ)))
  let : SecondCountableTopology (P.prod (Cylinder Y)).X :=
    inferInstanceAs (SecondCountableTopology (P.X × (Y.X × ℝ)))
  obtain ⟨χ, hχ, _, test, _⟩ :=
    exists_smooth_separator (P.prod (Cylinder Y)) ho.isClosed_compl isClosed_empty
      (disjoint_empty _)
  cases isEmpty_or_nonempty (Cylinder Y).X
  · exact ⟨⟨χ, hχ, fun z => (test z).symm, 0, Fin.elim0, fun j => Fin.elim0 j, K, hk,
      fun {p x} => isEmptyElim (show (Cylinder Y).X from x)⟩, rfl⟩
  obtain ⟨s⟩ :=
    EuclideanRetraction.exists_euclideanRetraction (M := Cylinder Y) (hc.image continuous_snd)
  let proj (j : Fin s.rank) : Skein.Euclidean s.rank →L[ℝ] ℝ := EuclideanSpace.proj j
  refine ⟨⟨χ, hχ, fun z => (test z).symm, s.rank, fun j => proj j ∘ s.lift,
    fun j x => (s.smooth_lift x).post _ (proj j).contDiff _, K, hk, ?_⟩, rfl⟩
  intro p x h u ne
  by_contra! fail
  apply ne
  apply (s.left (show x ∈ Prod.snd '' closure U from ⟨_, subset_closure h, rfl⟩)).injective
  rw [map_zero]
  ext j
  specialize fail j
  erw [(s.smooth_lift x).d_post (proj j) R.atlas.dim] at fail
  exact fail

namespace PerturbationBasis

variable (r : PerturbationBasis P Y U)

private lemma detecting {w : Frame (Cylinder Y)} {p : P.X} {x : Y.X × ℝ}
    (hw : Surjective (w x)) (h : (p, x) ∈ U) :
    ∃ j, Surjective ((w x).prod (derivAt (Cylinder Y) R (r.coord j) x)) := by
  obtain ⟨u, hu, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (w x).toLinearMap) (by
      erw [(TangleCategory.Euclidean 2).atlas.dim, (Cylinder Y).atlas.dim]; decide))
  obtain ⟨j, hj⟩ := r.detects h u ne
  exact ⟨j, pair_surj hw _ hu hj⟩

abbrev Coeff := Fin r.n × Fin (r.dimensionBound+5+1) → ℝ

def poly (a : r.Coeff) (x : Y.X × ℝ) :=
  ∑ j, ∑ i, r.coord j x ^ i.val * a (j, i)

private lemma poly_line (a b : r.Coeff) (x : Y.X × ℝ) (t : ℝ) :
    r.poly (a + t • b) x = r.poly a x + t * r.poly b x := by
  simp only [poly, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm t]

private lemma monomial (j : Fin r.n) (t : ℝ) (m : ℕ) (le : m ≤ r.dimensionBound+5) :
    ∃ a : r.Coeff, ∀ x, r.poly a x = (r.coord j x - t)^m := by
  let f (i : ℕ) := (-t)^(m-i) * (m.choose i : ℝ)
  refine ⟨fun z => if z.1 = j then f z.2.val else 0, fun x => ?_⟩
  rw [poly, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp only [ite_true]
    rw [Fin.sum_univ_eq_sum_range (fun i => r.coord j x ^ i * f i),
      sub_eq_add_neg, add_pow,
      ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ le))]
    · simp only [f, mul_assoc]
    intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    simp [f, Nat.choose_eq_zero_of_lt hi]
  intro l _ h
  simp [h]

variable {m : ℕ} {M : OpenManifold m} {z : M.X}

private lemma smooth_sum {I : Type} {u : I → M.X → ℝ}
    (h : ∀ i, SmoothAt M R (u i) z) (s : Finset I) :
    SmoothAt M R (fun y => show ℝ from ∑ i ∈ s, u i y) z := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact smoothAt_const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private lemma poly_smooth {a : M.X → r.Coeff} {x : M.X → Y.X × ℝ}
    (ha : SmoothAt M (vec r.Coeff) a z)
    (hx : SmoothAt M (Cylinder Y) x z) :
    SmoothAt M R (fun y => r.poly (a y) (x y)) z := by
  unfold poly
  refine smooth_sum (fun j => smooth_sum (fun i => ?_) _) _
  let L : r.Coeff →L[ℝ] ℝ := ContinuousLinearMap.proj (j, i)
  exact ((hx.comp_smoothMap (r.reg j _)).post (·^i.val) (contDiff_id.pow _) R.atlas.dim).mul
    (ha.post L L.contDiff R.atlas.dim)

/-- Deformed height. -/
def height (a : r.Coeff) (p : P.X) (t : ℝ) (x : Y.X × ℝ) :=
  x.2 + r.χ (p, x) * ((t * r.χ (p, x)) * r.poly a x)

private lemma height_smooth {a : M.X → r.Coeff} {x : M.X → Y.X × ℝ}
    {p : M.X → P.X} {t : M.X → ℝ}
    (ha : SmoothAt M (vec r.Coeff) a z) (hp : SmoothAt M P p z) (ht : SmoothAt M R t z)
    (hx : SmoothAt M (Cylinder Y) x z) :
    SmoothAt M R (fun y => r.height (a y) (p y) (t y) (x y)) z :=
  let e := (hp.pair hx).comp_smoothMap (r.smooth_cutoff _)
  hx.snd.add (e.mul ((ht.mul e).mul (r.poly_smooth ha hx)))

/-! The jet test. -/

private abbrev Test (P : OpenManifold k) (Y : OpenManifold 2) :=
  (P.prod R).prod (Cylinder Y)

private abbrev World :=
  (vec r.Coeff).prod (Test P Y)

private def evaluationTime (j : Fin r.n) (z : r.World.X) :=
  r.coord j z.2.2

private lemma evaluationTime_smooth (j : Fin r.n) (z : r.World.X) :
    SmoothAt r.World R (r.evaluationTime j) z :=
  smoothAt_snd.snd.comp_smoothMap (r.reg j _)

private def read (g : P.X × ℝ → Y.X × ℝ) (z : r.World.X × ℝ) :=
  r.height z.1.1 z.1.2.1.1 z.1.2.1.2 (g (z.1.2.1.1, z.2))

private lemma read_smooth {g : P.X × ℝ → Y.X × ℝ} {z : r.World.X × ℝ}
    (hg : SmoothAt (P.prod R) (Cylinder Y) g (z.1.2.1.1, z.2)) :
    SmoothAt (r.World.prod R) R (r.read g) z :=
  r.height_smooth smoothAt_fst.fst smoothAt_fst.snd.fst.fst smoothAt_fst.snd.fst.snd
    ((smoothAt_fst.snd.fst.fst.pair smoothAt_snd).comp_smoothMap hg)

variable {p : P.X} {x : Y.X × ℝ} {t : ℝ}

private lemma read_jet_surj {g : P.X × ℝ → Y.X × ℝ} {j : Fin r.n}
    (a : r.Coeff) (ne : t ≠ 0) (mem : (p, x) ∈ U)
    (hg : SmoothAt (P.prod R) (Cylinder Y) g (p, r.coord j x))
    (atg : g (p, r.coord j x) = x)
    (co : ∀ᶠ z in 𝓝 (p, r.coord j x), r.coord j (g z) = z.2) :
    Surjective (derivAt r.World (JetSpace (r.dimensionBound+5)) (jetAt _ (r.read g)
          (r.evaluationTime j))
      (a,(p,t),x)) := by
  let c := fun u => r.χ (p, g (p, u))
  have hc : SmoothAt R R c (r.coord j x) :=
    ((smoothAt_const (B := P) p).pair hg.slice).comp_smoothMap (r.smooth_cutoff _)
  refine jet_surj (r.read_smooth hg) (r.evaluationTime_smooth _ _)
    (fun u => c u * (t * c u)) (hc.mul ((smoothAt_const (B := R) _).mul hc)) ?_ ?_
  · have nz : c (r.coord j x) ≠ 0 := by
      rw [show c _ = _ from congrArg (fun y => r.χ (p, y)) atg]
      exact fun h => (r.cutoff_zero_iff _).mp h mem
    exact mul_ne_zero nz (mul_ne_zero ne nz)
  intro i
  obtain ⟨b, eb⟩ := r.monomial j (r.coord j x) _ (show i.val + 1 ≤ r.dimensionBound+5 from i.isLt)
  refine ⟨fun (s : ℝ) => (a + s • b, (p, t), x),
    ((smoothAt_const (B := vec r.Coeff) _).add
      ((smoothAt_id (A := R)).smul (smoothAt_const _))).pair (smoothAt_const _), by simp,
    fun _ => rfl, fun s => ?_⟩
  have cu : ∀ᶠ u in 𝓝 (r.coord j x), r.coord j (g (p, u)) = u :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually co
  filter_upwards [cu] with u hu
  dsimp only [read, height, evaluationTime, c]
  rw [poly_line, eb, hu]
  ring

variable (s : Set P.X) (v : P.X → Frame (Cylinder Y))

/-- A point without a witness of nonzero jet. -/
private structure VanishingJet (a : r.Coeff) (p : P.X) (t : ℝ) (x : Y.X × ℝ) : Prop where
  nearU : (p, x) ∈ U
  nonzero : t ≠ 0
  param : p ∈ s
  support : x ∈ TangleCategory.support (v p)
  regularFrame : RegularFamilyAt P (Cylinder Y) s v (p, x)
  flat (c : ℝ → Y.X × ℝ) (u : ℝ) : c u = x → LocalParametrization Y (v p) c u →
    jet (r.dimensionBound+5) (r.height a p t ∘ c) u = 0

private def good (a : r.Coeff) (z : (Test P Y).X) : Prop :=
  ¬r.VanishingJet s v a z.1.1 z.1.2 z.2

private lemma usual_good
    [SecondCountableTopology P.X] [SecondCountableTopology Y.X] :
    ∀ᶠ a in haarAE r.Coeff, ∀ z, r.good s v a z := by
  let : SecondCountableTopology (Test P Y).X :=
    inferInstanceAs (SecondCountableTopology ((P.X × ℝ) × (Y.X × ℝ)))
  apply haarAE_avoid rfl (Test P Y)
  rintro a ⟨⟨p, t⟩, x⟩ n
  have h : r.VanishingJet s v a p t x := not_not.mp n
  obtain ⟨j, hj⟩ := r.detecting (h.regularFrame.surjective h.param h.support) h.nearU
  obtain ⟨g, hg, co, full⟩ := support_chart h.regularFrame h.param h.support (r.reg j x) hj
  obtain ⟨atg, tr⟩ := full.self_of_nhds h.param h.support

  refine ⟨r.dimensionBound+5,by have := r.enough; omega,JetSpace _,jetAt _ (r.read g) (r.evaluationTime j),
    jet_smooth _ (r.read_smooth hg) (r.evaluationTime_smooth j _),
    r.read_jet_surj a h.nonzero h.nearU hg atg co, ?_⟩
  have tend : Tendsto (fun z : r.World.X => (z.2.1.1, z.2.2))
      (𝓝 (a, (p, t), x)) (𝓝 (p, x)) :=
    (continuous_snd.fst.fst.prodMk continuous_snd.snd).continuousAt
  filter_upwards [tend.eventually full] with z hz nz
  have q : r.VanishingJet s v z.1 z.2.1.1 z.2.1.2 z.2.2 := not_not.mp nz
  obtain ⟨eq, tr'⟩ := hz q.param q.support
  exact (q.flat _ _ eq tr').trans (h.flat _ _ atg tr).symm

private lemma small {ε : ℝ} (hc : IsCompact (closure U)) (he : 0 < ε) (a : r.Coeff) :
    ∃ F, ShearIsotopy P Y U ε F ∧
      ∀ p t, t ≠ 0 → ∃ t' ≠ 0, Prod.snd ∘ (F (p, t)).run = r.height a p t' := by
  let g (z : (P.X × ℝ) × (Y.X × ℝ)) := (z.2.1, r.height a z.1.1 z.1.2 z.2)
  have sm (z) : SmoothAt ((P.prod R).prod (Cylinder Y)) (Cylinder Y) g z :=
    smoothAt_snd.fst.pair (r.height_smooth (smoothAt_const _) smoothAt_fst.fst smoothAt_fst.snd smoothAt_snd)
  have off (p : P.X) (t : ℝ) (x : Y.X × ℝ) (h : (p, x) ∉ U) :
      g ((p, t), x) = x ∧
      derivAt (Cylinder Y) (Cylinder Y) (fun y => g ((p, t), y)) x = .id ℝ _ := by
    have zero := (r.cutoff_zero_iff _).mpr h
    have cz := (r.smooth_cutoff (p, x)).slice
    refine ⟨by simp [g,height,zero],
      slope_double_zero cz (((smoothAt_const (B := R) t).mul cz).mul
        (r.poly_smooth (smoothAt_const _) smoothAt_id)) zero ?_⟩
    simp [zero]
  obtain ⟨F, H, e⟩ := shearIsotopy_small hc he g sm (fun _ => rfl)
    (fun p x => by simp [g, height]) off
  refine ⟨F, H, fun p t h => ?_⟩
  obtain ⟨u, ne, eq⟩ := e p t h
  exact ⟨u, ne, funext fun x => congrArg Prod.snd (eq x)⟩

private lemma locallyFiniteAfterShear_of_good {ε : ℝ} {a : r.Coeff} {F : P.X × ℝ → Shear Y}
    (H : ShearIsotopy P Y U ε F)
    (e : ∀ p t, t ≠ 0 → ∃ t' ≠ 0, Prod.snd ∘ (F (p, t)).run = r.height a p t')
    (ha : ∀ z, r.good s v a z) :
    LocallyFiniteAfterShear P Y U F s v := by
  intro p t x hp ht n reg
  by_cases mem : (p, x) ∈ U
  · have n' := (F (p, t)).regularFrame_push (n.slice hp)
    by_cases wire : x ∈ TangleCategory.support (v p)
    · obtain ⟨t', ht', height⟩ := e p t ht
      by_contra fail
      refine ha ((p, t'), x) ⟨mem, ht', hp, wire, n, ?_⟩
      intro c u eq tr
      rw [← height]
      by_contra live
      replace eq : c u = x := eq
      subst x
      exact fail (((F (p, t)).localParametrization_push tr).finite_jet n' live)
    exact (Regular.off (fun w => wire ((F (p, t)).supp_push.mp w))).finite n'
  exact H.finite_off t mem (n.slice hp) (reg mem)

end PerturbationBasis

variable {V : Set (Y.X × ℝ)}

/-- Ambient wind, independent of any parameters. -/
abbrev AmbientShearIsotopy (Y : OpenManifold 2) (V : Set (Y.X × ℝ)) (ε : ℝ) (F : ℝ → Shear Y) :=
  ShearIsotopy (TangleCategory.Euclidean 0) Y (Prod.snd ⁻¹' V) ε (F ∘ Prod.snd)

lemma AmbientShearIsotopy.shearIsotopy {ε F} (h : AmbientShearIsotopy Y V ε F)
    (P : OpenManifold k) :
    ShearIsotopy P Y (Prod.snd ⁻¹' V) ε (F ∘ Prod.snd) where
  smooth _ := (((smoothAt_const (B := TangleCategory.Euclidean 0) 0).pair smoothAt_fst.snd).pair smoothAt_snd).comp_smoothMap (h.smooth _)
  start _ := h.start 0
  fix hx := h.fix (p := 0) hx
  deriv_eq_id hx := h.deriv_eq_id (p := 0) hx
  displacementBound z := h.displacementBound (0, z.2)

structure FrameFamily (Y : OpenManifold 2) where
  k : ℕ
  P : OpenManifold k
  [ct : SecondCountableTopology P.X]
  s : Set P.X
  v : P.X → Frame (Cylinder Y)

def FrameFamily.LocallyFiniteAfterShear (r : FrameFamily Y) (V : Set (Y.X × ℝ)) (F : ℝ → Shear Y) :=
  TransverseSlice.LocallyFiniteAfterShear r.P Y (Prod.snd ⁻¹' V) (F ∘ Prod.snd) r.s r.v

private def PerturbationBasis.unfold
    (r : PerturbationBasis (TangleCategory.Euclidean 0) Y (Prod.snd ⁻¹' V)) (P : OpenManifold k)
      (hk : k ≤ r.dimensionBound) :
    PerturbationBasis P Y (Prod.snd ⁻¹' V) :=
  ⟨fun z => r.χ (0, z.2), fun _ => ((smoothAt_const (B := TangleCategory.Euclidean 0) 0).pair
        smoothAt_snd).comp_smoothMap (r.smooth_cutoff _),
    fun z => r.cutoff_zero_iff (0, z.2), r.n, r.coord, r.reg, r.dimensionBound, hk,
    fun h => r.detects (p := 0) h⟩

theorem ambient
    (Y : OpenManifold 2) [T2Space Y.X] [SecondCountableTopology Y.X]
    {V : Set (Y.X × ℝ)} (ho : IsOpen V) (hc : IsCompact (closure V)) {ε : ℝ} (he : 0 < ε)
    {ι : Type*} [Countable ι] (r : ι → FrameFamily Y) (K : ℕ) (hb : ∀ i, (r i).k ≤ K) :
    ∃ F, AmbientShearIsotopy Y V ε F ∧ ∀ i, (r i).LocallyFiniteAfterShear V F := by
  let S : Set ((TangleCategory.Euclidean 0).X × (Y.X × ℝ)) := Prod.snd ⁻¹' V
  have compact : IsCompact (closure S) := by
    refine (isCompact_univ.prod hc).of_isClosed_subset isClosed_closure ?_
    exact closure_minimal (fun _ hx => ⟨trivial, subset_closure hx⟩)
      (isClosed_univ.prod isClosed_closure)
  obtain ⟨p, hp⟩ := perturbationBasis_exists (ho.preimage continuous_snd) compact (Nat.zero_le K)
  let q (i : ι) := p.unfold (r i).P ((hb i).trans hp.ge)

  have usual_all : ∀ᶠ a in haarAE p.Coeff, ∀ i z, (q i).good (r i).s (r i).v a z := by
    apply eventually_countable_forall.mpr
    intro i
    let := (r i).ct
    exact (q i).usual_good (r i).s (r i).v
  obtain ⟨a, ha⟩ := usual_all.exists
  obtain ⟨f, H, e⟩ := p.small compact he a
  let F (t : ℝ) := f (0, t)
  have h : AmbientShearIsotopy Y V ε F := by
    have eq : F ∘ Prod.snd = f :=
      funext fun _ => congrArg f (Prod.ext (Subsingleton.elim _ _) rfl)
    unfold AmbientShearIsotopy
    exact eq.symm ▸ H
  refine ⟨F, h, fun i =>
    (q i).locallyFiniteAfterShear_of_good (r i).s (r i).v (h.shearIsotopy _) (fun _ t => e 0 t) (ha i)⟩

end

end OAI.Geometry.Skein.TransverseSlice
