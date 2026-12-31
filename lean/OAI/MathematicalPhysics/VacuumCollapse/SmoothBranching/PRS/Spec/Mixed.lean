module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.RunEuler
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Run.Chords
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsNem

/-!
# Regular trace adjoint of the mixed Euler system

For `y'` regular part `A y + f.1`, singular equation
`(x-c) y'.2 = α y.2 + B y + f.2`, we build a smooth observable `L`
and weight `W` such that
`(L y)' = W f`, with `L` at the horizon the regular projection.

Idea: `L x` takes data at `x` to the horizon regular part via homogeneous
evolution. It is smooth across `x = c` because after affine rescaling to
a fixed interval one has a fixed mixed solver at `x = c`, which persists
by Banach inversion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Mixed

set_option autoImplicit false

noncomputable section

open Filter Set Volterra
open scoped Topology ContDiff FastInstances FastInstances.Normed Tempo Run.Presto

variable {R S : Type} [NormedAddCommGroup R] [NormedAddCommGroup S]
  [NormedSpace ℝ R] [NormedSpace ℝ S] [NormedSpace ℂ R] [NormedSpace ℂ S]
  {P : Mixed R S} {n : ℕ}

local notation "X" => R × S
local notation "Row" => X →L[ℂ] R

local instance (priority := 1100) : LinearMap.CompatibleSMul R S ℝ ℂ := by infer_instance
local instance (a b : ℝ) : CompactSpace (uIcc a b) :=
  isCompact_iff_compactSpace.mp isCompact_uIcc

/-! ## Smooth perturbation of a fixed solver

`Short.operator` bundles the fixed solver as a bounded linear map
`(edge data, forcing) ↦ path`. To change coefficients, count the
difference as additional forcing depending linearly on the path itself,
and solve by elimination (`feedback`). The resulting smooth family
of maps from edge data to center regular data is `Short.response`.
-/

section Solver

lemma Sol.smul {s : Set ℝ} {f y : ℝ → X} (h : P.Sol s f y) (α : ℂ) :
    P.Sol s (α • f) (α • y) := by
  constructor
  · intro t ht
    rw [Pi.smul_apply, Pi.smul_apply, map_smul, Prod.smul_fst, ← smul_add]
    exact (h.reg t ht).const_smul α
  · intro t ht
    obtain ⟨d, hd, e⟩ := h.sing t ht
    refine ⟨α • d, fun ne => (hd ne).const_smul α, ?_⟩
    rw [smul_comm, e]
    change α • (P.α • (y t).2 + (P.B t (y t) + (f t).2)) =
      P.α • (α • (y t).2) + (P.B t (α • y t) + α • (f t).2)
    rw [map_smul, smul_add, smul_add, smul_comm α P.α]

variable {b M : ℝ}

local notation "I" => uIcc P.c b
local notation "Y" => C(I, X)

lemma Short.eq {f g y z : ℝ → X}
    (h : P.Short b M) (cy : ContinuousOn y I) (cz : ContinuousOn z I)
    (hy : P.Sol I f y) (hz : P.Sol I g z) (e : y b = z b)
    (he : EqOn f g I) : EqOn y z I := by
  apply fun t ht => sub_eq_zero.mp (norm_le_zero_iff.mp ?_)
  simpa only [mul_zero] using! h.estimate (D := 0) right_mem_uIcc (hy.sub hz) (cy.sub cz)
    (by simp [e]) (by simp [e]) (fun x hx => by simp [he hx]) t ht

variable [CompleteSpace R] [CompleteSpace S]

lemma Short.operator (h : P.Short b M) :
    ∃ G : (X) × Y →L[ℂ] Y,
      (∀ p {f y}, ContinuousOn y I → P.Sol I f y → y b = p.1 →
        (∀ t : I, p.2 t = f t) → ∀ t : I, G p t = y t) := by
  choose y c s r u using fun p : (X) × Y => h.solve right_mem_uIcc
    (continuous_atTime p.2).continuousOn p.1.1 p.1.2
  have e p : y p b = p.1 := Prod.ext (r p) (u p)
  have eq (p) {f z} (cz : ContinuousOn z I) (hz : P.Sol I f z)
      (ez : z b = p.1) (hf : ∀ t : I, p.2 t = f t) : ∀ t : I, y p t = z t :=
    fun t => h.eq (c p) cz (s p) hz ((e p).trans ez.symm)
      (fun _ hx => (atTime_mem p.2 hx).trans (hf ⟨_, hx⟩)) t.property
  let g (p) : Y := ⟨_, (c p).domRestrict⟩
  have sub p q : g (p - q) = g p - g q := ContinuousMap.ext <|
    eq _ ((c p).sub (c q)) ((s p).sub (s q)) (by rw [Pi.sub_apply, e, e]; rfl)
      (fun _ => by erw [Pi.sub_apply, atTime_coe, atTime_coe]; rfl)
  let L : (X) × Y →ₗ[ℂ] Y := {
    toFun := g
    map_add' := fun p q => (sub_eq_iff_eq_add.mp <| by rw [← sub, add_sub_cancel_right])
    map_smul' := fun α p => ContinuousMap.ext <|
      eq _ ((c p).const_smul α) ((s p).smul α) (by rw [Pi.smul_apply, e]; rfl)
        (fun _ => by erw [Pi.smul_apply, atTime_coe]; rfl) }
  refine ⟨L.mkContinuous (8*M) ?_, eq⟩
  intro p
  have m := zero_le_one.trans h.M_one
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  refine h.estimate right_mem_uIcc (s p) (c p) ?_ ?_ ?_ _ t.property
  · rw [e]; exact (norm_fst_le _).trans (norm_fst_le _)
  · rw [e]; exact (norm_snd_le _).trans (norm_fst_le _)
  · intro x hx
    erw [atTime_mem _ hx]
    exact (p.2.norm_coe_le_norm _).trans (norm_snd_le _)

end Solver

lemma feedback {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [CompleteSpace F]
    {c : ℝ} (G : E × F →L[ℂ] F) {K : ℝ → F →L[ℂ] F}
    (h : ContDiffAt ℝ n K c) (e : K c = 0) :
    ∃ U : ℝ → E →L[ℂ] F, ContDiffAt ℝ n U c ∧
      ∀ᶠ x in 𝓝 c, ∀ v y, G (v, K x y) = y → U x v = y := by
  let A := G.comp (ContinuousLinearMap.inl ..)
  let B := G.comp (ContinuousLinearMap.inr ..)
  let W x := 1 - B.comp (K x)
  have w : W c = 1 := by simp [W, e]
  have cw : ContDiffAt ℝ n W c := contDiffAt_const.sub <|
    (((ContinuousLinearMap.compL ℂ F F F B).restrictScalars ℝ).contDiff.comp_contDiffAt c h)
  refine ⟨fun x => (Ring.inverse (W x)).comp A, ?_, ?_⟩
  · have ci : ContDiffAt ℂ n Ring.inverse (W c) := by
      rw [w]
      exact contDiffAt_ringInverse ℂ 1
    exact (((ContinuousLinearMap.compL ℂ E F F).flip A).restrictScalars ℝ).contDiff.comp_contDiffAt c
      ((ci.restrict_scalars ℝ).comp c cw)
  · have u : IsUnit (W c) := w.symm ▸ isUnit_one
    filter_upwards [cw.continuousAt (Units.isOpen.mem_nhds u)] with x hx v y hy
    have a : A v = W x y := by
      change G (v, 0) = y - G (0, K x y)
      rw [eq_sub_iff_add_eq, ← map_add]
      simpa using hy
    change Ring.inverse (W x) (A v) = y
    rw [a]
    change (Ring.inverse (W x) * W x) y = y
    rw [Ring.inverse_mul_cancel _ hx]
    rfl

lemma feedbackPath {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    {K : Set ℝ} [CompactSpace K] {c : ℝ} {d : ℝ × ℝ → F →L[ℂ] F}
    (cd : ∀ t ∈ K, ContDiffAt ℝ n d (c, t)) (e : ∀ t, d (c, t) = 0) :
    ∃ U : ℝ → C(K, F) →L[ℂ] C(K, F), ContDiffAt ℝ n U c ∧ U c = 0 ∧
      ∀ᶠ x in 𝓝 c, ∀ y (t : K), U x y t = d (x, t) (y t) := by
  let f x : C(K, F →L[ℂ] F) := ContinuousMap.mkD (fun t => d (x, t)) 0
  have cf : ContDiffAt ℝ n f c := contDiffAt_mkD
    (γ := ⟨Subtype.val, continuous_subtype_val⟩) (fun t => cd _ t.property) (by simp)
  have eq : ∀ᶠ x in 𝓝 c, ∀ t : K, f x t = d (x, t) := by
    have ev := Cross.tube (isCompact_iff_compactSpace.mpr inferInstance)
      (fun t ht => (cd t ht).eventually (by simp))
    filter_upwards [ev] with x hx
    have cc : Continuous (fun t : K => d (x, t)) := continuous_iff_continuousAt.mpr
      fun t => (hx _ t.property).continuousAt.comp (f := fun u : K => (x, (u:ℝ)))
        (continuousAt_const.prodMk continuous_subtype_val.continuousAt)
    intro t
    dsimp only [f]
    rw [ContinuousMap.mkD_of_continuous cc]
    rfl
  have z : f c = 0 := ContinuousMap.ext fun t =>
    (eq.self_of_nhds t).trans (e t)
  refine ⟨fun x => act (f x), ?_, by simp [z], ?_⟩
  · let A := act (K := K) (E := F) (F := F)
    exact (A.restrictScalars ℝ).contDiff.comp_contDiffAt c cf
  filter_upwards [eq] with x hx y t
  rw [act_apply, hx]

section Solver

variable [CompleteSpace R] [CompleteSpace S] {b M : ℝ}

local notation "I" => uIcc P.c b
local notation "Y" => C(I, X)

lemma Short.response (h : P.Short b M)
    {c : ℝ} {d : ℝ × ℝ → X →L[ℂ] X}
    (cd : ∀ t ∈ I, ContDiffAt ℝ n d (c, t)) (e : ∀ t, d (c, t) = 0) :
    ∃ L : ℝ → Row, ContDiffAt ℝ n L c ∧
      ∀ᶠ x in 𝓝 c, ∀ y, ContinuousOn y I →
        P.Sol I (fun t => d (x, t) (y t)) y → L x (y b) = (y P.c).1 := by
  obtain ⟨G, g⟩ := h.operator
  obtain ⟨K, ck, k, eq⟩ := feedbackPath cd e
  obtain ⟨U, cu, u⟩ := feedback G ck k
  let E : Y →L[ℂ] R := (ContinuousLinearMap.fst ..).comp
    (ContinuousMap.evalCLM ℂ (⟨_, left_mem_uIcc⟩ : I))
  refine ⟨fun x => E.comp (U x), ?_, ?_⟩
  · exact ((ContinuousLinearMap.compL ℂ (X) Y R E).restrictScalars ℝ).contDiff.comp_contDiffAt c cu
  · filter_upwards [u, eq] with x ux eqx y cy sy
    let z : Y := ⟨_, cy.domRestrict⟩
    have hz := ux (y b) z (ContinuousMap.ext (g (_, _) cy sy rfl (eqx z)))
    change E (U x (y b)) = E z
    rw [hz]

end Solver

/-! ## Moving the edge

After rescaling the arm from `c` to `x` onto the interval 0 to `b`,
as `x → c` the homogeneous system tends to `frozen`: regular component
constant, singular equation still damping. This gives smooth dependence
through `x = c`.
-/

def frozen (P : Mixed R S) : Mixed R S := ⟨0, P.α, 0, fun _ => P.B P.c⟩

omit [NormedSpace ℝ R] [NormedSpace ℝ S] in
lemma Ready.frozen (h : P.Ready) : P.frozen.Ready :=
  ⟨h.strong, Eventually.of_forall fun _ => continuousAt_const,
    Eventually.of_forall fun _ => continuousAt_const, h.gap⟩

def shift (P : Mixed R S) (k t : ℝ) : X →L[ℂ] X :=
  (k • P.A (P.c+k*t)).prod (P.B (P.c+k*t) - P.B P.c)

lemma Sol.affine {y : ℝ → X} {s u : Set ℝ} {k : ℝ} (h : P.Sol s 0 y)
    (hk : k ≠ 0) (hu : MapsTo (fun t => P.c+k*t) u s) :
    let z := fun t => y (P.c+k*t)
    P.frozen.Sol u (fun t => P.shift k t (z t)) z := by
  intro z
  constructor
  · intro t ht
    have d := h.reg _ (hu ht)
    simp only [Pi.zero_apply, Prod.fst_zero, add_zero] at d
    change HasDerivWithinAt _ (0 + k • P.A _ (z t)) _ _
    rw [zero_add]
    exact d.scomp t (by simpa using
      (((hasDerivWithinAt_id t u).const_mul k).const_add P.c)) hu
  · refine (h.sing.affine k hu hk).congr (fun _ _ => rfl) ?_
    intro t _
    change P.B _ (z t) + 0 = P.B P.c (z t) + (P.B _ (z t) - P.B P.c (z t))
    rw [add_zero, add_sub_cancel]

section
variable [CompleteSpace R] [CompleteSpace S]

lemma Ready.trace (h : P.Ready) (ca : ContDiffAt ℝ n P.A P.c) (cb : ContDiffAt ℝ n P.B P.c) :
    ∃ L : ℝ → Row, ContDiffAt ℝ n L P.c ∧ (∀ v, L P.c v = v.1) ∧
      ∀ᶠ x in 𝓝 P.c, ∀ y, ContinuousOn y (uIcc P.c x) →
        P.Sol (uIcc P.c x) 0 y → L x (y x) = (y P.c).1 := by
  obtain ⟨M, hs⟩ := h.frozen.short
  obtain ⟨b, hb⟩ := hs.exists
  have b0 : b ≠ 0 := hb.ne
  let k x := (x-P.c)/b
  have k0 : k P.c = 0 := by simp [k]
  let d (p : ℝ × ℝ) := P.shift (k p.1) p.2
  have e t : d (P.c, t) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    simp [d, shift, k0]
  have cd t : ContDiffAt ℝ n d (P.c, t) := by
    have ck : ContDiffAt ℝ n (fun p : ℝ × ℝ => k p.1) (P.c, t) :=
      (contDiffAt_fst.sub contDiffAt_const).div_const _
    have cr : ContDiffAt ℝ n (fun p : ℝ × ℝ => P.c + k p.1 * p.2) (P.c, t) :=
      contDiffAt_const.add (ck.mul contDiffAt_snd)
    have a := ContDiffAt.comp _ (g := P.A) (by simpa [k0] using ca) cr
    have b' := ContDiffAt.comp _ (g := P.B) (by simpa [k0] using cb) cr
    exact (ContinuousLinearMap.prodL (𝕜 := ℂ) (E := X) (F := R) (G := S)
      ℝ).contDiff.comp_contDiffAt _ ((ck.smul a).prodMk (b'.sub contDiffAt_const))
  obtain ⟨L, cL, tr⟩ := hb.response (fun t _ => cd t) e
  have center v : L P.c v = v.1 := by
    obtain ⟨y, cy, sy, a, s⟩ := hb.solve right_mem_uIcc (f := 0) continuousOn_const v.1 v.2
    have yb : y b = v := Prod.ext a s
    rw [← yb, tr.self_of_nhds y cy (by simpa [e] using! sy)]
    have z := (convex_uIcc ..).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x => (y x).1) (f' := fun _ => 0) (C := 0) (fun x hx => by
        have h' := sy.reg x hx
        change HasDerivWithinAt _ ((0 : R) + 0) _ _ at h'
        rwa [add_zero] at h') (by simp)
      (right_mem_uIcc (a := P.frozen.c) (b := b)) left_mem_uIcc
    simpa [sub_eq_zero] using z
  refine ⟨L, cL, center, ?_⟩
  filter_upwards [tr] with x hx y cy sy
  by_cases ne : x = P.c
  · rw [ne, center]
  have kx : k x ≠ 0 := div_ne_zero (sub_ne_zero.mpr ne) b0
  let r t := P.c + k x * t
  have r0 : r P.frozen.c = P.c := by simp [r, Mixed.frozen]
  have rb : r b = x := by simp [r, k, div_mul_cancel₀ _ b0]
  have m : MapsTo r (uIcc P.frozen.c b) (uIcc P.c x) := by
    suffices MapsTo r (uIcc P.frozen.c b) (uIcc (r P.frozen.c) (r b)) by rwa [r0, rb] at this
    rcases le_total 0 (k x) with hz|hz
    · exact Monotone.mapsTo_uIcc (fun _ _ le => by unfold r; gcongr)
    · exact Antitone.mapsTo_uIcc (fun _ _ le =>
        add_le_add le_rfl (mul_le_mul_of_nonpos_left le hz))
  have eq := hx (y ∘ r) (cy.comp (by unfold r; fun_prop) m) (sy.affine kx m)
  rwa [Function.comp_apply, Function.comp_apply, rb, r0] at eq

end

/-! ## Adjoint equation

The weight is `L` with the singular column divided by `x-c`. Obtain
the adjoint identity by testing at the edge on solutions with arbitrary
edge data, and pass to the center. -/

variable {L : ℝ → R × S →L[ℂ] R} {x : ℝ}

private def top : X →L[ℂ] X :=
  (ContinuousLinearMap.fst ..).prod 0
private def bot : X →L[ℂ] X :=
  (0 : X →L[ℂ] R).prod (ContinuousLinearMap.snd ..)

private def weight (P : Mixed R S) (L : ℝ → Row) (x : ℝ) : Row :=
  (L x).comp top + (Boot.ratio L P.c x).comp bot

omit [NormedSpace ℝ S] in
lemma weight_eq (v : X) :
    P.weight L x v = L x (v.1, 0) + Boot.ratio L P.c x (0, v.2) := rfl

omit [NormedSpace ℝ S] in
lemma cd_weight [CompleteSpace R] (h : ContDiffAt ℝ (n+1) L P.c) :
    ContDiffAt ℝ n (P.weight L) P.c := by
  let r := ContinuousLinearMap.compL ℂ (X) (X) R
  exact (((r.flip top).restrictScalars ℝ).contDiff.comp_contDiffAt _ (h.of_le le_self_add)).add
    (((r.flip bot).restrictScalars ℝ).contDiff.comp_contDiffAt _ (Boot.cd_ratio h))

lemma weight_tick (center : ∀ v, L P.c v = v.1) (u : R) (s : S) :
    P.weight L x (u, (x-P.c) • s) = L x (u, s) := by
  rw [weight_eq, show ((0:R), ((u, (x-P.c) • s)).2) = (x-P.c) • ((0:R), s) by simp]
  rw [ContinuousLinearMap.map_smul_of_tower, ← smul_apply, Boot.mul_ratio,
    sub_apply, center, sub_zero, ← map_add]
  simp

def beat (P : Mixed R S) (x : ℝ) (v : X) : X :=
  (P.A x v, P.α • v.2 + P.B x v)

lemma Sol.trace_der {s : Set ℝ} {f y : ℝ → X} (h : P.Sol s f y) (hx : x ∈ s) (ne : x ≠ P.c)
    (center : ∀ v, L P.c v = v.1) (dL : DifferentiableAt ℝ L x) :
    HasDerivWithinAt (fun t => L t (y t))
      ((deriv L x (y x) + P.weight L x (P.beat x (y x))) + P.weight L x (f x)) s x := by
  obtain ⟨d, dy, eq⟩ := h.sing x hx
  let r := P.A x (y x) + (f x).1
  have e : P.beat x (y x) + f x = (r, (x-P.c) • d) :=
    Prod.ext rfl (by simpa [beat, add_assoc] using eq.symm)
  rw [add_assoc, ← map_add, e, weight_tick center]
  let q := ContinuousLinearMap.restrictScalarsL ℂ (X) R ℝ ℝ
  exact (q.hasFDerivAt.comp_hasDerivAt x dL.hasDerivAt).hasDerivWithinAt.clm_apply
    ((h.reg x hx).prodMk (dy ne))

def Adjoint (P : Mixed R S) (L : ℝ → Row) (x : ℝ) : Prop :=
  ∀ v, deriv L x v + P.weight L x (P.beat x v) = 0

lemma Short.adjoint [CompleteSpace R] [CompleteSpace S] {M : ℝ}
    (h : P.Short x M) (center : ∀ v, L P.c v = v.1) (dL : DifferentiableAt ℝ L x)
    (tr : ∀ᶠ t in 𝓝 x, ∀ y, ContinuousOn y (uIcc P.c t) →
      P.Sol (uIcc P.c t) 0 y → L t (y t) = (y P.c).1) :
    P.Adjoint L x := by
  intro v
  obtain ⟨y, cy, sy, r, s⟩ := h.solve right_mem_uIcc (f := 0) continuousOn_const v.1 v.2
  have dy := sy.trace_der right_mem_uIcc h.ne center dL
  rw [show y x = v from Prod.ext r s, Pi.zero_apply, map_zero, add_zero] at dy
  have z : HasDerivWithinAt (fun t => L t (y t)) 0 (uIcc P.c x) x := by
    apply (hasDerivWithinAt_const x _ _).congr_of_eventuallyEq _ (tr.self_of_nhds y cy sy)
    filter_upwards [tr.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t eq ht
    have sub := ordConnected_uIcc.uIcc_subset left_mem_uIcc ht
    exact eq y (cy.mono sub) (sy.mono sub)
  have u := uniqueDiffOn_uIcc h.ne.symm _ right_mem_uIcc
  exact (dy.derivWithin u).symm.trans (z.derivWithin u)

lemma Ready.adjoint [CompleteSpace R] [CompleteSpace S] (h : P.Ready)
    (ca : ContDiffAt ℝ (n+1) P.A P.c) (cb : ContDiffAt ℝ (n+1) P.B P.c) :
    ∃ L : ℝ → Row, ContDiffAt ℝ (n+1) L P.c ∧ (∀ v, L P.c v = v.1) ∧
      ∀ᶠ x in 𝓝 P.c, P.Adjoint L x := by
  obtain ⟨L, cL, center, tr⟩ := h.trace (n := n+1)
    (by simpa using ca) (by simpa using cb)
  rw [Nat.cast_add, Nat.cast_one] at cL
  refine ⟨L, cL, center, ?_⟩
  have a : ∀ᶠ x in 𝓝[≠] P.c, P.Adjoint L x := by
    obtain ⟨M, hs⟩ := h.short
    filter_upwards [hs, ((cL.eventually (by simp)).and tr.eventually_nhds).filter_mono
      nhdsWithin_le_nhds] with x hx hx'
    exact hx.adjoint center (hx'.1.differentiableAt (by simp)) hx'.2
  refine eventually_nhdsWithin_iff.mp a |>.mono fun x hx => ?_
  by_cases ne : x = P.c
  · subst x
    intro v
    have c : ContinuousAt (fun x => deriv L x v + P.weight L x (P.beat x v)) P.c :=
      ((cL.derivWithin le_rfl).continuousAt.clm_apply continuousAt_const).add
        ((cd_weight cL).continuousAt.clm_apply
          ((ca.continuousAt.clm_apply continuousAt_const).prodMk
            (continuousAt_const.add (cb.continuousAt.clm_apply continuousAt_const))))
    exact tendsto_nhds_unique_of_eventuallyEq (c.tendsto.mono_left nhdsWithin_le_nhds)
      tendsto_const_nhds (a.mono fun _ h => h v)
  · exact hx ne

/-! ## Public API -/

/-- Adjoint response kernel on a set `I` around the center. For
a solution on a short arm, if the weighted forcing integral predicts
a putative regular center value `u` from zero edge data within `D`,
then it suffices to control either (a) all edge data, or (b) the actual
regular center value (versus `u`) and singular edge data. This yields
control at both ends without any size requirement on the solution or
forcing in between.

`jet` evaluates sensors annihilating the direct singular-to-regular
coupling at the center. -/
public structure Echo (P : Mixed R S) (n : ℕ) (I : Set ℝ) (W : ℝ → Row) : Prop where
  cd : ∀ x ∈ I, ContDiffAt ℝ n W x
  compare {b D : ℝ} {f y : ℝ → X} {u : R} :
    uIcc P.c b ⊆ I → ContinuousOn f (uIcc P.c b) →
    ContinuousOn y (uIcc P.c b) → P.Sol (uIcc P.c b) f y →
    ‖u + ∫ x in P.c..b, W x (f x)‖ ≤ D →
    (‖y b‖ ≤ D ∨ (‖(y P.c).1 - u‖ ≤ D ∧ ‖(y b).2‖ ≤ D)) →
    ‖(y P.c).1 - u‖ ≤ 4*D ∧ ‖y b‖ ≤ 4*D
  jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    (p : R →L[ℂ] E) :
    (∀ s, p (P.A P.c (0, s)) = 0) →
    (∀ v, p (W P.c v) = p v.1) ∧
    (∀ {z z'}, HasDerivAt z z' P.c →
      HasDerivAt (fun x => p (W x (z x, 0))) (p (z' - P.A P.c (z P.c, 0))) P.c)

lemma Adjoint.jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    (a : P.Adjoint L P.c) (h : P.Ready) (dL : DifferentiableAt ℝ L P.c)
    (center : ∀ v, L P.c v = v.1)
    (p : R →L[ℂ] E) (kill : ∀ s, p (P.A P.c (0, s)) = 0) :
    (∀ v, p (P.weight L P.c v) = p v.1) ∧
    (∀ {z z'}, HasDerivAt z z' P.c →
      HasDerivAt (fun x => p (P.weight L x (z x, 0))) (p (z' - P.A P.c (z P.c, 0))) P.c) := by
  let k : S →L[ℂ] E := p.comp ((deriv L P.c).comp (ContinuousLinearMap.inr ..))
  have val v : p (P.weight L P.c v) = p v.1 + k v.2 := by
    rw [weight_eq, Boot.ratio_self, center, map_add]
    rfl
  -- Test the center adjoint equation on pure singular data;
  -- invertibility forces the sensor-weighted singular column to vanish.
  have eq : (1 + P.α) • k = -(k.comp (P.selfCoeff P.c)) := by
    apply ContinuousLinearMap.ext
    intro s
    change (1+P.α) • k s = -(k (P.B P.c (0, s)))
    have e := congrArg p (a (0, s))
    rw [map_add, val, map_zero] at e
    change k s + (p (P.A P.c (0, s)) + k (P.α • s + P.B P.c (0, s))) = 0 at e
    rw [kill, zero_add, map_add, map_smul, ← add_assoc] at e
    rw [add_smul, one_smul]
    exact eq_neg_of_add_eq_zero_left e
  have gap : ‖P.selfCoeff P.c‖ < ‖1 + P.α‖ := by
    refine h.gap.trans_le (le_trans ?_ (Complex.re_le_norm _))
    simp only [Complex.add_re, Complex.one_re]
    linarith only [h.strong]
  have zero : k = 0 := by
    by_contra ne
    apply (mul_lt_mul_of_pos_left gap (norm_pos_iff.mpr ne)).not_ge
    rw [mul_comm, ← norm_smul, eq, norm_neg]
    exact k.opNorm_comp_le _
  have e v : p (P.weight L P.c v) = p v.1 := by simp [val, zero]
  refine ⟨e, ?_⟩
  intro z z' dz
  have r (x) : P.weight L x (z x, 0) = L x (z x, 0) := by
    simpa using weight_tick (x := x) center (z x) 0
  simp only [r]
  let q := ContinuousLinearMap.restrictScalarsL ℂ (X) R ℝ ℝ
  have d : HasDerivAt (fun x => L x (z x, 0)) (deriv L P.c (z P.c, 0) + L P.c (z', 0)) P.c :=
    (q.hasFDerivAt.comp_hasDerivAt _ dL.hasDerivAt).clm_apply
      (dz.prodMk (hasDerivAt_const _ _))
  rw [center, eq_neg_of_add_eq_zero_left (a _)] at d
  have g := (p.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ d
  change HasDerivAt _ (p (-_ + z')) _ at g
  rw [add_comm, map_add, map_neg, e] at g
  rw [map_sub, sub_eq_add_neg]
  exact g

omit [NormedSpace ℝ R] [NormedSpace ℝ S] in
lemma price {ℓ : Row} (small : ‖ℓ - ContinuousLinearMap.fst ..‖ ≤ 1/2)
    {v : X} {a : R} {D : ℝ} (h : ‖ℓ v - a‖ ≤ D)
    (init : ‖v‖ ≤ D ∨ (‖a‖ ≤ D ∧ ‖v.2‖ ≤ D)) :
    ‖a‖ ≤ 4*D ∧ ‖v‖ ≤ 4*D := by
  have e : ‖ℓ v - v.1‖ ≤ 1/2 * ‖v‖ :=
    (ℓ - ContinuousLinearMap.fst ..).le_of_opNorm_le small v
  have k : D ≤ 4*D := le_mul_of_one_le_left ((norm_nonneg _).trans h) (by norm_num)
  rcases init with b | ⟨b, c⟩
  · refine ⟨?_, b.trans k⟩
    rw [norm_sub_rev] at h
    linarith only [norm_le_norm_sub_add a (ℓ v), norm_le_norm_sub_add (ℓ v) v.1,
      norm_fst_le v, norm_nonneg v, b, e, h]
  · refine ⟨b.trans k, ?_⟩
    rw [norm_sub_rev] at e
    have z : ‖v‖ ≤ 1/2 * ‖v‖ + 2*D := max_le (by
      linarith only [norm_le_norm_sub_add v.1 (ℓ v), norm_le_norm_sub_add (ℓ v) a, e, h, b])
      (by linarith only [norm_nonneg v, norm_nonneg v.2, c])
    linarith only [z]

/-- Build a regular adjoint response kernel locally about the center. -/
public theorem Ready.echo [CompleteSpace R] [CompleteSpace S] (h : P.Ready)
    (ca : ContDiffAt ℝ (n+1) P.A P.c) (cb : ContDiffAt ℝ (n+1) P.B P.c) :
    ∃ I ∈ 𝓝 P.c, ∃ W, P.Echo n I W := by
  obtain ⟨L, cL, center, a⟩ := h.adjoint ca cb
  have cw := cd_weight cL
  let r := ContinuousLinearMap.fst ℂ R S
  have small := (cL.continuousAt.sub (continuousAt_const (y := r))).norm
  have eq : L P.c = r := ContinuousLinearMap.ext center
  have ev : ∀ᶠ x in 𝓝 P.c, ‖L x - r‖ < 1/2 :=
    small.eventually (gt_mem_nhds (by simp [eq]))
  refine ⟨_, ((cw.eventually (by simp)).and a).and ((cL.eventually (by simp)).and ev),
    P.weight L, fun _ hx => hx.1.1, ?_,
    (fun p => a.self_of_nhds.jet h (cL.differentiableAt (by simp)) center p)⟩
  intro b D f y u sub cf cy sy bound init
  have cl : ContinuousOn L (uIcc P.c b) := fun _ hx =>
    (sub hx).2.1.continuousAt.continuousWithinAt
  have w : ContinuousOn (P.weight L) (uIcc P.c b) := fun _ hx =>
    (sub hx).1.1.continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right (cl.clm_apply cy) _
    (w.clm_apply cf).intervalIntegrable] at bound
  · refine price (sub right_mem_uIcc).2.2.le ?_ init
    rw [center, add_comm] at bound
    rwa [sub_sub_eq_add_sub, add_sub_right_comm]
  · intro x hx
    have hx' : x ∈ uIcc P.c b := Ioo_subset_Icc_self hx
    have ne : x ≠ P.c := by
      intro he
      rw [he, mem_Ioo, min_lt_iff, lt_max_iff] at hx
      exact (hx.1.resolve_left (lt_irrefl _)).not_gt (hx.2.resolve_left (lt_irrefl _))
    have d := sy.trace_der hx' ne center ((sub hx').2.1.differentiableAt (by simp))
    rw [(sub hx').1.2, zero_add] at d
    exact (d.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Mixed
