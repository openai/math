module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Volume
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Selection of a homogeneous degree

Ratios of volume probes encode the normalized polynomial. Under dyadic
magnification, each higher-degree coefficient pays at least another factor
of two relative to the lower ones. Hence trapping regions for the sequence of
ratio observations; this selects a single degree for all profiles. Degree two
would imply volume growth and is thus ruled out.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

open scoped Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-- Ultrafilters at infinity. -/
abbrev Ends := {u : Ultrafilter ℕ // (u : Filter ℕ) ≤ atTop}
abbrev along (u : Ends) : Filter ℕ := u.val

namespace Degree
open SmoothBranching
open scoped SmoothBranching.RealArith

/-! Trapping lemma, separating low- from high-degree states on
a compact parameter space. -/

private lemma final_or (P : ℕ → Prop) (step : ∀ᶠ n in atTop, P n → P (n+1)) :
    (∀ᶠ n in atTop, P n) ∨ ∀ᶠ n in atTop, ¬ P n := by
  obtain ⟨n, h⟩ := eventually_atTop.mp step
  rcases em (∃ m ≥ n, P m) with ⟨m, hm, hp⟩ | no
  · left
    refine eventually_atTop.mpr ⟨m, fun k hk => ?_⟩
    induction k, hk using Nat.le_induction with
    | base => exact hp
    | succ k hk ih => exact h k (hm.trans hk) ih
  · exact Or.inr (eventually_atTop.mpr ⟨n, fun m hm hp => no ⟨m,hm,hp⟩⟩)

private lemma trap {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] [T3Space Z]
    {K : Set Y} (hk : IsCompact K) {e : Y → Z} (hc : ContinuousOn e K) (hi : InjOn e K)
    {p q : Ends → Y} {z : ℕ → Z}
    (now : ∀ u, p u ∈ K ∧ Tendsto z (along u) (𝓝 (e (p u))))
    (next' : ∀ u, q u ∈ K ∧ Tendsto (fun n => z (n+1)) (along u) (𝓝 (e (q u))))
    {a b : Y → ℝ} (ha : Continuous a) (hb : Continuous b)
    (nonneg : ∀ y ∈ K, 0 ≤ a y ∧ 0 ≤ b y ∧ 0 < a y + b y)
    (shift : ∀ u, ∀ t : ℝ, 0 < t → b (p u) ≤ t * a (p u) → 2 * b (q u) ≤ t * a (q u)) :
    (∀ u, a (p u) = 0) ∨ ∀ u, b (p u) = 0 := by
  have dichotomy (t : ℝ) (ht : 0 < t) :
      (∀ u, b (p u) < t * a (p u)) ∨ (∀ u, t * a (p u) < b (p u)) := by
    let L := e '' (K ∩ {y | 2 * b y ≤ t * a y})
    let H := e '' (K ∩ {y | t * a y ≤ b y})
    have lk : IsCompact L := (hk.inter_right
      (isClosed_le (continuous_const.mul hb) (continuous_const.mul ha))).image_of_continuousOn
        (hc.mono inter_subset_left)
    have ck : IsClosed H := ((hk.inter_right
      (isClosed_le (continuous_const.mul ha) hb)).image_of_continuousOn
        (hc.mono inter_subset_left)).isClosed
    have sep : L ⊆ Hᶜ := by
      rintro _ ⟨x, ⟨hx,xb⟩,rfl⟩ ⟨y, ⟨hy,ya⟩,eq⟩
      obtain rfl := hi hy hx eq
      change 2 * b y ≤ t * a y at xb
      change t * a y ≤ b y at ya
      obtain ⟨_,n,pos⟩ := nonneg y hy
      rarith [xb, ya, n, ht * xb, ht * ya, ht * pos]
    obtain ⟨U, o, lo, high⟩ := lk.exists_isOpen_closure_subset (ck.isOpen_compl.mem_nhdsSet.mpr sep)
    have low (u : Ends) (h : ∀ᶠ n in along u, z n ∈ U) : b (p u) < t * a (p u) :=
      lt_of_not_ge fun he =>
        high (mem_closure_of_tendsto (now u).2 h) ⟨_, ⟨(now u).1,he⟩, rfl⟩
    have hit (u : Ends) (h : b (p u) ≤ t * a (p u)) : ∀ᶠ n in along u, z (n+1) ∈ U :=
      (next' u).2.eventually (o.mem_nhds (lo ⟨_, ⟨(next' u).1, shift u t ht h⟩, rfl⟩))
    have step : ∀ᶠ n in atTop, z n ∈ U → z (n+1) ∈ U := by
      apply ev_ultra
      intro u hu
      exact Ultrafilter.eventually_imp.mpr fun h => hit ⟨u,hu⟩ (low ⟨u,hu⟩ h).le
    rcases final_or _ step with yes | no
    · exact Or.inl fun u => low u (yes.filter_mono u.property)
    · exact Or.inr fun u => lt_of_not_ge fun he =>
        (hit u he).frequently (show ∀ᶠ n in along u, z (n+1) ∉ U from
          ((tendsto_add_atTop_nat 1).mono_left u.property).eventually no)
  have pure (u : Ends) : a (p u) = 0 ∨ b (p u) = 0 := by
    obtain ⟨x,y,-⟩ := nonneg _ (now u).1
    rcases x.eq_or_lt with h | h
    · exact .inl h.symm
    rcases y.eq_or_lt with k | k
    · exact .inr k.symm
    rcases dichotomy _ (div_pos k h) with lo | hi
    · exact ((lo u).ne' (div_mul_cancel₀ _ h.ne')).elim
    · exact ((hi u).ne (div_mul_cancel₀ _ h.ne')).elim
  rcases dichotomy 1 zero_lt_one with lo | hi
  · exact .inr fun u => (pure u).resolve_left fun t => by
      rarith [lo u, t, (nonneg _ (now u).1).2.1]
  · exact .inl fun u => (pure u).resolve_right fun t => by
      rarith [hi u, t, (nonneg _ (now u).1).1]

/-! Ratios of volume probes as a continuous encoding -/

private def family (S : Set X) := {q : Coeff | ‖q‖ = 1 ∧ Positive S q}

variable {S : Set X} {φ : X → ℝ}

private lemma compact (ho : IsOpen S) : IsCompact (family S) := by
  have e : family S = Metric.sphere 0 1 ∩ {q | ∀ x ∈ S, 0 ≤ Q q x} := by
    ext q
    simp only [mem_inter_iff, Metric.mem_sphere, dist_zero_right]
    exact ⟨fun ⟨n,p⟩ => ⟨n,fun x hx => (p x hx).le⟩,
      fun ⟨n,p⟩ => ⟨n, fun x hx => Q_pos (norm_ne_zero_iff.mp (by rw [n]; exact one_ne_zero))
        ((ho.eventually_mem hx).mono fun y hy => p y hy)⟩⟩
  rw [e]
  apply (isCompact_sphere _ _).inter_right
  simp only [ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_iff_continuousAt.mpr fun q =>
      Q_tendsto q x tendsto_id tendsto_const_nhds)

private def encode (S : Set X) (φ v : X → ℝ) (ψ : {ψ // Probe S ψ}) :=
  mass ψ.val v / mass φ v

private lemma continuous (hφ : Bump S φ) :
    ContinuousOn (encode S φ ∘ density) (family S) := by
  refine continuousOn_pi.mpr fun ψ =>
    ((density_mass_cont ψ.property).div (density_mass_cont hφ.toProbe)
      (fun _ h => (hφ.positive h).ne')).mono (fun _ h => h.2)

private lemma inj (ho : IsOpen S) (hφ : Bump S φ) :
    InjOn (encode S φ ∘ density) (family S) := by
  rintro p ⟨np,hp⟩ q ⟨nq,hq⟩ e
  have m := hφ.positive hp
  have n := hφ.positive hq
  let R := mass φ (density p) / mass φ (density q)
  let r := √(√R)
  have ro : 0 < R := div_pos m n
  have hr : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ro)
  have k : r ^ 4 = R := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt ro.le]
  obtain ⟨x, hx⟩ := hφ.pos
  have eq : r • p = q := eq_of_mass (hp.smul hr) hq (by
    intro ψ hψ
    have e' : mass ψ (density p) / mass φ (density p) =
        mass ψ (density q) / mass φ (density q) := congrFun e ⟨ψ,hψ⟩
    rw [mass_smul,k]
    unfold R
    rw [div_div_eq_mul_div, mul_div_right_comm, e', div_mul_cancel₀ _ n.ne'])
    (ho.mem_nhds (hφ.toProbe.mem hx.ne'))
  rw [← eq, norm_smul, Real.norm_of_nonneg hr.le, np, mul_one] at nq
  rwa [nq, one_smul] at eq

private lemma scaled (q : Coeff) (r : ℝ) (hr : r ≠ 0) :
    encode S φ (density (r • q)) = encode S φ (density q) := by
  funext ψ
  rw [encode, encode, mass_smul, mass_smul, div_div_div_cancel_right₀ (pow_ne_zero _ hr)]

variable {v : ℕ → X → ℝ} {a : ℕ → ℝ} {l : Filter ℕ} {p : Coeff}

private lemma tendsto_encode (hφ : Bump S φ) (hp : Positive S p)
    (h : ∀ ψ, Probe S ψ → Tendsto (fun n => mass ψ (v n) / a n) l (𝓝 (mass ψ (density p)))) :
    Tendsto (fun n => encode S φ (v n)) l (𝓝 (encode S φ (density p))) := by
  have m := h φ hφ.toProbe
  have n := (hφ.positive hp).ne'
  refine tendsto_pi_nhds.mpr fun ψ => ((h _ ψ.property).div m n).congr' ?_
  filter_upwards [m.eventually_ne n] with i hi
  exact div_div_div_cancel_right₀ (div_ne_zero_iff.mp hi).2 _ _

/-! Dyadic step -/

private def step (p : Coeff) : Coeff := (2 * p.1, p.2.1, p.2.2 / 2)

private lemma eval (p : Coeff) (x : X) :
    Q (step p) x = 2 * Q p ((2 : ℝ)⁻¹ • x) := by
  simp only [Q, step, dotProduct_smul, smul_eq_mul, bil_smul_smul]
  rarith

variable (half : MapsTo (fun x => (2 : ℝ)⁻¹ • x) S S)
    (dyad : ∀ n x, v (n+1) x = v n ((2 : ℝ)⁻¹ • x) / 2^4)

include half in
private lemma step_pos (hp : Positive S p) : Positive S (step p) := fun x hx => by
  rw [eval]
  exact mul_pos two_pos (hp _ (half hx))

open MeasureTheory

private lemma mass_half {f g : X → ℝ}
    (h : ∀ x, f x = g ((2 : ℝ)⁻¹ • x) / 2^4) :
    mass φ f = mass (fun x => φ ((2 : ℝ) • x)) g := by
  have i := volume.integral_comp_smul_of_nonneg (φ * f) 2 (hR := two_pos.le)
  have d : Module.finrank ℝ X = 4 := by simp [X, V]
  rw [d, smul_eq_mul, ← div_eq_inv_mul] at i
  apply (div_left_inj' (pow_ne_zero 4 (two_ne_zero' ℝ))).mp
  rw [mass, ← i, mass, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.mul_apply, h, inv_smul_smul₀ (two_ne_zero' ℝ), mul_div_assoc]

include half dyad in
private lemma next_limit (h : Vague S l v p a) (φ) (hp : Probe S φ) :
    Tendsto (fun n => mass φ (v (n+1)) / a n) l (𝓝 (mass φ (density (step p)))) := by
  let e : X ≃ₜ X := Homeomorph.smulOfNeZero 2 (two_ne_zero' ℝ)
  have pr : Probe S (φ ∘ e) :=
    ⟨hp.cont.comp e.continuous, hp.compact.comp_homeomorph e, fun x hx => by
      have h2 : (2 : ℝ) • x ∈ S := hp.sub (tsupport_comp_subset_preimage φ e.continuous hx)
      simpa [inv_smul_smul₀ (two_ne_zero' ℝ)] using half h2⟩
  have eq (x : X) : density (step p) x = density p ((2 : ℝ)⁻¹ • x) / 2^4 := by
    rw [density,density,eval,mul_pow,_root_.mul_inv_rev,div_eq_mul_inv]
  rw [mass_half eq]
  simp_rw [mass_half (dyad _)]
  exact h.limit _ pr

private lemma normalize (ne : S.Nonempty) (hp : Positive S p) :
    ∃ r : ℝ, 0 < r ∧ r • p ∈ family S := by
  obtain ⟨x,hx⟩ := ne
  have h := (hp _ hx).ne'
  have pn : 0 < ‖p‖ := norm_pos_iff.mpr fun e => h (by rw [e,Q_zero])
  exact ⟨_, inv_pos.mpr pn, by rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr pn).le,
    inv_mul_cancel₀ pn.ne'], hp.smul (inv_pos.mpr pn)⟩

variable {q : Ends → Coeff} {w : Ends → ℕ → ℝ}

include half dyad in
private lemma select_blocks (ho : IsOpen S) (ne : S.Nonempty)
    (h : ∀ u, Vague S (along u) v (q u) (w u)) :
    ((∀ u, (q u).1 = 0) ∨ (∀ u, Constant (q u))) ∧
    ((∀ u, (q u).1 = 0 ∧ (q u).2.1 = 0) ∨ (∀ u, (q u).2.2 = 0)) := by
  obtain ⟨φ,hφ⟩ := bump (ho.mem_nhds ne.some_mem)
  choose r hr kr using fun u => normalize ne (h u).positive
  let p u := r u • q u
  choose s hs ks using fun u => normalize ne (step_pos half (kr u).2)
  let z (n : ℕ) := encode S φ (v n)
  let e := encode S φ ∘ density
  have now (u) : p u ∈ family S ∧ Tendsto z (along u) (𝓝 (e (p u))) := by
    refine ⟨kr u, ?_⟩
    rw [show e (p u) = _ from scaled (q u) _ (hr u).ne']
    exact tendsto_encode hφ (h u).positive (h u).limit
  have succ (u) : s u • step (p u) ∈ family S ∧
      Tendsto (fun n => z (n+1)) (along u) (𝓝 (e (s u • step (p u)))) := by
    refine ⟨ks u, ?_⟩
    have eq : step (p u) = r u • step (q u) := by
      simp [p,step, ← mul_div_assoc, mul_left_comm]
    unfold e
    rw [eq, Function.comp_apply, scaled _ _ (hs u).ne', scaled _ _ (hr u).ne']
    exact tendsto_encode hφ (step_pos half (h u).positive) (next_limit half dyad (h u))
  have pos : ∀ y ∈ family S, 0 < ‖y.1‖ + ‖y.2.1‖ + ‖y.2.2‖ := by
    intro y hy
    refine lt_of_le_of_ne (by positivity) fun e0 => ?_
    have : y = 0 := by
      refine Prod.ext (norm_eq_zero.mp ?_) (Prod.ext (norm_eq_zero.mp ?_) (norm_eq_zero.mp ?_))
      all_goals rarith [e0, norm_nonneg y.1, norm_nonneg y.2.1, norm_nonneg y.2.2]
    simpa [this] using hy.1
  have fst : Continuous (fun y : Coeff => ‖y.1‖) := continuous_fst.norm
  have mid : Continuous (fun y : Coeff => ‖y.2.1‖) := continuous_snd.fst.norm
  have last : Continuous (fun y : Coeff => ‖y.2.2‖) := continuous_snd.snd.norm
  constructor
  · rcases trap (compact ho) (continuous hφ) (inj ho hφ) now succ fst (mid.add last)
      (fun y hy => ⟨norm_nonneg _, add_nonneg (norm_nonneg _) (norm_nonneg _),
        by simpa [add_assoc] using pos y hy⟩) (by
        intro u t _ h
        simp only [Pi.add_apply] at h ⊢
        simp only [step, Prod.smul_fst, Prod.smul_snd, norm_smul, norm_mul, norm_div,
          Real.norm_of_nonneg (hs u).le, Real.norm_of_nonneg two_pos.le]
        rarith [(hs u) * h, (hs u) * norm_nonneg (p u).2.2]) with lo | hi
    · exact .inl fun u => (mul_eq_zero.mp (norm_eq_zero.mp (lo u))).resolve_left (hr u).ne'
    · right
      intro u
      obtain ⟨m,k⟩ := (add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _)).mp (hi u)
      have z : (p u).2 = 0 := Prod.ext (norm_eq_zero.mp m) (norm_eq_zero.mp k)
      exact (smul_eq_zero.mp z).resolve_left (hr u).ne'
  · rcases trap (compact ho) (continuous hφ) (inj ho hφ) now succ (fst.add mid) last
      (fun y hy => ⟨add_nonneg (norm_nonneg _) (norm_nonneg _), norm_nonneg _, pos y hy⟩) (by
        intro u t ht h
        simp only [Pi.add_apply] at h ⊢
        simp only [step, Prod.smul_fst, Prod.smul_snd, norm_smul, norm_mul, norm_div,
          Real.norm_of_nonneg (hs u).le, Real.norm_of_nonneg two_pos.le]
        rarith [(hs u) * h, (hs u) * ht * norm_nonneg (p u).1]) with lo | hi
    · left
      intro u
      obtain ⟨m,k⟩ := (add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _)).mp (lo u)
      exact ⟨(mul_eq_zero.mp (norm_eq_zero.mp m)).resolve_left (hr u).ne',
        (smul_eq_zero.mp (norm_eq_zero.mp k)).resolve_left (hr u).ne'⟩
    · exact .inr fun u => (mul_eq_zero.mp (norm_eq_zero.mp (hi u))).resolve_left (hr u).ne'

include half dyad in
theorem select (ho : IsOpen S) (ne : S.Nonempty)
    (h : ∀ u, Vague S (along u) v (q u) (w u))
    (small : ∀ u, Tendsto (w u) (along u) (𝓝 0)) :
    (∀ u, Constant (q u)) ∨ (∀ u, LinearQ (q u)) := by
  obtain ⟨first,last⟩ := select_blocks half dyad ho ne h
  rcases first with low | k
  case inr => exact .inl k
  rcases last with high | k
  case inr => exact .inr fun u => ⟨low u, k u⟩
  exfalso
  obtain ⟨φ,hφ⟩ := bump (ho.mem_nhds ne.some_mem)
  let m n := mass φ (v n)
  have growth (u : Ends) : Tendsto m (along u) (𝓝 0) ∧
      (∀ᶠ n in along u, 0 < |m n| ∧ |m n| < |m (n+1)|) := by
    have e : step (q u) = (2 : ℝ)⁻¹ • q u := Prod.ext
      (by simp [step, low]) (Prod.ext (by simp [step, (high u).2])
        (by simp [step, div_eq_inv_mul]))
    have A := (h u).limit _ hφ.toProbe
    have B := next_limit half dyad (h u) φ hφ.toProbe
    have pos := hφ.positive (h u).positive
    have p := A.eventually (lt_mem_nhds pos)
    rw [e, mass_smul] at B
    constructor
    · have r := A.mul (small u)
      rw [mul_zero] at r
      exact r.congr' (p.mono fun _ hp =>
        div_mul_cancel₀ _ (div_ne_zero_iff.mp (ne_of_gt hp)).2)
    · filter_upwards [p, A.eventually_lt B (by rarith [pos])] with n pn en
      obtain ⟨mn,wn⟩ := div_ne_zero_iff.mp (ne_of_gt pn)
      refine ⟨abs_pos.mpr mn, (div_lt_div_iff_of_pos_right (abs_pos.mpr wn)).mp ?_⟩
      change 0 < m n / w u n at pn
      change m n / w u n < m (n+1) / w u n at en
      rw [← abs_div, ← abs_div, abs_of_pos pn, abs_of_pos (pn.trans en)]
      exact en
  obtain ⟨n,k⟩ := eventually_atTop.mp (ev_ultra fun u hu => (growth ⟨u,hu⟩).2)
  let u : Ends := ⟨_, Ultrafilter.of_le (atTop (α := ℕ))⟩
  have big : ∀ᶠ i in atTop, |m n| ≤ |m i| := by
    refine eventually_atTop.mpr ⟨n, fun i hi => ?_⟩
    induction i, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact ih.trans (k i hi).2.le
  have b := ge_of_tendsto (growth u).1.abs (big.filter_mono u.property)
  rw [abs_zero] at b
  exact (k n le_rfl).1.not_ge b

end Degree

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex
