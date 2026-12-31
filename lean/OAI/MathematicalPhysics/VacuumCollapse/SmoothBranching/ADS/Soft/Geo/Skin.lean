module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastSoftGeoPencil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyAreaPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsQuot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormComp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral

/-!
# Estimates on the lift

Division over a "check set" contained in the time slice; continuity and
uniform near-empty bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Skin

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Set
open Filter hiding map₂
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action

open Geo.Extensions SmoothBranching.Extensions
variable {s : Skin} {x y : V 4}

/-! ## Division on check sets -/

lemma checks_self (s : Skin) (x) : x ∈ s.checks x := .inl rfl

lemma checks_subset (hy : y ∈ s.checks x) : s.checks y ⊆ s.checks x := by
  rcases hy with rfl|hy
  · exact subset_rfl
  rintro u (rfl|hu)
  · exact .inr hy
  exact .inr ⟨hy.1, hu.2.1, hu.2.2.1.trans hy.2.2.1,
    uIcc_subset_uIcc hy.2.2.2 right_mem_uIcc hu.2.2.2⟩

lemma checks_stripe (hx : x ∈ s.stripe) (hy : y ∈ s.checks x) : y ∈ s.stripe := by
  rcases hy with rfl|hy
  · exact hx
  exact ⟨hy.2.1, (le_min hx.2 (by norm_num)).trans hy.2.2.2.1⟩

lemma checks_shift (t : ℝ) (hy : y ∈ s.checks x) :
    y + tx t 0 ∈ s.checks (x + tx t 0) := by
  rcases hy with rfl|hy
  · exact s.checks_self _
  right
  simpa only [s.z_shift, s.mem_shift, Pi.add_apply, add_left_inj]

lemma foot_stripe (hx : x ∈ s.stripe) : foot x ∈ s.stripe :=
  ⟨s.mem_foot.mpr hx.1, by rw [s.z_foot]; exact hx.2⟩

variable (s)

/-- Move to prescribed z by latitude. -/
def adjust (q : V 4 × ℝ) : V 4 :=
  let p := s.showP q.1
  s.back (p.1, S3.latitude (S3.foot p.2) q.2)

lemma adjust_self (hx : x ∈ s.dom) : s.adjust (x, s.z x) = x := by
  rw [adjust, ← s.z_showP]
  simp [ESU.z, S3.latitude_foot, s.back_showP hx]

lemma adjust_eq {c : ℝ} (hc : c ∈ Ioo (-1) 1) (x) :
    s.adjust (x, c) ∈ s.dom ∧ s.adjust (x, c) 0 = x 0 ∧ s.z (s.adjust (x, c)) = c := by
  let p : ESU := ((s.showP x).1, S3.latitude (S3.foot (s.showP x).2) c)
  have e : ESU.z p = c := S3.z_latitude _ (Ioo_subset_Icc_self hc)
  have h := s.chartAt (s.back_mem (p := p) (e.symm ▸ hc.1.ne'))
  rw [s.showP_back (by rw [e]; exact hc.1.ne')] at h
  exact ⟨h.mem, h.time.trans (s.fst_showP x), h.z.trans e⟩

lemma cd_foot {u : S3} (h : S3.z u ∈ Ioo (-1) 1) :
    CdAt S3 S2 ∞ S3.foot u := by
  have hn : S3.xyz u ≠ 0 := by
    intro hu
    have e := S3.sq_xyz_add_sq_z u
    rw [hu, rad_zero] at e
    nlinarith [mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)]
  exact (sph.cdAt_toSph hn).comp _ (S3.cm_xyz _).cdAt

lemma cd_adjust {c : ℝ} (hc : c ∈ Ioo (-1) 1) (hx : s.z x ∈ Ioo (-1) 1) :
    ContDiffAt ℝ ∞ s.adjust (x, c) := by
  have h := (s.cd_showP (k := ∞) x).comp_fst (M := flat 4) (N := line) (x, c)
  have d : CmAt (flat 4 ×ᵐ line) ∞ Prod.snd (x, c) :=
    (cmAt_iff_contDiffAt (flat 4 ×ᵐ line)).mpr contDiffAt_snd
  rw [← s.z_showP] at hx
  have p := h.fst.prodMk (S3.cdAt_latitude ((cd_foot hx).comp (M := flat 4 ×ᵐ line) (x, c) h.snd) d hc)
  refine (cdAt_iff_contDiffAt (flat 4 ×ᵐ line) (flat 4)).mp
    ((s.cdAt_back ?_).comp _ p)
  exact ((S3.z_latitude _ (Ioo_subset_Icc_self hc)).trans_ne hc.1.ne')

lemma adjust_regular (hx : x ∈ s.dom) (hz : s.z x ∈ Ioo (-1) 1) :
    fderiv ℝ s.z x ≠ 0 := by
  let f (t : ℝ) := s.adjust (x, t)
  have df : ContDiffAt ℝ ∞ f (s.z x) :=
    (contDiffAt_const.prodMk contDiffAt_id).then_geo (s.cd_adjust hz hz)
  intro hn
  have h := ((s.contDiff_z (k := ∞)).differentiable (by decide) x).hasFDerivAt.comp_hasDerivAt_of_eq
    _ (df.differentiableAt (by decide)).hasDerivAt (s.adjust_self hx).symm
  rw [hn, zero_apply] at h
  exact zero_ne_one (h.unique ((hasDerivAt_id _).congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem hz).mono fun t ht => (s.adjust_eq ht x).2.2)))

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma quot_off {f : V 4 → E} (hz : s.z x ≠ 0) :
    Division.quot s.z (fun y => s.z y • f y) x = f x :=
  smul_right_injective _ hz (Division.smul_quot (by intro; contradiction))

lemma quot_eq {f : V 4 → E} (hx : x ∈ s.dom) (hf : ContDiffAt ℝ 1 f x) :
    Division.quot s.z (fun y => s.z y • f y) x = f x := by
  by_cases hz : s.z x = 0
  case neg => exact s.quot_off hz
  have hc := s.contDiff_z (k := 1) |>.contDiffAt (x := x)
  have h := Division.continuousAt_quot hc (hc.smul hf)
    (s.deriv_z_ne hx hz) (Eventually.of_forall fun _ he => by simp [he])
  exact tendsto_nhds_unique_of_frequently_eq h hf.continuousAt
    ((s.frequently_off hx).mono fun _ => s.quot_off)

end

lemma finite_order {n : ℕ} : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma compact_bound {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (n : ℕ) {K : Set A} (hK : IsCompact K) {f : A → B}
    (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, jnorm n f x ≤ C := by
  exact jnorm_bound hK fun x hx => (hf x hx).of_le finite_order

lemma belt_open {t : ℝ} (h : |t| ≤ 1/10) : t ∈ Ioo (-1) 1 :=
  abs_lt.mp (h.trans_lt (by norm_num))

section
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma unweight_foot (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x} {f : V 4 → E} {B : ℝ}, x ∈ foot '' s.stripe →
      (∀ y ∈ s.checks x, ContDiffAt ℝ ∞ f y) →
      (∀ y ∈ s.checks x, jnorm (n+1) (s.z • f) y ≤ B) →
      jnorm n f x ≤ C * B := by
  have K := s.isCompact_stripe
  have hz := (s.contDiff_z (k := ∞))
  obtain ⟨Z, hZ, hzK⟩ := compact_bound n K (f := s.z) (fun _ _ => hz.contDiffAt)
  have ho {x} (h : 1/10 ≤ |s.z x|) : s.z x ≠ 0 :=
    abs_pos.mp ((by norm_num : (0:ℝ) < 1/10).trans_le h)
  obtain ⟨A, hA, haway⟩ := compact_bound n
    (K.inter_right (isClosed_le continuous_const hz.continuous.abs))
    (f := fun x => (s.z x)⁻¹) (fun _ h => hz.contDiffAt.inv (ho h.2))
  obtain ⟨Q, hQ, hq⟩ := compact_bound (n+1)
    ((K.inter_right (isClosed_le hz.continuous.abs continuous_const)).prod isCompact_Icc)
    (f := s.adjust)
    (fun _ h => s.cd_adjust (belt_open (abs_le.mpr h.2)) (belt_open h.1.2))
  let C := (n.factorial:ℝ) * ((n+1).factorial * max 1 Q ^ (n+1)) * max 1 Z ^ n
  refine ⟨max (2^n * A) C, lt_max_of_lt_left (by positivity), ?_⟩
  intro x f B hx hf hg
  have hB := (jnorm_nonneg _ _ _).trans (hg x (s.checks_self _))
  have hd := hf x (s.checks_self _)
  have c : (n : ℕ∞ω) ≤ ∞ := finite_order
  rcases lt_or_ge |s.z x| (1/10) with h|h
  case inr =>
    have e : f =ᶠ[𝓝 x] (fun y => (s.z y)⁻¹) • (s.z • f) :=
      (hz.continuous.continuousAt.eventually_ne (ho h)).mono fun _ hy => (inv_smul_smul₀ hy _).symm
    rw [jnorm_congr e]
    apply (jnorm_smul ((hz.contDiffAt.of_le c).inv (ho h))
      (g := s.z • f) ((hz.contDiffAt.smul hd).of_le c)).trans
    apply mul_le_mul _ ((jnorm_mono (Nat.le_succ _)).trans (hg x (s.checks_self _)))
      (jnorm_nonneg _ _ _) (by positivity)
    exact le_max_of_le_left (mul_le_mul_of_nonneg_left (haway _ ⟨hx, h⟩) (by positivity))
  have hm : x ∈ s.dom := by obtain ⟨y, hy, rfl⟩ := hx; exact (foot_stripe hy).1
  have hr := belt_open h.le
  have ht {t} (ht : t ∈ Icc (0:ℝ) 1) : |t * s.z x| ≤ 1/10 := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans h.le
  have hu {t} (ht' : t ∈ Icc (0:ℝ) 1) : s.adjust (x, t*s.z x) ∈ s.checks x := by
    have he := s.adjust_eq (belt_open (ht ht')) x
    refine .inr ⟨h, he.1, he.2.1, ?_⟩
    rw [he.2.2]
    rcases le_total 0 (s.z x) with e|e
    · rw [uIcc_of_ge e]
      exact ⟨mul_nonneg ht'.1 e, mul_le_of_le_one_left e ht'.2⟩
    · rw [uIcc_of_le e]
      exact ⟨by nlinarith [ht'.2], mul_nonpos_of_nonneg_of_nonpos ht'.1 e⟩
  have c' : ((n+1:ℕ) : ℕ∞ω) ≤ ∞ := finite_order
  have he : f =ᶠ[𝓝 x] Division.quot s.z (s.z • f) := by
    filter_upwards [s.nhds_dom hm, (hd.of_le (show 1 ≤ _ by decide)).eventually (by decide)]
      with y hy hd'
    exact (s.quot_eq hy hd').symm
  rw [jnorm_congr he]
  apply (Division.jnorm_quot_of_section (hz.contDiffAt.of_le c')
    (s.adjust_regular hm hr)
    ((s.nhds_dom hm).mono fun _ => s.adjust_self)
    (Eventually.of_forall fun y => (s.adjust_eq (by norm_num : (0:ℝ) ∈ Ioo _ _) y).2.2)
    (Eventually.of_forall fun _ hy => by simp [Pi.smul_apply', hy])
    (fun _ h' => ⟨(s.cd_adjust (belt_open (ht h')) hr).of_le c',
      hq _ ⟨⟨hx, h.le⟩, abs_le.mp (ht h')⟩⟩)
    (fun _ h' => ⟨(hz.contDiffAt.smul (hf _ (hu h'))).of_le c', hg _ (hu h')⟩)).2.trans
  calc
    _ ≤ (n.factorial:ℝ) * ((n+1).factorial * B * max 1 Q ^ (n+1)) * max 1 Z ^ n := by
      gcongr; exact hzK _ hx
    _ = C * B := by dsimp [C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) hB

lemma unweight_once (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x} {f : V 4 → E} {B : ℝ}, x ∈ s.stripe →
      (∀ y ∈ s.checks x, ContDiffAt ℝ ∞ f y) →
      (∀ y ∈ s.checks x, jnorm (n+1) (s.z • f) y ≤ B) →
      jnorm n f x ≤ C * B := by
  obtain ⟨C, hC, h⟩ := s.unweight_foot E n
  refine ⟨C, hC, ?_⟩
  intro x f B hx hf hg
  have e : foot x + tx (x 0) 0 = x := by
    rw [foot_eq, add_assoc, ← tx_add, neg_add_cancel, zero_add]
    simp
  have he {y} (hy : y ∈ s.checks (foot x)) : y + tx (x 0) 0 ∈ s.checks x := by
    simpa only [e] using checks_shift (x 0) hy
  rw [← e, ← jnorm_comp_add_right]
  refine h (mem_image_of_mem _ hx) (fun y hy =>
    (contDiffAt_id.add contDiffAt_const).then_geo (hf _ (he hy))) (fun y hy => ?_)
  have d : s.z • (fun z => f (z + tx (x 0) 0)) = fun z => (s.z • f) (z + tx (x 0) 0) := by
    funext z; simp only [Pi.smul_apply', s.z_shift]
  rw [d, jnorm_comp_add_right]
  exact hg _ (he hy)

lemma unweight_many (k n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : V 4 → E} {x B}, x ∈ s.stripe →
      (∀ y ∈ s.checks x, ContDiffAt ℝ ∞ f y) →
      (∀ y ∈ s.checks x, jnorm (k+n) (fun q => s.z q ^ n • f q) y ≤ B) →
      jnorm k f x ≤ C * B := by
  induction n with
  | zero =>
    exact ⟨1, zero_lt_one, fun _ _ h => by simpa using h _ (s.checks_self _)⟩
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih
    obtain ⟨D, hD, g⟩ := s.unweight_once E (k+n)
    refine ⟨C*D, mul_pos hC hD, ?_⟩
    intro f x B hx hf hb
    rw [mul_assoc]
    simp only [pow_succ', mul_smul] at hb
    exact h hx hf (fun _ hy => g (checks_stripe hx hy)
      (fun _ hz => (s.contDiff_z.contDiffAt.pow n).smul (hf _ (checks_subset hy hz)))
      (fun _ hz => hb _ (checks_subset hy hz)))

end

/-! ## Continuity -/

local notation "Mat4" => Mat 4 4

section
variable {ι : Type} {l : Filter ι}

lemma tends_div {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : ι → V 4 → E} {f₀ : V 4 → E}
    (hx : x ∈ s.dom)
    (hf : ∀ᶠ q in l ×ˢ 𝓝 x, ContDiffAt ℝ 1 (f q.1) q.2)
    (h₀ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 f₀ y)
    {n : ℕ} (hg : TendsCAt ∞ l (fun i y => s.z y ^ n • f i y)
      (fun y => s.z y ^ n • f₀ y) x) :
    TendsCAt ∞ l f f₀ x := by
  induction n with
  | zero => simpa using hg
  | succ n ih =>
    apply ih
    simp only [pow_succ', mul_smul] at hg
    have hz : TendsCAt ∞ l (fun _ => s.z) s.z x := s.contDiff_z.contDiffAt.tendsCAt
    apply (TendsCAt.quot (n := ∞) hz hg le_rfl (s.deriv_z_ne hx)
      (Eventually.of_forall fun _ e => by simp [e]) (Eventually.of_forall fun _ e => by simp [e])).congr
    · filter_upwards [hf, tendsto_snd.eventually (s.nhds_dom hx)] with q hf' hq
      exact s.quot_eq hq ((s.contDiff_z.contDiffAt.pow n).smul hf')
    · filter_upwards [h₀, s.nhds_dom hx] with y hf' hq
      exact s.quot_eq hq ((s.contDiff_z.contDiffAt.pow n).smul hf')

variable {s}

lemma tends_jet {g₀ : V 4 → Mat4} {g : ι → V 4 → Mat4}
    (ht : TendsCAt ∞ l g g₀ x) :
    TendsCAt ∞ l (fun i => jet (g i)) (jet g₀) x := by
  have d := ht.fderiv_right (show ∞+1 ≤ ∞ from le_rfl)
  exact ht.prodMk (d.prodMk (d.fderiv_right le_rfl))

lemma seat_neg {g : V 4 → Mat4} (hx : x ∈ s.dom) (hz : s.z x < 0)
    (hg : ContDiffAt ℝ 10 g x) (hn : s.Near x (g x)) : s.Seat g 0 x := by
  have e := ((s.contDiff_z (k := ∞)).continuous.continuousAt (x := x)).eventually (gt_mem_nhds hz)
  exact ⟨hx, hg, contDiffAt_const, hn,
    e.mono (fun _ h h' => False.elim (h.not_ge h')),
    e.mono (fun _ h h' => False.elim (h.not_ge h'.le))⟩

variable [Theory]

lemma Seat.cdIn {g r} (h : s.Seat g r x) : ContDiffAt ℝ 1 (s.repIn g) x :=
  cmAt_flat_iff.mp ((h.output.cd.of_le (by decide)).comp (M := flat 4)
    (p := s.showP) _ (s.cd_showP x))

lemma tends_value (P : Forms s) {g₀ r₀} {g : ι → V 4 → Mat4}
    (h₀ : s.Fits g₀ r₀ x) (ht : TendsCAt ∞ l g g₀ x)
    (h : ∀ᶠ q in l ×ˢ 𝓝 x, 0 ≤ s.z q.2 → ∃ r, s.Seat (g q.1) r q.2) :
    TendsCAt ∞ l (fun i => s.repIn (g i)) (s.repIn g₀) x := by
  have e : ∀ᶠ q in l ×ˢ 𝓝 x, ∃ r, s.Seat (g q.1) r q.2 := by
    filter_upwards [h, ht.eventually_contDiffAt (k := 10) (by decide) (by decide),
      tendsto_snd.eventually (s.nhds_dom h₀.mem),
      (tendsto_snd.prodMk_nhds ht.tendsto).eventually (s.near_eventually h₀.mem h₀.near)]
      with q hq hc hm hn
    rcases le_or_gt 0 (s.z q.2) with hz|hz
    · exact hq hz
    · exact ⟨_, seat_neg hm hz hc hn⟩
  apply s.tends_div h₀.mem (e.mono fun _ he => he.choose_spec.cdIn)
    (h₀.seat.eventually.mono fun _ hs => hs.cdIn) (n := 3)
  have c := P.cd_phase (j := jet g₀ x) (s.mem_foot.mpr h₀.mem) h₀.seat.near_foot'
  have j := contDiff_foot.contDiffAt.tendsCAt.prodMk (tends_jet ht)
  exact (j.andThen c.tendsCAt).congr (e.mono fun _ he => (P.phase_eq he.choose_spec).symm)
    (h₀.seat.eventually.mono fun _ hs => (P.phase_eq hs).symm)

end

/-! ## Estimate for postcomposition (with linear term) -/

section
variable (E : Type) {A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

structure InTube (n : ℕ) (M r : ℝ) (u : A) (x : E) (a : E → A) : Prop where
  smooth : ContDiffAt ℝ n a x
  bound : jnorm n a x ≤ M
  dist : dist (a x) u ≤ r

open Metric

lemma jnorm_secant [FiniteDimensional ℝ A] [CompleteSpace B] (n : ℕ) (M : ℝ)
    {F : A → B} {K : Set A} (hK : IsCompact K) (hF : ∀ x ∈ K, ContDiffAt ℝ ∞ F x) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∀ {u} (_ : u ∈ K) {x : E} {a b c t : E → A},
      InTube E n M r u x a → InTube E n M r u x b → InTube E n M r u x c →
      ContDiffAt ℝ n t x →
      jnorm n (fun y => F (a y) - F (b y) - fderiv ℝ F (c y) (t y)) x ≤
        C * (jnorm n (a-b-t) x + jnorm n t x * (jnorm n (a-c) x + jnorm n (b-c) x)) := by
  let D := Function.uncurry (segDeriv F)
  -- The divided difference is smooth on a neighborhood of the compact diagonal.
  let S := interior {p : A × A | ContDiffAt ℝ (n+1) D p ∧
    D p (p.2 - p.1) = F p.2 - F p.1}
  let L := (fun u => (u, u)) '' K
  have hL : IsCompact L := hK.image (continuous_id.prodMk continuous_id)
  obtain ⟨r, hr, hS⟩ := hL.exists_cthickening_subset_open
    (t := S) isOpen_interior (by
      rintro _ ⟨u, hu, rfl⟩
      have hc : ContDiffAt ℝ ∞ D (u, u) :=
        (TendsCAt.segDeriv (l := pure ()) (x := (u, u)) (m := ∞)
          contDiffAt_fst.tendsCAt contDiffAt_snd.tendsCAt
          (fun z hz => by simpa [show z = u by simpa using hz] using (hF u hu).tendsCAt)
          le_rfl (by decide)).contDiffAt
      obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp
        (((hF u hu).of_le (show 1 ≤ _ by decide)).eventually (by decide))
      apply mem_interior_iff_mem_nhds.mpr
      have hb : (n : ℕ∞ω) + 1 ≤ ∞ := by exact_mod_cast (finite_order (n := n+1))
      filter_upwards [(hc.of_le hb).eventually (by simp),
        continuousAt_fst (ball_mem_nhds u hr), continuousAt_snd (ball_mem_nhds u hr)]
        with p hp h₁ h₂
      exact ⟨hp, segDeriv_apply_sub fun z hz => h ((convex_ball u r).segment_subset h₁ h₂ hz)⟩)

  have cd₁ (p) (hp : p ∈ cthickening r L) := (interior_subset (hS hp)).1
  have cd (p) (hp : p ∈ cthickening r L) : ContDiffAt ℝ n D p :=
    (cd₁ p hp).of_le le_self_add
  obtain ⟨C, hC, bnd⟩ := jnorm_comp_compact (E := E) hL.cthickening cd M
  obtain ⟨C', hC', lip⟩ := jnorm_comp_sub (E := E) hL.cthickening cd₁ M
  refine ⟨r, 2^n * max C C', hr, by positivity, ?_⟩
  intro u hu x a b c t ha hb hc ht
  let P y := (b y, a y)
  let Q y := (c y, c y)
  have cp : ContDiffAt ℝ n P x := hb.smooth.prodMk ha.smooth
  have cq : ContDiffAt ℝ n Q x := hc.smooth.prodMk hc.smooth
  have mp : P x ∈ cthickening r L := mem_cthickening_of_dist_le _ (u, u) _ _ ⟨_, hu, rfl⟩
    (max_le hb.dist ha.dist)
  have mq : Q x ∈ cthickening r L := mem_cthickening_of_dist_le _ (u, u) _ _ ⟨_, hu, rfl⟩
    (max_le hc.dist hc.dist)
  have bp : jnorm n P x ≤ M := (jnorm_prodMk hb.smooth ha.smooth).le.trans (max_le hb.bound ha.bound)
  have bq : jnorm n Q x ≤ M := (jnorm_prodMk hc.smooth hc.smooth).le.trans (max_le hc.bound hc.bound)
  have e : (fun y => F (a y) - F (b y) - fderiv ℝ F (c y) (t y)) =ᶠ[𝓝 x]
      (fun y => (D ∘ P) y ((a-b-t) y)) + (fun y => (D ∘ P - D ∘ Q) y (t y)) := by
    filter_upwards [cp.continuousAt.eventually (isOpen_interior.eventually_mem (hS mp))] with y hy
    have ey : D (P y) (a y - b y) = F (a y) - F (b y) := (interior_subset hy).2
    have eq : D (Q y) = fderiv ℝ F (c y) := segDeriv_self ..
    rw [← ey, ← eq]
    simp only [Function.comp_apply, Pi.sub_apply, Pi.add_apply, sub_apply, map_sub]
    abel
  have dp := cp.then_geo (cd _ mp)
  have dr : ContDiffAt ℝ n (D ∘ P - D ∘ Q) x := dp.sub (cq.then_geo (cd _ mq))
  have dt : ContDiffAt ℝ n (a-b-t) x := (ha.smooth.sub hb.smooth).sub ht
  have da : jnorm n (D ∘ P) x ≤ max C C' := le_max_of_le_left (bnd cp mp bp)
  have db : jnorm n (D ∘ P - D ∘ Q) x ≤ max C C' * (jnorm n (a-c) x + jnorm n (b-c) x) := by
    apply (lip cp cq mp mq bp bq).trans
    apply mul_le_mul (le_max_right ..) _ (jnorm_nonneg ..) (by positivity)
    exact (jnorm_prodMk (hb.smooth.sub hc.smooth) (ha.smooth.sub hc.smooth)).le.trans
      (max_le (le_add_of_nonneg_left (jnorm_nonneg ..))
        (le_add_of_nonneg_right (jnorm_nonneg ..)))
  rw [jnorm_congr e]
  apply (jnorm_add (dp.clm_apply dt) (dr.clm_apply ht)).trans
  calc
    _ ≤ 2^n * max C C' * jnorm n (a-b-t) x +
        2^n * (max C C' * (jnorm n (a-c) x + jnorm n (b-c) x)) * jnorm n t x :=
      add_le_add
        ((jnorm_clm_apply dp dt).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left da (by positivity)) (jnorm_nonneg ..)))
        ((jnorm_clm_apply dr ht).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left db (by positivity)) (jnorm_nonneg ..)))
    _ = _ := by ring

end

/-! ## Inputs to the postcomposition -/

section
variable {g g' v v' : V 4 → Mat4}

abbrev Input := V 4 × J2

def full (g : V 4 → Mat4) (x : V 4) : Input := (foot x, jet g x)
def inc (v : V 4 → Mat4) (x : V 4) : Input := (0, jet v x)

lemma cd_full (h : ContDiffAt ℝ ∞ g x) : ContDiffAt ℝ ∞ (full g) x :=
  contDiff_foot.contDiffAt.prodMk (cd_jet h)

lemma cd_inc (h : ContDiffAt ℝ ∞ v x) : ContDiffAt ℝ ∞ (inc v) x :=
  contDiffAt_const.prodMk (cd_jet h)

lemma inc_sub (h : ContDiffAt ℝ ∞ v x) (h' : ContDiffAt ℝ ∞ v' x) :
    inc (v - v') =ᶠ[𝓝 x] inc v - inc v' := by
  have e : (2:ℕ∞ω) ≤ ∞ := by decide
  filter_upwards [(h.of_le e).eventually (by decide), (h'.of_le e).eventually (by decide)]
    with y a b
  simp only [inc, jet_sub a b, Pi.sub_apply]
  exact Prod.ext (sub_self _).symm rfl

lemma full_sub (h : ContDiffAt ℝ ∞ g x) (h' : ContDiffAt ℝ ∞ g' x) :
    full g - full g' =ᶠ[𝓝 x] inc (g - g') := by
  symm
  exact (inc_sub h h').trans (Eventually.of_forall fun _ =>
    Prod.ext ((sub_self _).trans (sub_self _).symm) rfl)

lemma jnorm_jet (n : ℕ) (h : ContDiffAt ℝ ∞ v x) :
    jnorm n (jet v) x ≤ jnorm (n+2) v x := by
  have d := h.fderiv_right (show ∞+1 ≤ _ from le_rfl)
  have e := d.fderiv_right (show ∞+1 ≤ _ from le_rfl)
  unfold jet
  rw [jnorm_prodMk (h.of_le finite_order) ((d.prodMk e).of_le finite_order),
    jnorm_prodMk (d.of_le finite_order) (e.of_le finite_order)]
  exact max_le (jnorm_mono (by omega)) (max_le
    (jnorm_fderiv_le.trans (jnorm_mono (by omega))) (jnorm_fderiv_le.trans jnorm_fderiv_le))

lemma jnorm_inc (n : ℕ) (h : ContDiffAt ℝ ∞ v x) :
    jnorm n (inc v) x ≤ jnorm (n+2) v x := by
  unfold inc
  rw [jnorm_prodMk contDiffAt_const ((cd_jet h).of_le finite_order), jnorm_const, norm_zero]
  exact max_le (jnorm_nonneg ..) (jnorm_jet _ h)

lemma jnorm_full_sub (n : ℕ) (h : ContDiffAt ℝ ∞ g x) (h' : ContDiffAt ℝ ∞ g' x) :
    jnorm n (full g - full g') x ≤ jnorm (n+2) (g-g') x :=
  (jnorm_congr (full_sub h h')).le.trans (jnorm_inc n (h.sub h'))

lemma full_triple (n : ℕ) (h : ContDiffAt ℝ ∞ g x) (h' : ContDiffAt ℝ ∞ g' x)
    (hv : ContDiffAt ℝ ∞ v x) :
    jnorm n (full g - full g' - inc v) x ≤ jnorm (n+2) (g-g'-v) x := by
  have e : full g - full g' - inc v =ᶠ[𝓝 x] inc (g-g'-v) :=
    ((full_sub h h').sub (EventuallyEq.refl _ _)).trans (inc_sub (h.sub h') hv).symm
  exact (jnorm_congr e).le.trans (jnorm_inc n ((h.sub h').sub hv))

lemma jet_add_right (a x) : jet (fun y => g (y+a)) x = jet g (x+a) := by
  have e : fderiv ℝ (fun y => g (y+a)) = fun y => fderiv ℝ g (y+a) :=
    funext fun _ => fderiv_comp_add_right _
  rw [jet, jet, e, fderiv_comp_add_right]

lemma baseline_shift (x) (t) : full s.bg (x + tx t 0) = full s.bg x := by
  rw [full, full, ← jet_add_right, show (fun y => s.bg (y+tx t 0)) = s.bg from
    funext fun _ => s.bg_shift .., foot, foot, sp_shift]

lemma baseline_foot (x) : full s.bg (foot x) = full s.bg x := by
  rw [foot_eq, s.baseline_shift]

lemma baseline_bound (n : ℕ) :
    ∃ M : ℝ, ∀ x ∈ s.stripe, jnorm n (full s.bg) x ≤ M := by
  obtain ⟨M, _, h⟩ := compact_bound n s.isCompact_stripe
    (fun _ _ => cd_full s.contDiff_bg.contDiffAt)
  refine ⟨M, fun x hx => ?_⟩
  have a := h _ (mem_image_of_mem _ hx)
  rw [foot_eq, ← jnorm_comp_add_right,
    funext (fun _ => s.baseline_shift _ (-(x 0)))] at a
  exact a

lemma baseline_compact : IsCompact (full s.bg '' s.stripe) := by
  have c : Continuous (full s.bg) :=
    continuous_iff_continuousAt.mpr fun _ => (cd_full s.contDiff_bg.contDiffAt).continuousAt
  have h := s.isCompact_stripe.image c
  rw [image_image, funext (s.baseline_foot)] at h
  exact h

lemma baseline_tube {n : ℕ} {M r : ℝ} (hM : jnorm n (full s.bg) x ≤ M)
    (hg : ContDiffAt ℝ ∞ g x) (hb : jnorm (n+2) (g - s.bg) x ≤ min r 1) :
    InTube (V 4) n (M+1) r (full s.bg x) x (full g) := by
  have cg := s.contDiff_bg (k := ∞) |>.contDiffAt (x := x)
  have h₀ := (jnorm_full_sub n hg cg).trans hb
  refine ⟨(cd_full hg).of_le finite_order, ?_, ?_⟩
  · have h : ContDiffAt ℝ n (full g - full s.bg) x :=
      ((cd_full hg).sub (cd_full cg)).of_le finite_order
    have k := jnorm_add h ((cd_full cg).of_le finite_order)
    rw [sub_add_cancel] at k
    exact k.trans ((add_le_add (le_min_iff.mp h₀).2 hM).trans (add_comm _ _).le)
  · rw [dist_eq_norm]
    exact (norm_le_jnorm n (full g - full s.bg) x).trans (le_min_iff.mp h₀).1

end

/-! ## Bundle a linear term given by one or many pencils -/

namespace Forms

variable {s} (P : s.Forms)

structure Slant (g v : V 4 → Mat4) (L : V 4 → Phase) (x : V 4) : Prop where
  smooth : ContDiffAt ℝ ∞ v x
  output : ContDiffAt ℝ ∞ L x
  eqn : ∀ᶠ y in 𝓝 x, s.z y ^ 3 • L y = fderiv ℝ P.phase (full g y) (inc v y)

lemma inc_zero (x) : inc 0 x = 0 := by rw [inc, jet_zero]; rfl

lemma flat_slant (g) (x) : P.Slant g 0 0 x :=
  ⟨contDiffAt_const, contDiffAt_const, Eventually.of_forall fun _ => by
    rw [inc_zero, Pi.zero_apply, smul_zero, map_zero]⟩

variable {g v v' : V 4 → Mat4} {L L' : V 4 → Phase}

lemma slant [Theory] {r} (h : s.Pencil g v r x) : P.Slant g v (s.linIn g v) x :=
  ⟨h.var, cmAt_flat_iff.mp (h.cmAt_lin.comp (M := flat 4) (p := s.showP) _ (s.cd_showP x)),
    P.lin_eq h⟩

variable {P}

lemma Slant.sub (h : P.Slant g v L x) (h' : P.Slant g v' L' x) :
    P.Slant g (v-v') (L-L') x := by
  refine ⟨h.smooth.sub h'.smooth, h.output.sub h'.output, ?_⟩
  filter_upwards [h.eqn, h'.eqn, inc_sub h.smooth h'.smooth] with y a b c
  rw [c, Pi.sub_apply, Pi.sub_apply, smul_sub, a, b, map_sub]

lemma inc_smul (t : ℝ) (v : V 4 → Mat4) (x) : inc (t • v) x = t • inc v x := by
  rw [inc, inc, jet_smul]
  exact Prod.ext (smul_zero _).symm rfl

lemma Slant.scale (h : P.Slant g v L x) (t : ℝ) : P.Slant g (t • v) (t • L) x := by
  refine ⟨contDiffAt_const.smul h.smooth, contDiffAt_const.smul h.output, ?_⟩
  filter_upwards [h.eqn] with y a
  rw [Pi.smul_apply, smul_comm, a, inc_smul, map_smul]

lemma Slant.unique (h : P.Slant g v L x) (h' : P.Slant g v L' x) (hx : x ∈ s.dom) :
    L x = L' x :=
  tendsto_nhds_unique_of_frequently_eq h.output.continuousAt h'.output.continuousAt
    (((s.frequently_off hx).and_eventually (h.eqn.and h'.eqn)).mono fun _ hy =>
      smul_right_injective _ (pow_ne_zero _ hy.1) (hy.2.1.trans hy.2.2.symm))

end Forms

section
variable [Theory] {s}

lemma lin_linear (P : s.Forms) {E : Type} [AddCommGroup E] [Module ℝ E] {g}
    {v : E → V 4 → Mat4} (hp : ∀ a, ∃ r, s.Pencil g (v a) r x)
    (hv : IsLinearMap ℝ v) :
    IsLinearMap ℝ (fun a => s.lin g (v a) (s.showP x)) := by
  have h (a) := P.slant (hp a).choose_spec
  have hx := (hp 0).choose_spec.mem
  constructor
  · intro a b
    rw [← sub_eq_iff_eq_add]
    have e := (h (a+b)).sub (h b)
    rw [show v (a+b) - v b = v a by rw [hv.map_add, add_sub_cancel_right]] at e
    exact e.unique (h a) hx
  · intro t a
    have e := (h a).scale t
    rw [← hv.map_smul] at e
    exact (h _).unique e hx

/-! ## Costs -/

variable (P : s.Forms)

lemma Fits.cdIn {g r} (h : s.Fits g r x) : ContDiffAt ℝ ∞ (s.repIn g) x :=
  cmAt_flat_iff.mp (h.cmAt_rep.comp (M := flat 4) (p := s.showP) _ (s.cd_showP x))

omit [Theory] in
lemma weight_rep {g r} (h : s.Fits g r x) :
    ∀ᶠ y in 𝓝 x, s.z y ^ 3 • s.repIn g y = P.phase (full g y) :=
  h.seat.eventually.mono fun _ => P.phase_eq

omit [Theory] in
lemma weight_calc {g g' c r r' v L} (h : s.Fits g r x) (h' : s.Fits g' r' x)
    (hl : P.Slant c v L x) :
    (fun y => s.z y ^ 3 • (s.repIn g - s.repIn g' - L) y) =ᶠ[𝓝 x]
      fun y => P.phase (full g y) - P.phase (full g' y) -
        fderiv ℝ P.phase (full c y) (inc v y) := by
  filter_upwards [weight_rep P h, weight_rep P h', hl.eqn] with y a b d
  simp only [Pi.sub_apply, smul_sub, a, b, d]

def SecantCost (k : ℕ) (δ C : ℝ) : Prop :=
  ∀ {g g' c v L x B}, x ∈ s.stripe →
    s.Small k δ g x → s.Small k δ g' x → s.Small k δ c x →
    (∀ y ∈ s.checks x, P.Slant c v L y) →
    (∀ y ∈ s.checks x, jnorm (k+5) (g-g'-v) y + jnorm (k+5) v y *
      (jnorm (k+5) (g-c) y + jnorm (k+5) (g'-c) y) ≤ B) →
    jnorm k (s.repIn g - s.repIn g' - L) x ≤ C * B

omit [Theory] in
lemma cd_phase_base (p) (hp : p ∈ full s.bg '' s.stripe) :
    ContDiffAt ℝ ∞ P.phase p := by
  obtain ⟨x, hx, rfl⟩ := hp
  refine P.cd_phase (s.mem_foot.mpr hx.1) ?_
  rw [s.near_foot hx.1]
  exact s.near_background hx.1

lemma secant_est (k : ℕ) : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ SecantCost P k δ C := by
  let n := k+3
  obtain ⟨M, hM⟩ := s.baseline_bound n
  obtain ⟨r, C, hr, hC, h⟩ := jnorm_secant (V 4) n (M+1)
    s.baseline_compact (cd_phase_base P)
  obtain ⟨D, hD, hdiv⟩ := s.unweight_many Phase k 3
  refine ⟨min r 1, D*C, lt_min hr zero_lt_one, mul_pos hD hC, ?_⟩
  intro g g' c v L x B hx hg hg' hc hl hb
  rw [mul_assoc]
  refine hdiv hx (fun y hy =>
    (((hg y hy).1.choose_spec.cdIn).sub ((hg' y hy).1.choose_spec.cdIn)).sub (hl y hy).output)
    (fun y hy => ?_)
  obtain ⟨⟨_, a⟩, a'⟩ := hg y hy
  obtain ⟨⟨_, b⟩, b'⟩ := hg' y hy
  obtain ⟨⟨_, d⟩, d'⟩ := hc y hy
  have hz := checks_stripe hx hy
  have hm := hM y hz
  rw [jnorm_congr (weight_calc P a b (hl y hy))]
  have dt := (hl y hy).smooth
  refine (h (mem_image_of_mem _ hz) (s.baseline_tube hm a.smooth a')
    (s.baseline_tube hm b.smooth b') (s.baseline_tube hm d.smooth d')
    ((cd_inc dt).of_le finite_order)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply le_trans _ (hb y hy)
  apply add_le_add (full_triple n a.smooth b.smooth dt)
  exact mul_le_mul (jnorm_inc n dt)
    (add_le_add (jnorm_full_sub n a.smooth d.smooth) (jnorm_full_sub n b.smooth d.smooth))
    (add_nonneg (jnorm_nonneg ..) (jnorm_nonneg ..)) (jnorm_nonneg ..)

lemma small_background {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hx : x ∈ s.stripe) :
    s.Small k δ s.bg x := by
  intro y hy
  rw [sub_self, jnorm_zero_fun]
  exact ⟨⟨_, s.fits_bg (checks_stripe hx hy).1⟩, hδ⟩

omit [Theory] in
lemma SecantCost.sub {P : s.Forms} {k : ℕ} {δ C : ℝ} (h : SecantCost P k δ C)
    {g g' B} (hx : x ∈ s.stripe) (hg : s.Small k δ g x) (hg' : s.Small k δ g' x)
    (hb : ∀ y ∈ s.checks x, jnorm (k+5) (g-g') y ≤ B) :
    jnorm k (s.repIn g - s.repIn g') x ≤ C * B := by
  simpa only [sub_zero] using h hx hg hg' hg (fun y _ => P.flat_slant _ y)
    (show ∀ y ∈ s.checks x, _ ≤ B from fun y hy => by
      simpa only [jnorm_zero_fun, sub_zero, zero_mul, add_zero] using hb y hy)

include P in
lemma lift_costs (k : ℕ) : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ s.Costs k δ C := by
  obtain ⟨δ, C, hδ, hC, h⟩ := secant_est P k
  refine ⟨δ, C, hδ, hC, ⟨?_, h.sub, ?_, ?_, ?_⟩⟩
  · intro x g B hx hg hb
    have e : s.repIn g =ᶠ[𝓝 x] s.repIn g - s.repIn s.bg :=
      (s.nhds_dom hx.1).mono fun _ hy => by simp [repIn, s.rep_bg hy]
    exact (jnorm_congr e).le.trans (h.sub hx hg (small_background hδ.le hx) hb)
  · intro x g v B hx hg hp hb
    have a := h (B := B) hx hg hg hg (fun y hy => P.slant (hp y hy).choose_spec)
      (fun y hy => by
        rw [sub_self, zero_sub, jnorm_neg, jnorm_zero_fun, zero_add, mul_zero, add_zero]
        exact hb y hy)
    rwa [sub_self, zero_sub, jnorm_neg] at a
  · intro x g g' v B hx hg hg' hp hb
    exact h hx hg hg' (small_background hδ.le hx)
      (fun y hy => P.slant (hp y hy).choose_spec) hb
  · intro x g g' v v' B hx hg hg' hp hp' hb
    exact h hx hg hg' (small_background hδ.le hx)
      (fun y hy => (P.slant (hp y hy).choose_spec).sub (P.slant (hp' y hy).choose_spec)) hb

end

/-! ## Final assembly -/

lemma bg_foot (x) : s.bg (foot x) = s.bg x := by rw [foot_eq, s.bg_shift]

lemma compact_tube {E F : Type} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {K : Set E} (hK : IsCompact K) {f : E → F} (hf : Continuous f) {P : E → F → Prop}
    (h : ∀ x ∈ K, ∀ᶠ q in 𝓝 (x, f x), P q.1 q.2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y, dist y (f x) ≤ δ → P x y := by
  obtain ⟨δ, hδ, u⟩ := (hK.image (continuous_id.prodMk hf)).exists_cthickening_subset_open
    (t := interior {q | P q.1 q.2}) isOpen_interior (by
      rintro _ ⟨x, hx, rfl⟩
      exact mem_interior_iff_mem_nhds.mpr (h x hx))
  refine ⟨δ, hδ, fun x hx y hy => ?_⟩
  change (x, y) ∈ {q | P q.1 q.2}
  exact interior_subset (u (Metric.mem_cthickening_of_dist_le _ (x, f x) _ _
    ⟨x, hx, rfl⟩ (by rw [Prod.dist_eq]; exact max_le (by simpa using hδ.le) hy)))

lemma near_delta :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {x g}, x ∈ s.stripe → ‖g - s.bg x‖ ≤ δ → s.Near x g := by
  obtain ⟨δ, hδ, h⟩ := compact_tube s.isCompact_stripe (s.contDiff_bg (k := ∞)).continuous
    (P := s.Near) (by
      rintro _ ⟨x, hx, rfl⟩
      exact s.near_eventually (foot_stripe hx).1 (s.near_background (foot_stripe hx).1))
  refine ⟨δ, hδ, fun {x g} hx hg => ?_⟩
  rw [← s.near_foot hx.1]
  exact h _ (mem_image_of_mem _ hx) _ (by rwa [s.bg_foot, dist_eq_norm])

open Action.Adapter

theorem quantitative [Theory] [GeoExterior] [ConformalAPI] [InitialAPI] [RawAPI] :
    Quantitative where
  cd_solder s _ _ hx hg := s.contDiffAt_solder hx hg
  cd_scale s _ _ hx hg := s.contDiffAt_scale hx hg
  cd_source s _ _ hx hg := s.contDiffAt_source hx hg
  stationary s _ hx := ⟨s.near_foot hx, s.solder_foot hx, s.scale_foot hx, s.source_foot hx⟩
  near_uniform := near_delta
  forms s := ⟨s.formulas⟩
  linear s := lin_linear s.formulas
  tends h₀ := tends_value (formulas _) h₀
  costs s := lift_costs s.formulas
  unweight := unweight_many

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Soft.Geo.Skin.quantitative

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Skin
