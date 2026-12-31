module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Token
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.LP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Person
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DRowFacts

/-!
# Jet intertwining in physical space

* `see`: going back to physical space; includes the cutoff and damping.
  Bundles and costs. Comparing the jet systems on the two sides.
* Triangular elimination in the jet system: errors in jet compatibility
  cost one scaled derivative.
* Consequences for the wave synthesis and for the local solver.
* The global solver for high frequencies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option maxHeartbeats 20000

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Matrix EAlg Render Micro Ultra Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => V 4
local notation "X" => V 3
local notation "M" => Mat 10 10

section
open SmoothBranching.Extensions

open Chart

/-! ## Reading by lamp light -/

theorem small_width : Width 0 (1/10) := by constructor <;> norm_num

def light (c : Chart) (j : ℤ) : Film :=
  (c.film j 0 (1/10)).withCut (lamp c)

theorem light_level (c : Chart) (j : ℤ) : (light c j).Level :=
  film_level c j 0 (1/10)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem see_light (c : Chart) (j : ℤ) (f : T → E) :
    see c j f = (light c j).push f :=
  funext fun x => ((light c j).push_apply f x).symm

variable [Freq] [Later] {c : Hy Chart}

theorem light_good (hc : Valid c) (j : Hy ℤ) : Film.Good (light c j) := by
  refine (hc.film_good j small_width).withCut ?_ ?_
  · exact (hc.screen small_width).mul fun z => NiceAt.one_iff.mpr ((hc.damp_jet z).mono (.of_le
      (.of_forall (c.damp_pos _).le) (.of_forall (c.damp_le_one _))))
  · apply Ev.of_forall; intro
    refine closure_mono ?_
    intro x hx he
    exact hx (mul_eq_zero_of_left he _)

variable [BridgeAPI] {p A : Hy ℝ} {α : Prop}

theorem see_bundle [FiniteDimensional ℝ E] (hc : Valid c) (j : Hy ℤ)
    {f : Hy (T → E)} (hp : Scale p) (hf : Bundle α p f) : CBundle α p (see c j f) := by
  simp only [see_light]
  exact (light_good hc j).push_bundle hp hf

theorem see_bill {I : Hy Type} [Testable I] {τ : Tariff subpow I} {ι : Type} [Fintype ι]
    (hc : Valid c) (j : Hy ℤ) {f : Family (I → T → ι → ℂ)}
    (hf : τ.Bill α p f A) : τ.CBill α p (fun i => see c j (f i)) A := by
  simp only [see_light]
  exact (light_good hc j).push_bill (.of_forall (light_level ..)) hf

end

section

variable {c : Chart}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def lid (c : Chart) (j : ℤ) : T → ℝ :=
  c.cut 0 (1/10) ∘ c.coords j

theorem lid_diff (hc : c.Works) (j : ℤ) : Differentiable ℝ (lid c j) :=
  ((hc.contDiff_cut small_width).comp (hc.contDiff_coords j)).differentiable (by simp)

theorem rpd_comp (hc : c.Works) (j : ℤ) (x : T)
    {f : T → E} (hf : Differentiable ℝ f) (i : Ix) :
    Cyl.rpd i (f ∘ c.coords j) x =
      let y := c.coords j x
      ∑ k, (c.rho y * c.J y i k * c.rate k) • pd k f y := by
  dsimp only
  conv_lhs => rw [← hc.phys_coords j x]
  rw [Cyl.rpd, rad_phys, mul_comm, mul_smul, hc.pd_coords_comp _ (hf _), Finset.smul_sum]
  simp only [delta, mul_smul]

theorem rpd_prod {a : T → ℝ} {f : T → E} (ha : Differentiable ℝ a)
    (hf : Differentiable ℝ f) (i : Ix) (x : T) :
    Cyl.rpd i (a • f) x = Cyl.rpd i a x • f x + a x • Cyl.rpd i f x := by
  unfold Cyl.rpd
  rw [pd_smul (ha _) (hf _), smul_add, smul_assoc, smul_comm _ (a x)]

def glow (c : Chart) (y : T) : ℝ := c.damp (y 0)

theorem glow_diff (c : Chart) : Differentiable ℝ (glow c) :=
  (c.contDiff_damp.differentiable one_ne_zero).comp (by fun_prop)

theorem pd_glow (c : Chart) (y : T) (k : Ix) :
    pd k (glow c) y = if k = 0 then -c.damp (y 0) * c.tau (y 0) * c.D else 0 := by
  have h := c.hasDerivAt_damp (y 0)
  change pd k (c.damp ∘ fun z => z 0) y = _
  rw [pd_comp h.differentiableAt (by fun_prop), pd_proj, h.hasFDerivAt.fderiv]
  by_cases hk : k = 0 <;> simp [@eq_comm Ix 0 k, hk]

theorem rpd_glow (hc : c.Works) (j : ℤ) (x : T) (i : Ix) :
    Cyl.rpd i (glow c ∘ c.coords j) x =
      let y := c.coords j x;
      -c.damp (y 0) * (if i = 0 then c.rho y * c.tau (y 0) else 0) := by
  rw [rpd_comp hc j x (glow_diff c)]
  dsimp only
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · rw [pd_glow, ite_eq_left rfl, rate, ite_eq_left rfl, smul_eq_mul]
    have hJ (y : T) : c.J y i 0 = if i = 0 then 1 else 0 := by
      cases i using Fin.cases <;> simp [Chart.J]
    rw [hJ]
    split
    · have hd := (zero_lt_one.trans_le hc.dLarge).ne'
      field_simp
    · ring
  · intro k _ hk
    rw [pd_glow, ite_eq_right hk, smul_zero]

def drift (c : Chart) (y : T) (i : Ix) : ℝ :=
  if i = 0 then c.rho y * c.tau (y 0) else 0

def peel (c : Chart) (j : ℤ) (x : T) (i : Ix) : ℝ :=
  Cyl.rpd i (lid c j) x * c.damp (c.coords j x 0)

theorem rpd_see (hc : c.Works) (j : ℤ) (x : T) {f : T → E} (hf : Differentiable ℝ f) (i : Ix) :
    Cyl.rpd i (see c j f) x =
      let y := c.coords j x
      lamp c y • ((∑ k, (c.rho y * c.J y i k * c.rate k) • pd k f y) -
        drift c y i • f y) +
      peel c j x i • f y := by
  have hc' := (hc.contDiff_coords j).differentiable one_ne_zero
  rw [show see c j f = lid c j • ((glow c ∘ c.coords j) • (f ∘ c.coords j)) from
      funext fun x => mul_smul ..,
    rpd_prod (lid_diff hc _) (((glow_diff _).comp hc').smul (hf.comp hc')),
    rpd_prod ((glow_diff _).comp hc') (hf.comp hc'), rpd_glow hc, rpd_comp hc j x hf]
  simp only [lid, glow, Function.comp_apply, lamp, peel, drift]
  change _ • (c.damp (c.coords j x 0) • f (c.coords j x)) + _ = _
  module

theorem lamp_wrap (hc : c.Works) {y : T} (hy : lamp c y ≠ 0) :
    Cyl.wrap y = y ∧ pad c y = 1 := by
  have h := left_ne_zero_of_mul hy
  have he := hc.wrap_eq (hc.cut_zone small_width h)
  rw [pad, he]
  exact ⟨rfl, hc.cut_one (by constructor <;> norm_num) (hc.cut_mem small_width h)⟩

theorem system_see (hc : c.Works) (p : ℝ) (d : Core) (w : Tensor)
    (j : ℤ) (x : T) {u : T → Jets ℂ} (hu : Differentiable ℝ u) :
    system p d w (see c j u) x =
      see c j ((guide c p d j w).on p u) x +
      ∑ i, post i *ᵥ (ih p • peel c j x i • u (c.coords j x)) := by
  simp only [system, rpd_see hc j x hu, see, smul_add, mulVec_add, Finset.sum_add_distrib,
    ← add_assoc]
  congr 1
  simp only [smul_comm (ih p) (lamp c _), mulVec_smul _ (lamp c _),
    ← Finset.smul_sum, ← smul_add]
  by_cases h : lamp c (c.coords j x) = 0
  · simp only [h, zero_smul]
  obtain ⟨he, he'⟩ := lamp_wrap hc h
  congr 1
  simp only [Guide.on, guide, he, he', one_smul, hc.phys_coords, smul_sub, mulVec_sub,
    Finset.sum_sub_distrib, sub_mulVec, sum_mulVec]
  simp only [Finset.smul_sum, mulVec_sum, smul_mulVec, mulVec_smul,
    smul_comm (ih p) (_ : ℝ)]
  rw [← add_sub_assoc, add_sub_right_comm, Finset.sum_comm]
  congr 2
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · rw [drift, ite_eq_left rfl]
  · intro i _ hi
    rw [drift, ite_eq_right hi, zero_smul]

end

theorem edge_lid (c : Chart) (j : ℤ) (x : T) (i : Ix)
    (hn : Cyl.rpd i (lid c j) x ≠ 0) :
    lid c j x ≠ 0 ∧ lid c j x ≠ 1 := by
  have h : fderiv ℝ (lid c j) x ≠ 0 := fun he => hn (by simp [Cyl.rpd, pd, he])
  exact ⟨fun he => h (IsLocalMin.fderiv_eq_zero (.of_forall fun _ =>
      le_of_eq_of_le he (c.cut_nonneg ..))),
    fun he => h (IsLocalMax.fderiv_eq_zero (.of_forall fun _ =>
      le_of_le_of_eq (c.cut_le_one ..) he.symm))⟩

section

variable [Freq] [Later] [PacketAPI] [BridgeAPI] {c : Hy Chart}

theorem stamp_lid (hc : Valid c) (j : Hy ℤ) : CStamp False 1 (lid c j) 1 := by
  refine ((Stamp.const (v := (1 : Hy ℝ)) .one .one (by simp; exact .rfl)).chart_push
    hc small_width j).congr ?_
  exact .of_forall (funext fun x => by rw [push_apply, smul_eq_mul, mul_one]; rfl)

theorem peel_free (hc : Valid c) {u : Hy (T → Jets ℂ)} (hu : TReg u)
    (ha : Follows c u) (j : Hy ℤ) (x : Hy T) (i : Ix) :
    Tiny ‖peel c j x i • u (c.coords j x)‖ := by
  let y : Hy T := c.coords j x
  have hp := ((stamp_lid hc j).rpd i).sup x
  have hd : c.damp (y 0) ≲[poly] 1 := .of_le
    (.of_forall (c.damp_pos _).le) (.of_forall (c.damp_le_one _))
  simp only [norm_smul, peel]
  by_cases ht : Tiny (c.damp (y 0))
  · fgrow [ht, hp, subpow_le_poly, hu.val y]
  by_cases hs : Tiny ‖u y‖
  · fgrow [hs, hp, subpow_le_poly, hd]
  by_cases he : Ev (Cyl.rpd i (lid c j) x = 0)
  · exact .of_zero (he.mono fun h => by simp [h])
  have hn : Ev (lid c j x ≠ 0 ∧ lid c j x ≠ 1) :=
    (ev_not.mpr he).mono (edge_lid _ _ _ _)
  have hr : Reach c (y 0) (sp y) := by
    refine ha ?_ (by simpa only [tx_sp])
    filter_upwards [hc.works, hn] with _ hc hn
    obtain ⟨hl,hg⟩ := abs_le.mp (hc.cut_mem small_width hn.1).1
    exact ⟨le_trans (by norm_num) hl, hg.trans (by norm_num)⟩
  refine .of_zero ?_
  filter_upwards [hr.zone_early hc ht, hc.works, hn] with _ hz hc hn
  rw [Cyl.wrap_eq ((hc.norm_sp (hc.cut_zone small_width hn.1)).trans_lt (by norm_num)),
    tx_sp] at hz
  exact (hn.2 (hc.cut_one small_width (mem_of_mem_nhds hz))).elim

theorem see_copy (hc : Valid c) {p : Hy ℝ} (hp : Scale p)
    (d : Hy Core) (w : Hy Tensor) {u : Hy (T → Jets ℂ)}
    (hu : TReg u) (ha : Follows c u) (j : Hy ℤ) :
    system p d w (see c j u) ≋ see c j ((guide c p d j w).on p u) := by
  let v : Hy (T → Jets ℂ) := see c j ((guide c p d j w).on p u)
  let r : Hy (Ix → T → Jets ℂ) := fun i x =>
    post i *ᵥ (ih p • peel c j x i • u (c.coords j x))
  have hr (i : Ix) : r i ≋ 0 := by
    intro x
    have h := Pay.map (mv (post i))
      (show ‖ih p • peel c j x i • u (c.coords j x)‖ ≲[poly] ‖peel c j x i • u (c.coords j x)‖ by
        simp only [norm_smul]
        fgrow [ih_cost p, subpow_le_poly, hp.lower])
    simp only [Pi.zero_apply, dist_zero_right, r]
    change ‖r i x‖ ≲[poly] _ at h
    fgrow [h, peel_free hc hu ha j x i]
  have hz (s : Finset Ix) : v + ∑ i ∈ s, r i ≋ v := by
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty, add_zero]; exact .of_eq (.of_forall rfl)
    | insert i s hi ih =>
      simpa only [Finset.sum_insert hi, add_left_comm, zero_add, add_zero] using (hr i).add ih
  refine (Fuzz.of_eq ?_).trans (hz Finset.univ)
  filter_upwards [hc.works, hu.cd 1] with _ hc hu
  funext x
  rw [system_see hc p d w j x (hu.differentiable (by simp)),
    Pi.add_apply, Finset.sum_apply]

end

/-! ## Triangular elimination -/

open Cyl

abbrev Column := T → Jets ℂ

def slot (u : Column) (d : DiffSlot) (x : T) : Ten ℂ :=
  (u x).part d

def wound (p : ℝ) (u : Column) (x : T) : Jets ℂ :=
  (jPhys (slot u .val) x).scale p⁻¹ - (u x).scale Complex.I

/-- The derivative applied in forming a Hessian from a gradient.
The correction accounts for radial normalization. -/
def up (p : ℝ) (i : Ix) (u : CField) (x : T) : Ten ℂ :=
  p⁻¹ • (rpd i u x - dir x i • u x)

def take (d : DiffSlot) : Jets ℂ →L[ℝ] Ten ℂ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (d, i)

theorem slot_take (u : Column) (s : DiffSlot) (x : T) :
    slot u s x = take s (u x) := by rfl

theorem rpd_hess (i j : Ix) {v : CField} (hv : IsCd 2 v) (x : T) :
    (jPhys v x).part (.hess i j) =
      rpd i (rpd j v) x - dir x i • rpd j v x := by
  by_cases hx : x = 0
  · rw [hx, jPhys_origin, rpd_at_zero, rpd_at_zero, smul_zero, sub_zero]
    rfl
  have hp : DifferentiableAt ℝ (pd j v) x :=
    ((hv.contDiffAt hx).pd j (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt one_ne_zero
  rw [jPhys_eq hx (hv.contDiffAt hx)]
  change rad x ^ 2 • pd i (pd j v) x = rad x • pd i ((rad : T → ℝ) • pd j v) x -
    dir x i • rad x • pd j v x
  rw [pd_smul ((contDiffAt_rad hx).differentiableAt one_ne_zero) hp, Render.pd_rad i hx]
  module

section

variable (p : ℝ) {u : Column}

theorem slot_wound (u : Column) (s : DiffSlot) (x : T) :
    slot (wound p u) s x = p⁻¹ ^ s.order • (jPhys (slot u .val) x).part s -
      Complex.I ^ s.order • (u x).part s := rfl

theorem wound_val (hu : IsCd 2 u) : slot (wound p u) .val = 0 := by
  funext x
  rw [slot_wound, show DiffSlot.val.order = 0 from rfl,
    pow_zero, pow_zero, one_smul, one_smul]
  by_cases hx : x = 0
  · rw [hx, jPhys_origin, hu.at_zero, sub_self]
    rfl
  have hv : IsCd 2 (slot u .val) := hu.clm_comp (take _)
  rw [jPhys_eq hx (hv.contDiffAt hx), show DiffSlot.val.order = 0 from rfl,
    pow_zero, one_smul]
  exact sub_self _

theorem wound_g (hu : IsCd 2 u) (i : Ix) :
    slot (wound p u) (.grad i) =
      p⁻¹ • rpd i (slot u .val) - Complex.I • slot u (.grad i) := by
  funext x
  rw [slot_wound, show (DiffSlot.grad i).order = 1 from rfl, pow_one, pow_one]
  suffices (jPhys (slot u .val) x).part (.grad i) = rpd i (slot u .val) x by rw [this]; rfl
  by_cases hx : x = 0
  · rw [hx, jPhys_origin, rpd_at_zero]
    rfl
  have hv : IsCd 2 (slot u .val) := hu.clm_comp (take _)
  rw [jPhys_eq hx (hv.contDiffAt hx), show (DiffSlot.grad i).order = 1 from rfl, pow_one]
  rfl

theorem rpd_slot (hu : IsCd 2 u) (i : Ix) (s : DiffSlot) (x : T) :
    rpd i (slot u s) x = (rpd i u x).part s :=
  congrFun (rpd_clm_comp i (take s) (hu.of_le (by norm_num))) x

variable (d : Core) (w : Tensor)

theorem wound_grad (hu : IsCd 2 u) (i : Ix) :
    slot (wound p u) (.grad i) = Complex.I • slot (system p d w u) (.grad i) := by
  rw [wound_g p hu i]
  funext x
  rw [Pi.sub_apply, Pi.smul_apply, rpd_slot hu, Pi.smul_apply, Pi.smul_apply, slot, slot,
    system_grad, smul_add, ih, smul_assoc, smul_comm Complex.I p⁻¹, smul_smul, mul_neg,
    Complex.I_mul_I, neg_neg, one_smul, smul_neg]
  abel

theorem wound_hess (hu : IsCd 2 u) (i j : Ix) :
    slot (wound p u) (.hess i j) =
      up p i (slot (wound p u) (.grad j)) - slot (system p d w u) (.hess i j) := by
  have hv : IsCd 2 (slot u .val) := hu.clm_comp (take _)
  have ha : IsCd 1 (p⁻¹ • rpd j (slot u .val)) := (hv.rpd j (by norm_num)).const_smul _
  let L := (ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp (take (.grad j))
  have hu' : IsCd 1 u := hu.of_le (by norm_num)
  have hb : IsCd 1 (Complex.I • slot u (.grad j)) := hu'.clm_comp L
  funext x
  have h : rpd i (Complex.I • slot u (.grad j)) x = Complex.I • (rpd i u x).part (.grad j) :=
    congrFun (rpd_clm_comp i L hu') x
  rw [slot_wound, rpd_hess i j hv, Pi.sub_apply, up, wound_g p hu, rpd_sub i ha hb,
    rpd_const_smul, Pi.sub_apply, h, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
    show (DiffSlot.hess i j).order = 2 from rfl, Complex.I_sq]
  rw [show slot u (.grad j) x = (u x).part _ from rfl,
    show slot (system p d w u) (.hess i j) x = (system p d w u x).part _ from rfl, system_hess, ih]
  simp only [smul_assoc]
  module

def gate (p : ℝ) (d : Core) (w : Tensor) (x : T) : C1 :=
  weight₁ p⁻¹ (insertLin (d.row x) (jPhys w x))

theorem wound_fix (u : Column) (x : T) :
    (p⁻¹ ^ 2) • insertOp d (injectField ℂ w) (slot u .val) x =
      slot (system p d w u) .val x + act₁ (gate p d w x) (wound p u x) := by
  rw [insertOp_act, ← act₁_weight,
    show slot (system p d w u) .val x = (system p d w u x).part _ from rfl,
    system_val, gate, wound, ← act₁_add, add_sub_cancel]

def miss (p : ℝ) (d : Core) (w : Tensor) (u : Column) (v : CField) (x : T) : Jets ℂ :=
  system p d w u x - feed *ᵥ v x

theorem miss_val (u : Column) (v : CField) (x : T) :
    slot (miss p d w u v) .val x = slot (system p d w u) .val x - v x := by
  rw [slot, miss, ← pick_vec, mulVec_sub, pick_vec, mulVec_mulVec, feed, pick_pack, one_mulVec]
  rfl

theorem miss_other (u : Column) (v : CField) {s : DiffSlot} (h : s ≠ .val) :
    slot (miss p d w u v) s = slot (system p d w u) s := by
  funext x
  rw [slot, miss, ← pick_vec, mulVec_sub, pick_vec, mulVec_mulVec, feed, pick_pack]
  cases s
  · contradiction
  all_goals rw [zero_mulVec, sub_zero]; rfl

end

theorem miss_copy [Freq] [Later] [PacketAPI] [BridgeAPI]
    {c : Hy Chart} (hc : Valid c) {p : Hy ℝ} (hp : Scale p) (d : Hy Core) (w : Hy Tensor)
    {u : Hy Column} (hu : TReg u) (ha : Follows c u) (j : Hy ℤ) (v : Hy CField) :
    miss p d w (see c j u) (see c j v) ≋
      see c j (fun y => (guide c p d j w).on p u y - feed *ᵥ v y) := by
  refine ((see_copy hc hp d w hu ha j).sub (.of_eq (g := fun x => feed *ᵥ see c j v x)
    (.of_forall rfl))).trans (.of_eq (.of_forall (funext fun x => ?_)))
  simp only [see, Pi.sub_apply, mulVec_smul, smul_sub]

/-! ## Intertwining the launched wave -/

section

variable [Freq] [Later] {p A : Hy ℝ}

variable [PacketAPI]

omit [Later] in
theorem dir_stamp (i : Ix) : CStamp False 1 (fun x => dir x i) 1 :=
  (cnice_dir.stamp .one .one).apply i

variable [BridgeAPI]

theorem up_stamp {α : Prop} (i : Ix) {f : Hy CField} (h : CStamp α p f A) :
    CStamp α p (up p i f) A := by
  have h' := h.rpd i
  exact ((h'.sub ((h.times₁ (dir_stamp i)).trans (by fgrow [h.scale.lower]) h'.tame)).rsmul
    .rfl h.scale.tame.inv).trans (by fgrow [h.scale.lower]) h.tame

variable {d : Hy Core} {w : Hy Tensor}

omit [PacketAPI] [BridgeAPI] [Later] in
theorem cd_column {u : Hy Column} (hu : CLow p u) : Ev (IsCd 2 u) :=
  hu.reg.cd (.of_forall one_ne_zero) 2

omit [Later] [BridgeAPI] in
theorem wound_low (hp : Scale p) {u : Hy Column} (hu : CLow p u) :
    CBundle False p (wound p u) := by
  obtain ⟨B,h⟩ := hu.bundle.exists_stamp hp
  refine (((h.map (take .val)).nice.phys_inv hp.lower).stamp hp h.tame).bundle.sub ?_
  simp only [← spin_vec]
  exact hu.bundle.map (mv (spin Complex.I))

theorem wound_bound (hp : Scale p) (hA : Tame A) {u : Hy Column} {v : Hy CField}
    (hu : CLow p u) (h : ∀ x : Hy T, ‖miss p d w u v x‖ ≲ₛ A) :
    CStamp False p (wound p u) A := by
  have hc := cd_column hu
  have hs (s : DiffSlot) (hn : s ≠ .val) (x : Hy T) :
      ‖slot (system p d w u) s x‖ ≲ₛ A := by
    suffices ‖slot (miss p d w u v) s x‖ ≲ₛ A by simpa only [miss_other _ _ _ _ _ hn] using this
    simp only [slot_take]
    exact Pay.map (take s) (h x)
  have hb (s : DiffSlot) (hz : ∀ x : Hy T, ‖slot (wound p u) s x‖ ≲ₛ A) :
      CStamp False p (slot (wound p u) s) A :=
    ⟨hp,hA,(wound_low hp hu).map (take _),hz⟩
  have hg (i : Ix) : CStamp False p (slot (wound p u) (.grad i)) A := by
    refine hb _ fun x => .trans ?_ (hs (.grad i) (by simp) x)
    refine .of_le (.of_forall (norm_nonneg _)) (hc.mono fun hu => le_of_eq ?_)
    rw [wound_grad p d w hu, Pi.smul_apply, norm_smul, Complex.norm_I, one_mul]
  have ha (s : DiffSlot) : CStamp False p (slot (wound p u) s) A := by
    cases s with
    | val => exact (CStamp.zero hp hA).congr (hc.mono fun hu => (wound_val p hu).symm)
    | grad i => exact hg i
    | hess i j =>
      refine hb _ fun x => pay_add ((up_stamp i (hg j)).sup x)
        (show ‖-slot (system p d w u) (.hess i j) x‖ ≲ₛ A by
          simpa only [norm_neg] using hs (.hess i j) (by simp) x)
        (hc.mono fun hu => congrFun (wound_hess p d w hu i j) x)
  exact .pi hp hA fun ⟨s,k⟩ => (ha s).apply k

end

theorem see_gate {c : Chart} (hc : c.Works) (p : ℝ) (d : Core) (w : Tensor)
    (j : ℤ) (u : Column) (x : T) :
    act₁ (gate p d w x) (wound p (see c j u) x) =
      take .val ((guide c p d j w).C (c.coords j x) *ᵥ
        (spin (-Complex.I) *ᵥ wound p (see c j u) x)) := by
  by_cases hx : c.coords j x ∈ c.zone (1/10)
  · have he := hc.wrap_eq (hc.zone_mono (by norm_num : 1/10 ≤ (1 : ℝ)) hx)
    simp only [guide, pad, he, hc.phys_coords]
    rw [hc.cut_one (by constructor <;> norm_num) hx, one_smul]
    have eq (z : Jets ℂ) : take .val z = pick .val *ᵥ z := (pick_vec _ _).symm
    rw [eq, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, post,
      pick_pack, smul_zero, smul_zero, sub_zero, panel, block, pick_pack, seat_vec, spin_vec]
    have hh (z : Jets ℂ) : (z.scale (-Complex.I)).scale Complex.I = z := by
      refine Jets.ext fun s => ?_
      rw [Jets.part_scale, Jets.part_scale, smul_smul, ← mul_pow, mul_neg, Complex.I_mul_I, neg_neg,
        one_pow, one_smul]
    rw [hh]; rfl
  · have he : see c j u =ᶠ[𝓝 x] 0 := by
      filter_upwards [((hc.contDiff_coords (n := 1) j).continuous.continuousAt).eventually
        (hc.cut_zero_near small_width hx)] with x h
      simp only [see, lamp, h, Pi.zero_apply, zero_mul, zero_smul]
    have hs : slot (see c j u) .val =ᶠ[𝓝 x] 0 := he.mono fun y hy => by rw [slot, hy]; rfl
    rw [wound, he.self_of_nhds, jPhys_congr hs, jPhys_zero, Pi.zero_apply,
      show Jets.scale p⁻¹ (0 : Jets ℂ) = 0 from funext fun _ => smul_zero _,
      ← spin_vec, mulVec_zero, sub_self, act₁_zero, mulVec_zero, mulVec_zero, map_zero]

theorem lamp_cap {c : Chart} (hc : c.Works) {y : T} (hy : lamp c y ≠ 0) :
    y 0 ∈ propCap := by
  obtain ⟨hl,hg⟩ := abs_le.mp (hc.cut_mem small_width (left_ne_zero_of_mul hy)).1
  exact ⟨le_trans (by norm_num) hl, hg.trans (by norm_num)⟩

section

variable [Freq] [Later] [HardAPI] [PacketAPI] [SymbolAPI] [BridgeAPI]
  {c : Hy Chart} {p q : Hy ℝ} {d : Hy Core} {j : Hy ℤ} {w : Hy Tensor}
  {J : Hy Synth} {F L : Hy Gen} {z : Hy CField}

local notation "K" => capFreq

theorem Drive.damage (h : Drive c p q (guide c p d j w) J F L)
    (hz : Carried c p F z) (x : Hy T) :
    ‖miss p d w (see c j (send K J z)) (see c j (- (p⁻¹^2) • send K L z)) x‖ ≲ₛ (p^550)⁻¹ := by
  have hp := h.gap.freq
  let v : Hy Column := fun y => (guide c p d j w).on p (send K J z) y -
    feed *ᵥ (- (p⁻¹^2) • send K L z y)
  have he := (miss_copy h.valid hp d w (h.syn.send_low h.gap .one hz.low).reg
    (h.send_follows hz.low hz.supp) j (- (p⁻¹^2) • send K L z)).norm_sub x
  change Tiny ‖_ - see c j v x‖ at he
  suffices ‖see c j v x‖ ≲ₛ (p^550)⁻¹ by
    exact pay_add (by fgrow [hp.tame,he]) this (.of_forall (sub_add_cancel _ _).symm)
  let y : Hy T := c.coords j x
  change ‖lamp c y • v y‖ ≲ₛ _
  by_cases hn : Ev (lamp c y = 0)
  · exact .of_abs_le (hn.mono fun hn => by simp [hn])
  have hy := h.valid.works.and (ev_not.mpr hn)
  refine .trans ?_ (h.lift hz y (hy.mono fun ⟨hc,h⟩ => lamp_cap hc h))
  refine .of_le (.of_forall (norm_nonneg _)) (hy.mono fun ⟨hc,h⟩ => ?_)
  rw [show (guide c p d j w).mask y = 1 from (lamp_wrap hc h).2, mul_one, smul_mulVec]
  unfold v
  rw [mulVec_smul, neg_smul, sub_neg_eq_add, norm_smul]
  rw [Real.norm_eq_abs, lamp, abs_of_nonneg (mul_nonneg (c.cut_nonneg ..) (c.damp_pos _).le)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (c.damp_pos _).le (c.cut_le_one ..)).trans (c.damp_le_one _))

theorem Drive.wound (h : Drive c p q (guide c p d j w) J F L)
    (hz : Carried c p F z) (x : Hy T) :
    ‖Wave.wound p (see c j (send K J z)) x‖ ≲ₛ (p^550)⁻¹ :=
  (wound_bound h.gap.freq (h.gap.freq.tame.pow _).inv
    (see_bundle h.valid j h.gap.freq (h.syn.send_low h.gap .one hz.low).bundle).low
    (h.damage hz)).sup x

theorem Drive.charge (h : Drive c p q (guide c p d j w) J F L)
    (hz : Carried c p F z) (x : Hy T) :
    ‖insertOp d (injectField ℂ w) (slot (see c j (send K J z)) .val) x +
      see c j (send K L z) x‖ ≲ₛ (p^535)⁻¹ := by
  let u : Hy Column := see c j (send K J z)
  let s : Hy (Ten ℂ) := see c j (send K L z) x
  let l : Hy (Ten ℂ) := insertOp d (injectField ℂ w) (slot u .val) x + s
  suffices ‖(p⁻¹^2) • l‖ ≲ₛ (p^550)⁻¹ by
    change ‖l‖ ≲ₛ _
    simp only [norm_smul] at this
    fgrow [this,h.gap.freq.lower]
  have hr : ‖(guide c p d j w).C (c.coords j x) *ᵥ
      spin (-Complex.I) *ᵥ Wave.wound p u x‖ ≲ₛ (p^550)⁻¹ := by
    refine (mv_cost _ _).mono (Budget.base_le _) |>.trans ?_
    simpa only [one_mul] using! (h.C.2.val (c.coords j x)).mul
      (Pay.map (mv (spin (-Complex.I))) (h.wound hz x))
  refine pay_add (Pay.map (take .val) (h.damage hz x)) (Pay.map (take .val) hr)
    (h.valid.works.mono fun hc => ?_)
  unfold l u
  rw [smul_add, wound_fix, see_gate hc, ← slot_take, miss_val]
  dsimp only [s, see]
  rw [Pi.smul_apply, smul_comm (lamp _ _) (- (p⁻¹^2)), neg_smul,
    sub_neg_eq_add, add_right_comm]

end

section

local notation "N" => Freq.N

theorem slot_send (c : Chart) (j : ℤ) (k : ℝ) (a : Frame) (w : Tensor) (z : CField) :
    slot (see c j (send k (a.U w) z)) .val = see c j (send k (a.H w) z) := by
  funext x
  rw [slot, see, see, ← send_value]
  rfl

public theorem makeStitches [HardAPI] [PacketAPI] [SymbolAPI] [BridgeAPI] [Data] [API] [Link] :
    Stitches where
  stitch {_ _ c d m w j z} h hw hz := by
    have hf : Fine N (knee N) N⁻¹ (enter c j w) := by
      refine ⟨knee_high.scale, ?_, h.high.tame.inv, .rfl, ?_,
        .of_forall (fun [_] => enter_per c j w)⟩
      · unfold knee gap
        fgrow [h.high.pos,h.high.large]
      · simpa only [Chart.film_pull] using!
          (h.valid.film_good j enter_width).pull_nice le_rfl knee_high.scale.lower hw
    have g := launch_drive h hw hf
    constructor
    · intro x
      have h' := g.wound hz x
      simp only [wound, slot_send] at h'
      simp only [see, Jets.scale_smul, send_spin] at h'
      exact h'.trans (by fgrow [h.high.lower])
    · intro x
      simpa only [slot_send] using g.charge hz x

end

/-! ## A solver for one frequency and one chart -/

def jointRow : C1 →L[ℝ] Jets ℂ →L[ℝ] Ten ℂ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ ℝ (act₁ (K := ℂ)) add_act₁ smul_act₁ act₁_add
      (fun r m => act₁_smul m r))).toContinuousLinearMap

section

variable [Freq] {p A : Hy ℝ} {d : Hy Core}
  {I : Hy Type} {τ : Tariff subpow I}
  {u : Family (I → Column)} {v : Family (I → CField)}

theorem ih_bill {ι : Type} [Fintype ι] {f : Family (I → T → ι → ℂ)}
    (h : τ.CBill True p f (p*A)) :
    τ.CBill True p (ih p • f) A :=
  (h.smul (ih_cost p) h.scale.tame.inv).adjust (by fgrow [h.scale.lower])

variable [PacketAPI] [Testable I]

theorem slot_bill (ht : τ.IsReal) (h : τ.CBill True p u A) (s : DiffSlot) :
    τ.CBill True p (fun i => slot (u i) s) A := by
  have g := h.rmap (take s) ht
  simp only [← slot_take] at g
  exact g

omit [Testable I] in
theorem slots_bill (hp : Scale p) (hA : Tame A)
    (h : ∀ s, τ.CBill True p (fun i => slot (u i) s) A) :
    τ.CBill True p u A :=
  .pi hp hA fun ⟨s,k⟩ => (h s).apply k

variable [Later] [BridgeAPI]

theorem gate_bill (ht : τ.IsReal) (hd : Background d) (h : τ.CBill True p u A) :
    τ.CBill True p (fun i x => act₁ (gate p d 0 x) (u i x)) A := by
  have hr : CStamp False 1 (fun x => weight₁ p⁻¹ (d.linField x)) 1 :=
    ((hd.linField.mono_budget sharp_le).weight₁ (by fgrow [h.scale.lower])).stamp .one .one
  refine (h.rclm₁ ht (hr.map jointRow)).congr (Pay.family_ext fun i =>
    (h.bundle i).at_zero.mono fun hz => funext fun x => ?_)
  change act₁ (weight₁ p⁻¹ (d.linField x)) (u i x) = _
  by_cases hx : x = 0
  · rw [hx,hz,act₁_zero,act₁_zero]
  · rw [Core.linField, gate, puncture_eq _ hx, jPhys_zero, insertLin_zero]

variable [SliceFeeAPI]

theorem system_bill (ht : τ.IsReal) (hd : Background d) (h : τ.CBill True p u A) :
    τ.CBill True p (fun i => system p d 0 (u i)) A := by
  refine slots_bill h.scale h.tame ?_
  intro s
  unfold slot
  cases s with
  | val =>
    simp only [system_val, ← spin_vec]
    exact gate_bill ht hd (h.rmap (mv (spin Complex.I)) ht)
  | grad i =>
    simp only [system_grad]
    exact (slot_bill ht h (.grad i)).neg.add
      (ih_bill (slot_bill ht (h.rpd i) .val))
  | hess i j =>
    simp only [system_hess, smul_assoc]
    have hg := (slot_bill ht h (.grad j)).smul₁ (z := ih p)
      (by fgrow [ih_cost p,h.scale.lower])
    exact ((slot_bill ht h (.hess i j)).neg.sub (hg.times₁ (dir_stamp i))).add
      (ih_bill (slot_bill ht (h.rpd i) (.grad j)))

theorem up_bill (h : τ.CBill True p v A) (i : Ix) :
    τ.CBill True p (fun k => up p i (v k)) A := by
  have h' := h.rpd i
  exact ((h'.sub ((h.times₁ (dir_stamp i)).trans (by fgrow [h.scale.lower]) h'.tame)).rsmul
    .rfl h.scale.tame.inv).trans (by fgrow [h.scale.lower]) h.tame

theorem clean_bill (ht : τ.IsReal) (hd : Background d)
    (hu : ∀ i : Family I, CLow p (u i))
    (h : τ.CBill True p (fun i => miss p d 0 (u i) (v i)) A) :
    τ.CBill True p (fun i => (p⁻¹^2) • lhs d (slot (u i) .val) - v i) A := by
  have hs (s : DiffSlot) (hn : s ≠ .val) :
      τ.CBill True p (fun i => slot (system p d 0 (u i)) s) A := by
    simpa only [miss_other _ _ _ _ _ hn] using slot_bill ht h s
  have hg (j : Ix) : τ.CBill True p (fun i => slot (wound p (u i)) (.grad j)) A :=
    ((hs _ (by simp : DiffSlot.grad j ≠ .val)).smul₁
      (z := Complex.I) (by simp; exact .rfl)).congr (Pay.family_ext fun i =>
      (cd_column (hu i)).mono fun hi => (wound_grad p d 0 hi j).symm)
  have hw : τ.CBill True p (fun i => wound p (u i)) A := by
    refine slots_bill h.scale h.tame ?_
    intro s
    cases s with
    | val =>
      exact (Tariff.CBill.zero h.scale h.tame).congr
        (Pay.family_ext fun i => (cd_column (hu i)).mono fun hi => (wound_val p hi).symm)
    | grad j => exact hg j
    | hess j k =>
      exact ((up_bill (hg k) j).sub (hs (.hess j k) (by simp))).congr
        (Pay.family_ext fun i => (cd_column (hu i)).mono fun hi => (wound_hess p d 0 hi j k).symm)
  refine ((slot_bill ht h .val).add (gate_bill ht hd hw)).congr ?_
  refine .of_forall (funext fun i => funext fun x => ?_)
  have he := wound_fix p d 0 (u i) x
  rw [map_zero,insertOp_zero] at he
  simp only [Pi.add_apply, miss_val, Pi.sub_apply, Pi.smul_apply, he]
  exact sub_add_eq_add_sub ..

end

section

variable [Data] [Duhamel]

/-- One band of the solver, with source on one chart. Output is in
physical space; includes reading with damping. The real solution
is obtained as both halves of a conjugate pair. -/
def patchOne (R : ℝ) (c : Chart) (p : ℝ) (d : Core) (j : ℤ) (s : Spoke) :
    CField →ₗ[ℝ] CField :=
  let a := make c p d j 0
  let read : Column →ₗ[ℝ] CField := {
    toFun u := slot (see c j u) .val
    map_add' _ _ := funext fun x => by simp only [slot, see, Pi.add_apply, smul_add]; rfl
    map_smul' r _ := funext fun x => by simp only [slot, see, Pi.smul_apply, smul_comm _ r]; rfl
  }
  let w := (p⁻¹ ^ 2) • read.comp ((flight R c p (a.U 0) (a.F 0) s).restrictScalars ℝ)
  w + (starL' ℝ).toLinearMap.comp w

theorem patchOne_eq (R : ℝ) (c : Chart) (p : ℝ) (d : Core) (j : ℤ) (s : Spoke) (f : CField) :
    patchOne R c p d j s f =
      let a := make c p d j 0
      let w := (p⁻¹ ^ 2) • slot (see c j (flight R c p (a.U 0) (a.F 0) s f)) .val
      w + star w := by rfl

theorem patchOne_real (R : ℝ) (c : Chart) (p : ℝ) (d : Core) (j : ℤ) (s : Spoke) (f : CField) :
    star (patchOne R c p d j s f) = patchOne R c p d j s f := by
  simp only [patchOne_eq,star_add,star_star]
  exact add_comm ..

theorem patchOne_echo [API] (R : ℝ) {c : Chart} (hc : c.Works)
    (p : ℝ) (d : Core) (j k : ℤ) (s : Spoke) (f : CField) :
    patchOne R c p (scroll k d) j s f = scroll k (patchOne R c p d (j+k) s f) := by
  funext x
  simp only [scroll_apply, patchOne_eq, API.scroll, add_comm j k, Pi.add_apply, Pi.smul_apply,
    Pi.star_apply, slot, see, hc.coords_add]

theorem patchOne_out (R : ℝ) {c : Chart} (hc : c.Works)
    (p : ℝ) (d : Core) (j : ℤ) (s : Spoke) (f : CField) (x : T)
    (hx : c.coords j x ∉ c.zone 1) : patchOne R c p d j s f x = 0 := by
  have he : lamp c (c.coords j x) = 0 := by
    by_contra hn
    exact hx (hc.cut_zone small_width (left_ne_zero_of_mul hn))
  simp only [patchOne_eq, Pi.add_apply, Pi.smul_apply, Pi.star_apply, slot_take, see, he, zero_smul,
    map_zero, smul_zero, star_zero, add_zero]

end

theorem see_star (c : Chart) (j : ℤ) (v : CField) :
    see c j (v + star v) = see c j v + star (see c j v) :=
  funext fun x => by simp only [see, Pi.add_apply, Pi.star_apply, smul_add, star_smul, star_trivial]

theorem see_mask {c : Chart} (hc : c.Works) (j : ℤ) (v : CField) :
    see c j (fun y => pad c y • v y) = see c j v := by
  funext x
  by_cases hx : lamp c (c.coords j x) = 0
  · simp only [see,hx,zero_smul]
  · simp only [see,(lamp_wrap hc hx).2,one_smul]

theorem see_fuzz [Freq] [Later] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : Hy Chart} (hc : Valid c) (j : Hy ℤ) {f g : Hy (T → E)} (h : f ≋ g) :
    see c j f ≋ see c j g := by
  simp only [see_light]
  exact (light_good hc j).push_fuzz h

namespace KitSite

variable [Freq] [Later] [Data] [API] [Link] [Duhamel] [DuhamelAPI] [CenterAPI]
  [HardAPI] [PacketAPI]
  {c : Hy Chart} {p A : Hy ℝ} {d d' : Hy Core} {j : Hy ℤ} {s s' : Hy Spoke}

local notation "K" => capFreq

theorem patch_stable (h : KitSite c p d j s) (h' : KitSite c p d' j s') (hn : Nudge d d')
    (he : s.E ≋ s'.E) (hv : s.V ≋ s'.V)
    {f f' : Hy CField} (hf : Packet p f) (hf' : Packet p f') (hff : f ≋ f') :
    patchOne K c p d j s f ≋ patchOne K c p d' j s' f' := by
  have g := h.wind.stable h'.wind (fun t => (h.stable h' hn t).1)
    (fun t => (h.stable h' hn t).2) hv he hf hf' hff
  have hs := fuzzy_map (take .val) (see_fuzz h.ready.valid j g)
  simp only [← slot_take] at hs
  have hz := fuzz_scalar (c := Complex.ofReal (p⁻¹^2)) hs (by
    simp only [Complex.norm_real]
    fgrow [h.high.tame])
  simp only [Complex.coe_smul] at hz
  simp only [patchOne_eq]
  refine hz.add fun x => ?_
  simp only [Pi.star_apply, dist_eq_norm, ← star_sub, norm_star]
  exact hz.norm_sub x

variable [SymbolAPI] [TravelAPI] [BridgeAPI] [SliceFeeAPI]
  {I : Hy Type} [Testable I] {τ : Tariff subpow I}
  {f : Family (I → CField)}

theorem patch_bill (h : KitSite c p d j s) (ht : τ.IsReal) (hf : τ.Bill True p f A)
    (hs : ∀ i : Family I, Signal c p (f i))
    (hr : ∀ i : Family I, Ev (star (f i) = f i)) :
    τ.CBill True p (fun i => patchOne K c p d j s (f i)) (A/p) ∧
    τ.CBill True p (fun i => lhs d (patchOne K c p d j s (f i)) - see c j (f i)) (A/p) := by
  have g := h.wind
  have hc := h.ready.valid
  have hp := hf.scale
  have hJ := g.flight_bill hf
  let u : Family (I → Column) := fun i =>
    see c j (flight K c p ((make c p d j 0).U 0) ((make c p d j 0).F 0) s (f i))
  let v : Family (I → CField) := fun i => see c j (act K 0 (half s) (f i))
  let y : Family (I → CField) := fun i => see c j (f i)
  have hu : τ.CBill True p u (p*A) := see_bill hc j hJ
  have hv : τ.CBill True p v A :=
    see_bill hc j (bill_act g.gap (g.toWheel.halfBand.band hp .one .one) hf)
  have hy : τ.CBill True p y A := see_bill hc j hf
  constructor
  · have hb : τ.CBill True p (fun i => (p⁻¹ ^ 2) • slot (u i) .val) (A/p) :=
      ((slot_bill ht hu .val).rsmul .rfl (hp.tame.inv.pow _)).adjust (by fgrow [hp.tame])
    simp only [patchOne_eq]
    exact hb.add (hb.star ht)
  have hm : τ.CBill True p (fun i => miss p d 0 (u i) (v i)) (A/p) := by
    have hw := g.error_bill (hc.works.mono fun hc => guard_guide hc p d j 0) hf hs
    have hr' : τ.CBill True p (fun i => miss p d 0 (u i) (v i)) (p*A) :=
      (system_bill ht h.bg hu).sub ((hv.rmap (mv feed) ht).trans
        (by fgrow [hp.lower]) hu.tame)
    exact (see_bill hc j hw).fuzz (fun i => (hr'.low i).reg) (fun i =>
      (miss_copy hc hp d 0 (hJ.low i).reg (g.follows (hs i)) j _).symm)
  have hz : τ.CBill True p (v+star v-y) (A/p) := by
    refine (Tariff.CBill.zero hp hm.tame).fuzz
      (fun i => (((hv.add (hv.star ht)).sub hy).low i).reg)
      (fun i => ?_)
    have hvy : v i + star (v i) ≋ y i := by
      unfold v y
      simp only [← see_star]
      exact (see_fuzz hc j (g.toWheel.halves (hs i) (hr i))).trans
        (.of_eq (hc.works.mono fun hc => see_mask hc ..))
    intro x
    simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.star_apply, dist_zero_left]
    exact hvy.norm_sub x
  have hb := clean_bill ht h.bg hu.low hm
  refine ((hb.add (hb.star ht)).add hz).congr (.of_forall (funext fun i => ?_))
  simp only [patchOne_eq, lhs_add, ← star_lhs, lhs_smul, Pi.add_apply, Pi.star_apply, Pi.sub_apply,
    star_sub, u, y]
  abel

end KitSite

end

/-!
# High-frequency solver: global assembly

For a source on physical space, partition the source using spots.
For each spot:
* compensate damping and lift to the corresponding torus;
* frequencies: use torus LP slabs, keeping steps in the relevant
  range; the per-band solver applies with no frequency leakage
  problems since that LP is also pseudolocal;
* sum. Only comparable bands matter in estimates.

Then sum over spots. The output of each spot is spread over the
chart, but there are still locally only a subpower number of chart
labels active, and the summation preserves exact echo symmetry.
-/

open Cyl Chart

local notation "N" => Freq.N
local notation "K" => capFreq

/-! ## Preparing the input to one chart -/

def boost (x : T) : ℝ := Real.cosh (Real.arsinh (x 0))

def outMask (x : T) : ℝ := boost x * spotOut x

def bit (j : ℤ) : CField →ₗ[ℝ] CField :=
  (putSpot j).comp (spot j)

def strong (j : ℤ) : CField →ₗ[ℝ] CField :=
  (patch j outMask).comp (spot j)

/-- Source lifted to a chart. -/
def wire (c : Chart) (j : ℤ) : CField →ₗ[ℝ] CField :=
  (c.pull j 0 (1/10)).comp (strong j)

theorem mask_outMask : Cyl.Mask outMask := by
  have h := mask_spotOut (n := 4)
  obtain ⟨S,hc,hk,hs⟩ := h.compact
  exact ⟨(show ContDiff ℝ ∞ boost by unfold boost; fun_prop).mul h.smooth, S,hc,hk,
    fun _ hx => hs (right_ne_zero_of_mul hx)⟩

theorem damp_boost {c : Chart} (hc : c.Works) (j : ℤ) (x : T) :
    c.damp (c.coords j x 0) * boost (dy (-j) x) = 1 := by
  rw [damp,coords_time,mul_div_cancel₀ _ hc.dPos.ne',boost]
  have e : dy (-j) x 0 = x 0 / 2 ^ j := by simp [dy,div_eq_mul_inv,mul_comm]
  rw [e,inv_mul_cancel₀ (Real.cosh_pos _).ne']

theorem bit_eq (j : ℤ) (f : CField) (x : T) :
    bit j f x = spotMask (dy (-j) x)^2 • f x :=
  putSpot_spot ..

theorem bit_band {j : ℤ} {f : CField} {x : T} (h : bit j f x ≠ 0) :
    dy (-j) x ∈ spotBand :=
  support_spotMask fun he => h (by rw [bit_eq, he, pow_two, zero_mul, zero_smul])

theorem strong_eq (j : ℤ) (f : CField) (x : T) :
    strong j f x = boost (dy (-j) x) • bit j f x := by
  simp only [strong, bit, LinearMap.comp_apply, putSpot, patch_apply, outMask, mul_smul]

theorem wire_at (c : Chart) (j : ℤ) (f : CField) (y : T) :
    wire c j f y = c.cut 0 (1/10) (wrap y) • strong j f (c.phys j (wrap y)) :=
  pull_apply ..

theorem wire_echo (c : Chart) (j k : ℤ) (f : CField) :
    wire c j (scroll k f) = wire c (j+k) f := by
  funext y
  simp only [wire_at,strong_eq,bit_eq,scroll_apply,add_comm j k,phys_add,
    ← dy_add, show -(k+j) + k = -j by abel]

theorem wire_star (c : Chart) (j : ℤ) (f : CField) :
    star (wire c j f) = wire c j (star f) := by
  funext y
  simp only [Pi.star_apply,wire_at,strong_eq,bit_eq,star_smul,star_trivial]

/-- Spot support lands in zone zero. -/
def Lit (c : Chart) : Prop :=
  ∀ (j : ℤ) (x : T), dy (-j) x ∈ spotBand → c.coords j x ∈ c.zone 0

theorem Lit.rows {c : Chart} (h : Lit c) (hc : c.Works) (j : ℤ) (x : T)
    (hx : dy (-j) x ∈ spotBand) : j ∈ c.rowsAt x :=
  hc.mem_rowsAt.mpr (hc.zone_mono zero_le_one (h j x hx))

theorem see_wire {c : Chart} (hc : c.Works) (hl : Lit c) (j : ℤ) (f : CField) :
    see c j (wire c j f) = bit j f := by
  funext x
  simp only [see,lamp,wire_at,strong_eq]
  by_cases hn : bit j f x = 0
  · by_cases hm : c.cut 0 (1/10) (c.coords j x) = 0
    · rw [hm,zero_mul,zero_smul,hn]
    rw [hc.wrap_eq (hc.cut_zone small_width hm), hc.phys_coords, hn]
    simp only [smul_zero]
  · have hx := hl j x (bit_band hn)
    rw [hc.wrap_eq (hc.zone_mono zero_le_one hx), hc.phys_coords, hc.cut_one small_width hx,
      one_mul, one_smul, smul_smul, damp_boost hc, one_smul]

section

variable [Freq] {c : Hy Chart} {f f' : Hy CField}

theorem spot_lit (hc : Valid c) (j : Hy ℤ) (x : Hy T)
    (hx : Ev (dy (-j) x ∈ spotBand)) :
    Reach c (c.coords j x 0) (sp (c.coords j x)) ∧ Ev (c.coords j x ∈ c.zone 0) := by
  have hb := hx.mono fun h => mem_spotBand.mp h
  have h := Reach.spot hc j (u := dy (-j) x)
    (hb.mono fun h => le_trans (by norm_num) h.1) (hb.mono fun h => h.2.trans (by norm_num))
  simp only [← dy_add, add_neg_cancel, dy_zero] at h
  exact ⟨h.1,h.2.mono fun h => h.2.2.2⟩

theorem lit (hc : Valid c) : Ev (Lit c) :=
  ev_forall.mpr fun j => ev_forall.mpr fun x => ev_imp.mpr fun hx =>
    (spot_lit hc j x hx).2

theorem wire_reach (hc : Valid c) (j : Hy ℤ) (y : Hy T)
    (hy : Ev (|y 0| < 1/2)) (hw : Ev (wire c j f y ≠ 0)) :
    Reach c (y 0) (sp y) := by
  have hx : Ev (dy (-j) (c.phys j (wrap y)) ∈ spotBand) := hw.mono fun hn =>
    bit_band (f := f) fun he => hn (by rw [wire_at, strong_eq, he, smul_zero, smul_zero])
  have hs := (spot_lit hc j _ hx).1
  have he : Ev (c.coords j (c.phys j (wrap y)) = tx (y 0) (wrap (sp y))) := by
    filter_upwards [hc.works, hy] with _ hc hy
    rw [hc.coords_phys, ← wrap_tx hy, tx_sp]
  exact hs.congr (he.mono fun h => by rw [h,tx_zero]) (he.mono fun h => by
    rw [h,sp_tx]
    obtain ⟨k,hk⟩ := exists_wrap_grid (sp y)
    rw [← hk, wrap_grid,hk])

variable [Later] [BridgeAPI] {p q A : Hy ℝ}

theorem wire_reg (hc : Valid c) (j : Hy ℤ) (hp : Scale p) (hf : CLow p f) :
    TReg (wire c j f) :=
  ((((hf.bundle.spot j).patch hp mask_outMask j).chart_pull hp hc small_width j).low.reg)

theorem wire_bill {I : Hy Type} [Testable I] {τ : Tariff subpow I} {f : Family (I → CField)}
    (hc : Valid c) (j : Hy ℤ) (hf : τ.CBill True p f A) :
    τ.Bill True p (fun i => wire c j (f i)) A :=
  ((hf.spot j).patch mask_outMask j).chart_pull hc small_width j

omit [BridgeAPI] in
theorem wire_fuzz (hc : Valid c) (j : Hy ℤ) (hf : f ≋ f') :
    wire c j f ≋ wire c j f' := by
  have h := (Film.shell_good j mask_outMask).push_fuzz (hf.spot j)
  have g := (hc.film_good j small_width).pull_fuzz h
  simpa only [film_pull, Film.shell_push] using! g

omit [BridgeAPI] in
theorem wire_signal [PacketAPI] [LPAPI] (hc : Valid c) (j : Hy ℤ) (hf : TReg (wire c j f))
    (hq : High q) :
    Signal c q (tLP q (wire c j f)) where
  packed := hf.packed_tLP hq.pos hq.ne_one_tLP _
  halo {t x y} ht hy hn := by
    by_contra h
    refine hn (hf.tLP_point hq.scale fun z hz => ?_)
    have hz' : ‖z - tx t x‖ ≺ₛ 1 := by
      have : ‖z - tx t x‖ ≲ₛ ‖z-y‖ + ‖y-tx t x‖ :=
        .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le_norm_sub_add_norm_sub ..))
      fgrow [this,hq.large,hz,hy]
    have hpt : z 0 - t ≲ₛ ‖z - tx t x‖ :=
      .of_abs_le (.of_forall (by
        intro
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (z-tx t x) 0))
    have hps : ‖sp z - x‖ ≲ₛ ‖z - tx t x‖ :=
      .of_le (.of_forall (norm_nonneg _)) (.of_forall (by
        intro
        rw [show sp z - x = sp z - sp (tx t x) by rw [sp_tx]]
        exact norm_sp_le (z-tx t x)))
    by_cases hn : Ev (wire c j f z ≠ 0)
    swap
    · exact .of_zero ((Classical.byContradiction fun h' => hn (ev_not.mpr h') :
        Ev (wire c j f z = 0)).mono fun hz => norm_eq_zero.mpr hz)
    exfalso
    apply h
    refine (wire_reach hc j z ?_ hn).near hc (by fgrow [hpt,hz']) (by fgrow [hps,hz'])
    have h1 : Ev (|z 0-t| < 1/4) := by fgrow [hpt,hz']
    filter_upwards [ht,h1] with _ ht h1
    rcases abs_lt.mp h1 with ⟨_,_⟩
    exact abs_lt.mpr (by constructor <;> linarith [ht.1,ht.2])

end

/-! ## Bands -/

def bins (n : ℝ) : Finset ℕ :=
  (blocks n).filter (fun i => n ^ (0.05:ℝ) ≤ 2^i)

section

variable [Freq] {p : Hy ℝ}

theorem small_p (hp : Range p) : p ≺ₛ N ^ 3 := by
  fgrow [hp.2.2, freq_hints.1, freq_hints.2]

theorem bins_subset : Ev (bins N ⊆ blocks N) :=
  .of_forall (by intro; exact Finset.filter_subset ..)

theorem bins_card : Nat.cast (bins N).card ≲ₛ 1 :=
  blocks_subset_card bins_subset

theorem bins_hit (hp : Range p) (i : Hy ℕ) (hi : Ev (i ∈ blocks N)) (hq : p ≲ₛ 2^i) :
    Ev (i ∈ bins N) := by
  have hb : Ev (N^(0.05:ℝ) ≤ 2^i) := by
    have : Ev (0 < (2:ℝ)^i) := .of_forall (by intro; positivity)
    fgrow [hp.2.1,hq,this,freq_hints.1,freq_hints.2]
  filter_upwards [hi,hb] with _ hi hb using Finset.mem_filter.mpr ⟨hi,hb⟩

theorem range_high (hp : Range p) : High p :=
  ⟨hp.1, by fgrow [hp.2.1,freq_hints.1,freq_hints.2],
    by fgrow [hp.2.2,freq_hints.1,freq_hints.2]⟩

theorem bin_high {i : Hy ℕ} (hi : Ev (i ∈ bins N)) : High (2^i) := by
  have h := block_scale (hi.mono fun hi => (Finset.mem_filter.mp hi).1)
  have hl : N ^ (0.05:ℝ) ≲ₛ 2^i :=
    .of_le (freq_hints.1.mono fun hn => Real.rpow_nonneg hn.le _)
      (hi.mono fun hi => (Finset.mem_filter.mp hi).2)
  exact ⟨h.pos, by fgrow [hl,freq_hints.1,freq_hints.2], h.upper⟩

end

/-! ## Bookkeeping for the solved field and its defect -/

section

variable [Freq] {I : Hy Type}

structure DuoPay (τ : Tariff subpow I) (d : Hy Core) (p : Hy ℝ)
    (u f : Family (I → CField)) (A : Hy ℝ) : Prop where
  cost : τ.CBill True p u A
  error : τ.CBill True p (fun i => lhs d (u i) - f i) A

namespace DuoPay

variable {τ : Tariff subpow I} {d : Hy Core} {p q A : Hy ℝ}
  {f g u : Family (I → CField)}

theorem congr (h : DuoPay τ d p u f A) {u' f' : Family (I → CField)}
    (eu : Ev (u = u')) (ef : Ev (f = f')) :
    DuoPay τ d p u' f' A := by
  refine ⟨h.cost.congr eu,h.error.congr ?_⟩
  filter_upwards [eu,ef] with _ hu hf
  rw [hu,hf]

theorem hsum {J : Hy Type} [Testable J] {s : Family (Finset J)}
    {v a : Family (J → I → CField)}
    (hp : Scale p) (ha : Tame A) (hs : Nat.cast s.card ≲ₛ 1)
    (h : ∀ j : Family J, Ev (j ∈ s) → DuoPay τ d p (v j) (a j) A) :
    DuoPay τ d p (∑ j ∈ s, v j) (∑ j ∈ s, a j) A := by
  refine ⟨.hsum hp ha hs
    (fun j hj => (h j hj).cost), ?_⟩
  refine (Tariff.CBill.hsum (f := fun j i => lhs d (v j i) - a j i) hp ha hs (fun j hj => (h j hj).error)).congr ?_
  refine .of_forall (funext fun i => ?_)
  simp only [Finset.sum_apply, Finset.sum_sub_distrib]
  congr 1
  exact (map_sum (lhsL ℝ d) (fun j => v j i) s).symm

theorem close (h : DuoPay τ d q u f (A/q)) (hp : Scale p) (hq : High q) (he : q ≐ₛ p) :
    DuoPay τ d p u f (A/p) :=
  have w : Widen True q True p := ⟨hp, he.1, fun _ _ => ⟨trivial,hq,he.2⟩⟩
  ⟨(h.cost.freq w).adjust (by fgrow [he]),(h.error.freq w).adjust (by fgrow [he])⟩

variable [PacketAPI]

theorem swap {B : Hy ℝ} (h : DuoPay τ d p u f A)
    (hf : τ.CBill True p f B) (hg : τ.CBill True p g B)
    (he : ∀ i : Family I, f i ≋ g i) :
    DuoPay τ d p u g A := by
  have ht : τ.CBill True p (f-g) A :=
    (Tariff.CBill.zero h.cost.scale h.cost.tame).fuzz
      (fun i => ((hf.sub hg).low i).reg) (fun i => by
        intro x
        simp only [Pi.zero_apply,Pi.sub_apply,dist_zero_left]
        exact (he i).norm_sub x)
  exact ⟨h.cost, (h.error.add ht).congr (.of_forall (funext fun i => sub_add_sub_cancel ..))⟩

theorem far [Later] {B : Hy ℝ} (h : DuoPay τ d q u f A) (hd : Background d)
    (hp : Scale p) (hb : Tame B)
    (hu : ∀ i : Family I, u i ≋ 0) (hf : ∀ i : Family I, f i ≋ 0) :
    DuoPay τ d p u f B := by
  have hz : τ.CBill True p (0 : Family (I → CField)) B := .zero hp hb
  refine ⟨hz.fuzz (fun i => (h.cost.low i).reg) (fun i => (hu i).symm),
    hz.fuzz (fun i => (h.error.low i).reg) (fun i => ?_)⟩
  have he := (Nudge.refl d).lhs hd hd (hu i) (h.cost.low i).reg (hz.low i).reg
  simpa only [lhs_zero,sub_self,Pi.zero_apply] using (he.sub (hf i)).symm

end DuoPay
end

/-! ## Sum over bands -/

section

variable [Data] [Duhamel]

def rowSolver (c : Chart) (R n : ℝ) (d : Core) (j : ℤ) (r : Choices) :
    CField →ₗ[ℝ] CField :=
  ∑ i ∈ bins n, let p := (2:ℝ)^i
    (patchOne R c p d j (r p d j)).comp ((tLP p).comp (wire c j))

theorem row_eq (c : Chart) (R n : ℝ) (d : Core) (j : ℤ) (r : Choices) (f : CField) :
    rowSolver c R n d j r f = ∑ i ∈ bins n,
      patchOne R c (2^i) d j (r (2^i) d j) (tLP (2^i) (wire c j f)) := by
  simp only [rowSolver,LinearMap.sum_apply,LinearMap.comp_apply]

theorem row_out {c : Chart} (hc : c.Works) (R n : ℝ) (d : Core) (j : ℤ) (r : Choices) (f : CField)
    (x : T) (hx : j ∉ c.rowsAt x) :
    rowSolver c R n d j r f x = 0 := by
  rw [row_eq, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => patchOne_out _ hc _ _ _ _ _ _ (hc.mem_rowsAt.not.mp hx)

theorem row_real (c : Chart) (R n : ℝ) (d : Core) (j : ℤ) (r : Choices) (f : CField) :
    star (rowSolver c R n d j r f) = rowSolver c R n d j r f := by
  simp only [row_eq, star_sum, patchOne_real]

theorem row_echo [API] {c : Chart} (hc : c.Works) (R n : ℝ) (d : Core) (j k : ℤ)
    {r : Choices} (hr : ∀ p d j k, r p (scroll k d) j = r p d (j+k)) (f : CField) :
    rowSolver c R n (scroll k d) j r (scroll k f) =
      scroll k (rowSolver c R n d (j+k) r f) := by
  simp only [row_eq,wire_echo,hr, patchOne_echo _ hc, map_sum]

end

theorem tLP_real (q : ℝ) (f : CField) :
    star (tLP q f) = tLP q (star f) :=
  (tLP_map q (starLinearEquiv ℝ).toLinearMap f).symm

def Tracks [Freq] [Data] (c : Hy Chart) (d : Hy Core) (r : Hy Choices) : Prop :=
  ∀ {p : Hy ℝ}, High p → ∀ j : Hy ℤ, KitSite c p d j (r p d j)

def Paired [Freq] (d d' : Hy Core) (r : Hy Choices) : Prop :=
  ∀ {p : Hy ℝ}, High p → ∀ j : Hy ℤ,
    (r p d j).E ≋ (r p d' j).E ∧ (r p d j).V ≋ (r p d' j).V

section

variable [Freq] [Later] [Data] [API] [Link] [CenterAPI]
  [HardAPI] [PacketAPI] [Duhamel] [DuhamelAPI] [BridgeAPI]
  {c : Hy Chart} {p q A : Hy ℝ} {d d' : Hy Core} {r : Hy Choices}

theorem Tracks.row_stable (hc : Valid c) (h : Tracks c d r) (h' : Tracks c d' r)
    (hn : Nudge d d') (he : Paired d d' r) (hp : Scale p)
    {f f' : Hy CField} (hf : CLow p f) (hf' : CLow p f') (hff : f ≋ f')
    (j : Hy ℤ) :
    rowSolver c K N d j r f ≋ rowSolver c K N d' j r f' := by
  simp only [row_eq]
  refine Fuzz.hsum (bins_card.mono subpow_le_poly) (fun i hi => ?_)
  have hq := bin_high hi
  have g := wire_reg hc j hp hf
  have g' := wire_reg hc j hp hf'
  exact (h hq j).patch_stable (h' hq j) hn (he hq j).1 (he hq j).2
    ((g.bundle_tLP hq.scale).packet trivial hq) ((g'.bundle_tLP hq.scale).packet trivial hq)
    ((wire_fuzz hc j hff).tLP g g' hq.pos)

variable [SymbolAPI] [TravelAPI] [SliceFeeAPI] [LPAPI]
  {I : Hy Type} [Testable I] {τ : Tariff subpow I}
  {f : Family (I → CField)}

theorem Tracks.bin_pay (hc : Valid c) (h : Tracks c d r) (hq : High q) (ht : τ.IsReal)
    (hf : τ.CBill True p f A) (hr : ∀ i : Family I, Ev (star (f i) = f i)) (j : Hy ℤ) :
    DuoPay τ d p (fun i => patchOne K c q d j (r q d j) (tLP q (wire c j (f i))))
      (fun i => see c j (tLP q (wire c j (f i)))) (A/p) := by
  have g := wire_bill hc j hf
  have b := h hq j
  have t := g.tLP hq.scale
  have k := b.patch_bill ht t
    (fun i => wire_signal hc j (g.low i).reg hq)
    (fun i => (hr i).mono fun he => by rw [tLP_real,wire_star,he])
  by_cases he : q ≐ₛ p
  · exact DuoPay.close ⟨k.1,k.2⟩ hf.scale hq he
  have hz (i : Family I) := (g.bundle i).tLP_fuzz hf.scale hq.scale
    (fun e => he ⟨e.1,e.2 trivial⟩)
  refine DuoPay.far ⟨k.1,k.2⟩ b.bg hf.scale (hf.tame.div hf.scale.tame) (fun i => ?_) (fun i => ?_)
  · have hp := (t.bundle i).packet trivial hq
    simpa only [map_zero] using b.patch_stable b (.refl _) (.refl _) (.refl _) hp
      (show Packet q 0 from .zero) (hz i)
  · exact (see_fuzz hc j (hz i)).trans (.of_eq (.of_forall (funext fun x => smul_zero _)))

theorem Tracks.row_pay (hc : Valid c) (h : Tracks c d r) (hp : Range p) (ht : τ.IsReal)
    (hf : τ.CBill True p f A) (hr : ∀ i : Family I, Ev (star (f i) = f i)) (j : Hy ℤ) :
    DuoPay τ d p (fun i => rowSolver c K N d j r (f i)) (fun i => bit j (f i)) (A/p) := by
  have g := wire_bill hc j hf
  let a : Family (I → CField) := fun i =>
    see c j (∑ k ∈ bins N, tLP (2^k) (wire c j (f i)))
  have hy : DuoPay τ d p (fun i => rowSolver c K N d j r (f i)) a (A/p) := by
    refine (DuoPay.hsum
      (v := fun k i => patchOne K c (2^k) d j (r (2^k) d j) (tLP (2^k) (wire c j (f i))))
      (a := fun k i => see c j (tLP (2^k) (wire c j (f i))))
      hf.scale (hf.tame.div hf.scale.tame) bins_card
      (fun k hk => h.bin_pay hc (bin_high hk) ht hf hr j)).congr ?_ ?_
    · exact .of_forall (funext fun i => by rw [Finset.sum_apply,row_eq])
    · exact .of_forall (funext fun i => funext fun x => by
        simp only [a, Finset.sum_apply, see, Finset.smul_sum])
  have hz := hy.swap (see_bill hc j (g.sum_tLP bins_subset)) (see_bill hc j g)
    (fun i => see_fuzz hc j ((g.bundle i).reconstruct hf.scale (small_p hp)
      bins_subset (fun k hk _ hk' => bins_hit hp k hk (hk' trivial))))
  refine hz.congr (.of_forall rfl) ?_
  filter_upwards [hc.works,lit hc] with _ hc hl using funext fun _ => see_wire hc hl ..

end

/-! ## Global sum -/

section

variable [Data] [Duhamel]

def whole (c : Chart) (R n : ℝ) (d : Core) (r : Choices) : CField →ₗ[ℝ] CField where
  toFun f x := ∑ j ∈ c.rowsAt x, rowSolver c R n d j r f x
  map_add' _ _ := funext fun _ => by simp only [map_add,Pi.add_apply,Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ => by
    simp only [map_smul,RingHom.id_apply,Pi.smul_apply,Finset.smul_sum]

theorem whole_eq (c : Chart) (R n : ℝ) (d : Core) (r : Choices) (f : CField) (x : T) :
    whole c R n d r f x = ∑ j ∈ c.rowsAt x, rowSolver c R n d j r f x := rfl

theorem whole_real (c : Chart) (R n : ℝ) (d : Core) (r : Choices) (f : CField) :
    star (whole c R n d r f) = whole c R n d r f := by
  funext x
  rw [Pi.star_apply,whole_eq,star_sum]
  exact Finset.sum_congr rfl fun j _ => congrFun (row_real c R n d j r f) x

theorem whole_echo [API] {c : Chart} (hc : c.Works) (R n : ℝ) (d : Core) (k : ℤ)
    {r : Choices} (hr : ∀ p d j k, r p (scroll k d) j = r p d (j+k)) (f : CField) :
    whole c R n (scroll k d) r (scroll k f) = scroll k (whole c R n d r f) := by
  funext x
  simp only [whole_eq, row_echo hc _ _ _ _ _ hr, scroll_apply]
  exact Finset.sum_equiv (Equiv.addLeft k)
    (fun j => (hc.add_mem_rowsAt k j x).symm) (fun j _ => by rw [add_comm]; rfl)

theorem whole_germ {c : Chart} (hc : c.Works) (R n : ℝ) (d : Core) (r : Choices) (f : CField)
    {x : T} (hx : x ≠ 0) {s : Finset ℤ} (hs : c.rowsAt x ⊆ s) :
    whole c R n d r f =ᶠ[𝓝 x] ∑ j ∈ s, rowSolver c R n d j r f := by
  filter_upwards [hc.rows_near hx] with y hy
  rw [whole_eq, Finset.sum_apply]
  exact Finset.sum_subset (hy.trans hs) fun j _ hj => row_out hc _ _ _ _ _ _ _ hj

end

theorem bit_sum {c : Chart} (hc : c.Works) (hl : Lit c) {f : CField} (hf : f 0 = 0)
    (x : T) {s : Finset ℤ} (hs : c.rowsAt x ⊆ s) :
    (∑ j ∈ s, bit j f) x = f x := by
  have hx : Function.support (fun j => bit j f x) ⊆ (s : Set ℤ) :=
    fun j hj => hs (hl.rows hc j x (bit_band hj))
  rw [Finset.sum_apply, ← finsum_eq_sum_of_support_subset _ hx]
  exact (putSpots_finsum (fun j => spot j f) x).symm.trans (congrFun (putSpots_spot hf) x)

theorem spot_same {u v : CField} (k : ℤ)
    (h : ∀ x, dy (-k) x ∈ spotBand → u x = v x) :
    spot k u = spot k v := by
  funext y
  simp only [spot,look_apply]
  by_cases hy : spotIn (wrap y) = 0
  · simp only [hy,zero_smul]
  rw [h _ (by rw [dy_neg_dy]; exact support_spotIn hy)]

theorem DuoPay.localize [Freq] {p A : Hy ℝ} {d : Hy Core}
    {I : Hy Type} [Testable I] {τ : Tariff subpow I} {u f : Family (I → CField)}
    (hu : ∀ i : Family I, Ev (u i 0 = 0)) (hf : ∀ i : Family I, Ev (f i 0 = 0))
    (h : ∀ k : Hy ℤ, ∃ v g : Family (I → CField), DuoPay τ d p v g A ∧
      ∀ i : Family I, Ev (∀ x, dy (-k) x ∈ spotBand →
        v i =ᶠ[𝓝 x] u i ∧ g i x = f i x)) :
    DuoPay τ d p u f A := by
  constructor
  · refine .of_spot hu fun k => ?_
    obtain ⟨v,g,hb,he⟩ := h k
    exact (hb.cost.spot k).congr (Pay.family_ext fun i => (he i).mono fun he =>
      spot_same k fun x hx => (he x hx).1.self_of_nhds)
  · refine .of_spot (fun i => (hf i).mono fun h => by rw [Pi.sub_apply,lhs_origin,h,sub_self])
      fun k => ?_
    obtain ⟨v,g,hb,he⟩ := h k
    exact (hb.error.spot k).congr (Pay.family_ext fun i => (he i).mono fun he =>
      spot_same k fun x hx => by
        rw [Pi.sub_apply,Pi.sub_apply,lhs_apply,lhs_apply,jPhys_congr (he x hx).1,(he x hx).2])

section

variable [Freq] [Later] [Data] [API] [Link] [CenterAPI] [HardAPI] [PacketAPI]
  [Duhamel] [DuhamelAPI] [BridgeAPI]
  {c : Hy Chart} {p A : Hy ℝ} {d d' : Hy Core} {r : Hy Choices}

theorem Tracks.whole_stable (hc : Valid c) (h : Tracks c d r) (h' : Tracks c d' r)
    (hn : Nudge d d') (he : Paired d d' r) (hp : Scale p)
    {f f' : Hy CField} (hf : CLow p f) (hf' : CLow p f') (hff : f ≋ f') :
    whole c K N d r f ≋ whole c K N d' r f' := by
  intro x
  simp only [whole_eq,dist_eq_norm, ← Finset.sum_sub_distrib]
  exact tiny_norm_hsum ((hc.rows_sub x).mono subpow_le_poly) fun j _ =>
    (h.row_stable hc h' hn he hp hf hf' hff j).norm_sub x

variable [SymbolAPI] [TravelAPI] [SliceFeeAPI] [LPAPI]

theorem Tracks.whole_pay {I : Hy Type} [Testable I] {τ : Tariff subpow I} {f : Family (I → CField)}
    (hc : Valid c) (h : Tracks c d r) (hp : Range p) (ht : τ.IsReal)
    (hf : τ.CBill True p f A) (hr : ∀ i : Family I, Ev (star (f i) = f i)) :
    DuoPay τ d p (fun i => whole c K N d r (f i)) f (A/p) := by
  refine DuoPay.localize (fun i => hc.works.mono fun h => by
    rw [whole_eq,h.rowsAt_zero,Finset.sum_empty]) (fun i => (hf.bundle i).at_zero) fun k => ?_
  refine ⟨_,_,DuoPay.hsum (v := fun j i => rowSolver c K N d j r (f i))
    (a := fun j i => bit j (f i)) hf.scale (hf.tame.div hf.scale.tame)
    (hc.window_sub k) (fun j _ => h.row_pay hc hp ht hf hr j), fun i => ?_⟩
  filter_upwards [hc.works, lit hc, hc.window_spot, (hf.bundle i).at_zero]
    with _ hc hl hw hf x hx
  have hn : x ≠ 0 := fun he => (spotBand_region hx).1 (by rw [he,dy,smul_zero])
  rw [Finset.sum_apply,Finset.sum_apply]
  exact ⟨(whole_germ hc _ _ _ _ _ hn (hw x k hx)).symm, bit_sum hc hl hf x (hw x k hx)⟩

end

/-! ## Returning to real tensors -/

def clear : Ten ℂ →L[ℝ] Ten ℝ :=
  ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i)

def into : Ten ℝ →L[ℝ] Ten ℂ :=
  (injectVec ℂ).toContinuousLinearMap

section

variable [Data] [Duhamel]

def mend (c : Chart) (R n : ℝ) (d : Core) (r : Choices) :
    Tensor →ₗ[ℝ] Tensor where
  toFun f x := clear (whole c R n d r (injectField ℂ f) x)
  map_add' _ _ := funext fun _ => by simp only [map_add,Pi.add_apply]
  map_smul' _ _ := funext fun _ => by simp only [map_smul,RingHom.id_apply,Pi.smul_apply]

theorem mend_inc (c : Chart) (R n : ℝ) (d : Core) (r : Choices) (f : Tensor) :
    injectField ℂ (mend c R n d r f) = whole c R n d r (injectField ℂ f) := by
  funext x i
  exact Complex.conj_eq_iff_re.mp
    (congrFun (congrFun (whole_real c R n d r (injectField ℂ f)) x) i)

theorem mend_echo [API] {c : Chart} (hc : c.Works) (R n : ℝ) (d : Core) (k : ℤ)
    {r : Choices} (hr : ∀ p d j k, r p (scroll k d) j = r p d (j+k)) (f : Tensor) :
    mend c R n (scroll k d) r (scroll k f) = scroll k (mend c R n d r f) :=
  funext fun x => congrArg clear (congrFun (whole_echo hc R n d k hr (injectField ℂ f)) x)

end

section

variable [Freq] {p A : Hy ℝ} {I : Hy Type} {τ : Tariff subpow I} {f : Family (I → Tensor)}

theorem real_bill :
    τ.RBill True p f A ↔ τ.CBill True p (fun i => injectField ℂ (f i)) A :=
  ⟨fun h => ⟨h.scale, h.tame, fun i => (h.bundle i).map into, h.cost⟩,
   fun h => ⟨h.scale, h.tame, fun i => (h.bundle i).map clear, h.cost⟩⟩

variable [Later] [Data] [API] [Link] [CenterAPI] [HardAPI] [PacketAPI]
  [Duhamel] [DuhamelAPI] [BridgeAPI]
  {c : Hy Chart} {d d' : Hy Core} {r : Hy Choices}

theorem Tracks.mend_stable (hc : Valid c) (h : Tracks c d r) (h' : Tracks c d' r)
    (hn : Nudge d d') (he : Paired d d' r) (hp : Range p)
    {f f' : Hy Tensor} (hf : CPacket p f) (hf' : CPacket p f') (hff : f ≋ f') :
    mend c K N d r f ≋ mend c K N d' r f' :=
  fuzzy_map clear (h.whole_stable hc h' hn he (range_high hp).scale
    (hf.low.bundle.map into).low (hf'.low.bundle.map into).low (fuzzy_map into hff))

variable [SymbolAPI] [TravelAPI] [SliceFeeAPI] [LPAPI]

theorem Tracks.mend_pay [Testable I] (hc : Valid c) (h : Tracks c d r)
    (hp : Range p) (ht : τ.IsReal) (hf : τ.RBill True p f A) :
    τ.RBill True p (fun i => mend c K N d r (f i)) (A/p) ∧
    τ.RBill True p (fun i => lhs d (mend c K N d r (f i)) - f i) (A/p) := by
  have g := h.whole_pay hc hp ht (real_bill.mp hf) fun i =>
    .of_forall (funext fun x => funext fun j => Complex.conj_ofReal (f i x j))
  simp only [real_bill, map_sub, injectField_lhs, mend_inc]
  exact ⟨g.cost,g.error⟩

end

/-! ## Locality -/

theorem wire_local {c : Chart} (hc : c.Works) {j : ℤ} {f f' : CField}
    (hf : ∀ y, j ∈ c.rowsAt y → dy (-j) y ∈ spotBand → f y = f' y) :
    wire c j f = wire c j f' := by
  funext z
  rw [wire_at, wire_at]
  by_cases he : c.cut 0 (1/10) (wrap z) = 0
  · rw [he, zero_smul, zero_smul]
  let y := c.phys j (wrap z)
  have hy : j ∈ c.rowsAt y := by
    rw [hc.mem_rowsAt, hc.coords_phys]
    exact hc.cut_zone small_width he
  rw [strong_eq, strong_eq]
  suffices bit j f y = bit j f' y from congrArg (_ • ·) (congrArg (_ • ·) this)
  by_cases h : dy (-j) y ∈ spotBand
  · rw [bit_eq, bit_eq, hf y hy h]
  · exact (not_imp_comm.mp bit_band h).trans (not_imp_comm.mp bit_band h).symm

theorem mend_private [Data] [Duhamel] [API] [HingeAPI]
    {s : Chart → Choices} (hs : WheelPlan s) (R n : ℝ) {c : Chart} (hc : c.Works) :
    Private c (fun d => mend c R n d (s c)) where
  scroll _ _ := mend_echo hc _ _ _ _ (hs.scroll c)
  nearby {d d' f f' x} hf hd := by
    refine congrArg clear ?_
    rw [whole_eq, whole_eq]
    refine Finset.sum_congr rfl fun j hj => congrFun ?_ x
    have hw : wire c j (injectField ℂ f) = wire c j (injectField ℂ f') :=
      wire_local hc fun y hy h => congrArg (injectVec ℂ) (hf j hj y hy h)
    rw [row_eq, row_eq, ← hw]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases e : ∀ y, j ∈ c.rowsAt y → dy (-j) y ∈ spotBand → f y = 0
    · have hz : wire c j (injectField ℂ f) = wire c j 0 := by
        refine wire_local hc fun y hy h => ?_
        change injectVec ℂ (f y) = 0
        rw [e y hy h, map_zero]
      rw [hz, map_zero, map_zero, map_zero, map_zero]
    · push Not at e
      obtain ⟨z,hz,hb,hn⟩ := e
      have hi := hd j hj z hz hb hn
      rw [patchOne_eq, patchOne_eq, hs.rows hc _ hi,
        HingeAPI.local_frame hc _ hi (fun _ _ => rfl)]

/-! ## Solver assembly -/

/-- The high-frequency solver from the jet parametrix. -/
public theorem makeSolverExplicit [Data] [API] [Link] [CenterAPI] [HardAPI] [PacketAPI]
    [Duhamel] [DuhamelAPI] [BridgeAPI] [SymbolAPI] [TravelAPI] [SliceFeeAPI] [LPAPI]
    [HingeAPI] : SolverExplicit where
  solve := by
    obtain ⟨s, hs⟩ := Link.wheel
    refine ⟨fun n c d => mend c (n^100) n d (s c), ?_, fun n c => mend_private hs _ n⟩
    intro _ _ c P hc h
    have site {d : Hy Core} (hd : Ev (d ∈ P)) : Tracks c d (s c) :=
      have g := h d hd
      fun hp j => ⟨g.1,hp,g.2,hs.turns hc hp g.1 j⟩
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [hc.works] with _ hc d k f using mend_echo hc _ _ _ _ (hs.scroll c) f
    · exact fun hd => Tracks.mend_pay hc (site hd)
    · intro d d' p f f' hd hd' hn hp
      exact Tracks.mend_stable hc (site hd) (site hd') hn
        (fun hq => hs.nudge hc hq (h d hd).1 (h d' hd').1 hn) hp

public theorem makeSolver [SolverExplicit] : Solver where
  solver hc h := by
    obtain ⟨_,r,_⟩ := SolverExplicit.solve
    exact ⟨_, r hc h⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.Wave.makeStitches
  SmoothBranching.Stat.D.Wave.makeSolverExplicit SmoothBranching.Stat.D.Wave.makeSolver

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave
