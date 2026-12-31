module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Evolution
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignUnitGrade
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev

/-!
# Principal symbol at infinity and the endpoint estimate

This file verifies the microlocal transfer argument for the high-frequency
parametrix on a patch. It is the weak-sequence version of the contraction
estimate from Egorov and flux.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Chart Cyl Micro Ultra Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Micro.FastC
sb_fix_matrix

local notation "ℬ" => Budget.base
section
open scoped RealArith
local notation "gain" => (198/100:ℝ)
private abbrev I := Icc (0:ℝ) 1

/-- Convergence of homogeneous symbols. -/
abbrev Lag {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (m : ℝ) (a : Hy (Phase → E)) (a₀ : Phase → E) :=
  HTends uf k m @a a₀

namespace Lag

variable {k : ℕ} {m : ℝ} {a : Hy Sym} {a₀ : Sym}

lemma exterior (h : Lag k m a a₀) : ExteriorSym ℬ m a :=
  h.unitGrade.exterior

lemma jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Hy (Phase → E)} {b₀ : Phase → E} (h : Lag k m b b₀) :
    HighJet ℬ 1 0 m k b :=
  h.unitGrade.jet

lemma jet₂ (h : Lag 2 m a a₀) :
    HighJet ℬ (199/200) (1/200) m 2 a :=
  (jet h).weaken (by rarith) (by rarith)

lemma space_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} {f : Hy (V 4 → E)}
    (h : UnitGrade b k 0 (fun z => f z.1))
    (x : Hy (V 4)) : JetAt b k 1 f x := by
  have hx : JetAt b k 1 (fun y => -x + y) x := .comp_add_left (-x) (.id (by simp; exact .const _))
  simp only [neg_add_eq_sub] at hx
  simpa only [Real.rpow_zero] using h.test (w := fun y => (y,1)) (u := x)
    (.of_forall one_ne_zero) hx (by simp; exact .zero)

lemma space {f : V 4 → CM} (hp : TPer f) (hc : ContDiff ℝ ∞ f) :
    ProxySym ℬ 0 (fun z => f z.1) :=
  ⟨0, le_rfl, by rarith,
    SymOn.position le_rfl (fun _ => .of_forall hp)
      (fun x _ _ => space_jet
        (HClass.space hp (hc.of_le (WithTop.coe_le_coe.mpr le_top))).unitGrade x)⟩

lemma path {a : ℝ → Sym} (h : HPath univ k m a)
    {t : ℝ} {i : Hy ℝ} (hi : Near (𝓝 t) i) : Lag k m (a i) (a t) :=
  h.htends hi trivial (.of_forall (fun _ => trivial))

lemma tiny_near (h : Lag k m a a₀) {y : Phase} (hy : y.2 ≠ 0) {z : Hy Phase}
    (hz : Near (𝓝 y) z) : ‖a z - a₀ z‖ ≺₀ 1 := by
  have hm : Near (𝓝 0) (a z - a₀ z) := by
    have hu := h.tends hy
    simpa only [Near, sub_self] using! (hu.tendsto.comp (tendsto_id.prodMk hz.tendsto)).sub
      (hu.contDiffAt.continuousAt.tendsto.comp hz)
  exact fun ε hε => (Metric.tendsto_nhds.mp hm _ hε).mono fun _ hh => by simpa using hh.le

lemma tiny (h : Lag k m a a₀) (z : Hy Phase) (hz : 1 ≺ brk z.2) :
    ‖a z - a₀ z‖ ≺ brk z.2 ^ m := by
  rw [← Budget.strict_base] at hz
  let u : Hy Phase := (z.1, dir z.2)
  have hn := freq_ne_high hz
  obtain ⟨i, y, hy, hnear⟩ := exists_near_deckPhase_unit (z := u) (hn.mono fun hn => rad_dir hn)
  have ht := h.tiny_near (rad_pos_iff.mp (hy ▸ zero_lt_one)) hnear
  have hb := Budget.bound_base.mp (rad_brk_pow (rad_high hz).bound m).1
  have hm := hb.mul_little ht
  simp only [mul_one] at hm
  refine Little.strict ?_ (.of_forall (Real.rpow_pos_of_pos (brk_pos _) _).ne')
  refine Bound.trans_little (.of_ev_eq ?_) hm
  filter_upwards [h.eventually, hn] with _ g hn
  have hp := rad_pos_iff.mpr hn
  have hu : u.2 ≠ 0 := dir_eq_zero.not.mpr hn
  rw [g.deck hu i, h.base.deck hu i, ← norm_smul_of_nonneg
    (Real.rpow_nonneg hp.le _), smul_sub, ← g.dil hu hp, ← h.base.dil hu hp]
  simp [dilPhase, u]

private lemma cluster {i : Hy ℝ} (hi : Ev (i ∈ I)) : ∃ t ∈ I, Near (𝓝 t) i :=
  isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc (ultra.map @i)
    (le_principal_iff.mpr hi)

private lemma unit {a : ℝ → Sym} (h : HPath univ k m a) :
    ∃ C, ∀ i ∈ I, UnitBound k (a i) C := by
  obtain ⟨C, -, -, hc⟩ := Budget.base.uniform
    (fun y : ℝ × Phase × ℕ => y.1 ∈ I ∧ rad y.2.1.2 = 1 ∧ y.2.2 ≤ k)
    (fun y => ‖iteratedFDeriv ℝ y.2.2 (a y.1) y.2.1‖) (fun _ => 1)
    (fun y hy => by
      obtain ⟨_, _, ht⟩ := cluster hy.left
      exact ((path h ht).unitGrade.2 y.2.1 hy.right.left).iter hy.right.right)
  obtain ⟨n, hc⟩ := hc.exists_point
  exact ⟨@C n, fun i hi z hz j hj => by simpa using hc (i,z,j) ⟨hi,hz,hj⟩⟩

end Lag

/-! ## Ghost calculus -/

/-- Operator of order `m` with the indicated limiting principal symbol
on weak sequences, via raw symbols. -/
def Ghost (m : ℝ) (a : Sym) (A : Hy Endo) : Prop :=
  ∃ r : Hy Sym, Quant ℬ m (98/100) r A ∧ Lag 0 m r a

variable {m l s : ℝ}

namespace Ghost

variable {a b : Sym} {A B : Hy Endo} [QuantAPI]

lemma ord (h : Ghost m a A) : OrdOp ℬ m A := by
  obtain ⟨_, hq, _⟩ := h
  exact hq.ord

lemma id : Ghost 0 1 LinearMap.id :=
  ⟨_, Quant.lite Quant.id, HTends.const 1⟩

lemma add (ha : Ghost m a A) (hb : Ghost m b B) :
    Ghost m (a+b) (A+B) := by
  obtain ⟨_, h, h'⟩ := ha
  obtain ⟨_, k, k'⟩ := hb
  exact ⟨_, h.add k, h'.add k'⟩

lemma sub (ha : Ghost m a A) (hb : Ghost m b B) :
    Ghost m (a-b) (A-B) := by
  obtain ⟨_, h, h'⟩ := ha
  obtain ⟨_, k, k'⟩ := hb
  exact ⟨_, h.sub k, h'.sub k'⟩

lemma scale (ha : Ghost m a A) (z : ℂ) :
    Ghost m (z • a) (z • A) := by
  obtain ⟨_, h, h'⟩ := ha
  exact ⟨_, h.smul_const z, h'.const_smul z⟩

lemma comp (ha : Ghost m a A) (hb : Ghost l b B) :
    Ghost (m+l) (a*b) (A ∘ₗ B) := by
  obtain ⟨_, h, h'⟩ := ha
  obtain ⟨_, k, k'⟩ := hb
  exact ⟨_, h.comp k, h'.mmul k'⟩

lemma adj (ha : Ghost m a A) : Ghost m (star a) (adj A) := by
  obtain ⟨_, h, h'⟩ := ha
  exact ⟨_, h.adj, h'.conjTranspose⟩

lemma congr (ha : Ghost m a A) (hl : m = l) (hb : ∀ z, a z = b z) (e : Ev (A = B)) :
    Ghost l b B := by
  subst hl
  rw [← funext hb]
  obtain ⟨_, h, h'⟩ := ha
  exact ⟨_, h.congrOp e, h'⟩

def Ceiling (a : Sym) : Prop :=
  ∀ z : Phase, z.2 ≠ 0 → ∀ v, (star v ⬝ᵥ (a z *ᵥ v)).re ≤ 0

omit [QuantAPI] in
private lemma form_bound :
    ∃ C : ℝ, ∀ A B : CM, ∀ v, (star v ⬝ᵥ (B *ᵥ v)).re ≤ 0 →
      max 0 (star v ⬝ᵥ (A *ᵥ v)).re ≤ C * ‖A-B‖ * ‖v‖^2 := by
  let D : (Pol → ℂ) →L[ℝ] (Pol → ℂ) →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℝ ℝ))
  let F : CM →L[ℝ] (Pol → ℂ) →L[ℝ] Pol → ℂ := cmatVecL
  refine ⟨‖D‖ * ‖F‖, fun A B v h => max_le (by positivity) ?_⟩
  refine le_trans (le_sub_iff_add_le.mpr (add_le_of_nonpos_right h)) ?_
  rw [← Complex.sub_re, ← dotProduct_sub, ← Matrix.sub_mulVec]
  refine (Complex.re_le_norm _).trans ((D.le_opNorm₂ (star v) _).trans ?_)
  rw [norm_star]
  refine (mul_le_mul_of_nonneg_left (F.le_opNorm₂ (A-B) v) (by positivity)).trans ?_
  exact le_of_eq (by ring)

omit [QuantAPI] in
lemma high_ne {z : Hy Phase} (hz : 1 ≺[ℬ] brk z.2) : Ev (z.2 ≠ 0) :=
  (Budget.strict_base.mp hz).lt.mono fun h e => by rw [e, brk_zero] at h; exact lt_irrefl _ h

lemma upper (ha : Ghost (2*s) a A)
    {u : Hy Wave} (hx : WeakSeq ℬ s u) (hc : Ceiling a) :
    Within (energy A u) 0 := by
  apply Within.of_small
  simp only [energy, sub_zero]
  obtain ⟨r, hr, h⟩ := ha
  rw [← Budget.strict_base]
  refine hr.weak_upper le_rfl hx hx.bound ?_ (fun z hz v => ?_)
  · rw [show 2*s/2 = s by ring]
    exact hx.bound.fits
  obtain ⟨C, hC⟩ := form_bound
  rw [Budget.little_base]
  have ht := Lag.tiny h z (Budget.strict_base.mp hz)
  refine Bound.trans_little (Bound.of_le (.of_forall (le_max_left _ _))
    ((high_ne hz).mono fun hz => hC (r z) (a z) v (hc z hz v))) ?_
  exact ((Bound.rfl.const_mul C).trans_little ht.little).mul_bound Bound.rfl

end Ghost

/-! ## Computing Quant of the para-operator -/

private lemma Lag.quant [QuantAPI] {r : Hy Sym} {a : Sym} (h : Lag 1000 m r a) :
    Quant ℬ m gain r (requant r) :=
  ((quant_requant (Lag.exterior h) (by simpa using Lag.jet h)).gain _).lite

private lemma Lag.ghost [QuantAPI] {r : Hy Sym} {a : Sym} (h : Lag 1000 m r a) :
    Ghost m a (requant r) :=
  ⟨r, (Lag.quant h).gain _, h.of_le (Nat.zero_le _)⟩

namespace DiffOp

def Paint (p : ParaCfg 4) (a : Hy (V 4 → RM)) : Prop :=
  Quant ℬ 0 gain (fun z => cpx (a z.1)) (p.pmul (fun x => cpx (a x)))

/-- Hypotheses on paraproducts (here for high-order but finite coefficient
regularity). -/
structure Mold (D : Hy DiffOp) (p : ParaCfg 4) : Prop where
  a (i j) : Paint p (D.a i j)
  b (j) : Paint p (D.b j)

private lemma qMinus [QuantAPI] (i : Slot) :
    Quant ℬ 1 gain (minusD i) (-vdiffOp i) := by
  refine (Quant.neg (Quant.lite (Quant.vdiff i))).congrHigh (fun z _ => .of_forall ?_)
  simp [minusD, mul_smul]

private lemma pxMinus (i j : Slot) (z : Phase) : px i (minusD j) z = 0 := by
  let F : Phase →L[ℝ] CM := LinearMap.toContinuousLinearMap
    { toFun := minusD j
      map_add' := by simp [minusD, add_smul]
      map_smul' := by intro r u; simp [minusD, mul_smul, smul_comm r] }
  change fderiv ℝ F z _ = 0
  rw [F.fderiv]
  change minusD _ _ = _
  simp [minusD]

variable [QuantAPI] {D : Hy DiffOp} {D₀ : DiffOp} {p : ParaCfg 4}

private lemma qQuad (i j : Slot) :
    Quant ℬ 2 gain (quad i j) ((-vdiffOp i) ∘ₗ vdiffOp j) := by
  have h := (qMinus i).comp₂ (qMinus j) (Lag.jet₂ (minusD_hClass i).fixed)
    (Lag.jet₂ (minusD_hClass j).fixed)
  refine h.neg.order.congr (.of_forall ?_) (.of_forall ?_)
  · intro _
    funext z
    simp only [Pi.neg_apply, weylProd, pbracket, pxMinus, mul_zero, zero_mul, sub_self,
      Finset.sum_const_zero, smul_zero, add_zero]
    simp [minusD, quad]
    rw [smul_comm (z.2 j), ← mul_smul, Complex.I_mul_I, neg_one_smul, neg_neg,
      smul_comm (z.2 j), mul_smul]
  · simp

omit [QuantAPI] in
private lemma ev_diff (hd : Tends uf 2 @D D₀) :
    Ev (∀ i j, Differentiable ℝ (D.a i j)) := by
  refine eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
    (hd.a i j).eventually.mono fun k hk x => ?_))
  exact ((hk.cd (z := (x, 1)) one_ne_zero).comp x
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)

private def highQuad (D : DiffOp) (i j : Slot) : Sym :=
  weylProd (fun z => cpx (D.a i j z.1)) (quad i j)

private def lowD (D : DiffOp) (i : Slot) : Sym :=
  fun z => cpx (D.b i z.1) * minusD i z

lemma Mold.quant (h : Mold D p) (hd : Tends uf 2 @D D₀) :
    Quant ℬ 2 gain (D.top + D.sub) (D.op p) := by
  simp only [op_def]
  have : Quant ℬ 2 gain ((∑ i, ∑ j, highQuad D i j) + ∑ i, lowD D i)
      ((∑ i, ∑ j, p.pmul (fun x => cpx (D.a i j x)) ∘ₗ (-vdiffOp i) ∘ₗ vdiffOp j) +
      ∑ i, p.pmul (fun x => cpx (D.b i x)) ∘ₗ (-vdiffOp i)) := by
    refine Quant.add (Quant.sum (fun i _ => Quant.sum (fun j _ => ?_))) (Quant.sum (fun i _ => ?_))
    · exact (Quant.comp₂ (h.a i j) (qQuad i j) (Lag.jet₂ ((hd.a i j).map cpx))
        (Lag.jet₂ (quad_hClass i j).fixed)).order
    · exact ((Quant.gain (h.b i) (98/100)).comp ((qMinus i).gain _)).weaken
  refine this.congrHigh (fun z _ => (ev_diff hd).mono fun hh => ?_)
  simp only [Pi.add_apply, Finset.sum_apply, highQuad, weylProd, lowD, Finset.sum_add_distrib]
  rw [top_sum, sub_sum _ _ (fun i j => hh i j _), one_div, ← add_assoc]
  rfl

end DiffOp

/-- Two-term Weyl description via a splitting of operators. -/
def Split (m : ℝ) (a b : Hy Sym) (A : Hy Endo) : Prop :=
  ∃ F : Hy Endo, Quant ℬ m gain a F ∧ Quant ℬ (m-1) (98/100) b (A-F)

namespace Split

variable {a b r : Hy Sym} {A R : Hy Endo} [QuantAPI]

lemma of_quant (ha : Quant ℬ m gain (a+b) A) {a₀ b₀ : Sym}
    (ht : Lag 1000 m a a₀) (hs : Lag 1000 (m-1) b b₀) : Split m a b A := by
  have f := Lag.quant ht
  refine ⟨_, f, Quant.improve (m := m) (g := gain) ?_ (Lag.quant hs).high⟩
  simpa only [add_sub_cancel_left] using ha.sub f

lemma right (ha : Split m a b A) (hr : Quant ℬ l gain r R)
    (ja : HighJet ℬ (199/200) (1/200) m 2 a)
    (jr : HighJet ℬ (199/200) (1/200) l 2 r) :
    Quant ℬ (m+l) gain (weylProd a r + b*r) (A ∘ₗ R) := by
  obtain ⟨F,hf,h⟩ := ha
  have h₁ := hf.comp₂ hr ja jr
  have h₂ := h.comp (hr.gain _)
  refine (h₁.addLow h₂).congrOp (.of_forall ?_)
  intro _
  rw [LinearMap.sub_comp, add_sub_cancel]

lemma ghost (ha : Split m a b A) {a₀ : Sym} (ht : Lag 0 m a a₀) : Ghost m a₀ A := by
  obtain ⟨F,hf,h⟩ := ha
  exact ⟨a, (hf.gain _).perturb h.ord, ht⟩

end Split

/-! ## The nominal generator -/

def stamp (χ : V 4 → ℝ) (z : Phase) : CM := χ (wrap z.1) • 1

variable {χ : V 4 → ℝ} {k : ℕ}

lemma stamp_class (h : Mask χ) : HClass k 0 (stamp χ) :=
  ((mask_hClass h).smul (HClass.const 1)).order (by simp)

private lemma qCut [QuantAPI] (h : Mask χ) :
    Quant ℬ 0 gain (stamp χ) (cutOp χ) :=
  Quant.lite <| Quant.spaceMul <| Lag.space
    (tPer_wrapFun (fun x => χ x • 1))
    ((h.short.contDiff_wrap h.smooth).smul contDiff_const)

lemma Ghost.cut [QuantAPI] (h : Mask χ) :
    Ghost 0 (stamp χ) (cutOp χ) :=
  ⟨_, (qCut h).gain _, (stamp_class h).fixed⟩

lemma mask_local (h : Mask χ) {x : V 4} {r : ℝ} (he : χ =ᶠ[𝓝 (wrap x)] fun _ => r) :
    wrapFun χ =ᶠ[𝓝 x] fun _ => r := by
  obtain ⟨j, hj⟩ := exists_wrap_grid x
  have hn : ‖x + grid j‖ < 3/4 := by rw [hj]; exact (norm_wrap _).trans_lt (by rarith)
  rw [← hj] at he
  exact (h.short.wrap_ev hn).trans (he.comp_tendsto (tendsto_id.add_const _))

private lemma weyl_loc (a b : Sym) (z : Phase)
    (h : a =ᶠ[𝓝 z] (fun _ => 1) ∨ b =ᶠ[𝓝 z] fun _ => 0) :
    weylProd a b z = b z := by
  rcases h with h|h <;>
    simp [weylProd, pbracket, pξ, px, h.self_of_nhds, h.fderiv_eq]

private lemma weyl_stamp (w : ℕ) (f : Sym) (m : ℝ) :
    weylProd (stamp (η w)) (shell m (ν w) f) = shell m (ν w) f := by
  funext z
  apply weyl_loc
  by_cases h : wrap z.1 ∈ tsupport (ν w)
  · left
    exact ((mask_local (mask_η w) (η_on_ν h)).comp_tendsto continuous_fst.continuousAt).mono
      fun y (hy : η w (wrap y.1) = 1) => by simp [stamp, hy]
  · right
    have he := mask_local (mask_ν w) (notMem_tsupport_iff_eventuallyEq.mp h)
    exact (he.comp_tendsto continuous_fst.continuousAt).mono
      fun y (hy : ν w (wrap y.1) = 0) => by simp [shell, hy]

private lemma gen_eq {M : Model} {z : Phase} (h : M.D.top z * M.v z = M.p z • 1)
    (T : ℝ) :
    ((-Complex.I * T) • (weylProd M.D.top M.v + M.D.sub * M.v)) z =
      genSym (M.speed T) (M.growth T) z := by
  simp only [Pi.smul_apply, Pi.add_apply, Pi.mul_apply, weylProd, h, genSym, oscSym,
    Model.speed, Model.growth, Model.rate, generatorSub, smul_eq_mul, Complex.ofReal_mul]
  have hi : (2 * Complex.I)⁻¹ = -Complex.I / 2 := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination -Complex.I_mul_I
  rw [hi]
  simp only [← Complex.coe_smul]
  match_scalars
  · ring
  · linear_combination ((T:ℂ)/2)*Complex.I_mul_I
  · ring

private lemma qStamp [QuantAPI] {r : Hy Sym} {a : Sym} {w : ℕ}
    (h : Lag 1000 m r a) (e : Ev (weylProd (stamp (η w)) r = r)) :
    Quant ℬ m gain r (cutOp (η w) ∘ₗ requant r) :=
  let H := mask_η w
  (((qCut H).comp₂ (Lag.quant h) (Lag.jet₂ (stamp_class H).fixed)
    (Lag.jet₂ (h.of_le (by decide)))).congr e (.of_forall rfl)).order

abbrev Page.spd (P : Page) (c : Config) (e : Bool) : Phase → ℝ :=
  (P.model c).speed (c.time e)

abbrev Page.grow (P : Page) (c : Config) (e : Bool) : Sym :=
  (P.model c).growth (c.time e)

/-- Raw inputs needed for nominal calculus. -/
structure Scan (P : Hy Page) (P₀ : Page) (c : Config) : Prop where
  tracks : Page.Tracks uf 1001 @P P₀
  valid : c.Valid
  mold : DiffOp.Mold (P.diff c) c.para

variable {P : Hy Page} {P₀ : Page} {c : Config}

namespace Scan

variable (h : Scan P P₀ c)
include h

lemma spd (e) : Lag 1001 1 (P.spd c e) (P₀.spd c e) :=
  (h.tracks.p c).const_smul _

lemma grow (e) : Lag 1000 0 (P.grow c e) (P₀.grow c e) :=
  (h.tracks.model c).rate.const_smul _

variable [QuantAPI]

private lemma split :
    Split 2 (P.diff c).top (P.diff c).sub (P.L c 0) := by
  simp only [Page.L, Prod.fst_zero, add_zero]
  exact Split.of_quant (h.mold.quant ((h.tracks.of_le (by decide)).diff c))
    ((h.tracks.diff c).top.of_le (by decide)) ((h.tracks.diff c).sub.order (by rarith))

lemma ghost : Ghost 2 (P₀.diff c).top (P.L c 0) :=
  h.split.ghost ((h.tracks.diff c).top.of_le (by decide))

lemma gen (e) : SingleGen ℬ (P.spd c e) (P.grow c e) (P.gen c 0 e) := by
  have ht := h.tracks.diff c
  have hv := h.tracks.v c
  have v : Quant ℬ (-1) gain (P.v c) (P.Vop c 0) := by
    simp only [Page.Vop, Page.core, Prod.snd_zero, add_zero]
    exact qStamp (hv.of_le (by decide)) (.of_forall (weyl_stamp ..))
  refine ⟨?_, ?_, ?_⟩
  · simpa using Lag.jet ((h.spd e).of_le (show 3 ≤ 1001 by decide))
  · simpa using Lag.jet ((h.grow e).of_le (show 2 ≤ 1000 by decide))
  have main := h.split.right v (Lag.jet₂ (ht.top.of_le (by decide)))
    (Lag.jet₂ (hv.of_le (by decide)))
  refine ((main.smul_const _).congrHigh (fun z hz => ?_)).order
  filter_upwards [h.tracks.ev, Ghost.high_ne hz] with _ hp hz'
  exact gen_eq (M := P.model c) (Page.product hp hz') _

lemma leftOver : Ghost 0 (P₀.defect c) (P.leftOver c 0) := by
  have hp := h.tracks.post h.valid
  have w : Ghost (-2) (P₀.post c) (P.Wop c) :=
    ⟨_, (qStamp (hp.of_le (by decide)) (.of_forall (weyl_stamp ..))).gain _,
      hp.of_le (by decide)⟩
  have r := h.ghost.comp w
  rw [add_neg_cancel] at r
  exact Ghost.id.sub r

lemma sign (e) : Ghost 0 (fun z => P₀.sign c e z • 1) (P.signOp c e) := by
  have f := h.tracks.forward h.valid
  have g := Lag.ghost (((f.smul (HTends.const (1 : CM))).order (add_zero _)).of_le (by decide))
  cases e
  · refine (Ghost.id.sub g).congr rfl (fun z => ?_) (.of_forall rfl)
    simp [Page.sign, sub_smul]
  · exact g

lemma nominal [EgAPI] : Nominal P c where
  para := by simpa only [Page.L, Prod.fst_zero, add_zero] using h.ghost.ord
  v := (Lag.quant ((h.tracks.v c).of_le (by decide))).ord
  w := (Lag.quant ((h.tracks.post h.valid).of_le (by decide))).ord
  sign e := (h.sign e).ord
  crop := (Ghost.cut (mask_η _)).ord
  rate s e := by
    obtain ⟨M, hb, hm⟩ := (h.gen e).skew.energy s
    obtain ⟨C, hC⟩ := bound_one_iff.mp (Budget.bound_base.mp hb)
    refine ⟨2*|C|, by positivity, ?_⟩
    filter_upwards [hC, hm] with _ hc ⟨hM, hu⟩ u hf r hr
    rw [eb_meter, mul_assoc]
    gcongr
    refine (le_abs_self _).trans ((hu u hf).trans ?_)
    rw [hr.fits.energy_eq]
    exact mul_le_mul ((le_abs_self _).trans (hc.trans (le_abs_self _)))
      (pow_le_pow_left₀ (wnorm_nonneg ..) hr.wnorm_le _) (sq_nonneg _) (abs_nonneg _)

end Scan

/-! ## Transported tests -/

def radial (m : ℝ) (z : Phase) : CM := freqRad m z • 1

lemma ghostMeter [QuantAPI] (s : ℝ) : Ghost (2*s) (radial (2*s)) (meter s) :=
  ⟨_, (Quant.weightRad _).lite.gain _,
    ((HClass.freqRad _).smul (HClass.const 1)).fixed.order (add_zero _)⟩

/-- The classical transport problem. We keep the derivative as an
argument, and only impose the equations for nonzero frequencies. -/
structure Transport (P : Page) (c : Config) (e : Bool) (k : ℕ)
    (s d : ℝ) (a b : ℝ → Sym) : Prop where
  many : 1001 ≤ k
  obs : HPath univ k (2*s) a
  deriv : HPath univ k (2*s) b
  time (t : ℝ) (z : Phase) (hz : z.2 ≠ 0) :
    HasDerivAt (fun u => a u z) (b t z) t
  flux (t : ℝ) (z : Phase) (hz : z.2 ≠ 0) :
    hamFlux (P.spd c e) (P.grow c e) (a t) z + b t z = 0
  last (z : Phase) (hz : z.2 ≠ 0) : (P.last c s z)ᴴ * P.last c s z = a 1 z
  first : Ghost.Ceiling
    (star (P.first c s e) * a 0 * P.first c s e - (d^2) • radial (2*s))

namespace Transport

variable {e : Bool} {d : ℝ} {a b : ℝ → Sym}

private lemma exterior {z : Phase} (hz : z ∈ freqExterior 4) : z.2 ≠ 0 :=
  fun e => by change 1 < rad z.2 at hz; norm_num [e] at hz

private lemma continuous (ha : HPath univ k m a) :
    ContinuousOn (Function.uncurry a) (I ×ˢ freqExterior 4) :=
  fun _ hz => (ha.cd trivial (exterior hz.2)).continuousAt.continuousWithinAt

variable [QuantAPI]

private lemma maps (ha : HPath univ k (2*s) a) (hk : 1001 ≤ k) :
    MapsOn I (vsob s) (vsob (-s)) (fun t => requant (a t)) := by
  have h : ∀ i : Hy ℝ, Ev (i ∈ I) → BOp s (-s) (requant (a i)) := by
    intro i hi
    obtain ⟨t, -, ht⟩ := Lag.cluster hi
    exact .of_ord (Lag.quant ((Lag.path ha ht).of_le (by omega))).ord
  obtain ⟨_, _, _, h⟩ := EvValid.uniform_const (.of_forall (opGauge_valid ..)) (· ∈ I)
    (fun i => requant (a i)) 1 h
  obtain ⟨_, h⟩ := h.exists_point
  exact ⟨_, h⟩

private lemma movie (h : Transport P₀ c e k s d a b) :
    Movie s I (fun t => requant (a t)) (fun t => requant (b t)) :=
  ⟨entryDerivOn_requant isPreconnected_Icc (continuous h.obs) (continuous h.deriv)
    (fun _ _ _ hz => (h.time _ _ (exterior hz)).hasDerivWithinAt),
   maps h.obs h.many, maps h.deriv h.many⟩

private lemma ghostFlux [EgAPI] {r : Hy Sym} {a : Sym}
    (hs : Scan P P₀ c) (hr : Lag 1000 m r a) :
    Ghost m (hamFlux (P₀.spd c e) (P₀.grow c e) a)
      (energyFlux (P.gen c 0 e) (requant r)) := by
  refine ⟨_, (hs.gen e).flux (Lag.quant hr) ?_, ?_⟩
  · simpa using Lag.jet (hr.of_le (show 2 ≤ 1000 by decide))
  have hp := (hs.spd e).of_le (show 0+1 ≤ 1001 by decide)
  have hg := (hs.grow e).of_le (show 0 ≤ 1000 by decide)
  have hr₀ := hr.of_le (show 0 ≤ 1000 by decide)
  exact (((hp.hamApply (hr.of_le (by decide))).order (by rarith)).add
    ((hr₀.mmul hg).order (by rarith))).add ((hg.conjTranspose.mmul hr₀).order (by rarith))

variable [EgAPI] {u : Hy Wave}

private lemma zeroFlux (h : Transport P₀ c e k s d a b) (hs : Scan P P₀ c)
    {i j : Hy ℝ} (hi : Ev (i ∈ I)) (hd : i-j ≺ 1)
    (hu : Ev (Fits (vsob (s+1)) u)) (hw : WeakSeq ℬ s u) :
    Within (eb (P.gen c 0 e) (requant (a i)) u + energy (requant (b j)) u) 0 := by
  obtain ⟨t,-,ht⟩ := Lag.cluster hi
  have hj : Near (𝓝 t) j := by
    have hn : Near (𝓝 0) (i-j) :=
      Metric.tendsto_nhds.mpr fun ε hε => (hd.lt_mul hε).mono fun h => by simpa using h
    simpa only [Near, sub_zero, sub_sub_cancel] using ht.tendsto.sub hn.tendsto
  have hk := (Nat.le_succ 1000).trans h.many
  have ha := (Lag.path h.obs ht).of_le hk
  have hb := (Lag.path h.deriv hj).of_le hk
  refine (((ghostFlux (e := e) hs ha).add (Lag.ghost hb)).upper hw
    (fun z hz v => by simp [h.flux t z hz])).cong ?_ (.of_forall rfl)
  have mg := (BOp.of_ord (a := s+1) (b := s) (hs.gen e).ord).maps
  have ma := (BOp.of_ord (a := s+1) (b := -s) (Lag.quant ha).ord).maps
  filter_upwards [hu, mg, ma] with _ hu mg ma
  rw [energy_add, energyFlux, energy_add]
  unfold eb energy
  simp only [LinearMap.comp_apply]
  rw [mg.pair_adj hu (by simpa only [vsob_neg] using ma.ap hu), add_comm (pair _ _).re]

lemma compare (h : Transport P₀ c e k s d a b) (hs : Scan P P₀ c)
    {Δ : Hy Change} (ht : Tested P c k s Δ) (hw : WeakSeq ℬ s u) :
    Within (energy (requant (a 1)) (evolve (P.gen c Δ e) 1 u))
      (energy (requant (a 0)) u) := by
  have ok := (ht.active hs.nominal).ok e
  have lo := (ht.below hs.nominal).ok e
  obtain ⟨τ,hτ,hp,hc⟩ := ht
  refine ok.movie lo h.movie ?_ hτ (fun _ _ hi _ hd _ => h.zeroFlux hs hi hd) hw
  obtain ⟨C,hC⟩ := Lag.unit h.obs
  have tiny : C*τ ≺ 1 := (Bound.rfl.const_mul C).trans_strict hτ
  filter_upwards [hc, hp, tiny.lt] with _ ck hp hz i hi
  apply (ck.tests e).transport _
  · exact (Lag.path h.obs (show Near (𝓝 i) i from tendsto_const_nhds)).base
  · apply (hC i hi).mono
    rw [← one_div, le_div_iff₀ hp]
    rw [abs_one] at hz
    exact (le_abs_self _).trans hz.le

end Transport

namespace Ghost

variable {a b : Sym} {A B : Hy Endo} {u : Hy Wave} [QuantAPI]

def pull (A B : Endo) : Endo := Micro.adj B ∘ₗ A ∘ₗ B

lemma pulled (ha : Ghost m a A) (hb : Ghost 0 b B) :
    Ghost m (star b * a * b) (pull A B) := by
  simpa only [pull, mul_assoc, add_zero, zero_add] using hb.adj.comp (ha.comp hb)

lemma fits (hb : Ghost 0 b B) (hu : Ev (Fits (vsob s) u)) :
    Ev (Fits (vsob s) (B u)) :=
  let h : BOp s s B := .of_ord hb.ord
  (h.maps.and hu).mono fun ⟨h,h'⟩ => h.ap h'

lemma pull_energy (ha : Ghost (2*s) a A) (hb : Ghost 0 b B)
    (hu : Ev (Fits (vsob s) u)) :
    Ev (energy A (B u) = energy (pull A B) u) := by
  have abar : BOp s (-s) A := .of_ord ha.ord
  have bbar : BOp s s B := .of_ord hb.ord
  filter_upwards [abar.maps, bbar.maps, hu] with _ h k hu
  unfold energy pull
  rw [LinearMap.comp_apply, LinearMap.comp_apply, k.pair_adj hu]
  simpa only [vsob_neg] using h.ap (k.ap hu)

lemma compare (ha : Ghost (2*s) a A) (hb : Ghost (2*s) b B)
    (hu : WeakSeq ℬ s u) (hc : Ceiling (a-b)) :
    Within (energy A u) (energy B u) := by
  intro ε hε
  refine ((ha.sub hb).upper hu hc ε hε).mono fun h => ?_
  simp only [energy] at *
  rw [LinearMap.sub_apply, pair_sub_right, Complex.sub_re, zero_add] at h
  rw [add_comm]
  exact sub_le_iff_le_add.mp h

lemma compare_meter (ha : Ghost (2*s) a A) (hb : Ghost 0 b B)
    (hu : WeakSeq ℬ s u) {d : ℝ} (hc : Ceiling (star b * a * b - (d^2) • radial (2*s))) :
    Within (energy A (B u)) ((d * wnorm (vsob s) u)^2) := by
  have h := ghostMeter s
  refine ((ha.pulled hb).compare (h.scale (d^2 : ℝ)) hu
    (by simpa only [Complex.coe_smul])).cong (ha.pull_energy hb hu.bound.fits) ?_
  refine hu.bound.fits.mono fun hf => ?_
  rw [mul_pow, ← energy_meter hf]
  rw [energy, energy, LinearMap.smul_apply, pair_smul_right, Complex.re_ofReal_mul]

end Ghost

/-! ## The endpoint estimate -/

def entry (c : Config) (s : ℝ) : Endo :=
  cutOp (wt (-s) (θ c.w))

def exit (c : Config) (s : ℝ) : Endo :=
  cutOp (wt s (γ c.w))

namespace Page

def input (P : Page) (c : Config) (s : ℝ) (e : Bool) : Endo :=
  P.signOp c e ∘ₗ entry c s

def output (P : Page) (c : Config) (s : ℝ) (Δ : Change) : Endo :=
  exit c s ∘ₗ P.leftOver c Δ

def tail (P : Page) (c : Config) (s : ℝ) (z : Phase) : CM :=
  wt s (γ c.w) (wrap z.1) • P.defect c z

lemma tail_energy (P : Page) (c : Config) (s : ℝ) {z : Phase} (hz : z.2 ≠ 0) :
    (star (P.tail c s) * radial (2*s) * P.tail c s) z = (P.last c s z)ᴴ * P.last c s z := by
  change (P.tail c s z)ᴴ * (freqRad (2*s) z • 1) * P.tail c s z =
    (freqRad s z • P.tail c s z)ᴴ * (freqRad s z • P.tail c s z)
  simp [freqRad, two_mul, Real.rpow_add (rad_pos_iff.mpr hz), mul_smul]

end Page

variable [QuantAPI]

lemma Scan.input (hs : Scan P P₀ c) (s : ℝ) (e) :
    Ghost 0 (P₀.first c s e) (P.input c s e) := by
  refine ((hs.sign e).comp (Ghost.cut (mask_wt _ (mask_θ _)))).congr (by simp)
    (fun z => ?_) (.of_forall rfl)
  simp only [Pi.mul_apply, stamp, Page.first, Matrix.smul_mul, one_mul]

lemma Scan.output (hs : Scan P P₀ c) (s : ℝ) :
    Ghost 0 (P₀.tail c s) (P.output c s 0) := by
  refine ((Ghost.cut (mask_wt _ (mask_γ _))).comp hs.leftOver).congr (by simp)
    (fun z => ?_) (.of_forall rfl)
  simp [Page.tail, stamp]

lemma exit_ord (c : Config) (s : ℝ) : OrdOp ℬ 0 (exit c s) :=
  (Ghost.cut (mask_wt _ (mask_γ _))).ord

lemma entry_ord (c : Config) (s : ℝ) : OrdOp ℬ 0 (entry c s) :=
  (Ghost.cut (mask_wt _ (mask_θ _))).ord

variable {e : Bool} {d : ℝ} {a b : ℝ → Sym} {u : Hy Wave} {Δ : Hy Change} [EgAPI]

private lemma tiny_output (hs : Scan P P₀ c) (ht : Tested P c k s Δ)
    (hu : OBall ℬ (vsob s) u 1) :
    Within (wnorm (vsob s) (P.output c s Δ u)) (wnorm (vsob s) (P.output c s 0 u)) := by
  have ha := ht.active hs.nominal
  have eout : BOp s s (exit c s) := .of_ord (exit_ord c s)
  have w : BOp s (s+2) (P.Wop c) := (ha.crop _).chain ha.w
  have ho := (hs.output s).fits hu.fits
  have first := ht.first 0 (by decide)
  rw [Int.cast_zero, add_zero] at first
  have htiny := eout.apply (first.ap (w.apply hu))
  simp only [one_mul] at htiny
  have tiny := little_one_iff.mp (Budget.little_base.mp htiny.norm)
  refine Within.trans (.of_le ?_) ((Within.of_le (.of_forall le_rfl)).add_tiny tiny)
  filter_upwards [ho, htiny.fits] with _ ho hx
  have : P.output c s Δ u = P.output c s 0 u - exit c s (Δ.1 (P.Wop c u)) := by
    simp [Page.output, Page.leftOver, Page.L, ← sub_sub]
  rw [this]
  exact (ho.self.sub hx.self).wnorm_le

private lemma Transport.endpoint (h : Transport P₀ c e k s d a b) (hd : 0 ≤ d)
    (hs : Scan P P₀ c) (ht : Tested P c k s Δ) (hu : WeakSeq ℬ s u) :
    Within (wnorm (vsob s) (exit c s (P.endTerm c Δ e (entry c s u)))) (d * wnorm (vsob s) u) := by
  have hin := hs.input s e
  have hout := hs.output s
  have g (t : ℝ) : Ghost (2*s) (a t) (requant (a t)) :=
    Lag.ghost ((Lag.path h.obs tendsto_const_nhds).of_le ((Nat.le_succ _).trans h.many))
  have w : WeakSeq ℬ s (P.input c s e u) := hin.ord.weakSeq hu
  have t : Ev ((1:ℝ) ∈ I) := .of_forall (right_mem_Icc.mpr zero_le_one)
  let y : Hy Wave := evolve (P.gen c Δ e) 1 (P.input c s e u)
  have wy : WeakSeq ℬ s y :=
    (((ht.active hs.nominal).ok e).evolve_bound t).weak
      (((ht.below hs.nominal).ok e).evolve_bound t) w
  refine (tiny_output hs ht wy.bound).trans (.of_square ?_
    (.of_forall (mul_nonneg hd (wnorm_nonneg ..))))
  refine Within.trans ?_ ((h.compare hs ht w).trans ((g 0).compare_meter hin hu h.first))
  refine (((ghostMeter s).pulled hout).compare (g 1) wy ?_).cong ?_ (.of_forall rfl)
  · intro z hz v
    rw [Pi.sub_apply, Page.tail_energy _ _ _ hz, h.last z hz]
    simp
  · filter_upwards [(ghostMeter s).pull_energy hout wy.bound.fits, hout.fits wy.bound.fits]
      with _ he hf
    exact (energy_meter hf).symm.trans he

/-- Endpoint bound on weak sequences. -/
theorem Scan.endpoint (hs : Scan P P₀ c) (hd : 0 ≤ d)
    (h : ∀ e, ∃ a b, Transport P₀ c e k s d a b)
    (ht : Tested P c k s Δ) (hu : WeakSeq ℬ s u) :
    Within (wnorm (vsob s) (exit c s (P.miss c Δ (entry c s u)))) (2 * d * wnorm (vsob s) u) := by
  have ha := ht.active hs.nominal
  have fit (e) : Ev (Fits (vsob s) (exit c s (P.endTerm c Δ e (entry c s u)))) := by
    have t : Ev ((1:ℝ) ∈ I) := .of_forall (right_mem_Icc.mpr zero_le_one)
    have g : BOp s s (exit c s ∘ₗ P.endTerm c Δ e ∘ₗ entry c s) :=
      (BOp.of_ord (exit_ord c s)).chain ((ha.leftOver.chain
        (((ha.ok e).evolve_bound t).chain (ha.sign e))).chain (.of_ord (entry_ord c s)))
    exact (g.apply hu.bound).fits
  obtain ⟨_,_,g⟩ := h true
  obtain ⟨_,_,f⟩ := h false
  simp only [two_mul, add_mul]
  refine Within.trans (.of_le ?_) ((g.endpoint hd hs ht hu).add (f.endpoint hd hs ht hu))
  filter_upwards [fit true, fit false] with _ h₁ h₂
  rw [Page.miss, LinearMap.add_apply, map_add]
  exact (h₁.self.add h₂.self).wnorm_le

end

/-! ## From classical transfer to the transport test -/

namespace Page

variable (P : Page) (c : Config) (s : ℝ) (e : Bool)

def finalSym : Sym := star (P.last c s) * P.last c s

def tape : ℝ → Sym :=
  rayCong (fun _ => P.spd c e) (fun _ => P.grow c e) 1 (P.finalSym c s)

lemma tape_last : P.tape c s e 1 = P.finalSym c s := by
  funext z
  simp [tape, rayCong]

private lemma tape_first (z : Phase) :
    P.tape c s e 0 z =
      (P.carry c e z 1)ᴴ * ((P.last c s (P.track c e z 1))ᴴ * P.last c s (P.track c e z 1))
        * P.carry c e z 1 := rfl

open scoped ComplexOrder

variable {P c s e} {d : ℝ} {k : ℕ}

private lemma unit_floor (ht : Transfer P c s d)
    (hf : HClass k 0 (P.first c s e)) (ha : HClass k (2*s) (P.tape c s e 0))
    {z : Phase} (hz : rad z.2 = 1) :
    ((d^2) • (1 : CM) - (P.first c s e z)ᴴ * P.tape c s e 0 z * P.first c s e z).PosSemidef := by
  by_cases hθ : θ c.w (wrap z.1) = 0
  · simp only [first, wt, hθ, zero_mul, zero_smul, smul_zero, mul_zero, sub_zero]
    exact .smul .one (sq_nonneg _)
  have hn : z.2 ≠ 0 := rad_pos_iff.mp (hz ▸ zero_lt_one)
  obtain ⟨j,hj⟩ := exists_wrap_grid z.1
  have hc : deckPhase j z ∈ center c.w := by
    refine ⟨?_, hz⟩
    change z.1 + _ ∈ _
    rw [hj]
    exact (cut_θ c.w).supp (subset_tsupport _ hθ)
  rw [← hf.deck hn j, ← ha.deck hn j, tape_first]
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
    psd_of_opn_le (ht e _ hc)

lemma floor (ht : Transfer P c s d)
    (hf : HClass k 0 (P.first c s e)) (ha : HClass k (2*s) (P.tape c s e 0)) :
    Ghost.Ceiling
      (star (P.first c s e) * P.tape c s e 0 * P.first c s e - (d^2) • radial (2*s)) := by
  intro z hz v
  rw [Pi.sub_apply, ← neg_nonneg, ← Complex.neg_re, ← dotProduct_neg, ← Matrix.neg_mulVec,
    neg_sub]
  suffices ((d^2) • radial (2*s) z -
      (P.first c s e z)ᴴ * P.tape c s e 0 z * P.first c s e z).PosSemidef from
    (this.dotProduct_mulVec_nonneg v).1
  let u := (z.1, dir z.2)
  have hu : u.2 ≠ 0 := dir_eq_zero.not.mpr hz
  have hp := rad_pos_iff.mpr hz
  have a := ha.dil hu hp
  have f := hf.dil hu hp
  have r : dilPhase (rad z.2) u = z := by simp [dilPhase, u]
  rw [r] at a f
  rw [Real.rpow_zero, one_smul] at f
  rw [a, f, radial, freqRad, smul_comm (d^2), Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
  exact (unit_floor ht hf ha (show rad u.2 = 1 from rad_dir hz)).smul
    (Real.rpow_nonneg hp.le _)

lemma Tracks.transport {P : Page} (h : Tracks uf (k+2) (fun _ => P) P) (hk : 1001 ≤ k)
    (hc : c.Valid) (ht : Transfer P c s d) (e : Bool) :
    ∃ a b, Transport P c e k s d a b := by
  have h' := h.of_le (Nat.le_succ _)
  have hm := (h.model c).smooth
  have hh := hm.ham (by omega) (c.time e)
  have hl := (h'.last hc s).base
  have hf : HClass (k+1) (2*s) (P.finalSym c s) := by
    rw [two_mul]
    exact hl.conjTranspose.mmul hl
  have ha : HPath univ (k+1) (2*s) (P.tape c s e) :=
    hh.path_cong (hm.path _) (mem_univ _) hf
  refine ⟨_, _, hk, ha.of_le (Nat.le_succ _), ha.hTime uniqueDiffOn_univ, ?_, ?_, ?_,
    floor ht (h'.first hc s e).base (ha.slice (mem_univ _))⟩
  · exact fun t z hz => ha.deriv (by omega) (mem_univ _) hz
  · intro t z hz
    rw [add_comm]
    exact hh.cong_eqn (hm.path _) (mem_univ _) hf (mem_univ _) hz
  · intro z _
    rw [tape_last]
    rfl

end Page

namespace DiffOp

variable [QuantAPI]

lemma principal {B : Budget} {D : Hy DiffOp} {p : Hy (ParaCfg 4)}
    (ha : ∀ i j, Quant B 0 1 (fun z => cpx (D.a i j z.1))
      (p.pmul (fun x => cpx (D.a i j x))))
    (hb : ∀ i, Quant B 0 1 (fun z => cpx (D.b i z.1)) (p.pmul (fun x => cpx (D.b i x))))
    (hj : ∀ i j, HighJet B 1 0 0 2 (fun z : Phase => cpx (D.a i j z.1)))
    (hq : ∀ i j, HighJet B 1 0 2 2 (quad i j)) :
    Quant B 2 1 D.top (D.op p) := by
  simp only [op_def]
  have h : Quant B 2 1
      (∑ i, ∑ j, (fun z : Phase => cpx (D.a i j z.1) * quad i j z))
      (∑ i, ∑ j, p.pmul (fun x => cpx (D.a i j x)) ∘ₗ (-vdiffOp i) ∘ₗ vdiffOp j) :=
    Quant.sum fun i _ => Quant.sum fun j _ =>
      ((ha i j).comp₁ (((qQuad i j).gain 1).mono B.base_le) (hj i j) (hq i j)).order
  have l : Quant B 1 (9/10) (∑ i, lowD D i)
      (∑ i, p.pmul (fun x => cpx (D.b i x)) ∘ₗ (-vdiffOp i)) :=
    Quant.sum fun i _ => (((hb i).gain (9/10)).comp (((qMinus i).gain _).mono B.base_le)).order
  refine (h.congrHigh ?_).perturb (l := 1) ?_
  · exact fun _ _ => .of_forall (by simp [Finset.sum_apply, top_sum, mainQuad])
  · simpa using l.ord

end DiffOp

/-! ## Coefficient regularity used above -/

variable {B : Budget}

lemma space_tor {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} {k : ℕ}
    (h : UnitGrade B k 0 (fun z => f z.1)) :
    f ≲g[B, torGauge (sob k)] 1 := by
  obtain ⟨C, hC, -, hc⟩ := jetAt_uniform B (fun _ => True) (fun _ => k) (fun _ => 1)
    (fun _ => f) (fun y => y) (fun y _ => Lag.space_jet h y)
  refine ⟨_, ?_, (Budget.Bound.const ((((4:ℕ) : ℝ)+1)^k)).mul_left hC⟩
  filter_upwards [h.1, hc] with _ hh hc
  refine torBall_of_jnorm (fun x i => ?_) (contDiff_iff_contDiffAt.mpr
    (fun x => (hc x trivial).1)) (fun x => by simpa using (hc x trivial).2)
  exact hh.deck (z := (x,1)) one_ne_zero i

lemma cpx_tor {s : ℝ} {f : Hy (V 4 → RM)} {r : Hy ℝ}
    (h : f ≲g[B, torGauge (sob s)] r) :
    (fun x => cpx (f x)) ≲g[B, torGauge (sob s)] r := by
  obtain ⟨_,hf,h⟩ := h
  exact ⟨_, hf.mono (fun ht => TorBall.clm ht cpx), (Budget.Bound.const _).mul_left h⟩

variable [QuantAPI] [SignCompareAPI] [SignSymbolAPI]

lemma Page.nominalL {P : Hy Page} {c : Hy Config}
    (hp : ParaCfg.SignLimited B c.para)
    (ha : ∀ i j, (P.diff c).a i j ≲g[B, torGauge (sob 50000)] 1)
    (hb : ∀ i, (P.diff c).b i ≲g[B, torGauge (sob 50000)] 1) :
    Quant B 2 1 (P.diff c).top (P.L c 0) := by
  simp only [L, Prod.fst_zero, add_zero]
  refine DiffOp.principal
    (fun i j => (quant_pmul hp le_rfl (cpx_tor (ha i j))).gain _)
    (fun i => (quant_pmul hp le_rfl (cpx_tor (hb i))).gain _)
    (fun i j => (cleanSpace le_rfl (cpx_tor (ha i j))).jet.of_le (by decide))
    (fun i j => ?_)
  simpa using (UnitGrade.of_hClass (b := B) (DiffOp.quad_hClass (k := 2) i j)).jet

private lemma paint (p : ParaCfg 4) {f : Hy (V 4 → RM)}
    (h : UnitGrade ℬ 50000 0 (fun z => f z.1)) : DiffOp.Paint p f := by
  have ht := cpx_tor (space_tor h)
  norm_num at ht
  exact (quant_pmul (.standard p _) le_rfl ht).gain _

lemma Page.Tracks.scan {P : Hy Page} {P₀ : Page} {c : Config}
    (h : Tracks uf 50000 @P P₀) (hc : c.Valid) : Scan P P₀ c where
  tracks := h.of_le (by decide)
  valid := hc
  mold := ⟨fun i j => paint _ ((h.diff c).a i j).unitGrade,
    fun i => paint _ ((h.diff c).b i).unitGrade⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High
