module
public import OAI.NumberTheory.BSD.C05.Energy.Optimize
import Mathlib.Analysis.Convex.Continuous
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Continuity of optimizers and energy

* At positive definite tests, for finite degree.
* At all tests, under Basic (regular charges).
* Upper semicontinuity of matrix degree on regular flags.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.Paints.MatrixDegree
open HeckeWeil.AR Filter Topology

variable {P : Paint} {L : Type*} [RankLat L] {D : MatrixDegree P L}
  {α : Type*} {l : Filter α} {q : Request P L} {e : P.Euler}

/-! ## General criterion -/

variable (D) in
/-- Convergence of energy and optimizer. -/
structure Settles (f : α → Request P L) (l : Filter α) (q : Request P L) : Prop where
  energy : Tendsto (fun i => D.energy (f i)) l (𝓝 (D.energy q))
  opt : Tendsto (fun i => D.opt (f i)) l (𝓝 (D.opt q))

namespace OK
variable {f : α → Request P L} (hq : D.OK q) (hf : ∀ᶠ i in l, D.OK (f i))
include hq hf

lemma settles_of_opt (ht : Tendsto (fun i => D.opt (f i)) l (𝓝 (D.opt q))) :
    D.Settles f l q :=
  ⟨hq.tendsto_energy_of_opt hf ht, ht⟩

variable (heval : ∀ F, D.Simple F →
  Tendsto (fun i => D.eval (f i) F) l (𝓝 (D.eval q F)))
include heval

lemma lsc {b : ℝ} (hb : b < D.energy q) :
    ∀ᶠ i in l, b < D.energy (f i) := by
  obtain ⟨F,hF,k⟩ := D.exists_obj_gt hq.nonneg hb
  have ht : Tendsto (fun i => D.obj (f i) F) l (𝓝 (D.obj q F)) :=
    (heval _ hF).sub_const _
  exact (hf.and (ht.eventually_const_lt k)).mono fun _ h =>
    h.2.trans_le (h.1.obj_le hF.regular)

omit hq hf heval in
private lemma gap_small {a b : ℝ} (hab : 0 < b) (h : a ^ 2 / 2 < b ^ 2 / 2) :
    a < b := by
  by_contra! h'
  cash only [h, pow_le_pow_left₀ hab.le h' 2]

lemma settles_of_energy (ht : Tendsto (fun i => D.energy (f i)) l (𝓝 (D.energy q))) :
    D.Settles f l q := by
  refine ⟨ht, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨F,hF,k⟩ := D.exists_obj_gt hq.nonneg (sub_lt_self _
    (show 0 < (ε/2)^2/2 by positivity))
  have hgap := hq.gap hF.regular
  have hu : Tendsto (fun i => D.obj (f i) F) l (𝓝 (D.obj q F)) :=
    (heval _ hF).sub_const _
  filter_upwards [hf, (ht.sub_const _).eventually_lt hu k] with i hi ki
  have hgap' := hi.gap hF.regular
  refine (dist_triangle_right _ _ F).trans_lt ?_
  rw [← add_halves ε]
  exact add_lt_add (gap_small (half_pos hε) (by cash only [ki,hgap']))
    (gap_small (half_pos hε) (by cash only [k,hgap]))

lemma settles_of_usc (h : ∀ b, D.energy q < b → ∀ᶠ i in l, D.energy (f i) < b) :
    D.Settles f l q :=
  hq.settles_of_energy hf heval (tendsto_order.2 ⟨fun _ => hq.lsc hf heval, h⟩)

end OK

/-! ## Fixed charges -/

variable {X : P.Swatch} {x : α → P.Swatch}

lemma tendsto_eval_fixed (D : MatrixDegree P L) (hx : Tendsto x l (𝓝 q.1)) (F : ShaFiniteness.F L) :
    Tendsto (fun i => D.eval (x i,q.2) F) l (𝓝 (D.eval q F)) :=
  (P.tendsto_dot hx tendsto_const_nhds).add_const (q.toll F)

namespace Finite
variable (hf : D.Finite)
include hf

private lemma convex_energy (hq : 0 ≤ q.2) :
    ConvexOn ℝ {X | 0 ≤ X} (fun X => D.energy (X,q.2)) := by
  refine ⟨fun _ hx _ hy _ _ ha hb _ => add_nonneg (P.smul_nonneg ha hx) (P.smul_nonneg hb hy),
    fun X hx Y hy a b ha hb he => ?_⟩
  have k := (hf.ok (q := (X,q.2)) ⟨hx,hq⟩).energy_convex
    (hf.ok (q := (Y,q.2)) ⟨hy,hq⟩) hb (by cash)
  have e : (a • X + b • Y, q.2) = a • (X,q.2) + b • (Y,q.2) :=
    Prod.ext rfl (show q.2 = a • q.2 + b • q.2 by rw [← add_smul, he, one_smul])
  dsimp only
  rw [e]
  rwa [show 1 - b = a by cash] at k

lemma settles_fixed_pd (hq : 0 ≤ q) (hp : P.PD q.1) (hx : Tendsto x l (𝓝 q.1)) :
    D.Settles (fun i => (x i, q.2)) l q := by
  have hm : interior {X | 0 ≤ X} ∈ 𝓝 q.1 :=
    isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (hp.eventually.mono
      fun _ h => h.nonneg))
  have he := (((hf.convex_energy hq.2).continuousOn_interior).continuousAt hm).tendsto.comp hx
  exact (hf.ok hq).settles_of_energy
    ((hx.eventually hp.eventually).mono fun _ h => hf.ok ⟨h.nonneg,hq.2⟩)
    (fun F _ => D.tendsto_eval_fixed hx F) he

end Finite

lemma tendsto_pay_fixed (D : MatrixDegree P L) (e : P.Euler)
    (hx : Tendsto x l (𝓝 q.1)) (Y : P.Swatch) :
    Tendsto (fun i => D.pay e (x i,q.2) (bare Y)) l (𝓝 (D.pay e q (bare Y))) := by
  simp only [pay_bare_right]
  exact (((e.left Y).continuous.tendsto _).comp hx).add_const
    (q.tally (fun F => Y ⬝ₘ D.spread F))

namespace Finite
variable (hf : D.Finite)
include hf

private lemma exists_small_step (hq : 0 ≤ q) {r : Request P L} (hr : 0 ≤ r) (c : ℝ)
    {b} (hb : D.energy q < b) :
    ∃ t : ℝ, 0 < t ∧ D.energy (q + t • r) - t*c < b := by
  have h : Tendsto (fun t : ℝ => (1-t) * D.energy q + t * D.energy (q+r) - t*c)
      (𝓝[>] 0) (𝓝 (D.energy q)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have id := tendsto_id (x := 𝓝 (0:ℝ))
    simpa using (((id.const_sub 1).mul_const (D.energy q)).add
      (id.mul_const (D.energy (q+r)))).sub (id.mul_const c)
  obtain ⟨t, ht, hlt⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and (h.eventually_lt_const hb)).exists
  exact ⟨t, ht.1, lt_of_le_of_lt
    (sub_le_sub ((hf.ok hq).energy_segment (hf.ok (add_nonneg hq hr)) ht.1.le ht.2) le_rfl) hlt⟩

lemma settles_fixed_of_earn (hq : 0 ≤ q) (hx : Tendsto x l (𝓝 q.1))
    (hx' : ∀ᶠ i in l, 0 ≤ x i) (e : P.Euler)
    (earn : ∀ᶠ i in l, D.Earn (x i,q.2) (bare 1) (D.pay e (x i,q.2) (bare 1))) :
    D.Settles (fun i => (x i,q.2)) l q := by
  refine (hf.ok hq).settles_of_usc (hx'.mono fun _ h => hf.ok ⟨h,hq.2⟩)
    (fun F _ => D.tendsto_eval_fixed hx F) ?_
  intro b hb
  have hi : 0 ≤ (bare 1 : Request P L) := bare_nonneg P.one_nonneg
  obtain ⟨t,ht,k⟩ := hf.exists_small_step hq hi (D.pay e q (bare 1)) hb
  let r : Request P L := t • bare 1
  have hr : 0 ≤ r := Request.smul_nonneg ht.le hi
  have he : Tendsto (fun i => D.energy ((x i,q.2) + r)) l (𝓝 (D.energy (q+r))) :=
    (hf.settles_fixed_pd (add_nonneg hq hr) (P.pd_add_smul_one hq.1 ht)
      (hx.add_const r.1)).energy
  filter_upwards [(he.sub ((D.tendsto_pay_fixed e hx 1).const_mul t)).eventually_lt_const k,
    earn] with i hlt h
  exact lt_of_le_of_lt (le_sub_iff_add_le.mpr (h t ht)) hlt

end Finite

namespace Basic

lemma settles_fixed_simple (h : D.Basic e) (hq : q.On D.Simple)
    (hx : Tendsto x l (𝓝 q.1)) (hx' : ∀ᶠ i in l, 0 ≤ x i) :
    D.Settles (fun i => (x i,q.2)) l q :=
  h.finite.settles_fixed_of_earn hq.nonneg hx hx' e <| hx'.mono fun _ hi =>
    h.earn_simple (hq.change hi) (Request.on_bare P.one_nonneg)

lemma settles_fixed (h : D.Basic e) (hc : D.Closed) (hq : q.On D.Regular)
    (hx : Tendsto x l (𝓝 q.1)) (hx' : ∀ᶠ i in l, 0 ≤ x i) :
    D.Settles (fun i => (x i,q.2)) l q :=
  h.finite.settles_fixed_of_earn hq.nonneg hx hx' e <| hx'.mono fun _ hi =>
    h.earn hc (hq.change hi) (Request.on_bare P.one_nonneg)

lemma settles_bare (h : D.Basic e) (hX : 0 ≤ X) (hx : Tendsto x l (𝓝 X))
    (hx' : ∀ᶠ i in l, 0 ≤ x i) :
    D.Settles (fun i => bare (x i)) l (bare X) :=
  h.settles_fixed_simple (Request.on_bare hX) hx hx'

end Basic

/-! ## Joint continuity -/

variable {ι : Type*} [Fintype ι]
  {w : α → ι → ShaFiniteness.F L} {W : ι → ShaFiniteness.F L}
  {a : α → ι → ℝ} {A : ι → ℝ}

lemma Finite.settles_ask_of_fixed (hf : D.Finite)
    (hX : 0 ≤ X) (hx' : ∀ᶠ i in l, 0 ≤ x i)
    (hw : ∀ j, Tendsto (fun i => w i j) l (𝓝 (W j)))
    (ha : ∀ j, Tendsto (fun i => a i j) l (𝓝 (A j)))
    (ha' : ∀ᶠ i in l, 0 ≤ a i) (hA : 0 ≤ A)
    (h : D.Settles (fun i => ask (x i) W A) l (ask X W A)) :
    D.Settles (fun i => ask (x i) (w i) (a i)) l (ask X W A) :=
  (hf.ok (ask_nonneg W hX hA)).settles_of_opt
    ((hx'.and ha').mono fun i hi => hf.ok (ask_nonneg (w i) hi.1 hi.2))
    (tendsto_opt_moving (hx'.mono fun _ hi => ⟨hi, hf hi⟩) hw ha ha' hA h.opt)

lemma Finite.settles_ask_pd (hf : D.Finite)
    (hp : P.PD X) (hx : Tendsto x l (𝓝 X))
    (hw : ∀ j, Tendsto (fun i => w i j) l (𝓝 (W j)))
    (ha : ∀ j, Tendsto (fun i => a i j) l (𝓝 (A j)))
    (ha' : ∀ᶠ i in l, 0 ≤ a i) (hA : 0 ≤ A) :
    D.Settles (fun i => ask (x i) (w i) (a i)) l (ask X W A) :=
  hf.settles_ask_of_fixed hp.nonneg
    ((hx.eventually hp.eventually).mono fun _ hi => hi.nonneg) hw ha ha' hA
    (hf.settles_fixed_pd (ask_nonneg W hp.nonneg hA) hp hx)

lemma Basic.settles_ask (h : D.Basic e) (hc : D.Closed)
    (hX : 0 ≤ X) (hW : ∀ j, D.Regular (W j))
    (hx : Tendsto x l (𝓝 X)) (hx' : ∀ᶠ i in l, 0 ≤ x i)
    (hw : ∀ j, Tendsto (fun i => w i j) l (𝓝 (W j)))
    (ha : ∀ j, Tendsto (fun i => a i j) l (𝓝 (A j)))
    (ha' : ∀ᶠ i in l, 0 ≤ a i) (hA : 0 ≤ A) :
    D.Settles (fun i => ask (x i) (w i) (a i)) l (ask X W A) :=
  h.finite.settles_ask_of_fixed hX hx' hw ha ha' hA
    (h.settles_fixed hc (Request.on_ask hX hW hA) hx hx')

lemma Basic.settles_ask_simple (h : D.Basic e)
    (hX : 0 ≤ X) (hW : ∀ j, D.Simple (W j))
    (hx : Tendsto x l (𝓝 X)) (hx' : ∀ᶠ i in l, 0 ≤ x i)
    (hw : ∀ j, Tendsto (fun i => w i j) l (𝓝 (W j)))
    (ha : ∀ j, Tendsto (fun i => a i j) l (𝓝 (A j)))
    (ha' : ∀ᶠ i in l, 0 ≤ a i) (hA : 0 ≤ A) :
    D.Settles (fun i => ask (x i) (w i) (a i)) l (ask X W A) :=
  h.finite.settles_ask_of_fixed hX hx' hw ha ha' hA
    (h.settles_fixed_simple (Request.on_ask hX hW hA) hx hx')

/-! ## Upper semicontinuity on regular flags -/

namespace Basic
variable (h : D.Basic e) (hc : D.Closed) {f : α → ShaFiniteness.F L} {F : ShaFiniteness.F L}
include h hc

lemma spread_dot_lt
    (hF : D.Regular F) (hf : Tendsto f l (𝓝 F)) (hr : ∀ᶠ i in l, D.Regular (f i))
    (hX : 0 ≤ X) (hx : Tendsto x l (𝓝 X)) (hx' : ∀ᶠ i in l, 0 ≤ x i)
    {b} (hb : X ⬝ₘ D.spread F < b) :
    ∀ᶠ i in l, x i ⬝ₘ D.spread (f i) < b := by
  let q : Request P L := atom F 1
  have hq : q.On D.Regular := Request.on_atom hF zero_le_one
  have hm : D.Maximizer q F := hF.maximizer_atom
  have hn : ¬ D.Earn q (bare X) b := by
    rw [h.earn_iff hc hq (Request.on_bare hX), ← hm.eq_opt, eval_bare]
    exact hb.not_ge
  unfold Earn at hn
  push Not at hn
  obtain ⟨t,ht,k⟩ := hn
  have he : Tendsto (fun i => D.energy (q + t • bare (x i))) l
      (𝓝 (D.energy (q + t • bare X))) :=
    (h.settles_fixed hc (hq.add ((Request.on_bare hX).smul ht.le))
      ((hx.const_smul t).const_add q.1) (hx'.mono fun _ h' =>
        add_nonneg hq.nonneg.1 (P.smul_nonneg ht.le h'))).energy
  have ho : Tendsto (fun i => D.obj q (f i)) l (𝓝 (D.energy q)) := by
    rw [← hm.obj_eq]
    simp only [obj, q, eval_atom, one_mul]
    exact (tendsto_const_nhds.pair hf).sub ((((continuous_size.tendsto _).comp hf).pow 2).div_const 2)
  filter_upwards [hr, hx', he.eventually_lt (ho.add_const _) k] with i hi hx' hk
  have hg := (h.finite.ok (add_nonneg hq.nonneg
    (Request.smul_nonneg ht.le (bare_nonneg hx')))).obj_le hi
  rw [obj_add, eval_smul, eval_bare] at hg
  exact lt_of_mul_lt_mul_left (lt_of_add_lt_add_left (hg.trans_lt hk)) ht.le

lemma spread_usc (hF : D.Regular F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ G in 𝓝 F, D.Regular G → D.spread G ≤ D.spread F + ε • 1 := by
  let K := Metric.sphere (0 : P.Swatch) 1 ∩ {X | 0 ≤ X}
  have hK : IsCompact K := (isCompact_sphere ..).inter_right P.isClosed_nonneg
  let s : Set (ShaFiniteness.F L × P.Swatch) := {z | D.Regular z.1 ∧ 0 ≤ z.2}
  have k : ∀ᶠ G in 𝓝 F, ∀ X ∈ K, (G,X) ∈ s → X ⬝ₘ D.spread G ≤ X ⬝ₘ D.spread F + ε := by
    apply hK.eventually_forall_of_forall_eventually
    intro X hX
    obtain ⟨b,hb,hb'⟩ := exists_between (lt_add_of_pos_right (X ⬝ₘ D.spread F) hε)
    apply eventually_nhdsWithin_iff.mp
    have hfst : Tendsto Prod.fst (𝓝[s] (F,X)) (𝓝 F) :=
      continuous_fst.continuousWithinAt
    have hsnd : Tendsto Prod.snd (𝓝[s] (F,X)) (𝓝 X) :=
      continuous_snd.continuousWithinAt
    have hs : ∀ᶠ z in 𝓝[s] (F,X), z ∈ s := self_mem_nhdsWithin
    filter_upwards [h.spread_dot_lt hc hF hfst (hs.mono fun _ k => k.1)
      hX.2 hsnd (hs.mono fun _ k => k.2) hb,
      ((P.tendsto_dot hsnd tendsto_const_nhds).add_const ε).eventually_const_lt hb'] with z k k'
    exact k.le.trans k'.le
  filter_upwards [k] with G hG hr
  apply P.le_add_smul_one_iff.mpr
  intro i x hx
  exact hG _ ⟨by rw [Metric.mem_sphere, dist_zero_right, hx], P.probe_nonneg i x⟩
    ⟨hr, P.probe_nonneg i x⟩

lemma spread_cap (hF : D.Regular F) (hf : Tendsto f l (𝓝 F)) (hr : ∀ᶠ i in l, D.Regular (f i)) :
    Paint.Cap (fun i => D.spread (f i)) l (D.spread F) := by
  intro ε he
  filter_upwards [hf.eventually (h.spread_usc hc hF he), hr] with i hi using hi

lemma rusc_of_spread : D.RUSC := by
  intro x hx ε he
  have hi : Tendsto ShaFiniteness.indic (𝓝 x) (𝓝 (ShaFiniteness.indic x)) :=
    (continuous_ind (X := ShaFiniteness.F L)).tendsto _
  filter_upwards [hi.eventually (h.spread_usc hc (D.regular_indic hx) he)] with y hy hr
  simpa only [spread_indic] using hy (D.regular_indic hr)

end Basic

/-! ## Growth estimate -/

variable (D) in
/-- Growth control from energy and pricing norm. -/
def growthConstant (e : P.Euler) : ℝ :=
  Real.sqrt (size (D.opt (bare 1))^2 + 2 * ‖e‖ * ‖(1 : P.Swatch)‖)

lemma Basic.size_le (h : D.Basic e) (hx : 0 ≤ X) :
    size (D.opt (bare X)) ≤ D.growthConstant e * ‖X‖ := by
  rw [growthConstant, ← Real.sqrt_sq (norm_nonneg X), ← Real.sqrt_mul' _ (sq_nonneg _)]
  apply Real.le_sqrt_of_sq_le
  let Y := ‖X‖ • 1 - X
  have hy : 0 ≤ Y := sub_nonneg.mpr (P.le_norm_smul_one X)
  have hk : ‖Y‖ ≤ ‖X‖ * ‖(1 : P.Swatch)‖ := by
    rw [← norm_smul_of_nonneg (norm_nonneg X)]
    exact P.norm_mono hy (sub_le_self _ hx)
  have ht := (neg_le_abs (e X Y)).trans ((e.abs_le X Y).trans
    (mul_le_mul_of_nonneg_left hk (by positivity)))
  have he := h.dec_bare hx hy
  rw [show X + Y = ‖X‖ • 1 from add_sub_cancel _ _, bare_smul,
    (h.finite.ok (bare_nonneg P.one_nonneg)).energy_smul (norm_nonneg _)] at he
  rw [(h.finite.ok (bare_nonneg hx)).size_sq,
    (h.finite.ok (bare_nonneg P.one_nonneg)).size_sq]
  cash only [ht, he]

lemma Basic.spread_le (h : D.Basic e) {F} (hF : D.Regular F) :
    D.spread F ≤ (D.growthConstant e * size F) • 1 := by
  apply P.le_of_unit_probe
  intro i x hk
  rw [Paint.dot_smul_right, P.probe_dot_one_eq_norm, hk, mul_one, ← eval_bare]
  have hx := P.probe_nonneg i x
  apply ((h.finite.ok (bare_nonneg hx)).eval_le hF).trans
  exact mul_le_mul_of_nonneg_right (by simpa only [hk, mul_one] using h.size_le hx)
    (size_nonneg _)

end OAI.NumberTheory.BSD.Paints.MatrixDegree
