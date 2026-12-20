module
public import OAI.NumberTheory.BSD.C02.Rig.Spec
import OAI.NumberTheory.ShaFiniteness.Flags.Convex
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw
import OAI.NumberTheory.HeckeWeil.AR.Calibrate
import OAI.NumberTheory.HeckeWeil.AR.Recognition
import OAI.NumberTheory.HeckeWeil.AR.CutProof
import OAI.NumberTheory.HeckeWeil.AR.ScoreProof

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Rig

open HeckeWeil.AR HeckeWeil.G Filter
open Set hiding pair_comm
open scoped unitInterval Topology

section Detect
open MeasureTheory

variable {X : Type*} [Flags X] [CutTheory X] [ScoreTheory X]
    {f g : X → WithTop ℝ}

lemma detect_min (hf : ConeCost f) (hg : BTCost g)
    (h : ∀ U, f (ind U) ≤ g (ind U))
    (ha : ∀ t, f (anchor t) = g (anchor t)) (x : X) :
    objective f (hn f) ≤ objective g x := by
  have cl : len (hn f) = len (hn g) := by
    simpa using hf.len_hn (a := -len (hn g))
      (fun t => by rw [ha, hg.anchor_value, mul_neg])
  have p : pair (hn g) (hn g) ≤ pair (hn g) (hn f) := by
    rw [← integral_layer_pair, ← integral_layer_pair (hn g) (hn f)]
    refine integral_mono (integrable_layer_pair ..) (integrable_layer_pair ..) (fun t => ?_)
    unfold layer
    beta_reduce
    rw [ind_top, pair_comm (anchor _), pair_comm (anchor _), pair_anchor, pair_anchor, cl]
    apply sub_le_sub _ le_rfl
    have b := (hf.support _).trans (h (cut (hn g) t))
    rwa [hg.cut_value, WithTop.coe_le_coe, neg_le_neg_iff] at b
  refine le_trans ?_ (hg.isHN x)
  rw [hf.objective_hn, hg.objective_hn, WithTop.coe_le_coe]
  rw [pair_self] at p
  linarith [dist_sq_eq (hn g) (hn f), sq_nonneg (dist (hn g) (hn f))]

/-- To compare the whole costs it's enough to compare on cuts: calibrate
one optimizer against the other's supporting inequality, then use this
comparison of minima with a large proximal term. -/
lemma detect_le (hf : ConeCost f) (hg : BTCost g)
    (nf : ∀ x, 0 ≤ f x) (h : ∀ U, f (ind U) ≤ g (ind U))
    (ha : ∀ t, f (anchor t) = g (anchor t)) (x : X) :
    f x ≤ g x := by
  by_contra! hbad
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp hbad.ne_top
  obtain ⟨r, hr, ball⟩ := Metric.eventually_nhds_iff.mp (hf.lsc x _ hbad)
  obtain ⟨t, ht, tr⟩ : ∃ t : ℝ, 0 < t ∧ t*c < r^2 / 2 := by
    have z : 0*c < r^2 / 2 := by rw [zero_mul]; positivity
    have ht : Tendsto (fun t => t*c) (𝓝[>] 0) (𝓝 (0*c)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds) |>.mul_const _
    have pos : ∀ᶠ (t : ℝ) in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    exact (pos.and (ht.eventually_lt_const z)).exists
  have p := detect_min ((hf.mul ht.le).add (neg_pair_cost x))
    ((hg.mul ht.le).add (btCost_neg_pair x))
    (fun U => add_le_add (WT.mul_le ht.le (h U)) le_rfl)
    (fun u => by rw [ha]) x
  dsimp only [objective] at p
  generalize (hn _ : X) = y at p
  rw [← hc, ← WithTop.coe_mul, ← WithTop.coe_add, ← WithTop.coe_add,
    WT.slide_le, WT.slide_le, ← WithTop.coe_add, ← WithTop.coe_add, pair_self] at p
  have b := WithTop.coe_nonneg.mp ((WT.mul_nonneg ht.le (nf y)).trans p)
  have d := dist_sq_eq y x
  have d' : dist y x < r :=
    lt_of_pow_lt_pow_left₀ 2 hr.le (by linarith)
  apply (ball d').not_ge
  apply (WT.mul_le_iff ht).mp
  rw [← hc, ← WithTop.coe_mul]
  exact p.trans (WithTop.coe_le_coe.mpr (by linarith [sq_nonneg (dist y x)]))

end Detect

section Split
variable {X Y : Type*} [Flags X] [WBT Y] {R : X → Y} (hR : OrderedSolar R)

lemma pair_split_sandwich (y z : Y) :
    pair y z ≤ pair (0 ⊓ y) z + pair (0 ⊔ y) z ∧
    pair (0 ⊓ y) z + pair (0 ⊔ y) z ≤ 2 * pair (halfChord 0 y) z := by
  have hs := dist_sq_sort 0 y z z
  have hr := dist_sq_rectangle 0 y
  have hc := half_cn (0 ⊓ y) (0 ⊔ y) z
  rw [halfChord_sort, dist_inf_sup, dist_comm z, dist_comm z, dist_comm z] at hc
  have em : size (halfChord 0 y) = size y / 2 := by
    simp [size]; exact dist_comm ..
  rw [inf_idem, sup_idem] at hs
  simp only [dist_sq_eq, pair_zero_left, pair_zero_right, size_zero, em] at hs hr hc
  constructor <;> linarith

include hR

lemma charge_zero_split (x : X) (z : Y) :
    charge R (x ⊓ 0) z + charge R (x ⊔ 0) z = charge R x z := by
  let t0 := halfTime
  have h0 := t0.property.1
  have high := (hR.tendsto_pair (dil t0 x) z).const_mul 2
  rw [hR.charge_dil h0, show ∀ a : ℝ, 2 * ((t0 : ℝ)*a) = a from fun _ => by
    rw [show (t0 : ℝ) = 1/2 from rfl]; ring] at high
  refine tendsto_nhds_unique ((hR.tendsto_pair ..).add (hR.tendsto_pair ..))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' (hR.tendsto_pair x z) high ?_ ?_) <;>
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  all_goals
    have e := hR.inf_anchor (dil t x) 0
    have f := hR.sup_anchor (dil t x) 0
    rw [anchor_zero, anchor_zero] at e f
    rw [dil_inf, dil_sup, dil_zero, e, f, ← add_div, inf_comm, sup_comm]
  · exact div_le_div_of_nonneg_right (pair_split_sandwich _ _).1 ht.le
  · rw [← dil_mul ht.le h0, mul_comm t, dil_mul h0 ht.le, hR.dil_unit, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (pair_split_sandwich _ _).2 ht.le

variable [CutTheory X]

lemma charge_step (x : X) (z : Y) {a b : ℝ} (hab : a < b)
    (h : ∀ t, a < t → t ≤ b → cut x t = cut x b) :
    (b-a) * charge R (ind (cut x b)) z =
      charge R (x ⊓ anchor b) z - charge R (x ⊓ anchor a) z := by
  have e : shift (x ⊓ anchor b) (-a) ⊓ 0 = shift (x ⊓ anchor a) (-a) := by
    have e0 : shift (anchor a : X) (-a) = 0 := by simp [anchor, shift_shift]
    rw [← e0, ← shift_inf, inf_assoc, inf_eq_right.mpr (anchor_mono hab.le)]
  have f : shift (x ⊓ anchor b) (-a) ⊔ 0 = dil (b-a) (ind (cut x b)) := by
    apply cut_ext
    intro t
    rw [cut_sup, cut_shift, cut_inf, cut_anchor, cut_zero, cut_dil (sub_pos.mpr hab), cut_ind]
    simp only [div_le_iff₀ (sub_pos.mpr hab), zero_mul, one_mul, le_sub_iff_add_le, sub_neg_eq_add]
    split_ifs <;> simp
    apply h <;> linarith
  have k := charge_zero_split hR (shift (x ⊓ anchor b) (-a)) z
  rw [e, f, hR.charge_dil (sub_nonneg.mpr hab.le), hR.charge_shift_left,
    hR.charge_shift_left] at k
  linarith

lemma spread_charge [ScoreTheory X] {x : X} (hx : ShaFiniteness.Simple x) (z : Y) :
    ShaFiniteness.spread (fun U => charge R (ind U) z) x = charge R x z := by
  obtain ⟨g,hg⟩ := hx.levels
  rw [hg.spread_eq (by rw [ind_bot, hR.charge_zero_left])]
  simp only [ind_top, ShaFiniteness.Levels.jump, charge_step hR x z (g.lt_succ _) (fun _ => hg.gap _)]
  rw [ShaFiniteness.sum_rises (fun i => charge R (x ⊓ anchor (g i)) z),
    ← ShaFiniteness.Levels.hi, ← ShaFiniteness.Levels.lo, inf_eq_left.mpr hg.cap.2, inf_eq_right.mpr hg.cap.1]
  simp only [anchor, hR.charge_shift_left, hR.charge_zero_left]
  ring

end Split

section Envelope

lemma envelope {X : Type*} [Cone X] (D : X → Prop) (c : X → ℝ)
    (nn : ∀ x, D x → 0 ≤ c x) (z : D 0) (cz : c 0 = 0)
    (scale : ∀ x, D x → ∀ t, 0 < t → D (dil t x) ∧ c (dil t x) = t*c x)
    (closed : ∀ x y, D x → D y → ∀ t, D (chord x y t)) :
    ∃ f : X → WithTop ℝ, LowerSemicontinuous f ∧ (∀ x, 0 ≤ f x) ∧
    (∀ x, D x → f x ≤ ↑(c x)) ∧ ConeHomog f ∧
    ∀ L : X → ℝ, Continuous L →
      (∀ x y, D x → D y → ∀ t, c (chord x y t) + L (chord x y t) ≤
        (1 - t) * (c x + L x) + (t : ℝ) * (c y + L y)) →
      GeoConvex (fun x => f x + ↑(L x)) := by
  let E := {p : X × ℝ | D p.1 ∧ c p.1 ≤ p.2}
  have bd : closure E ⊆ {p | 0 ≤ p.2} :=
    closure_minimal (fun p h => (nn _ h.1).trans h.2)
      (isClosed_le continuous_const continuous_snd)
  have ex (x : X) : ∃ b : WithTop ℝ, 0 ≤ b ∧ ∀ a : ℝ, b ≤ ↑a ↔ (x,a) ∈ closure E := by
    let fiber := {a | (x,a) ∈ closure E}
    by_cases h : fiber.Nonempty
    · have cl : IsClosed fiber := isClosed_closure.preimage (continuous_const.prodMk continuous_id)
      have m := cl.isLeast_csInf h ⟨0, fun a ha => bd ha⟩
      refine ⟨_, WithTop.coe_nonneg.mpr (bd m.1), fun a => ?_⟩
      rw [WithTop.coe_le_coe]
      refine ⟨fun ha => ?_, fun h => m.2 h⟩
      have k := map_mem_closure (t := E)
        (continuous_fst.prodMk (continuous_snd.max (continuous_const (y := a)))) m.1
        (fun _ h => ⟨h.1, le_max_of_le_left h.2⟩)
      simpa [max_eq_right ha] using k
    · exact ⟨⊤, le_top, fun a => iff_of_false (WithTop.coe_lt_top a).not_ge (fun ha => h ⟨a,ha⟩)⟩
  choose f nf hf using ex
  have le (x : X) (d : D x) : f x ≤ ↑(c x) := (hf ..).mpr (subset_closure ⟨d, le_rfl⟩)
  refine ⟨f, ?_, nf, le, ?_, ?_⟩
  · apply lowerSemicontinuous_iff_isClosed_preimage.mpr
    intro a
    cases a with
    | top => simp
    | coe a =>
      simp only [preimage, mem_Iic, hf]
      exact isClosed_closure.preimage (continuous_id.prodMk continuous_const)
  · have b (t : ℝ) (ht : 0 < t) (x : X) : f (dil t x) ≤ ↑t * f x := by
      cases e : f x with
      | top => rw [WithTop.mul_top (WithTop.coe_pos.mpr ht).ne']; exact le_top
      | coe a =>
        rw [← WithTop.coe_mul, hf]
        refine map_mem_closure (f := fun p => (dil t p.1, t*p.2)) (by fun_prop) ((hf x a).mp e.le) ?_
        intro p hp
        exact ⟨(scale _ hp.1 t ht).1, (scale _ hp.1 t ht).2.le.trans
          (mul_le_mul_of_nonneg_left hp.2 ht.le)⟩
    intro t ht x
    rcases ht.eq_or_lt with rfl | h
    · simp [show f 0 = 0 from le_antisymm (by simpa [cz] using le 0 z) (nf _)]
    have k := WT.mul_le h.le (b t⁻¹ (by positivity) (dil t x))
    rw [← dil_mul (by positivity) ht, inv_mul_cancel₀ h.ne', dil_one, WT.mul_inv_cancel h.ne'] at k
    exact (b _ h _).antisymm k
  · intro L hL add
    apply GeoConvex.of_bound
    intro x y a b hx hy t
    simp only [WT.slide_le, ← WithTop.coe_add, hf] at hx hy ⊢
    have k := map_mem_closure₂ (u := E) (f := fun p q => (chord p.1 q.1 t,
        (1 - t) * (p.2 + L p.1) + (t : ℝ)*(q.2 + L q.1) + -L (chord p.1 q.1 t)))
      (by unfold Function.uncurry; fun_prop) hx hy
      (by
        intro p hp q hq
        refine ⟨closed _ _ hp.1 hq.1 t, le_add_neg_iff_add_le.mpr
          ((add _ _ hp.1 hq.1 t).trans ?_)⟩
        gcongr
        · exact sub_nonneg.mpr t.property.2
        · exact hp.2
        · exact t.property.1
        · exact hq.2)
    simpa using k

end Envelope

section Extension

open ShaFiniteness (Simple SimpleOn spread)

variable {X : Type*} [Flags X] [CutTheory X] [ScoreTheory X]

lemma extend (Q : Obj X → WithTop ℝ) (nonneg : ∀ U, 0 ≤ Q U)
    (bot : Q ⊥ = 0) (top : Q ⊤ = 0) (submod : Submod Q) :
    ∃ f : X → WithTop ℝ, LowerSemicontinuous f ∧
      (∀ x, 0 ≤ f x) ∧ (∀ t, f (anchor t) = 0) ∧
      (∀ U, f (ind U) ≤ Q U) ∧ ConeHomog f ∧
      (∀ L : X → ℝ, Continuous L → L 0 = 0 →
        (∀ x, Simple x → spread (fun U => L (ind U)) x = L x) →
        Submod (fun U => Q U + ↑(L (ind U))) →
        GeoConvex (fun x => f x + ↑(L x))) := by
  let D := {U | Q U ≠ ⊤}
  have hb : ⊥ ∈ D := show Q ⊥ ≠ ⊤ by simp [bot]
  have ht : ⊤ ∈ D := show Q ⊤ ≠ ⊤ by simp [top]
  have both {u v} (hu : u ∈ D) (hv : v ∈ D) : u ⊓ v ∈ D ∧ u ⊔ v ∈ D :=
    WithTop.add_ne_top.mp (ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨hu,hv⟩) (submod u v))
  have hD : IsSublattice D :=
    ⟨fun _ hx _ hy => (both hx hy).2, fun _ hx _ hy => (both hx hy).1⟩
  have ha (t : ℝ) : SimpleOn D (anchor t) :=
    ⟨ShaFiniteness.simple_anchor _, fun s => by rw [cut_anchor]; split <;> assumption⟩
  let r (U) := (Q U).untopD 0
  have rb : r ⊥ = 0 := by simp [r, bot]
  have rt : r ⊤ = 0 := by simp [r, top]
  have eqr {U} (h : U ∈ D) : ↑(r U) = Q U := by
    obtain ⟨a,e⟩ := WithTop.ne_top_iff_exists.mp h
    simp [r, ← e]
  have nn (x) (hx : SimpleOn D x) : 0 ≤ spread r x := by
    rw [ShaFiniteness.spread_eq_integral rt]
    exact MeasureTheory.integral_nonneg fun t =>
      WithTop.coe_nonneg.mp ((nonneg _).trans (eqr (hx.mem t)).ge)
  obtain ⟨f,lsc,nf,le,homog,conv⟩ := envelope (SimpleOn D) (spread r) nn
    (by simpa using ha 0) (ShaFiniteness.spread_zero rb)
    (fun x hx t h => ⟨hx.dil _, ShaFiniteness.spread_dil rb h.le _⟩)
    (fun _ _ hx hy => hx.chord hy hD)
  refine ⟨f, lsc, nf, fun t => le_antisymm ?_ (nf _), ?_, homog, ?_⟩
  · simpa [ShaFiniteness.spread_anchor rb, rt] using le _ (ha t)
  · intro U
    by_cases h : Q U = ⊤
    · rw [h]; exact le_top
    have hd : U ∈ D := h
    rw [← eqr hd, ← ShaFiniteness.spread_ind rb]
    exact le _ ⟨ShaFiniteness.simple_ind _, fun t => by rw [cut_ind]; split_ifs <;> assumption⟩
  · intro L cont z layer sub
    apply conv L cont
    intro x y hx hy t
    let p := fun U => r U + L (ind U)
    have pb : p ⊥ = 0 := by simp [p, rb, ind_bot, z]
    have sp {z'} (hz : SimpleOn D z') : spread p z' = spread r z' + L z' :=
      (hz.simple.spread_add rb (by simp [ind_bot,z])).trans
        (congrArg _ (layer z' hz.simple))
    rw [← sp (hx.chord hy hD t), ← sp hx, ← sp hy]
    refine hx.spread_chord_le hy hD pb ?_ t
    intro a ha b hb
    dsimp only [p]
    apply WithTop.coe_le_coe.mp
    simp only [WithTop.coe_add, eqr ha, eqr hb, eqr (both ha hb).1, eqr (both ha hb).2]
    exact sub a b

end Extension

section Test

variable {P : Type} {ν : P → ℝ} {S : Stage ν} {A : S.F}

lemma test_fee {f : S.X A → WithTop ℝ} (hf : ConeCost f) (nn : ∀ x, 0 ≤ f x)
    (s : Finset P) {m : S.X A} (hm : f m = 0)
    (conv : GeoConvex (aug ν S.R f s (fun v => S.R v m) 0)) (x : S.X A) :
    (S.fee s x m (fun v => S.R v m) : WithTop ℝ) ≤ f x := by
  let W := ∑ v ∈ s, ν v
  have nw (v) := (S.pos v).le
  have hw : 0 ≤ W := Finset.sum_nonneg (fun v _ => nw v)
  let z := fun v => S.R v m
  have sol (v) := (S.solar (A := A) v).toIsSolar
  have hc : ConeCost (aug ν S.R f s z 0) :=
    ⟨conv, lsc_aug ν sol _ _ _ _ hf.lsc, hf.homog.aug ν sol ..⟩
  have hn : IsHN (aug ν S.R f s z 0) (dil W m) := by
    intro y
    rw [objective, objective, hc.homog hw, size_dil hw, aug, hm, zero_add,
      reward_zero_ref]
    simp only [z, fun v => (sol v).charge_self, ← Finset.sum_mul,
      ← WithTop.coe_mul, ← WithTop.coe_add]
    rw [aug]
    refine le_trans ?_ (add_le_add (add_le_add (nn y) le_rfl) le_rfl)
    rw [zero_add, ← WithTop.coe_add, WithTop.coe_le_coe]
    have b := le_trans (le_abs_self _) (abs_reward sol s z 0 y nw)
    simp only [z, fun v => (sol v).size, size_zero, ← Finset.sum_mul] at b
    dsimp only [W]
    linarith [sq_nonneg (size y - (∑ i ∈ s, ν i) * size m)]
  have b := hn.support hc x
  rw [aug_zero_ref, WT.le_slide, neg_neg, pair_dil_right hw, ← WithTop.coe_add, add_comm] at b
  simp only [Bare.fee, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  exact b

lemma convex_tight (f : S.X A → WithTop ℝ) (s : Finset P)
    (hc : ∀ z, (∀ v, Capped (z v)) → GeoConvex (aug ν S.R f s z 0))
    (z : ∀ v, S.Y v A) (hz : ∀ v, Tight (z v)) :
    GeoConvex (aug ν S.R f s z 0) := by
  let Z := fun r v => clip (z v) (-r) r
  have lim : Tendsto Z atTop (𝓝 z) :=
    tendsto_pi_nhds.mpr fun v => (hz v).tendsto_clip
  have l (w) : Tendsto (fun r => aug ν S.R f s (Z r) 0 w) atTop (𝓝 (aug ν S.R f s z 0 w)) :=
    tendsto_const_nhds.add (((continuous_reward ν (fun v => (S.solar v).toIsSolar) s
      continuous_id continuous_const continuous_const).neg.tendsto _).comp lim).wt
  intro x y t
  exact le_of_tendsto_of_tendsto' (l _)
    (((l x).wtMul (sub_nonneg.mpr t.property.2)).add ((l y).wtMul t.property.1))
    (fun r => hc _ (fun _ => capped_clip ..) x y t)

attribute [local instance] recognitionAPI cutAPI strikeAPI displAPI scoreAPI

lemma spread_reward (z : ∀ v, S.Y v A) {x : S.X A} (hx : ShaFiniteness.Simple x) (s : Finset P) :
    ShaFiniteness.spread (fun U => reward ν S.R s z 0 (ind U)) x = reward ν S.R s z 0 x := by
  classical
  have sol (v) := S.arith (A := A) |>.ordered v
  simp only [reward_zero_ref]
  induction s using Finset.induction_on with
  | empty => simp [ShaFiniteness.spread, layer]
  | @insert v s hv ih =>
    simp only [Finset.sum_insert hv]
    rw [hx.spread_add ?_ ?_, ih, ShaFiniteness.spread_mul, spread_charge (sol v) hx] <;>
      simp [ind_bot, fun v => (sol v).charge_zero_left]

lemma Rival.get {q : S.X A → WithTop ℝ} (h : Rival S q) :
    ∃ f : S.X A → WithTop ℝ, ConeCost f ∧
      (∀ x, IsInd x → f x ≤ q x) ∧
      (∀ x, f x ≤ S.h x) ∧
      (∀ m, S.h m = 0 → ∀ s x, (S.fee s x m (fun v => S.R v m) : WithTop ℝ) ≤ f x) := by
  let Q := fun U => q (ind U)
  have indcut (U : Obj (S.X A)) : IsInd (ind U) := IndicatorObj.good U
  have nn (U) : 0 ≤ Q U := h.nonneg (indcut U)
  have le (U) : Q U ≤ S.h (ind U) := h.le (indcut U)
  have bot : Q ⊥ = 0 := le_antisymm (by simpa [ind_bot, S.arith.zero] using le ⊥) (nn _)
  have top : Q ⊤ = 0 := le_antisymm (by simpa [ind_top, S.arith.anchor] using le ⊤) (nn _)
  have sub (s) (z) (hz : ∀ v, Capped (z v)) :
      Submod (fun U => Q U + ↑(-reward ν S.R s z 0 (ind U) : ℝ)) := by
    intro u v
    simp only [Q, reward_zero_ref, ind_inf, ind_sup]
    exact h.aug_submod s z hz (indcut u) (indcut v)
  have sm : Submod Q := by simpa [reward_zero_ref] using sub ∅ (fun _ => 0) (fun _ => capped_zero)
  obtain ⟨f, lsc, nf, anchor, cut, hom, cv⟩ := extend Q nn bot top sm
  have hc (s z) (hz : ∀ v, Capped (z v)) : GeoConvex (aug ν S.R f s z 0) := by
    have sol (v) := (S.solar (A := A) v).toIsSolar
    exact cv (fun x => -reward ν S.R s z 0 x)
      (continuous_reward ν sol s continuous_const continuous_const continuous_id).neg
      (by rw [reward_zero ν sol, neg_zero])
      (fun x hx => by rw [ShaFiniteness.spread_neg, spread_reward z hx])
      (sub s z hz)
  have hf : ConeCost f :=
    ⟨by simpa only [aug_empty] using hc ∅ (fun _ => 0) (fun _ => capped_zero), lsc, hom⟩
  have le' := detect_le hf S.arith.btCost nf (fun U => (cut U).trans (le U))
    (fun t => (anchor t).trans (S.arith.anchor t).symm)
  refine ⟨f, hf, fun x hx => cut ⟨x,hx⟩, le', fun m hm s x => ?_⟩
  exact test_fee hf nf s ((le' m).trans_eq hm |>.antisymm (nf m))
    (convex_tight f s (hc s) _ (fun v => (S.arith.ordered v).tight m)) x

end Test

section Compound

variable {P : Type} {ν : P → ℝ} {S : Stage ν} {A : S.F}

lemma leftInd {x : S.X A} (hx : IsInd x) (B : S.F) : IsInd (x ⊗ᵍ (0 : S.X B)) := by
  refine ⟨by simpa using ten_mono hx.1 (le_refl (0 : S.X B)), ?_, ?_⟩
  · have h := ten_mono hx.2.1 (le_refl (anchor 0 : S.X B))
    rw [anchor_ten_anchor] at h
    simpa using h
  · rw [len_ten, len_zero, add_zero, Web.size_ten_zero]; exact hx.2.2

lemma rightInd {x : S.X A} (hx : IsInd x) (B : S.F) : IsInd ((0 : S.X B) ⊗ᵍ x) := by
  refine ⟨by simpa using ten_mono (le_refl (0 : S.X B)) hx.1, ?_, ?_⟩
  · have h := ten_mono (le_refl (anchor 0 : S.X B)) hx.2.1
    rw [anchor_ten_anchor] at h
    simpa using h
  · rw [len_ten, len_zero, zero_add, Web.size_zero_ten]; exact hx.2.2

lemma powInd {x : S.X A} (hx : IsInd x) {n y} (h : InPow x n y) : IsInd y := by
  induction h with
  | here => exact leftInd hx _
  | there _ ih => exact rightInd ih _

lemma compound₁ (x : S.X A) (b : WithTop ℝ)
    (n : ℕ) (p : S.X (powReg A n) → WithTop ℝ)
    (zero : p 0 = 0) (add : ∀ y z, p (cadd y z) ≤ p y + p z)
    (bound : ∀ y, InPow x n y → p y ≤ b) :
    p (powPt x n) ≤ n • b := by
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    have split : powPt x (n+1) = cadd (x ⊗ᵍ (0 : S.X (powReg A n)))
        ((0 : S.X A) ⊗ᵍ powPt x n) := by rw [← ten_cadd]; simp [powPt_succ]
    rw [split, succ_nsmul']
    refine (add ..).trans (add_le_add (bound _ .here)
      (ih (fun y => p ((0 : S.X A) ⊗ᵍ y)) ?_ ?_ (fun _ h => bound _ (.there h))))
    · rwa [Web.ten_zero]
    · intro y z
      have a := add ((0 : S.X A) ⊗ᵍ y) ((0 : S.X A) ⊗ᵍ z)
      rwa [← ten_cadd, zero_cadd] at a

end Compound

public theorem proved : API where
  rigid := by
    intro P ν S hw A x hx b h
    cases b with
    | top => exact le_top
    | coe b =>
      by_contra! high
      obtain ⟨n,pos,B,y,s,_,m,_,⟨hm,rfl⟩,bad⟩ := hw.witness x b high
      obtain ⟨q,hq,bound⟩ := h n B pos
      obtain ⟨f, hf, cut, le, fee⟩ := hq.get
      refine bad.not_ge ((fee _ (hm.height S.isHeight) s _).trans ?_)
      have a := hf.cadd (powPt x n ⊗ᵍ (0 : S.X B)) ((0 : S.X (powReg A n)) ⊗ᵍ y)
      rw [← ten_cadd, zero_cadd, cadd_zero] at a
      rw [WithTop.coe_mul, WT.cast_nat_mul]
      refine a.trans (add_le_add ?_ ?_)
      · apply compound₁ x b n (fun w => f (w ⊗ᵍ (0 : S.X B)))
        · rw [Web.ten_zero, hf.zero]
        · intro u v
          have a := hf.cadd (u ⊗ᵍ (0 : S.X B)) (v ⊗ᵍ (0 : S.X B))
          rwa [← ten_cadd, zero_cadd] at a
        · exact fun w hw => (cut _ (leftInd (powInd hx hw) B)).trans (bound _ hw)
      · refine (le _).trans ?_
        rw [S.isHeight.h_ten, S.arith.zero, zero_add]

end OAI.NumberTheory.BSD.C02.Rig
