module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Impl.Auto
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.BanSlice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Cost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sequential

/-!
# Operator cost completeness

Given rapidly decaying step bounds, we obtain limits on each input
section, locally for some tail, by imposing all step bounds for
that tail; the cost of doing so tends to zero. We glue such limits
and check cost convergence with the same bound. This works sliced.
Global cost structure is then a corollary, by working at the slice
over the terminal test.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

namespace Impl

section Local

variable {X : P.RAb} {U V : P.C}

private def LocalLim (B : Gauge X) (x : ℕ → X U) (y : X U) : Prop :=
  Loc fun f => B.HasLim (fun n => X.res f (x n)) (X.res f y)

variable {B : Gauge X} {x : ℕ → X U} {y z : X U}

private theorem LocalLim.unique (hy : LocalLim B x y) (hz : LocalLim B x z) : y = z :=
  X.sheaf.sep ((Loc.and hy hz).mono fun _ h => h.1.unique h.2)

private theorem LocalLim.res (hy : LocalLim B x y) (f : V ⟶ U) :
    LocalLim B (fun n => X.res f (x n)) (X.res f y) :=
  (Loc.res hy f).mono fun _ h => by simpa using h

private theorem LocalLim.add {x' : ℕ → X U} (hy : LocalLim B x y) (hz : LocalLim B x' z) :
    LocalLim B (fun n => x n + x' n) (y+z) :=
  (Loc.and hy hz).mono fun _ h => by simpa using h.1.add h.2

private theorem LocalLim.of_global (hy : B.HasLim x y) : LocalLim B x y :=
  Loc.pure fun f => hy.res f

private theorem LocalLim.scalar {C : Banach 𝕜 X} (hy : LocalLim C.toGauge x y) (a : 𝕜) :
    LocalLim C.toGauge (fun n => C.scalar a (x n)) (C.scalar a y) := by
  refine Loc.mono hy ?_
  intro V f hf t ht
  obtain ⟨r, hr, hr'⟩ : ∃ r > 0, ‖a‖*r ≤ t := by
    refine ⟨t/(‖a‖+1), by positivity, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  simp only [PreAb.Hom.natural, ← PreAb.Hom.app_sub]
  filter_upwards [hf r hr] with n hn
  exact C.mono_mem hr' (C.scalar_mem a hn)

private theorem localLim_exists
    (h : Loc (fun f => ∃ z, B.HasLim (fun n => X.res f (x n)) z)) :
    ∃ y, LocalLim B x y := by
  obtain ⟨y, hy⟩ := X.sheaf.glue _ (fun {_} _ _ h {_} g => by simpa using h.res g)
    (fun _ _ _ h g => h.unique g) h
  refine ⟨y, h.mono ?_⟩
  rintro V f ⟨z, hz⟩
  rwa [hy f z hz]

end Local

section Bound

variable {U : P.C} {X : P.RAb}

private def δ (n : ℕ) : ℝ := Real.exp (-↑n)
private theorem δp (n) : 0 < δ n := Real.exp_pos _
private theorem δs (n) : Summable (fun k => δ (k+n)) :=
  (summable_nat_add_iff n).mpr Real.summable_exp_neg_nat

private def σ (n : ℕ) : ℝ := ∑' k, δ (k+n)
private theorem σt : Tendsto σ atTop (𝓝 0) := tendsto_sum_nat_add δ
private theorem σe : Tendsto (fun n => ENNReal.ofReal (σ n)) atTop (𝓝 0) := by
  simpa using (ENNReal.tendsto_ofReal σt)

/-- Sectionwise estimate for a tail. -/
private theorem tail (B : Gauge X) (x : ℕ → X U) {r : ℝ} (hr : 0 < r) (n : ℕ)
    (hx : ∀ k, B.ball (δ (k+n) * r) (x ((k+n)+1) - x (k+n))) :
    ∃ z, B.HasLim x z ∧ ∀ t, σ n * r < t → B.ball t (z - x n) := by
  obtain ⟨z, hz⟩ := B.complete (x <| · + n) (fun k => δ (k + n) * r)
    (fun _ => mul_nonneg (δp _).le hr.le) ((δs _).mul_right _)
    (fun k => by rw [add_right_comm]; exact hx k)
  refine ⟨z, ?_, ?_⟩
  · intro t ht
    rw [← map_add_atTop_eq_nat n, eventually_map]
    exact Balls.hasLim_of_bounds (r := fun k => δ (k+n)*r) hz t ht
  · simpa [σ, tsum_mul_right] using hz 0

private theorem cost_tail [P.Saturated] (B : Gauge X) (x : ℕ → X U) {r : ℝ} (hr : 0 < r)
    (hx : ∀ k ⦃V⦄ (a : V ⟶ U),
      (B.ball (δ k * r)).cost (X.res a (x (k+1) - x k)) ≤ ENNReal.ofReal (δ k))
    (n : ℕ) :
    cost (fun a => ∃ z, B.HasLim (fun i => X.res a (x i)) z ∧
      ∀ t, σ n * r < t → B.ball t (z - X.res a (x n))) ≤ ENNReal.ofReal (σ n) := by
  rw [σ, ENNReal.ofReal_tsum_of_nonneg (fun _ => (δp _).le) (δs _)]
  refine le_trans ?_ (cost_all_nat (fun k _ a => B.ball (δ (k+n) * r)
    (X.res a (x ((k+n)+1) - x (k+n)))) _ ?_ ?_)
  · exact cost_mono fun a ha => tail B _ hr n (fun k => by simpa using ha k)
  · intro k V W a b h
    simpa using (B.ball _).res b h
  · intro k V a
    exact (cost_mono fun b hb => by simpa using hb).trans (hx _ a)

end Bound

open BanSlice

section Slice

variable [P.Saturated] {U V : P.C} {X Y : BanSlice 𝕜 U}

private def Rapid (f : ℕ → (X ⟶ Y)) : Prop :=
  ∀ n, raw X Y (f (n+1) - f n).hom (-↑n) ≤ ENNReal.ofReal (δ n)

variable {f : ℕ → (X ⟶ Y)}

private theorem Rapid.cost_tail (hf : Rapid f) (a : V ⟶ U)
    {r : ℝ} (hr : 0 < r) {x : X.base.obj V} (hx : X.ball r x) (n : ℕ) :
    cost (fun b => ∃ z, Y.base.gauge.HasLim (fun i => Y.base.obj.res b ((f i).hom a x)) z ∧
      ∀ t, σ n * r < t → Y.ball t (z - Y.base.obj.res b ((f n).hom a x)))
        ≤ ENNReal.ofReal (σ n) := by
  apply Impl.cost_tail Y.base.gauge.toGauge _ hr
  intro k W b
  change (Y.ball _).cost (Y.base.obj.res b ((f (k+1) - f k).hom a x)) ≤ _
  rw [(f (k+1) - f k).hom.natural]
  exact (cost_le_raw _ _ hr (b ≫ a) ((X.ball r).res b hx)).trans (hf k)

omit [P.Saturated] in
private theorem app_res {W} (g : X ⟶ Y) (a : V ⟶ U) (b : W ⟶ V) (x) :
    Y.base.obj.res b (g.hom a x) = g.hom (b ≫ a) (X.base.obj.res b x) :=
  g.hom.natural ..

omit [P.Saturated] in
private theorem app_add (g : X ⟶ Y) (a : V ⟶ U) (x y : X.base.obj V) :
    g.hom a (x+y) = g.hom a x + g.hom a y :=
  g.hom.app_add ..

private theorem Rapid.exists_lim (hf : Rapid f) (a : V ⟶ U) (x : X.base.obj V) :
    ∃ y, LocalLim Y.base.gauge.toGauge (fun i => (f i).hom a x) y := by
  refine localLim_exists ((X.base.gauge.loc x).bind ?_)
  rintro W b ⟨r, hr, hx⟩
  constructor
  · intro W' c hc
    simp only [Y.base.obj.res_comp, Y.base.obj.res_silent c hc]
    exact ⟨0, Y.base.gauge.hasLim_const 0⟩
  · intro W' c
    apply bot_unique
    apply ge_of_tendsto σe
    refine .of_forall fun n => le_trans ?_ (hf.cost_tail (c ≫ b ≫ a) hr
      ((X.ball r).res c hx) n)
    refine cost_mono ?_
    rintro W'' d ⟨z, hz, -⟩ W''' e
    refine ⟨Y.base.obj.res e z, ?_⟩
    simpa [app_res] using hz.res e

private theorem Rapid.exists_hom (hf : Rapid f) :
    ∃ g : X.obj ⟶ Y.obj, X.scalar.Inter Y.scalar g ∧
      ∀ ⦃V⦄ (a : V ⟶ U) (x : X.base.obj V),
        LocalLim Y.base.gauge.toGauge (fun i => (f i).hom a x) (g a x) := by
  choose g hg using fun (V) (a : V ⟶ U) x => hf.exists_lim a x
  have nat {V W} (a : V ⟶ U) (b : W ⟶ V) (x) :
      Y.base.obj.res b (g V a x) = g W (b ≫ a) (X.base.obj.res b x) := by
    apply LocalLim.unique _ (hg _ _ _)
    simpa [app_res] using (hg _ a x).res b
  have add {V} (a : V ⟶ U) (x y) : g V a (x+y) = g V a x + g V a y := by
    apply (hg _ _ _).unique
    simpa [app_add] using (hg _ a x).add (hg _ a y)
  refine ⟨⟨g _, nat, add⟩, linear_iff.mpr ?_, hg⟩
  intro z V a x
  apply (hg V a (X.base.scalar z x)).unique
  simpa using (hg V a x).scalar z

private theorem Rapid.raw_lim (hf : Rapid f) (g : X.obj ⟶ Y.obj)
    (hg : ∀ ⦃V⦄ (a : V ⟶ U) (x : X.base.obj V),
      LocalLim Y.base.gauge.toGauge (fun i => (f i).hom a x) (g a x)) (t : ℝ) :
    Tendsto (fun i => raw X Y ((f i).hom - g) t) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds σe
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [σt.eventually (gt_mem_nhds (Real.exp_pos t))] with i hi
  refine raw_le_iff.mpr fun r hr _ a x hx => le_trans (cost_mono ?_) (hf.cost_tail a hr hx i)
  rintro W b ⟨z, hz, hz'⟩
  have eq := (LocalLim.of_global hz).unique ((hg a x).res b)
  rw [SliceR.sub_apply, Y.base.obj.res_sub, ← eq]
  simpa using Y.base.gauge.neg_mem (hz' _ (mul_lt_mul_of_pos_right hi hr))

omit [P.Saturated] in
private theorem cont_lim (g : X.obj ⟶ Y.obj)
    (h : Tendsto (fun i => raw X Y ((f i).hom - g) 0) atTop (𝓝 0)) : Cont X Y g := by
  refine tendsto_order.mpr ⟨fun _ h => (not_lt_bot h).elim, fun ε hε => ?_⟩
  have hs : 0 < ε/2 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨i, hi⟩ := (h.eventually (gt_mem_nhds hs)).exists
  obtain ⟨t, ht⟩ := ((f i).cont.eventually (gt_mem_nhds hs)).exists
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop
      (Real.exp t + Real.exp 0))] with u hu
  have q := raw_add (X := X) (Y := Y) (f i).hom (-((f i).hom - g)) hu
  rw [neg_sub, add_sub_cancel] at q
  have r : raw X Y (g - (f i).hom) 0 = raw X Y ((f i).hom - g) 0 := by
    rw [← neg_sub, raw_neg]
  rw [r] at q
  exact q.trans_lt (by simpa using ENNReal.add_lt_add ht hi)

theorem raw_series (f : ℕ → (X ⟶ Y))
    (h : ∀ n, raw X Y (f (n+1) - f n).hom (-↑n) ≤ ENNReal.ofReal (Real.exp (-↑n))) :
    ∃ g, ∀ t, Tendsto (fun n => raw X Y (f n - g).hom t) atTop (𝓝 0) := by
  replace h : Rapid f := h
  obtain ⟨g, gl, hg⟩ := h.exists_hom
  have lim := h.raw_lim g hg
  exact ⟨⟨g, gl, cont_lim g (lim 0)⟩, lim⟩

end Slice

section Global

variable {X Y : Ban 𝕜 P}

private abbrev overHom (f : X ⟶ Y) : (X.over P.k.term).obj ⟶ (Y.over P.k.term).obj :=
  (P.over P.k.term).map f.hom

private def op (f : X ⟶ Y) : ℝ → ℝ≥0∞ :=
  raw (X.over P.k.term) (Y.over P.k.term) (overHom f)

private theorem op_scaled (f : X ⟶ Y) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    op f t = h ((X.ball r).image f.hom) (Y.ball (Real.exp t*r)) := by
  rw [h_image]
  apply eq_of_forall_ge_iff
  intro c
  rw [op, raw_scaled_le_iff (f.linear.map (P.over P.k.term)) hr, h_le_iff]
  simp only [Part.cost_preimage]
  exact ⟨fun h _ _ hx => h (P.k.exit _) _ hx, fun h _ _ _ hx => h hx⟩

variable [P.Saturated]

private theorem op_lim (f : X ⟶ Y) : Tendsto (op f) atTop (𝓝 0) := by
  have ha : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_neg_atTop_nhds_zero,
      .of_forall fun _ => Real.exp_pos _⟩
  refine ((ban_continuous f.hom _ zero_lt_one).comp ha).congr fun t => ?_
  rw [Function.comp_apply, op_scaled _ _ (Real.exp_pos (-t)), ← Real.exp_add, add_neg_cancel,
    Real.exp_zero]

private def overMap (f : X ⟶ Y) : X.over P.k.term ⟶ Y.over P.k.term :=
  ⟨overHom f, f.linear.map (P.over P.k.term), op_lim f⟩

private theorem overMap_surj : Function.Surjective (overMap (X := X) (Y := Y)) := by
  intro f
  obtain ⟨g, hg⟩ := (P.over P.k.term).map_surjective (X := X.obj) (Y := Y.obj) f.hom
  refine ⟨⟨g, fun z => (P.over P.k.term).map_injective ?_⟩, hom_ext hg⟩
  rw [Functor.map_comp, Functor.map_comp, hg]
  exact f.linear z

private abbrev costs : CostCat (Ban 𝕜 P) where
  ocost := op
  ocost_zero := raw_zero _ _
  ocost_neg f := raw_neg (overHom f)
  ocost_add f g := raw_add (overHom f) (overHom g)
  ocost_comp f g := raw_comp (overHom f) (overHom g)
  ocost_id X := raw_id (X.over _)
  ocost_mono f := raw_mono (overHom f)
  ocost_sep _ h := Ban.hom_ext ((P.over P.k.term).map_injective (raw_sep h))
  ocost_tendsto := op_lim
  ocost_series f h := by
    obtain ⟨g, hg⟩ := raw_series (fun n => overMap (f n)) h
    obtain ⟨g, rfl⟩ := overMap_surj g
    exact ⟨g, hg⟩

theorem exists_cost_ban :
    ∃ _ : CostCat (Ban 𝕜 P), CostLinear 𝕜 (Ban 𝕜 P) ∧
      ∀ {X Y : Ban 𝕜 P} (f : X ⟶ Y) (t : ℝ),
        ocost f t = h ((X.ball 1).image f.hom) (Y.ball (Real.exp t)) ∧
        ∀ r > 0,
          ocost f t = h ((X.ball r).image f.hom) (Y.ball (Real.exp t*r)) ∧
          ocost f t = h (X.ball r) ((Y.ball (Real.exp t*r)).preimage f.hom) ∧
          (ocost f t = 0 ↔ (X.ball r).image f.hom ≤ Y.ball (Real.exp t*r)) := by
  let : CostCat (Ban 𝕜 P) := costs
  refine ⟨costs, ⟨fun z f => raw_comp_scalar (overHom f) z⟩, ?_⟩
  intro X Y f t
  constructor
  · change op f t = _
    simpa only [mul_one] using op_scaled f t zero_lt_one
  · intro r hr
    exact ⟨op_scaled f t hr, (op_scaled f t hr).trans (h_image ..),
      (eq_iff_eq_cancel_right.mpr (op_scaled f t hr)).trans h_eq_zero⟩

end Global

end Impl
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
