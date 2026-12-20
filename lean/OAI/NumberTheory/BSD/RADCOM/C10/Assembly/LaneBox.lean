module

public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Lane
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Variation
import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.BoxFee
import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.BoxAPI
import OAI.NumberTheory.BSD.RADCOM.C10.Geo.WordSplit
import OAI.NumberTheory.BSD.RADCOM.C10.Letter.Cylinder
import OAI.NumberTheory.BSD.RADCOM.C10.Site.Budget
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Degree
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Cost
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

/-!
# A lane box

Split samples into active and passive slots, placing all variation
in the former.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C10
attribute [local instance_reducible] Scale.raw
open Sheet Filter Topology

variable {s : Kit} {D C R Λ : Type} [Fintype D] [Fintype C]
  [Fintype R] [Nonempty R] [Fintype Λ]

variable {Y : s.N.Ob} {a : D ↪ C}
  {A J : Type} [Fintype A] [Fintype J]

private theorem Spread.split_mul {Ω : Samples} {x y : ℝ}
    {f : Ω.power A → ℝ} {g : Ω.power J → ℝ}
    (e : A ⊕ J ≃ C)
    (h : Spread (Ω.power A) 1 x f) (k : Spread (Ω.power J) 1 y g) :
    Spread (Ω.power C) 1 (x*y)
      (fun ω => f (fun i => ω (e (.inl i))) * g (fun i => ω (e (.inr i)))) where
  integrable := Ω.integrable_split e h.integrable k.integrable
  eq := by rw [Ω.integral_split e f g, ← h.eq, ← k.eq]; simp

variable [s.Law]

namespace Stage
omit [Fintype D] [Fintype C]
variable {Ω : Samples} {a : D → C} (S : Stage s Ω a) {Z : HMat D}

private theorem spread_mass (hz : Z ∈ S.dom) (v : Ends S.Tpl) :
    Spread Ω S.r (S.mass v.lo v.hi Z) (S.bias v Z) :=
  (S.spread_ρ hz _).sub (S.spread_ρ hz _)

public theorem continuous_bias (hz : Z ∈ S.dom) (v : Ends S.Tpl) :
    Continuous (S.bias v Z) := (S.continuous_rk hz _).sub (S.continuous_rk hz _)

public theorem bias_nonneg (hz : Z ∈ S.dom) {v : Ends S.Tpl} (hv : v.lo ≤ v.hi) (ω) :
    0 ≤ S.bias v Z ω :=
  sub_nonneg.mpr (Term.rk_mono (S.cov_legal hz ω) hv)

public theorem fee_nil [s.CostLimit] (hz : Z ∈ S.dom) {x : QCol D} {U : S.Tpl}
    (hu : S.h Z x U = 0) {t r} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    S.F Z x U t r = 0 :=
  le_antisymm ((S.F_le_neg_h hz x U ht hr).trans (by rw [hu, neg_zero]))
    (S.F_nonneg hz x U ht hr)

end Stage

namespace Root

variable (r : Root s) (e : A ⊕ J ≃ C)

local notation "l" => Function.Embedding.inl.trans e.toEmbedding
local notation "k" => Function.Embedding.inr.trans e.toEmbedding
local notation "τ" => Split.repeat (Split.ofEquiv e) r.geo.P

omit [s.Law] in
private theorem peelBox (U : r.Tpl A 1) (V : r.Tpl J Y) :
    (r.pair l k U V).map _ (r.Cf.peel e 1 Y) =
      Term.box (r.geo.P.repeatEmb l) (r.geo.P.repeatEmb k) U V :=
  r.map_peel_pair e U V

omit [s.Law] in
private theorem peelOn :
    r.Cf.peel e 1 Y :ₒ r.Cf.letter C Y ⟶ (r.Cf.letter A 1 * r.Cf.letter J Y) := by wt

omit [s.Law] in
private theorem tile_le {u : Ends (r.Tpl A 1)} {v : Ends (r.Tpl J Y)}
    (hu : u.lo ≤ u.hi) (hv : v.lo ≤ v.hi) :
    (r.tile e u v).lo ≤ (r.tile e u v).hi := by
  refine sup_le (inf_le_inf ?_ le_rfl) (inf_le_inf le_rfl (r.cyl_mono k hv))
  exact Term.amp_mono (r.cyl_mono l hu) Y

variable (p : A ≃ D)
local notation "S" => r.stage a Y
local notation "L" => r.all A
local notation "K" => r.stage (Function.Embedding.refl J) Y

variable (hp : ∀ i, a (p i) = e (.inl i)) {Z : HMat D}
include hp

omit [s.Law] in
private theorem cov_eq (ω) :
    (S).cov Z ω =
      (τ).anc.block ((L).cov (Z.select p) (ω ∘ l)) ((K).cov 0 (ω ∘ k)) :=
  r.geo.cov_word_split_left a (.refl A) (.refl J) (Split.ofEquiv e) p hp Z ω

omit [s.Law] in
private theorem probe_eq (x : QCol D) :
    (S).B * x = (QMat.select (r.geo.P.repeatEmb l).anc).adj * ((L).B * (QMat.select p * x)) := by
  rw [← QMat.mul_assoc (L).B, ← QMat.mul_assoc]
  exact congrArg (· * x) (r.geo.B_word_split_left a (.refl A) (Split.ofEquiv e) p hp)

local notation "Z'" => Z.select p
variable (hz : Z ∈ (r.stage a Y).dom) (ha : Z.select p ∈ (r.all A).dom)
include hz ha

private theorem rk_pair (U : r.Tpl A 1) (V : r.Tpl J Y) (ω) :
    (r.pair l k U V).rk ((S).cov Z ω) =
      U.rk ((L).cov Z' (ω ∘ l)) * V.rk ((K).cov 0 (ω ∘ k)) := by
  rw [← Term.rk_map_of_mono ((S).cov_legal hz ω) (r.peelOn e) (by wt), peelBox,
    r.cov_eq e p hp]
  exact Term.rk_box U V τ ((L).cov_legal ha _) ((K).cov_legal (K).zero_mem_dom _)

private theorem ρ_pair (U : r.Tpl A 1) (V : r.Tpl J Y) :
    (S).ρ Z (r.pair l k U V) = (L).ρ Z' U * (K).ρ 0 V :=
  Spread.congr (S).r_pos ((S).spread_ρ hz _)
    (Spread.split_mul e ((L).spread_ρ ha _) ((K).spread_ρ (K).zero_mem_dom _))
      (r.rk_pair e p hp hz ha U V)

private theorem fee_pair (x : QCol D) (U : r.Tpl A 1) (V : r.Tpl J Y)
    {t b} (ht : 0 ≤ t) (hb : 0 ≤ b) :
    (S).F Z x (r.pair l k U V) t b = (L).F Z' (QMat.select p * x) U t b * (K).ρ 0 V := by
  apply Spread.congr (S).r_pos ((S).spread_F hz _ _ ht hb)
    (Spread.split_mul e ((L).spread_F ha _ _ ht hb) ((K).spread_ρ (K).zero_mem_dom _))
  intro ω
  rw [← Term.F_map ((S).cov_legal hz ω) _ (r.peelOn e) (by wt) _ ht hb, peelBox,
    r.cov_eq e p hp, r.probe_eq e p hp]
  exact Term.F_box τ ((L).cov_legal ha _) ((K).cov_legal (K).zero_mem_dom _) _ _ _ ht hb

variable {u : Ends (r.Tpl A 1)} {v : Ends (r.Tpl J Y)}
  (hu : u.lo ≤ u.hi) (hv : v.lo ≤ v.hi)
include hu hv

private theorem bias_tile (ω) :
    (S).bias (r.tile e u v) Z ω =
      (L).bias u Z' (ω ∘ l) * (K).bias v 0 (ω ∘ k) := by
  unfold Stage.bias
  rw [tile, Ends.box_lo, Ends.box_hi, rk_pair r e p hp hz ha,
    ← Term.rk_map_of_mono ((S).cov_legal hz ω) (r.peelOn e) (by wt),
    Term.map_sup, peelBox, peelBox, r.cov_eq e p hp,
    Term.rk_lo_box τ ((L).cov_legal ha _) ((K).cov_legal (K).zero_mem_dom _) hu hv]
  ring

private theorem mass_tile :
    (S).mass (r.tile e u v).lo (r.tile e u v).hi Z =
      (L).mass u.lo u.hi Z' * (K).mass v.lo v.hi 0 :=
  Spread.congr (S).r_pos ((S).spread_mass hz _)
    (Spread.split_mul e ((L).spread_mass ha _) ((K).spread_mass (K).zero_mem_dom _))
    (r.bias_tile e p hp hz ha hu hv)

private theorem fee_tile (x : QCol D) {t b} (ht : 0 ≤ t) (hb : 0 ≤ b) :
    (S).F Z x (r.tile e u v).lo t b =
      (L).F Z' (QMat.select p * x) u.hi t b * (K).ρ 0 v.lo +
      (L).F Z' (QMat.select p * x) u.lo t b * (K).mass v.lo v.hi 0 := by
  apply Spread.congr (S).r_pos ((S).spread_F hz _ _ ht hb)
    (.add (Spread.split_mul e ((L).spread_F ha _ _ ht hb) ((K).spread_ρ (K).zero_mem_dom _))
      (Spread.split_mul e ((L).spread_F ha _ _ ht hb) ((K).spread_mass (K).zero_mem_dom v)))
  intro ω
  rw [tile, Ends.box_lo, ← Term.F_map ((S).cov_legal hz ω) _ (r.peelOn e) (by wt) _ ht hb,
    Term.map_sup, peelBox, peelBox, r.cov_eq e p hp, r.probe_eq e p hp]
  exact Term.F_lo_box τ ((L).cov_legal ha _) ((K).cov_legal (K).zero_mem_dom _) hu hv _ ht hb

omit hz ha

private theorem tile_budget {ξ : r.Ω → ℝ} (hm : MeasureTheory.MemLp ξ 2 r.Ω.μ) {c}
    (hb : r.Ω.Budget ξ c (.refl A) ((L).bias u 0)) :
    r.Ω.Budget ξ c a ((S).bias (r.tile e u v) 0) := by
  rw [funext (r.bias_tile e p hp (S).zero_mem_dom
    (by rw [HMat.zero_select]; exact (L).zero_mem_dom) hu hv), HMat.zero_select]
  exact hb.passive ((K).continuous_bias (K).zero_mem_dom v)
    ((K).bias_nonneg (K).zero_mem_dom hv) hm e p hp

end Root

public section
namespace Site

variable {d : Site s}

omit [s.Law] in
theorem Laws.joint_mass_pos (hd : d.Laws) (R : Type) [Fintype R] [Nonempty R] :
    0 < (d.joint R).mass 0 := by
  rw [hd.mass]
  exact pow_pos hd.m_pos _

omit [s.Law] in
theorem Laws.ratio_mul (hd : d.Laws) (R : Type) [Fintype R] [Nonempty R] (w) :
    d.ratio R w * (d.joint R).mass 0 = w :=
  div_mul_cancel₀ _ (hd.joint_mass_pos R).ne'

namespace Lane

variable (hd : d.Laws) {p : R × Bool ≃ D} {w : ℝ} {v : Ends (d.r.Tpl C Y)}
  (h : d.Lane a p w v)
include hd h

omit [s.Law] in
theorem le : v.lo ≤ v.hi := by
  obtain ⟨_, _, e, _, _, hv, rfl⟩ := h.tile
  exact d.r.tile_le e (hd.joint R).le hv

local notation "S" => d.r.stage a Y
local notation "L" => d.r.all (R × Bool)

theorem nonneg : 0 ≤ w := by
  rw [← h.mass]
  exact sub_nonneg.mpr ((S).ρ_mono (S).zero_mem_dom (h.le hd))

theorem ratio_nonneg : 0 ≤ d.ratio R w :=
  div_nonneg (h.nonneg hd) (hd.joint_mass_pos R).le

theorem budget : d.r.Ω.Budget d.centered d.budget a ((S).bias v 0) := by
  obtain ⟨_, _, e, _, hp, hv, rfl⟩ := h.tile
  exact d.r.tile_budget e p hp (hd.joint R).le hv hd.centered_L2 (hd.joint_budget R)

omit hd h in
structure ScaledAt (d : Site s) (a : D ↪ C) (p : R × Bool ≃ D) (w : ℝ)
    (v : Ends (d.r.Tpl C Y)) (Z : HMat D) : Prop where
  rankT : (d.r.stage a Y).ρ Z v.hi = (d.r.stage a Y).ρ 0 v.hi
  mass : (d.r.stage a Y).mass v.lo v.hi Z =
    d.ratio R w * (d.joint R).mass (Z.select p)
  feeT (x) {t r} : 0 ≤ t → 0 ≤ r → (d.r.stage a Y).F Z x v.hi t r = 0
  feeK (x) {t r} : 0 ≤ t → 0 ≤ r →
    (d.r.stage a Y).F Z x v.lo t r = d.ratio R w *
      (d.r.all _).F (Z.select p) (QMat.select p * x) (d.joint R).K t r

theorem scaled [s.CostLimit] {Z} (hz : Z ∈ (S).dom) (ha : Z.select p ∈ (L).dom)
    (he : EndAt (L) (d.joint R).K (d.joint R).T (Z.select p) ((d.joint R).M (Z.select p))) :
    ScaledAt d a p w v Z := by
  obtain ⟨B, _, e, u, hp, hu, rfl⟩ := h.tile
  let V := d.r.stage (.refl B) Y
  have hv : (d.joint R).ends.lo ≤ (d.joint R).ends.hi := (hd.joint R).le
  have ha₀ : (0 : HMat D).select p ∈ (L).dom := by
    rw [HMat.zero_select]; exact (L).zero_mem_dom
  have hr : d.ratio R w = V.mass u.lo u.hi 0 := by
    rw [ratio, ← h.mass, d.r.mass_tile e p hp (S).zero_mem_dom ha₀ hv hu, HMat.zero_select]
    exact mul_div_cancel_left₀ _ (hd.joint_mass_pos R).ne'
  constructor
  · simp only [Root.tile, Ends.box_hi, Root.Tip.ends]
    rw [d.r.ρ_pair e p hp hz ha, d.r.ρ_pair e p hp (S).zero_mem_dom ha₀,
      HMat.zero_select, he.rankT]
  · rw [d.r.mass_tile e p hp hz ha hv hu, hr]
    exact mul_comm ..
  · intro x t b ht hb
    rw [Root.tile, Ends.box_hi, d.r.fee_pair e p hp hz ha _ _ _ ht hb,
      show (d.joint R).ends.hi = (d.joint R).T from rfl,
      (L).fee_nil ha (he.hT _) ht hb, zero_mul]
  · intro x t b ht hb
    rw [d.r.fee_tile e p hp hz ha hv hu _ ht hb,
      show (d.joint R).ends.hi = (d.joint R).T from rfl,
      (L).fee_nil ha (he.hT _) ht hb, zero_mul, zero_add, hr]
    exact mul_comm ..

end Lane
end Site

end
end OAI.NumberTheory.BSD.RADCOM.C10
