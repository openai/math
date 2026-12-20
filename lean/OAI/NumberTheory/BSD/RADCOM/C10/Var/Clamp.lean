module

public import OAI.NumberTheory.BSD.RADCOM.C10.Var.EndpointIn
public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Projection
public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Variation
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Compare
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Degree
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Cost
import OAI.NumberTheory.BSD.RADCOM.Pressure.Pens

/-!
# Clamped pressure

Penalty limit on an interval of templates. The normalized values are
decreasing by profile comparison. Saturation at the lower endpoint determines
a spot value; zero degree at the upper endpoint determines another.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Stage

open Filter Topology

variable {s : Kit} {Ω : Samples} {D C ι κ : Type} {a : D → C}
  [Fintype ι] [Fintype κ]
  (S : Stage s Ω a)

def clamped (K T : S.Tpl) (Z : HMat D) (x : QCol D)
    (p : Pens ι S.Tpl) (t r : ℝ) : ℝ :=
  S.W Z x ((p.push r K).push r T) (t + r) - r * S.ρ Z K

def clamp (K T : S.Tpl) (Z : HMat D) (x : QCol D)
    (p : Pens ι S.Tpl) (t : ℝ) : ℝ :=
  limUnder atTop (S.clamped K T Z x p t)

/-- Limit jump for clamped pressures. -/
def jumpLim (K T : S.Tpl) (p : Pens ι S.Tpl) (l : ℝ)
    (A B : S.Tpl) (Z : HMat D) (x : QCol D) (t : ℝ) : ℝ :=
  S.clamp K T Z x (p.push l B) t - S.clamp K T Z x (p.push l A) t + l * S.ρ Z A

def loss (Z : HMat D) (p : Pens ι S.Tpl) (U : S.Tpl) : ℝ :=
  ∑ i, p.w i * (S.ρ Z (p.tgt i ⊔ U) - S.ρ Z (p.tgt i))

lemma loss_single (Z) (l : ℝ) (A U : S.Tpl) :
    S.loss Z (.single l A) U = l * (S.ρ Z (A ⊔ U) - S.ρ Z A) := by
  simp [loss, Pens.single]

lemma loss_push (Z) (p : Pens ι S.Tpl) (l) (A U) :
    S.loss Z (p.push l A) U =
      S.loss Z p U + l * (S.ρ Z (A ⊔ U) - S.ρ Z A) := by
  simp [loss, Pens.push, Pens.append, Pens.single, Fintype.sum_sum_type]

lemma payoff_push {L : Type*} [SemilatticeSup L] [OrderBot L] [OrderTop L] {r : L → ℝ}
    (g : GapProfile r) (p : Pens ι L) (w : ℝ) (U : L) (t) :
    g.payoff (p.push w U) t = g.payoff p t - w * g.g U := by
  simp [GapProfile.payoff, Pens.push, Pens.append, Pens.single, Fintype.sum_sum_type, sub_add_eq_sub_sub]

variable [s.Law] {K T : S.Tpl} {Z : HMat D} (hZ : Z ∈ S.dom)
  (x : QCol D) {p : Pens ι S.Tpl} (hp : p.Nonneg) (t : ℝ)
include hZ

lemma profile_bot_le (g : GapProfile (S.ρ Z)) (U : S.Tpl) :
    g.g ⊥ - g.g U ≤ S.ρ Z U := by
  simpa [S.ρ_bot hZ] using g.sub_le ⊥ U

include hp

lemma W_lower [s.CostLimit] (U : S.Tpl) :
    S.h Z x U + t * S.ρ Z U - S.loss Z p U ≤ S.W Z x p t := by
  let u := max t 0
  let v := p.mass + (u - t)
  have hu : 0 ≤ u := le_max_right ..
  have hd : 0 ≤ u - t := sub_nonneg.mpr (le_max_left ..)
  have hv : 0 ≤ v := add_nonneg hp.mass_nonneg hd
  obtain ⟨g, d, -, he, hw⟩ := S.opt_W hZ x
    ((Pens.single_nonneg _ U).mpr (add_nonneg hu hv)) u
  apply le_trans _ (hw hp t)
  have hf := S.F_le_neg_h hZ x U hu hv
  rw [S.F_def hZ x U hu hv, he, g.payoff_single] at hf
  have hl : (∑ i, p.w i * g.g (p.tgt i)) - p.mass * g.g U ≤ S.loss Z p U := by
    rw [Pens.mass, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (g.sub_le ..) (hp i)
  unfold GapProfile.payoff
  unfold v at hf
  linear_combination hf + hl + (u - t) * S.profile_bot_le hZ g U + u * g.nonneg U

lemma clamped_lower [s.CostLimit] {U : S.Tpl} (hK : K ≤ U) (hT : U ≤ T) {r} (hr : 0 ≤ r) :
    S.h Z x U + t * S.ρ Z U - S.loss Z p U ≤ S.clamped K T Z x p t r := by
  have h := S.W_lower hZ x ((hp.push hr K).push hr T) (t + r) U
  rw [loss_push, loss_push, sup_eq_right.mpr hK, sup_eq_left.mpr hT] at h
  unfold clamped
  linear_combination h

lemma clamped_anti (K T) {r r'} (hr : 0 ≤ r) (hle : r ≤ r') :
    S.clamped K T Z x p t r' ≤ S.clamped K T Z x p t r := by
  have hr' := hr.trans hle
  obtain ⟨g, d, -, he, hw⟩ := S.opt_W hZ x ((hp.push hr' K).push hr' T) (t + r')
  have h := hw ((hp.push hr K).push hr T) (t + r)
  unfold clamped
  rw [he, payoff_push, payoff_push]
  rw [payoff_push, payoff_push] at h
  unfold GapProfile.payoff at *
  have hnn : 0 ≤ r' - r := sub_nonneg.mpr hle
  linear_combination h + (r' - r) * S.profile_bot_le hZ g K + (r' - r) * g.nonneg T

variable [s.CostLimit]

lemma tendsto_clamped (hle : K ≤ T) :
    Tendsto (S.clamped K T Z x p t) atTop (𝓝 (S.clamp K T Z x p t)) := by
  let f (r) := S.clamped K T Z x p t (max r 0)
  have ha : Antitone f := fun _ _ h =>
    S.clamped_anti hZ x hp t K T (le_max_right ..) (max_le_max h le_rfl)
  have hb : BddBelow (Set.range f) :=
    ⟨_, by rintro _ ⟨r, rfl⟩; exact S.clamped_lower hZ x hp t le_rfl hle (le_max_right ..)⟩
  have he : f =ᶠ[atTop] S.clamped K T Z x p t := by
    filter_upwards [eventually_ge_atTop 0] with r hr
    unfold f
    rw [max_eq_left hr]
  have ht := (tendsto_atTop_ciInf ha hb).congr' he
  rw [clamp, ht.limUnder_eq]
  exact ht

lemma clamp_lower {U : S.Tpl} (hK : K ≤ U) (hT : U ≤ T) :
    S.h Z x U + t * S.ρ Z U - S.loss Z p U ≤ S.clamp K T Z x p t :=
  ge_of_tendsto (S.tendsto_clamped hZ x hp t (hK.trans hT))
    ((eventually_ge_atTop 0).mono fun _ => S.clamped_lower hZ x hp t hK hT)

lemma clamp_le_clamped (hle : K ≤ T) {r} (hr : 0 ≤ r) :
    S.clamp K T Z x p t ≤ S.clamped K T Z x p t r :=
  le_of_tendsto (S.tendsto_clamped hZ x hp t hle)
    ((eventually_ge_atTop r).mono fun _ => S.clamped_anti hZ x hp t K T hr)

omit [s.CostLimit] in
lemma W_eq {q : Pens κ S.Tpl} (hq : q.Nonneg)
    (he : ∀ g : GapProfile (S.ρ Z), g.payoff p t = g.payoff q t) :
    S.W Z x p t = S.W Z x q t := by
  apply le_antisymm
  · rw [← add_zero (S.W Z x q t)]
    exact S.W_compare hZ x hp hq (fun g => by rw [add_zero, he])
  · rw [← add_zero (S.W Z x p t)]
    exact S.W_compare hZ x hq hp (fun g => by rw [add_zero, he])

lemma clamp_eq (hle : K ≤ T) {q : Pens κ S.Tpl} (hq : q.Nonneg)
    (he : ∀ (g : GapProfile (S.ρ Z)) u, g.payoff p u = g.payoff q u) :
    S.clamp K T Z x p t = S.clamp K T Z x q t := by
  refine tendsto_nhds_unique_of_eventuallyEq (S.tendsto_clamped hZ x hp t hle)
    (S.tendsto_clamped hZ x hq t hle) ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  unfold clamped
  rw [S.W_eq hZ x ((hp.push hr K).push hr T) _ ((hq.push hr K).push hr T)]
  intro g
  simp only [payoff_push, he]

lemma tendsto_jump (hle : K ≤ T) {l} (hl : 0 ≤ l) (A B : S.Tpl) :
    Tendsto (fun r => S.jump ((p.push r K).push r T) l A B Z x (t + r))
      atTop (𝓝 (S.jumpLim K T p l A B Z x t)) := by
  have ht (U) := S.tendsto_clamped hZ x (hp.push hl U) t hle
  refine (((ht B).sub (ht A)).add tendsto_const_nhds).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  have he (U) := S.W_eq hZ x (((hp.push hl U).push hr K).push hr T) (t + r)
    (((hp.push hr K).push hr T).push hl U) (fun _ => by simp only [payoff_push]; ring)
  simp only [clamped, jump, he, sub_sub_sub_cancel_right]

lemma clamp_le (hle : K ≤ T) :
    S.clamp K T Z x p t ≤ S.W Z x p t := by
  apply (S.clamp_le_clamped hZ x hp t hle le_rfl).trans_eq
  rw [clamped, add_zero, zero_mul, sub_zero]
  exact S.W_eq hZ x ((hp.push le_rfl K).push le_rfl T) _ hp
    (fun _ => by simp [payoff_push])

omit hp
variable {t}

lemma clamp_top (hle : K ≤ T) (hT : S.h Z x T = 0)
    (ht : 0 ≤ t) {l} (hl : t ≤ l) :
    S.clamp K T Z x (.single l T) t = t * S.ρ Z T := by
  have hp := (Pens.single_nonneg l T).mpr (ht.trans hl)
  apply le_antisymm
  · apply (S.clamp_le hZ x hp t hle).trans
    have hf := S.F_nonneg hZ x T ht (sub_nonneg.mpr hl)
    rw [S.F_def hZ x _ ht (sub_nonneg.mpr hl), add_sub_cancel] at hf
    exact sub_nonneg.mp hf
  · simpa [hT, loss_single] using S.clamp_lower hZ x hp t hle le_rfl

lemma clamp_bot (hle : K ≤ T) {M} (h : EndAt S K T Z M)
    (ht : 0 ≤ t) {l} (hl : t + s.a * ‖x‖ ^ 2 ≤ l) :
    S.clamp K T Z x (.single l K) t = S.h Z x K + t * S.ρ Z K := by
  have ha : 0 ≤ (s.a : ℝ) * ‖x‖ ^ 2 := by positivity
  have hp := (Pens.single_nonneg l K).mpr ((add_nonneg ht ha).trans hl)
  refine le_antisymm ?_ (by simpa [loss_single] using S.clamp_lower hZ x hp t le_rfl hle)
  have hlim := (S.tendsto_F hZ x K).neg.add_const (t * S.ρ Z K)
  rw [neg_neg] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop t] with u hu
  apply (S.clamp_le_clamped hZ x hp t hle (sub_nonneg.mpr hu)).trans
  have hur := sub_nonneg.mpr hu
  have hu0 := ht.trans hu
  obtain ⟨g, d, -, he, hw⟩ := S.opt_W hZ x ((hp.push hur K).push hur T) u
  have hf := hw ((Pens.single_nonneg _ K).mpr (add_nonneg hu0 ha)) u
  have hs := h.sat x hu0 hu0
  rw [S.F_def hZ x K hu0 ha] at hs
  rw [g.payoff_single] at hf
  rw [clamped, add_sub_cancel, he, payoff_push, payoff_push, g.payoff_single]
  linear_combination hs + hf + (g.nonneg K) * (l - (t + s.a * ‖x‖ ^ 2)) +
    (u - t) * g.nonneg T

lemma clamp_diff (hle : K ≤ T) {M} (h : EndAt S K T Z M)
    (ht : 0 ≤ t) {l} (hl : t + s.a * ‖x‖ ^ 2 ≤ l) :
    S.clamp K T Z x (.single l T) t - S.clamp K T Z x (.single l K) t =
      M.quad x + t * S.mass K T Z := by
  have ha : 0 ≤ (s.a : ℝ) * ‖x‖ ^ 2 := by positivity
  rw [S.clamp_top hZ x hle (h.hT x) ht ((le_add_of_nonneg_right ha).trans hl),
    S.clamp_bot hZ x hle h ht hl, h.hK, mass]
  ring

lemma jumpLim_empty (hle : K ≤ T) {M} (h : EndAt S K T Z M) :
    S.jumpLim K T .empty (s.a * ‖x‖ ^ 2) K T Z x 0 =
      M.quad x + s.a * ‖x‖ ^ 2 * S.ρ Z K := by
  have ha : 0 ≤ (s.a : ℝ) * ‖x‖ ^ 2 := by positivity
  have hp : (Pens.empty (L := S.Tpl)).Nonneg := fun i => i.elim
  have he (U) := S.clamp_eq hZ x (hp.push ha U) 0 hle ((Pens.single_nonneg _ U).mpr ha)
    (fun g t => by rw [payoff_push, g.payoff_single]; simp [GapProfile.payoff])
  rw [jumpLim, he, he, S.clamp_diff hZ x hle h le_rfl (by simp), zero_mul, add_zero]

end OAI.NumberTheory.BSD.RADCOM.C10.Stage
