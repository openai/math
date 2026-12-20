module

public import OAI.NumberTheory.BSD.C05.Energy.Pay
public import OAI.NumberTheory.BSD.C05.Energy.PaintNorm
public import OAI.NumberTheory.BSD.C05.Energy.Price
public import OAI.NumberTheory.BSD.Prob.Energy.Defs
import OAI.NumberTheory.BSD.Prob.Energy.Probe
import OAI.NumberTheory.ShaFiniteness.Flags.Layered
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.Paints.MatrixDegree

open HeckeWeil.AR MeasureTheory Filter Topology

variable {P : Paint} {L : Type*} [RankLat L] (D : MatrixDegree P L)

/-! ## Definitions -/

/-- Finite energy at all tests. -/
def Finite : Prop :=
  ∀ ⦃X : P.Swatch⦄, 0 ≤ X → (D.view X).Finite

/-- Positive request with finite energy. -/
structure OK (q : Request P L) : Prop where
  nonneg : 0 ≤ q
  finite : (D.channel q).Finite

/-- Energy S. Use for `OK` requests. -/
def energy (q : Request P L) : ℝ :=
  (D.channel q).energy

/-- Optimizer flag as a point in flag space (limit of maximizing sequences).
Use for `OK` requests. Its own regularity is a separate issue. -/
def opt (q : Request P L) : ShaFiniteness.F L :=
  (D.channel q).probe

/-- A regular flag attaining `energy`. -/
structure Maximizer (q : Request P L) (F : ShaFiniteness.F L) : Prop where
  ok : D.OK q
  regular : D.Regular F
  obj_eq : D.obj q F = D.energy q

abbrev Attains (q : Request P L) : Prop :=
  D.Maximizer q (D.opt q)

/-- The decoupled energy inequality, including finiteness. The charges in
its definition need only be indicators of regular cuts. -/
structure Basic (e : P.Euler) : Prop where
  finite : D.Finite
  symm : ∀ X Y, e X Y = e Y X
  dec {ι : Type} [Fintype ι] {U : ι → L} (hU : ∀ j, D.reg (U j))
    {X Y : P.Swatch} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    {a b : ι → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    D.energy (bid X U a) + D.pay e (bid X U a) (bid Y U b) ≤
      D.energy (bid X U a + bid Y U b)

/-- Full energy inequality, including the mixed probe test. -/
structure EI (e : P.Euler) : Prop extends D.Basic e where
  mix {ι : Type} [Fintype ι] {U : ι → L} (hU : ∀ j, D.reg (U j))
    (i : P.I) (x y : P.axis i → ℝ)
    {a b c : ι → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : ∀ j, c j ^ 2 ≤ a j * b j) :
    D.energy (bid (P.probe i x) U a) +
      (D.pay e (bid (P.probe i x) U a) (bid (P.probe i y) U b)
       - P.k i * D.tax (bid (P.mix i x y) U c)) ≤
    D.energy (bid (P.probe i x) U a + bid (P.probe i y) U b)

/-! ## The spread in a channel -/

variable {q : Request P L} {X : P.Swatch} {F : ShaFiniteness.F L}

@[simp] lemma simple_channel : (D.channel q).Simple F ↔ D.Simple F :=
  ⟨fun h => ⟨h.simple, h.reg⟩, fun h => ⟨h.simple, h.reg⟩⟩

@[simp] lemma simple_view : (D.view X).Simple F ↔ D.Simple F :=
  ⟨fun h => ⟨h.simple, h.reg⟩, fun h => ⟨h.simple, h.reg⟩⟩

lemma spread_view (h : Integrable (D.layer F)) (hX : 0 ≤ X) :
    (D.view X).spread F = X ⬝ₘ D.spread F := by
  rw [Degree.spread, funext (D.d_view hX), D.dot_spread h]
  rfl

variable {D}

lemma Regular.view (h : D.Regular F) (hX : 0 ≤ X) : (D.view X).Regular F := by
  refine ⟨h.reg, ?_⟩
  rw [funext (D.layer_view hX _)]
  exact P.integrable_dot X h.int

private lemma tollLayered (q : Request P L) : ShaFiniteness.Layered q.toll := by
  unfold Request.toll Request.tally
  exact ShaFiniteness.Layered.sum fun J _ => (ShaFiniteness.Layered.pair_right J).const_mul _

private lemma layer_channel (hq : 0 ≤ q) (hF : ∀ᵐ t, D.reg (cut F t)) :
    HeckeWeil.AR.layer (D.channel q).d F =ᵐ[volume]
      fun t => HeckeWeil.AR.layer (D.view q.1).d F t +
        HeckeWeil.AR.layer (fun x => q.toll (ind x)) F t := by
  filter_upwards [hF] with t ht
  unfold HeckeWeil.AR.layer
  rw [D.d_channel hq ht, D.d_channel hq D.reg_top, D.d_view hq.1, D.d_view hq.1]
  split
  · exact add_sub_add_comm ..
  · simp only [sub_zero]

variable (D)

lemma regular_channel (hq : 0 ≤ q) :
    (D.channel q).Regular F ↔ (D.view q.1).Regular F := by
  constructor
  · intro h
    refine ⟨h.reg, ?_⟩
    have hi := h.int.congr (layer_channel hq h.reg)
    have hg := hi.sub (tollLayered q F).1
    simpa only [add_sub_cancel_right, Pi.sub_def] using hg
  · intro h
    exact ⟨h.reg, (h.int.add (tollLayered q F).1).congr (layer_channel hq h.reg).symm⟩

lemma Regular.channel {D : MatrixDegree P L} (h : D.Regular F) (hq : 0 ≤ q) : (D.channel q).Regular F :=
  (D.regular_channel hq).mpr (h.view hq.1)

lemma spread_channel_eq (hq : 0 ≤ q) (h : (D.view q.1).Regular F) :
    (D.channel q).spread F = (D.view q.1).spread F + q.toll F := by
  rw [Degree.spread, ShaFiniteness.spread, integral_congr_ae (layer_channel hq h.reg),
    integral_add h.int (tollLayered q F).1, (tollLayered q F).2]
  rfl

lemma spread_channel (hq : 0 ≤ q) (h : D.Regular F) :
    (D.channel q).spread F = D.eval q F := by
  rw [D.spread_channel_eq hq (h.view hq.1), D.spread_view h.int hq.1, eval]

lemma obj_channel (hq : 0 ≤ q) (h : D.Regular F) :
    (D.channel q).obj F = D.obj q F := by
  rw [Degree.obj, D.spread_channel hq h, obj]

/-! ## Basic energy bounds -/

lemma bound_channel (hq : 0 ≤ q) {b : ℝ} :
    (D.channel q).Bound b ↔ ∀ F, D.Simple F → D.obj q F ≤ b := by
  simp only [Degree.Bound, simple_channel]
  exact forall_congr' fun F => imp_congr_right fun h => by rw [D.obj_channel hq h.regular]

lemma growth_channel (hq : 0 ≤ q) {b : ℝ} :
    (D.channel q).Growth b ↔ ∀ F, D.Simple F → D.eval q F ≤ b * size F := by
  simp only [Degree.Growth, simple_channel]
  exact forall_congr' fun F => imp_congr_right fun h => by rw [D.spread_channel hq h.regular]

lemma growth_view (hX : 0 ≤ X) {b : ℝ} :
    (D.view X).Growth b ↔ ∀ F, D.Simple F → X ⬝ₘ D.spread F ≤ b * size F := by
  rw [← channel_bare, D.growth_channel (bare_nonneg hX)]
  simp only [eval_bare]

lemma growth_channel_of_view (hq : 0 ≤ q) {b : ℝ} (h : (D.view q.1).Growth b) :
    (D.channel q).Growth (b + q.tally size) := by
  rw [D.growth_channel hq]
  intro F hF
  rw [add_mul]
  exact add_le_add ((D.growth_view hq.1).mp h F hF) (Request.toll_le hq F)

lemma ok_of_view (hq : 0 ≤ q) (h : (D.view q.1).Finite) : D.OK q :=
  ⟨hq, (D.growth_channel_of_view hq h.growth).finite⟩

lemma Finite.ok {D : MatrixDegree P L} (h : D.Finite) (hq : 0 ≤ q) : D.OK q :=
  D.ok_of_view hq (h hq.1)

lemma _root_.OAI.NumberTheory.BSD.Paints.Request.le_toll (hq : 0 ≤ q) (F : ShaFiniteness.F L) :
    -(q.tally size * size F) ≤ q.toll F := by
  rw [mul_comm, ← neg_mul, ← Request.tally_mul]
  apply Request.tally_mono hq
  intro J _
  rw [neg_mul, mul_comm]
  exact (abs_le.mp (abs_pair_le J F)).1

lemma growth_view_of_channel (hq : 0 ≤ q) {b : ℝ} (h : (D.channel q).Growth b) :
    (D.view q.1).Growth (b + q.tally size) := by
  rw [D.growth_view hq.1]
  intro F hF
  rw [add_mul, ← sub_le_iff_le_add, sub_eq_add_neg]
  exact (add_le_add le_rfl (Request.le_toll hq F)).trans ((D.growth_channel hq).mp h F hF)

lemma OK.view {D : MatrixDegree P L} (h : D.OK q) : (D.view q.1).Finite :=
  (D.growth_view_of_channel h.nonneg h.finite.growth).finite

lemma ok_iff (hq : 0 ≤ q) : D.OK q ↔ (D.view q.1).Finite :=
  ⟨OK.view, D.ok_of_view hq⟩

lemma ok_bare (hX : 0 ≤ X) : D.OK (bare X) ↔ (D.view X).Finite :=
  D.ok_iff (bare_nonneg hX)

lemma ok_energy_le_iff (hq : 0 ≤ q) {b : ℝ} :
    (D.OK q ∧ D.energy q ≤ b) ↔ ∀ F, D.Simple F → D.obj q F ≤ b := by
  rw [← D.bound_channel hq, Degree.bound_iff]
  exact and_congr ⟨OK.finite, fun h => ⟨hq, h⟩⟩ .rfl

lemma energy_le (hq : 0 ≤ q) {b : ℝ} (h : ∀ F, D.Simple F → D.obj q F ≤ b) :
    D.energy q ≤ b :=
  ((D.ok_energy_le_iff hq).mpr h).2

lemma exists_obj_gt (hq : 0 ≤ q) {b : ℝ} (h : b < D.energy q) :
    ∃ F, D.Simple F ∧ b < D.obj q F := by
  by_contra! k
  exact h.not_ge (D.energy_le hq k)

lemma energy_bare (X : P.Swatch) : D.energy (bare X) = (D.view X).energy := by
  rw [energy, channel_bare]

lemma opt_bare (X : P.Swatch) : D.opt (bare X) = (D.view X).probe := by
  rw [opt, channel_bare]

namespace OK
variable {D}

lemma energy_nonneg (h : D.OK q) : 0 ≤ D.energy q := h.finite.energy_nonneg

lemma obj_le (h : D.OK q) (hF : D.Regular F) : D.obj q F ≤ D.energy q := by
  rw [← D.obj_channel h.nonneg hF]
  exact h.finite.obj_le (hF.channel h.nonneg)

lemma size_sq (h : D.OK q) : size (D.opt q) ^ 2 = 2 * D.energy q :=
  h.finite.size_sq

lemma len_opt (h : D.OK q) : len (D.opt q) = D.eval q (ShaFiniteness.indic ⊤) := by
  rw [← D.spread_channel h.nonneg (D.regular_indic D.reg_top), Degree.spread_ind]
  exact h.finite.len_probe

lemma gap (h : D.OK q) (hF : D.Regular F) :
    D.obj q F + dist (D.opt q) F ^ 2 / 2 ≤ D.energy q := by
  rw [← D.obj_channel h.nonneg hF]
  exact h.finite.gap (hF.channel h.nonneg)

lemma eval_le_pair (h : D.OK q) (hF : D.Regular F) : D.eval q F ≤ pair (D.opt q) F := by
  rw [← D.spread_channel h.nonneg hF]
  exact h.finite.supports.spread_le (hF.channel h.nonneg)

lemma eval_le (h : D.OK q) (hF : D.Regular F) : D.eval q F ≤ size (D.opt q) * size F :=
  (h.eval_le_pair hF).trans (pair_le ..)

lemma tendsto_opt (h : D.OK q) {ι : Type*} {l : Filter ι} {f : ι → ShaFiniteness.F L}
    (hr : ∀ᶠ i in l, D.Regular (f i))
    (hm : Tendsto (fun i => D.obj q (f i)) l (𝓝 (D.energy q))) :
    Tendsto f l (𝓝 (D.opt q)) :=
  h.finite.tendsto_probe (hr.mono fun _ hF => hF.channel h.nonneg)
    (hm.congr' (hr.mono fun _ hF => (D.obj_channel h.nonneg hF).symm))

lemma approx_opt (h : D.OK q) :
    ∃ f : ℕ → ShaFiniteness.F L, (∀ n, D.Simple (f n)) ∧ Tendsto f atTop (𝓝 (D.opt q)) ∧
      Tendsto (fun n => D.eval q (f n)) atTop (𝓝 (size (D.opt q) ^ 2)) := by
  obtain ⟨f, hf, hf', hf''⟩ := h.finite.approx_probe
  simp only [simple_channel] at hf
  exact ⟨f, hf, hf', hf''.congr fun n => D.spread_channel h.nonneg (hf n).regular⟩

lemma size_le_iff (h : D.OK q) {b : ℝ} (hb : 0 ≤ b) :
    size (D.opt q) ≤ b ↔ ∀ F, D.Simple F → D.eval q F ≤ b * size F := by
  refine ⟨fun hle F hF => (h.eval_le hF.regular).trans
    (mul_le_mul_of_nonneg_right hle (size_nonneg _)), fun k => ?_⟩
  exact ((D.growth_channel h.nonneg).mpr k).size_le hb

end OK

/-! ## Maximizers -/

lemma maximizer_iff (hq : 0 ≤ q) (hF : D.Regular F) :
    D.Maximizer q F ↔ ∀ G, D.Simple G → D.obj q G ≤ D.obj q F := by
  rw [← D.ok_energy_le_iff hq]
  exact ⟨fun h => ⟨h.ok, h.obj_eq.ge⟩, fun ⟨h, k⟩ => ⟨h, hF, (h.obj_le hF).antisymm k⟩⟩

lemma maximizer_channel (hq : 0 ≤ q) (hF : D.Regular F) :
    (D.channel q).Maximizer F ↔ D.Maximizer q F := by
  rw [D.maximizer_iff hq hF, ← D.obj_channel hq hF, ← D.bound_channel hq]
  exact ⟨Degree.Maximizer.bound, fun k => ⟨hF.channel hq, k⟩⟩

namespace Maximizer
variable {D}

lemma nonneg (h : D.Maximizer q F) : 0 ≤ q := h.ok.nonneg

lemma channel (h : D.Maximizer q F) : (D.channel q).Maximizer F :=
  (D.maximizer_channel h.nonneg h.regular).mpr h

lemma eq_opt (h : D.Maximizer q F) : F = D.opt q := h.channel.eq_probe

lemma attains (h : D.Maximizer q F) : D.Attains q := by
  unfold Attains
  exact h.eq_opt ▸ h

lemma eval_eq (h : D.Maximizer q F) : D.eval q F = size F ^ 2 := by
  rw [← D.spread_channel h.nonneg h.regular, h.channel.spread_eq]

lemma size_sq (h : D.Maximizer q F) : size F ^ 2 = 2 * D.energy q := h.channel.size_sq

lemma eval_le_pair (h : D.Maximizer q F) {G} (hG : D.Regular G) :
    D.eval q G ≤ pair F G := by
  rw [h.eq_opt]; exact h.ok.eval_le_pair hG

end Maximizer

lemma supports_channel (hq : 0 ≤ q) (F : ShaFiniteness.F L) :
    (D.channel q).Supports F ↔ ∀ G, D.Simple G → D.eval q G ≤ pair F G := by
  simp only [Degree.Supports, simple_channel]
  exact forall_congr' fun G => imp_congr_right fun h => by rw [D.spread_channel hq h.regular]

lemma maximizer_of_support (hq : 0 ≤ q) (hF : D.Regular F)
    (h : ∀ G, D.Simple G → D.eval q G ≤ pair F G) (he : size F ^ 2 ≤ D.eval q F) :
    D.Maximizer q F := by
  apply (D.maximizer_channel hq hF).mp
  apply ((D.supports_channel hq F).mpr h).maximizer (hF.channel hq)
  rwa [D.spread_channel hq hF]

lemma maximizer_zero : D.Maximizer 0 0 :=
  D.maximizer_of_support le_rfl D.regular_zero (by simp [pair_zero_left]) (by simp)

@[simp] lemma opt_zero : D.opt 0 = 0 := D.maximizer_zero.eq_opt.symm
@[simp] lemma energy_zero : D.energy 0 = 0 := by rw [← D.maximizer_zero.obj_eq, obj_at_zero]
lemma ok_zero : D.OK 0 := D.maximizer_zero.ok

/-! ## Adding requests -/

variable {r : Request P L}

lemma ok_size_le_iff (hq : 0 ≤ q) {b : ℝ} (hb : 0 ≤ b) :
    D.OK q ∧ size (D.opt q) ≤ b ↔ ∀ F, D.Simple F → D.eval q F ≤ b * size F := by
  refine ⟨fun ⟨h,k⟩ => (h.size_le_iff hb).mp k, fun k => ?_⟩
  have h : D.OK q := ⟨hq, ((D.growth_channel hq).mpr k).finite⟩
  exact ⟨h, (h.size_le_iff hb).mpr k⟩

variable {D}

private lemma add_aux (h : D.OK q) (k : D.OK r) :
    D.OK (q+r) ∧ size (D.opt (q+r)) ≤ size (D.opt q) + size (D.opt r) := by
  apply (D.ok_size_le_iff (add_nonneg h.nonneg k.nonneg) (add_nonneg (size_nonneg _) (size_nonneg _))).mpr
  intro F hF
  rw [eval_add, add_mul]
  exact add_le_add (h.eval_le hF.regular) (k.eval_le hF.regular)

lemma OK.add (h : D.OK q) (k : D.OK r) : D.OK (q+r) := (add_aux h k).1

lemma OK.triangle (h : D.OK q) (k : D.OK r) :
    size (D.opt (q+r)) ≤ size (D.opt q) + size (D.opt r) := (add_aux h k).2

/-! ## Scaling -/

variable {a : ℝ}

protected lemma _root_.OAI.NumberTheory.BSD.Paints.Request.smul_nonneg (ha : 0 ≤ a) (hq : 0 ≤ q) :
    0 ≤ a • q :=
  ⟨P.smul_nonneg ha hq.1, fun F => mul_nonneg ha (hq.2 F)⟩

lemma _root_.OAI.NumberTheory.BSD.Paints.Request.On.smul {p : ShaFiniteness.F L → Prop} (h : q.On p) (ha : 0 ≤ a) :
    (a • q).On p := by
  refine ⟨Request.smul_nonneg ha h.nonneg, fun F hF => h.good F ?_⟩
  rw [Finsupp.mem_support_iff]
  exact fun e => Finsupp.mem_support_iff.mp hF (show a * q.2 F = 0 by rw [e, mul_zero])

namespace OK

lemma support_smul (h : D.OK q) (ha : 0 ≤ a) :
    (D.channel (a • q)).Supports (dil a (D.opt q)) := by
  rw [D.supports_channel (Request.smul_nonneg ha h.nonneg)]
  intro F hF
  rw [eval_smul, pair_dil_left ha]
  exact mul_le_mul_of_nonneg_left (h.eval_le_pair hF.regular) ha

lemma smul (h : D.OK q) (ha : 0 ≤ a) : D.OK (a • q) :=
  ⟨Request.smul_nonneg ha h.nonneg, (h.support_smul ha).finite⟩

private lemma size_smul_le (h : D.OK q) (ha : 0 ≤ a) :
    size (D.opt (a • q)) ≤ a * size (D.opt q) := by
  rw [← size_dil ha]
  exact (h.support_smul ha).growth.size_le (size_nonneg _)

lemma size_smul (h : D.OK q) (ha : 0 ≤ a) :
    size (D.opt (a • q)) = a * size (D.opt q) := by
  rcases ha.eq_or_lt with h0|h0
  · rw [← h0, zero_smul, opt_zero, size_zero, zero_mul]
  apply (h.size_smul_le ha).antisymm
  have k := (h.smul ha).size_smul_le (inv_nonneg.mpr ha)
  rw [inv_smul_smul₀ h0.ne', le_inv_mul_iff₀ h0] at k
  exact k

lemma opt_smul (h : D.OK q) (ha : 0 ≤ a) : D.opt (a • q) = dil a (D.opt q) := by
  symm
  apply (h.support_smul ha).eq_probe
  rw [size_dil ha, ← h.size_smul ha]
  exact (h.smul ha).size_sq.le

lemma energy_smul (h : D.OK q) (ha : 0 ≤ a) :
    D.energy (a • q) = a^2 * D.energy q := by
  apply mul_left_cancel₀ (two_ne_zero' ℝ)
  rw [← (h.smul ha).size_sq, h.size_smul ha, mul_pow, h.size_sq, mul_left_comm]

end OK

/-! ## Energy as convex homogeneous function -/

namespace OK
variable {t : ℝ}

lemma energy_add_le (h : D.OK q) (k : D.OK r) :
    D.energy (q+r) ≤ D.energy q + size (D.opt q) * size (D.opt r) + D.energy r := by
  have ht := pow_le_pow_left₀ (size_nonneg _) (h.triangle k) 2
  cash only [ht, (h.add k).size_sq, h.size_sq, k.size_sq]

lemma energy_convex (h : D.OK q) (k : D.OK r) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    D.energy ((1-t) • q + t • r) ≤ (1-t) * D.energy q + t * D.energy r := by
  have h' := sub_nonneg.mpr ht'
  apply D.energy_le ((h.smul h').add (k.smul ht)).nonneg
  intro F hF
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (h.obj_le hF.regular) h')
    (mul_le_mul_of_nonneg_left (k.obj_le hF.regular) ht))
  rw [obj, obj, obj, eval_add, eval_smul, eval_smul]
  exact le_of_eq (by ring)

lemma energy_segment (h : D.OK q) (k : D.OK (q+r)) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    D.energy (q + t • r) ≤ (1-t) * D.energy q + t * D.energy (q+r) := by
  have hi := h.energy_convex k ht ht'
  rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul] at hi
  exact hi

lemma energy_add_ge (h : D.OK q) (k : D.OK (q+r)) {x : ℝ} (c : ℝ)
    (hle : ∀ᶠ t in 𝓝[>] (0:ℝ), D.energy q + t*x - t^2*c ≤ D.energy (q+t • r)) :
    D.energy q + x ≤ D.energy (q+r) := by
  have hlim : Tendsto (fun t : ℝ => D.energy q + x - t*c) (𝓝[>] 0) (𝓝 (D.energy q + x)) := by
    simpa only [id_eq, zero_mul, sub_zero] using
      ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (tendsto_id (x := 𝓝 (0:ℝ)))).mul_const c).const_sub
        (D.energy q + x)
  apply le_of_tendsto hlim
  filter_upwards [hle, Ioc_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with t ht ht'
  have hi := h.energy_segment k ht'.1.le ht'.2
  apply le_of_mul_le_mul_left _ ht'.1
  cash only [hi, ht]

end OK

/-- Any lower bound on the forward energy slope is bounded by the
product of optimal sizes. -/
lemma OK.slope_le (h : D.OK q) (k : D.OK r) {x : ℝ}
    (hle : ∀ᶠ t in 𝓝[>] (0:ℝ), D.energy q + t*x ≤ D.energy (q+t • r)) :
    x ≤ size (D.opt q) * size (D.opt r) := by
  let c := size (D.opt q) * size (D.opt r)
  have ht : Tendsto (fun t => c + t*D.energy r) (𝓝[>] (0:ℝ)) (𝓝 c) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [id_eq, zero_mul, add_zero] using
      ((tendsto_id (x := 𝓝 (0:ℝ))).mul_const (D.energy r)).const_add c
  apply ge_of_tendsto ht
  filter_upwards [hle, self_mem_nhdsWithin] with t hl (ht : 0 < t)
  replace hl := hl.trans (h.energy_add_le (k.smul ht.le))
  rw [k.size_smul ht.le, k.energy_smul ht.le] at hl
  apply le_of_mul_le_mul_left _ ht
  cash only [hl]

/-! ## Elementary uses of the inequality -/

variable {e : P.Euler} {Y : P.Swatch}

lemma Basic.dec_bare (h : D.Basic e) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    D.energy (bare X) + e X Y ≤ D.energy (bare (X+Y)) := by
  rw [bare_add]
  simpa only [bid_zero, pay_bare_bare] using
    h.dec (fun _ : Unit => D.reg_bot) hX hY le_rfl le_rfl

lemma Basic.euler_le (h : D.Basic e) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    e X Y ≤ size (D.opt (bare X)) * size (D.opt (bare Y)) := by
  apply (h.finite.ok (bare_nonneg hX)).slope_le (h.finite.ok (bare_nonneg hY))
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [← bare_smul, ← bare_add, ← Biform.smul_right]
  exact h.dec_bare hX (P.smul_nonneg ht.le hY)

section Weaken

variable {e' : P.Euler}
variable (le : ∀ i j x y,
  e' (P.probe i x) (P.probe j y) ≤ e (P.probe i x) (P.probe j y))
include le

variable (P) in
lemma _root_.OAI.NumberTheory.BSD.Paints.Paint.euler_le_of_probe (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    e' X Y ≤ e X Y :=
  sub_nonneg.mp (P.euler_nonneg_of_probe (e := e - e')
    (fun i j x y => sub_nonneg.mpr (le i j x y)) hX hY)

lemma pay_le_pay (D : MatrixDegree P L) (hq : 0 ≤ q.1) (hr : 0 ≤ r.1) :
    D.pay e' q r ≤ D.pay e q r := by
  rw [D.pay_euler e', D.pay_euler e]
  exact add_le_add (P.euler_le_of_probe le hq hr) le_rfl

lemma Basic.weaken (h : D.Basic e) (hs : ∀ X Y, e' X Y = e' Y X) : D.Basic e' where
  finite := h.finite
  symm := hs
  dec hU _ _ hX hY _ _ ha hb := by
    refine le_trans ?_ (h.dec hU hX hY ha hb)
    exact add_le_add le_rfl (D.pay_le_pay le hX hY)

lemma EI.weaken (h : D.EI e) (hs : ∀ X Y, e' X Y = e' Y X) : D.EI e' where
  toBasic := h.toBasic.weaken le hs
  mix hU i x y _ _ _ ha hb hc := by
    refine le_trans ?_ (h.mix hU i x y ha hb hc)
    exact add_le_add le_rfl (sub_le_sub (D.pay_le_pay le (P.probe_nonneg i x) (P.probe_nonneg i y))
      le_rfl)

end Weaken
end OAI.NumberTheory.BSD.Paints.MatrixDegree
