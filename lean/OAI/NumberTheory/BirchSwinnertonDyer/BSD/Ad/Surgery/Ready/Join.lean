module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Surgery.Fields
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Cusp surgery

F and B are joined in two ways, swapping over a collar on which
they are close. The sum of the two energies is controlled by the
sum of their original energies plus a small error.

One join is costly, because distance to o has to change by at least
d(o,q)−δ over length L+1, through every cusp strip. This accounts
for (nearly) the full energy spent on F. The other join can therefore
be compared to B with only a small energy difference.

The last step uses gauge locality. The energy difference bounds the
cost in the transformed frame where the join ends in the constant O:
the required ψ.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Surgery

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set _root_.Filter Filter Topology MeasureTheory
open RS CAT
open scoped ENNReal NNReal
open RS.Modular
open scoped UpperHalfPlane

open scoped Real

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y]
namespace Ready

variable {G : ℍ → X → Y} {p o : X} {O : Y} {δ L : ℝ}
  (h : Ready G p o O δ L) {i j : arena.Cusp} {γ σ : group} {τ : ℍ}
  {K : Subgroup group}


/-- Swapping angle, rising from 0 to π in the collar. -/
def angle (_h : Ready G p o O δ L) (τ : ℍ) :=
  π * clip (ht τ - (L+2))

lemma a_lo (hh : ht τ ≤ L+2) : h.angle τ = 0 := by
  rw [angle, clip_lo (by linarith), mul_zero]

lemma a_hi (hh : L+3 ≤ ht τ) : h.angle τ = π := by
  rw [angle, clip_hi (by linarith), mul_one]

lemma per_angle : IsPeriod K h.angle := by
  intro γ _ τ
  unfold angle ht
  rw [arena.height_smul]

lemma reg_angle : arena.Reg h.angle := by
  apply arena.reg_of_locally_constant_tail (h:=L+3) _
    (h.per_angle (K:=⊤)).finPeriod
  · intro τ hx
    have hh : L+3 < ht τ :=
      not_le.mp (fun hh => (height_low (by linarith [h.one_le]) τ).mp hh hx)
    filter_upwards [ht_gt hh] with w hw
    rw [h.a_hi hh.le, h.a_hi hw.le]
  · intro τ
    apply NiceAt.mul niceAt_const
    exact niceAt_iff_lipAt.mpr (lipschitz_clip.lipAt.comp
      (niceAt_iff_lipAt.mp ((arena.nice_height τ).sub niceAt_const)))

lemma cost_angle : arena.energy (dir ℝ) h.angle ≤ Nat.card arena.Cusp * 48 := by
  have ha : 2 ≤ L+2 := by linarith [h.one_le]
  rw [← tally_eq ha h.reg_angle (h.per_angle (K:=⊤)) 0
      (fun τ hx => h.a_lo ((height_low ha _).mpr hx)),
    ← tally_const (K:=⊤)]
  apply tally_mono
  intro c
  let p := page c.2 c.1.out
  have hv : ∀ z : ℂ, L+3 < z.im → h.angle (p z) = π :=
    fun _ hz => h.a_hi (hz.le.trans_eq (height_page _ _ (by linarith)).symm)
  have hl : L+3 - (L+2) = 1 := by ring
  apply le_trans (strip_upper (f:=h.angle ∘ p) (by linarith) _ hv (d:=4) (by norm_num) ?_)
  · rw [hl]; norm_num
  · intro z hz w hw
    unfold p
    rw [Function.comp_apply, Function.comp_apply, angle, angle, ht,
      height_page _ _ (ha.trans hz.le), height_page _ _ (ha.trans hw.le),
      Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos Real.pi_pos, hl, div_one]
    exact mul_le_mul Real.pi_le_four
      ((clip_nonexp ..).trans_eq (dist_sub_right ..)) (by positivity) (by norm_num)

def clocked (τ : ℍ) := (1 - Real.cos (h.angle τ)) / 2

lemma reg_clocked : arena.Reg h.clocked := by
  apply h.reg_angle.post_bdd (p:=fun a => (1 - Real.cos a)/2)
  apply lipBdd_proper
  intro x
  have hc : ContDiff ℝ 1 (fun a => (1 - Real.cos a)/2) := by fun_prop
  exact hc.locallyLipschitz.lipAt x

def A (τ : ℍ) := mix (h.clocked τ) (h.F τ) (h.B τ)
def Z (τ : ℍ) := mix (h.clocked τ) (h.B τ) (h.F τ)

lemma regA : arena.Reg h.A := h.regF.mix h.regB h.reg_clocked
lemma regZ : arena.Reg h.Z := h.regB.mix h.regF h.reg_clocked

lemma low (hh : ht τ ≤ L+2) : h.A τ = h.F τ ∧ h.Z τ = h.B τ := by
  have : h.clocked τ = 0 := by rw [clocked, h.a_lo hh, Real.cos_zero]; norm_num
  rw [A,Z,this,mix_zero,mix_zero]
  exact ⟨rfl,rfl⟩

lemma high (hh : L+3 ≤ ht τ) : h.A τ = h.B τ ∧ h.Z τ = h.F τ := by
  have : h.clocked τ = 1 := by rw [clocked, h.a_hi hh, Real.cos_pi]; norm_num
  rw [A,Z,this,mix_one,mix_one]
  exact ⟨rfl,rfl⟩

lemma collar (hl : L+2 ≤ ht τ) (hu : ht τ ≤ L+3) :
    dist (h.F τ) (h.B τ) ≤ δ := by
  rw [← (h.iso τ).dist_eq, h.G_B (by linarith)]
  obtain ⟨i,γ,z,hz,rfl⟩ := in_page (show 2 ≤ ht τ by linarith [h.one_le])
  rw [ht, height_page i γ hz] at hl hu
  rw [h.F_end hl]
  exact (h.tar i γ).2.2.2 z ⟨hl,hu⟩

lemma swap :
    arena.J h.A + arena.J h.Z ≤
      arena.J h.F + arena.J h.B + δ^2 * arena.energy (dir ℝ) h.angle / 2 := by
  apply h.regF.J_swap h.regB h.reg_angle
  intro τ hx
  rcases lt_or_ge (ht τ) (L+2) with hl|hl
  · filter_upwards [ht_lt hl] with w hw
    rw [h.a_lo hl.le, h.a_lo hw.le]
  · have hu : L+3 < ht τ := not_le.mp fun hu => hx.not_ge (h.collar hl hu)
    filter_upwards [ht_gt hu] with w hw
    rw [h.a_hi hu.le, h.a_hi hw.le]

/-! ### Comparing initial ramp and reverse join -/

/-- Distances at the bottom of the reverse join are small. -/
lemma Z_base {z : ℂ} (hz : z.im = 2) : dist (h.Z (page i γ z)) o ≤ δ := by
  have hh : ht (page i γ z) = 2 := (height_page _ _ hz.ge).trans hz
  rw [(h.low (by linarith [h.one_le])).2, ← (h.iso (page i γ z)).dist_eq,
    h.G_B (by linarith [h.one_le]), dist_comm]
  exact h.base i γ z hz

section
variable [K.Normal] [K.FiniteIndex] (c : Slots K)

omit [K.Normal] [K.FiniteIndex] in
lemma cost_F :
    cost 2 h.F c ≤ 3 * dist p (h.target c.2 c.1.out)^2 / L := by
  have he : L+2-2 = L := by ring
  have hl : 2 < L+2 := by linarith [h.one_le]
  apply le_trans (strip_upper (f:=h.F ∘ page c.2 c.1.out) hl _
    (fun z hz => h.F_end hz.le) (d:=dist p (h.target c.2 c.1.out)) dist_nonneg ?_)
  · rw [he]
  · intro z hz w hw
    rw [he]
    exact h.F_vert hz.le hw.le

private lemma lower {u : ℍ → ℝ} (hu : arena.Reg u) (hp : IsPeriod K u)
    {b d : ℝ} (hb : 2 < b) (hd : ∀ x,
      d ≤ (u (page c.2 c.1.out ⟨x,b⟩) - u (page c.2 c.1.out ⟨x,2⟩))^2) :
    3 * d / (b-2) ≤ cost 2 u c :=
  strip_lower (lip_page hu le_rfl _ _) ((tally_dir le_rfl hu hp).1 c) hb hd

lemma lower_F (hp : IsPeriod K (fun τ => dist (h.F τ) p)) :
    3 * dist p (h.target c.2 c.1.out)^2 / L ≤
      cost 2 (fun τ => dist (h.F τ) p) c := by
  have hl : 2 < L+2 := by linarith [h.one_le]
  apply le_trans (b := 3 * dist p (h.target c.2 c.1.out)^2 / (L+2-2)) (by simp)
  apply lower c (h.regF.dist (Arena.Reg.const p)) hp hl
  intro x
  have hh : ht (page c.2 c.1.out ⟨x,2⟩) = 2 := height_page _ _ le_rfl
  rw [h.F_lo hh.le, h.F_end le_rfl, dist_self, sub_zero, dist_comm]

lemma lower_Z (hp : IsPeriod K (fun τ => dist (h.Z τ) o)) :
    3 * (dist p (h.target c.2 c.1.out)^2 - 3*δ*L) / (L+3-2) ≤
      cost 2 (fun τ => dist (h.Z τ) o) c := by
  have hl : 2 < L+3 := by linarith [h.one_le]
  apply lower c (h.regZ.dist (Arena.Reg.const o)) hp hl
  intro x
  have hh : ht (page c.2 c.1.out ⟨x,L+3⟩) = L+3 := height_page _ _ hl.le
  rw [(h.high hh.ge).2, h.F_end (by change L+2 ≤ L+3; linarith),
    dist_comm (h.target ..) o]
  have hb : dist (h.Z (page c.2 c.1.out ⟨x,2⟩)) o ≤ δ := h.Z_base rfl
  have hu : dist o (h.target c.2 c.1.out) ≤ L :=
    (h.tar ..).2.1.trans (mul_le_of_le_one_left h.length_pos.le h.le_one)
  nlinarith only [(h.tar c.2 c.1.out).2.2.1, mul_le_mul hb hu dist_nonneg h.pos.le,
    sq_nonneg (dist (h.Z (page c.2 c.1.out ⟨x,2⟩)) o)]

lemma account
    (hf : IsPeriod K (fun τ => dist (h.F τ) p))
    (hz : IsPeriod K (fun τ => dist (h.Z τ) o)) :
    2 * cost 2 h.F c ≤
      cost 2 (fun τ => dist (h.F τ) p) c +
      cost 2 (fun τ => dist (h.Z τ) o) c + 12 * δ := by
  rw [two_mul, add_assoc]
  apply add_le_add ((h.cost_F c).trans (h.lower_F c hf))
  refine (h.cost_F c).trans (le_trans ?_ (add_le_add (h.lower_Z c hz) le_rfl))
  have hl := h.length_pos
  have hl' : 0 < L+3-2 := by linarith
  have hd := (h.tar c.2 c.1.out).1
  have hd' := hd.trans (mul_le_of_le_one_left hl.le h.le_one)
  field_simp
  nlinarith only [mul_le_mul hd hd' dist_nonneg (mul_nonneg h.pos.le hl.le),
    mul_nonneg h.pos.le hl.le]

end

lemma compare : arena.J h.F ≤ arena.J h.Z + Nat.card arena.Cusp * (12 * δ) := by
  obtain ⟨K,_,_,hf,hz⟩ := h.regF.per.both h.regZ.per
  have hu : IsPeriod K (fun τ => dist (h.F τ) p) := hf.comp (dist · p)
  have hv : IsPeriod K (fun τ => dist (h.Z τ) o) := hz.comp (dist · o)
  have ha := tally_mono (K:=K) (fun c => h.account c hu hv)
  rw [tally_smul, tally_add, tally_add, tally_const,
    tally_eq le_rfl h.regF hf p (fun τ hx => h.F_lo ((height_low le_rfl _).mpr hx))] at ha
  have ha' := ha.trans (add_le_add (add_le_add
    (tally_le le_rfl (h.regF.dist (Arena.Reg.const p)) hu)
    (tally_le le_rfl (h.regZ.dist (Arena.Reg.const o)) hv)) le_rfl)
  linarith only [ha', h.regF.J_le_radial p, h.regZ.dir_dist_le_J o]

/-- Main cost estimate. -/
lemma joined : arena.J h.A - arena.J h.B ≤ fee * δ := by
  have ha : δ^2 * arena.energy (dir ℝ) h.angle ≤
      δ * (Nat.card arena.Cusp * 48) :=
    (mul_le_mul_of_nonneg_left h.cost_angle (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by
        rw [sq]
        exact mul_le_of_le_one_right h.pos.le h.le_one) (by positivity))
  unfold fee
  rw [← area_eq_fund]
  have hN : 0 ≤ (Nat.card arena.Cusp : ℝ) := by positivity
  linarith only [h.swap, h.compare, ha, h.pos, mul_nonneg hN h.pos.le,
    mul_nonneg area_pos.le h.pos.le]

/-! ### Gauge change and the low-energy field -/

def field (τ : ℍ) :=
  if ht τ ≤ L+4 then G τ (h.A τ) else O

lemma field_lo (hh : ht τ ≤ L+4) : h.field τ = G τ (h.A τ) := _root_.ite_eq_left hh

lemma field_hi (hh : L+3 ≤ ht τ) : h.field τ = O := by
  unfold field
  split
  · rename_i hx
    rw [(h.high hh).1, h.G_B hx]
  · rfl

include h in
lemma tail_gt (hx : τ ∈ arena.tail (L+3)) : L+3 < ht τ :=
  not_le.mp fun hh => (height_low (by linarith [h.one_le]) _).mp hh hx

lemma field_reg : arena.Reg h.field := by
  obtain ⟨K,_,_,hp,hq⟩ := h.period.both h.regA.per
  apply arena.reg_of_locally_constant_tail (h:=L+3)
  · intro τ
    rcases lt_or_ge (L+3) (ht τ) with hu|hl
    · exact niceAt_const.congr ((ht_gt hu).mono fun _ hw => (h.field_hi hw.le).symm)
    have hx : ht τ < L+4 := by linarith
    exact (h.nice_gauge (h.regA.nice τ)).congr
      ((ht_lt hx).mono fun _ hw => (h.field_lo hw.le).symm)
  · apply IsPeriod.finPeriod (K:=K)
    intro γ hγ τ
    unfold field ht
    rw [arena.height_smul, hp γ hγ, hq γ hγ]
  · intro τ hx
    filter_upwards [ht_gt (h.tail_gt hx)] with w hw
    rw [h.field_hi hw.le, h.field_hi (h.tail_gt hx).le]

lemma field_bound : arena.J h.field ≤ fee * δ := by
  have ha : 2 ≤ L+3 := by linarith [h.one_le]
  have he : arena.J h.A - arena.J h.B = arena.J h.field - arena.J (fun _ => O) := by
    apply h.regB.J_gauge h.regA (Arena.Reg.const O) h.field_reg (bot_lt ha).le
      (fun τ hx => (h.high (h.tail_gt hx).le).1.symm)
      (fun τ hx => (h.field_hi (h.tail_gt hx).le).symm)
    intro τ hx
    have hl := (height_low ha _).mpr hx
    obtain ⟨u,hu,hg⟩ := h.gauge τ
    refine ⟨u ∩ {w | ht w < L+4}, inter_mem hu (ht_lt (by linarith)), G, ?_,
      (fun _ hw => h.G_B (le_of_lt hw.2)), (fun _ hw => (h.field_lo (le_of_lt hw.2)).symm)⟩
    obtain ⟨c,hc⟩ := hg.lip
    exact ⟨fun w hw => hg.isometry w hw.1, fun w hw => hg.preserves w hw.1,
      ⟨c,fun x => (hc x).mono inter_subset_left⟩, fun w hw => hg.sends w hw.1⟩
  rw [arena.J_const, sub_zero] at he
  rw [← he]
  exact h.joined

include h in
lemma result :
    ∃ ψ : ℍ → Y, arena.Reg ψ ∧ arena.J ψ ≤ fee * δ ∧
      ∀ H ∈ Icc 2 (L+2), ∀ τ ∉ arena.tail H, dist (ψ τ) (G τ p) ≤ H * δ := by
  refine ⟨h.field, h.field_reg, h.field_bound, fun H hH τ hx => ?_⟩
  have hh := (height_low hH.1 _).mpr hx
  rw [h.field_lo (by linarith [hH.2]), (h.iso τ).dist_eq, (h.low (hh.trans hH.2)).1]
  exact h.near_F hH.1 hh

end Ready
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Surgery
