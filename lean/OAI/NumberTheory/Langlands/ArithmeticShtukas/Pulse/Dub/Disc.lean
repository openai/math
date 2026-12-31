module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.SweepAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.Loop
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.PulseEquity
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.Harvest
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# From storage and chamber replies to sweep
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse


namespace Dub
open ArithmeticIntersections Arith Real Filter Topology
open scoped Ac

variable {B : Base} {E : GField}


open _root_.MeasureTheory
variable {Ω : Type} [MeasureSpace Ω]

namespace Loop
open Bundle

variable (L : Loop B Ω) (D : Deck B E)

def β := 4 * D.w * L.S

def carry (f : Profile E.G) := (L.β D * f.mass + D.w * f.moment + fee f) / 2

def wealth (U : (L.T D).Cut) (f : Profile E.G) :=
  D.X.equity L.V (L.β D) U (D.slot f) - L.carry D f

def gain (U : Ω → (L.T D).Cut) (f h : Profile E.G) (t : ℝ) :=
  Mean (fun r => L.wealth D (U r) h - L.wealth D (U r) f) (-t)

variable {L D} {f h : Profile E.G} {U : Ω → (L.T D).Cut}

omit [MeasureSpace Ω] in
lemma fits (c : Cap D.w L.S f) : D.Fits f := ⟨c.step,by linarith only [c.mass]⟩

variable [D.Sound]

omit [MeasureSpace Ω] in
lemma carry_formula (L : Loop B Ω) (c : D.Fits f) :
    L.carry D f = (D.X.strike (L.β D) (D.slot f) + f.mass * f.moment) / 2 := by
  rw [strike,c.rank,sub_eq_add_neg,c.price,carry,Deck.room]
  ring


omit [MeasureSpace Ω] in
lemma wealth_zero (u : (L.T D).Cut) :
    L.wealth D u 0 = L.β D * rk u + -(L.T D).rd u := by
  simp [wealth,carry,strike,equity_bot,fee_zero D.fees,T,sub_eq_add_neg]

variable [Full B.R]

lemma residual (v : L.Vault D U) (c : Cap D.w L.S f) {X}
    (r : D.X.Rational X) (le : D.slot f ≤ X) :
    D.X.cc (D.slot f) X (L.β D) ≤ fee f := by
  have m : f.moment ≤ L.β D :=
    c.moment.trans (by unfold β; linarith [mul_pos D.pos v.pos])
  have k := fits c
  apply le_trans _ (Deck.Sound.residual k)
  apply le_trans (D.X.cc_anti _ _ m)
  exact cc_le k.rat r le fun _ q l _ => le_cc k.rat D.X.rational_top q l le_top _

variable [DeviationAPI] [IsProbabilityMeasure (volume : Measure Ω)]

lemma skip (v : L.Vault D U) (c : Cap D.w L.S f) (d : Cap D.w L.S h) (le : f ≤ h) :
    L.gain D U f h (-fee f) := by
  apply Mean.upper
  filter_upwards [v.rat] with r rr
  have s := equity_skip (fits c).rat (fits d).rat (D.mono le) v.neutral v.rank rr (L.β D)
  rw [flutter_eq_cc] at s
  unfold wealth
  rw [L.carry_formula (fits c),L.carry_formula (fits d)]
  have m := mul_le_mul (Profile.mass_le_mass le) (Profile.moment_le_moment le)
    f.moment_nonneg h.mass_nonneg
  linarith only [m,s,residual v c (fits d).rat (D.mono le)]

lemma reach (v : L.Vault D U) (big : 1024 ≤ D.w)
    (c : Cap D.w L.S f) (small : fee f ≤ L.S)
    {t : ℝ} (g : L.gain D U 0 f t) :
    t ≤ (D.w-1) * ceiling D.w L.S := by
  have pos : 0 ≤ L.β D := (mul_pos (mul_pos (by norm_num) D.pos) v.pos).le
  have m := Mean.add g ((v.rank_bound.mul pos).add v.height)
  have le : -(fee f + f.mass*f.moment/2) ≤
      -t + (L.β D * (D.w/2+256) + 100*D.w*L.S) := by
    apply m.lower
    filter_upwards [v.rat] with r rr
    rw [wealth_zero,sub_add_cancel,wealth,L.carry_formula (fits c)]
    have s := equity_skip (fits c).rat D.X.rational_top le_top
      v.neutral v.rank rr (L.β D)
    have eq : D.X.strike (L.β D) ⊤ = L.β D * D.X.rank := by
      rw [strike,rd_top,D.neutral.deg,sub_zero,rk_cut_top]
    rw [equity_top D.neutral.deg v.neutral.deg v.rank,flutter_eq_cc,eq] at s
    linarith only [s,residual v c D.X.rational_top le_top]
  have k := mul_le_mul c.mass c.moment f.moment_nonneg (by linarith)
  unfold β at le
  unfold ceiling
  linarith only [k,le,small,mul_le_mul_of_nonneg_right big v.pos.le,v.pos]

variable [HaveCanSpec] [Excess B.R]
variable {Y : ℝ → Ω → ℝ} {g : E.G} {x : ℝ} {b : Bar}

def Reachable (L : Loop B Ω) (D : Deck B E) (U : Ω → (L.T D).Cut) (b : Bar) :=
  ∀ x : ℕ → ℝ, Tendsto x atTop atTop → ∃ F : Ω → ℝ, Mean F (b.mass E * (8 / D.w)) ∧
    ∀ᵐ r ∂volume, L.Remote D b x r (U r) (F r)

lemma record_step (v : L.Vault D U) (rp : L.Reachable D U b)
    (lb : L.Loopback D Y g x b f) (eq : h = f + b.tile (log L.S+x) g)
    (c : D.Fits f) (d : D.Fits h) {t : ℝ} (wide : D.w * L.S ≤ L.β D - t) :
    Mean (fun r =>
      D.X.equity L.V (L.β D) (U r) (D.slot h) -
      D.X.equity L.V (L.β D) (U r) (D.slot f) +
      b.mass E * (rate g (Y x r) - L.S) -
      D.X.flutter (D.slot f) (D.slot h) t)
      (2*(L.β D-t) * (b.mass E * (9 / D.w))) := by
  obtain ⟨ι,I,z,seq,pos,cop,rt,quote⟩ := lb
  let a := (L.β D - t) / total B z
  have ap : 0 < a := div_pos ((mul_pos D.pos v.pos).trans_le wide) pos
  have width : total B z * a = L.β D - t := by unfold a; field_simp
  let ε := b.mass E / D.w
  have ep : 0 < ε := div_pos b.mass_pos D.pos
  choose F m rem using fun i => rp _ (rt i)
  have sums := Mean.sum Finset.univ fun i _ =>
    (((m i).add (Mean.const ε)).mul (show 0 ≤ 2*a by positivity)).mul
      (pl B (z i)).weight_pos.le
  rw [← Finset.sum_mul, ← total] at sums
  refine (sums.trans (le_of_eq ?_)).mono ?_
  · rw [← width]
    unfold ε; ring
  filter_upwards [v.rat,ae_all_iff.mpr rem] with r ur fr
  obtain ⟨q,lo,hi,cost,test⟩ :=
    quote r ap (width.symm ▸ wide) _ ur _ fr ε ep
  rw [← eq] at test
  have align : t - (∑ i, (pl B (z i)).weight) * -a = L.β D := by
    rw [← total,mul_neg,width]
    ring
  have le : D.slot f ≤ D.slot h := eq.symm ▸ D.extends_slot
  rw [width] at cost
  have s := equity_step c.rat d.rat le v.rank ur cop
    (fun i => spec B (z i)) (show -a ≤ a by linarith) q lo hi align
    (reward := rate g (Y x r) - L.S) (by linarith only [cost])
    (fee := fun i => 2*a*(F i r+ε)) test
  have diff : rk (D.slot h) - rk (D.slot f) = b.mass E := by
    rw [d.rank,c.rank,eq,Profile.mass_add,b.scale]; ring
  rw [diff] at s
  linarith only [s]

omit [DeviationAPI] [HaveCanSpec] in
lemma tile_lower (b : Bar) (x : ℝ) (g : E.G) : b.mass E * exp x ≤ (b.tile x g).moment := by
  let c : NNReal := ⟨exp x, (exp_pos _).le⟩
  calc
    _ = (c • b.tile x g).mass := by rw [Profile.mass_smul,b.scale,mul_comm]; rfl
    _ ≤ _ := by
      rw [Profile.moment_eq_mass_weight]
      refine Profile.mass_le_mass fun z => ?_
      rw [Profile.weight_apply, one_mul]
      change exp x * _ ≤ _
      by_cases h : b.tile x g z = 0
      · simp [h]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (b.locate _ _ h).1.1.le)
        ((b.tile x g).nonneg_apply z)

lemma tile_gain (v : L.Vault D U) (rep : L.Reply D Y)
    (rp : L.Reachable D U b) (lb : L.Loopback D Y g x b f)
    (eq : h = f + b.tile (log L.S+x) g)
    (c : Cap D.w L.S f) (d : Cap D.w L.S h)
    (short : b.len ≤ 1) (thin : D.smear b ≤ 8) :
    L.gain D U f h (b.mass E * bid D.w L.S (fun x => ∫ r, Y x r) g x - 3*fee f) := by
  let y := log L.S+x
  let t := D.anchor f y
  have wide : D.w * L.S ≤ L.β D - t := by
    unfold β t Deck.anchor
    linarith only [c.moment,mul_pos D.pos v.pos,mul_pos (fits c).room (exp_pos y)]
  have hi : L.β D-t ≤ D.w * (4 * L.S + exp y) := by
    unfold β t Deck.anchor Deck.room
    linarith only [f.moment_nonneg,mul_nonneg f.mass_nonneg (exp_pos y).le]
  have rateMean : Mean (fun r => -rate g (Y x r)) (-rate g (∫ r, Y x r)) := by
    unfold rate
    split
    · rw [← integral_neg]
      exact Mean.integral (rep.integrable x).neg
    · exact Mean.const _
  have src := ((record_step v rp lb eq (fits c) (fits d) wide).add
    (rateMean.mul (b.mass_pos (E := E)).le)).add (Mean.const
      (L.carry D f - L.carry D h + D.X.flutter (D.slot f) (D.slot h) t + b.mass E*L.S))
  refine (src.trans ?_).mono (Eventually.of_forall fun r => le_of_eq ?_)
  · have positive : 0 ≤ b.mass E * (9/D.w) :=
      mul_nonneg b.mass_pos.le (div_nonneg (by norm_num) D.pos.le)
    have bill : 2*(L.β D-t)*(b.mass E*(9/D.w)) ≤ b.mass E * (72*L.S + 18*exp y) := by
      apply le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hi (show (0:ℝ) ≤ 2 by norm_num)) positive)
      have := D.pos
      exact le_of_eq (by field_simp; ring)
    have mad : D.X.flutter (D.slot f) (D.slot h) t ≤
        (4 * fee f + fee h + b.mass E * (8 * exp y)) / 2 := by
      have k : D.Fits (f + b.tile y g) := eq ▸ fits d
      rw [eq]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply (Deck.Sound.monoGrade (fits c) k short).trans
      have := b.mass_pos (E := E)
      gcongr
    have car : (L.β D * b.mass E + D.w * (b.mass E * exp y) + fee h - fee f) / 2 ≤
        L.carry D h - L.carry D f := by
      rw [carry,carry,eq,Profile.mass_add,b.scale,Profile.moment_add]
      unfold y
      linarith only [mul_le_mul_of_nonneg_left (tile_lower b (log L.S+x) g) D.pos.le]
    unfold bid rate
    unfold y at car mad bill
    unfold β at car bill ⊢
    linarith only [car,mad,bill,fee_nn f,mul_pos (b.mass_pos (E:=E)) v.pos,
      mul_pos (b.mass_pos (E:=E)) (exp_pos (log L.S+x))]
  · unfold wealth; ring

theorem floors (v : L.Vault D U) (rep : L.Reply D Y) (big : 1024 ≤ D.w) :
    Floors E D.w L.S (fun x => ∫ r, Y x r) (L.gain D U) := by
  refine ⟨D.fees,big,v.pos,rep.cont,fun x => integral_nonneg (rep.nn x),
    fun s le => Mean.trans s (neg_le_neg le), ?_, ?_, skip v,
    fun c _ m q => reach v big c m q, ?_⟩
  · intro f g h x y a b
    unfold gain
    rw [neg_add_rev]
    apply (Mean.add b a).mono
    exact Eventually.of_forall fun _ => le_of_eq (by ring)
  · simp only [gain,sub_self,neg_zero]
    exact Mean.const _
  · obtain ⟨d,hd,r⟩ := v.replay
    obtain ⟨d',hd',t⟩ := rep.chamber
    have e : ∀ᶠ l in 𝓝[>] (0:ℝ), 2 * D.w * (l + (exp l-1)) < 4 :=
      (show Continuous (fun l => 2 * D.w * (l + (exp l-1))) from by fun_prop).continuousWithinAt
        (gt_mem_nhds (by norm_num))
    obtain ⟨k,hk,s⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp e
    refine ⟨min (min d d') (min k 1),lt_min (lt_min hd hd') (lt_min hk zero_lt_one),
      fun l pl sl g x => ?_⟩
    simp only [lt_min_iff] at sl
    obtain ⟨a,pa,z⟩ := r l pl sl.1.1
    refine ⟨min a (1/2),by positivity,fun b bl ba f c h => ?_⟩
    rw [lt_min_iff] at ba
    have m : b.mass E < 1/2 := by
      rw [Bar.mass,div_lt_iff₀ voices_pos,bl]
      apply (mul_lt_mul_of_pos_right ba.2 pl).trans_le
      gcongr
      exact sl.2.2.le.trans one_le_voices
    apply tile_gain v rep (z b bl ba.1) (t g x b (bl.trans_lt sl.1.2) m f c.step h.mass)
      rfl c h (bl.trans_lt sl.2.2).le
    have : 2 * D.w * (l + (exp l-1)) < 4 := s ⟨pl,sl.2.1⟩
    rw [Deck.smear,bl]
    linarith only [this,ba.2]

end Loop

theorem loop [Full B.R] [DeviationAPI] [HaveCanSpec] [Excess B.R]
    (sw : SweepAPI E) : LoopAPI B E := by
  obtain ⟨K,hk,s⟩ := sw
  refine ⟨K,hk,?_⟩
  intro D ok big Ω μ p L Y U r v
  exact s (Loop.floors v r big)

end Dub
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
