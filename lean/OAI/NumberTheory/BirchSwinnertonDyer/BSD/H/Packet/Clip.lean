module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Frames
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Source
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Sector.Slab

@[expose] public section
noncomputable section

/-!
Transport by changing horizontal axis.

Clip the source sector to enforce target directions and the ratio
bound needed to land in the target frequency band. This is enough
if essentially the whole target sector is captured.
Continuity of share allows a small perturbation of target frame
in this comparison (starting at a full hit).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet
open scoped RealInnerProductSpace
open Filter Topology MeasureTheory ProbabilityTheory

namespace Sector

/-- Continuous motion of sector cuts, via a.e. stability. -/
def Stable (C : Frame → Sector) : Prop :=
  ∀ v, ∀ᵐ q ∂stdGaussian Plane, ∀ᶠ w in 𝓝 v, q ∈ (C w).region ↔ q ∈ (C v).region

lemma Stable.const (c : Sector) : Stable (fun _ => c) :=
  fun _ => .of_forall fun _ => .of_forall fun _ => Iff.rfl

lemma Stable.cut {C} (h : Stable C) {d : Frame → Base}
    (hd : Continuous d) (ne : ∀ v, d v ≠ 0) :
    Stable (fun v => (C v).cut (d v)) := by
  intro v
  filter_upwards [h v,gaussian_ae_ne_zero (ne v)] with q hq u
  have t : Continuous (fun v => ⟪Base.plane (d v), q⟫) := by fun_prop
  rcases u.lt_or_gt with l|r
  · filter_upwards [hq, t.continuousAt.eventually (gt_mem_nhds l)] with w hw a
    simp only [mem_cut,hw,a.le,l.le]
  · filter_upwards [hq,t.continuousAt.eventually (lt_mem_nhds r)] with w hw a
    simp only [mem_cut,hw,a.not_ge,r.not_ge]

lemma Stable.share {C} (h : Stable C) (e) (fixed : ∀ v, (C v).axis = e) :
    Continuous (fun v => (C v).share) := by
  classical
  simp_rw [share_eq]
  apply continuous_const.mul
  refine continuous_iff_continuousAt.mpr fun v => continuousAt_of_dominated
    (.of_forall fun w => (C w).integrable_weight.aestronglyMeasurable)
    ?_ (IsGaussian.integrable_dual _ (horizontal e)).norm ?_
  · exact .of_forall fun w => .of_forall fun q => by
      rw [weight,fixed]
      exact norm_indicator_le_norm_self ..
  · filter_upwards [h v] with q s
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [s] with w sw
    simp only [weight,fixed,Set.indicator,sw]

lemma meet_slab (c : Sector) (e z : Axis) (l r : ℝ) :
    c.meet (slab e z l r) =
      (c.cut (l • e.val - z.val)).cut (z.val - r • e.val) := by
  refine Sector.ext rfl ?_
  ext
  simp only [mem_dirs_meet,mem_dirs_slab,mem_dirs_cut]
  tauto

lemma Stable.slab {C} (h : Stable C) {e z : Frame → Axis}
    (he : Continuous e) (hz : Continuous z) {l r} (hl : |l| < 1) (hr : |r| < 1) :
    Stable (fun v => (C v).meet (slab (e v) (z v) l r)) := by
  simp only [meet_slab]
  have ne (v) {a : ℝ} (ha : |a| < 1) : a • (e v).val ≠ (z v).val := by
    intro eq
    have := congrArg norm eq
    rw [norm_smul,(e v).prop,(z v).prop,mul_one] at this
    exact ha.ne this
  exact (h.cut (by fun_prop) (fun v => sub_ne_zero.mpr (ne v hl))).cut
    (by fun_prop) (fun v => sub_ne_zero.mpr (ne v hr).symm)

lemma share_mono' {c d : Sector} {a : ℝ}
    (h : ∀ q ∈ c.region, q ∈ d.region ∧ a * horizontal c.axis q ≤ horizontal d.axis q) :
    a * c.share ≤ d.share := by
  rw [c.share_eq,d.share_eq,mul_left_comm, ← integral_const_mul]
  refine mul_le_mul_of_nonneg_left (integral_mono
    (c.integrable_weight.const_mul _) d.integrable_weight ?_) (by positivity)
  intro q
  dsimp only
  by_cases m : q ∈ c.region
  · simpa [weight,m,(h q m).1] using (h q m).2
  · rw [weight,Set.indicator_of_notMem m,mul_zero]
    exact d.weight_nonneg q

end Sector

namespace Dial
variable (τ : Dial) (x : ℝ) (c d : Sector)

/-- The nominal incidence. -/
def Hits : Prop :=
  ∀ q ∈ d.region, q ∈ c.region ∧
    horizontal c.axis q ∈ Set.Icc (τ.lo x * horizontal d.axis q)
      (τ.hi x * horizontal d.axis q)

def clip :=
  (c.meet d).meet (.slab d.axis c.axis (τ.lo x) (τ.hi x))

lemma mem_clip (q : Plane) :
    q ∈ (τ.clip x c d).region ↔
      q ∈ c.region ∧
      (∀ v ∈ d.dirs, ⟪Base.plane v,q⟫ ≤ 0) ∧
      horizontal c.axis q ∈ Set.Icc (τ.lo x * horizontal d.axis q)
        (τ.hi x * horizontal d.axis q) := by
  simp only [Sector.region,_root_.Set.mem_ofPred,show (τ.clip x c d).axis = c.axis from rfl]
  simp only [clip,Sector.mem_dirs_meet,Sector.mem_dirs_slab,or_imp,
    forall_and,forall_eq,map_sub,map_smul,inner_sub_left,real_inner_smul_left,
    Set.mem_Icc,horizontal_apply,sub_nonpos,and_assoc]

lemma clip_high : (τ.clip x c d).share ≤ d.share := by
  refine Sector.share_mono (fun q h => ?_)
  obtain ⟨l,r,-,u⟩ := (τ.mem_clip x c d q).mp h
  have hd := pos_of_mul_pos_right (l.1.trans_le u) (τ.hi_pos x).le
  exact ⟨⟨hd,r⟩, u.trans (mul_le_of_le_one_left hd.le (by linarith [τ.hi_high x]))⟩

lemma clip_low (hit : τ.Hits x c d) : τ.lo x * d.share ≤ (τ.clip x c d).share :=
  Sector.share_mono' (fun q h => by
    obtain ⟨m,b⟩ := hit q h
    exact ⟨(τ.mem_clip x c d q).mpr ⟨m,h.2,b⟩,b.1⟩)

end Dial

lemma Port.turn {τ : Dial} (p : Port τ) (S : Surface) {a} (ha : 0 < a)
    (Y : Aspect) {x : ℝ} {c d : Sector}
    (close : (τ.lo x - τ.η) * d.share ≤ (τ.clip x c d).share) :
    p.bill S a (τ.T/10) Y.target d ≤
      p.bill S a (τ.T/2) (τ.source Y x) c + 300000 * S.d * p.vol d := by
  have t := τ.pos
  have e := τ.η_pos
  have pos := τ.hi_pos x
  have w := d.share_nonneg
  obtain ⟨mass,len⟩ := τ.comparable Y x
  let f := τ.clip x c d
  have relay : p.Relay p (τ.source Y x) Y.target f d 1 (1/τ.hi x) := by
    refine ⟨τ.mild Y x,Y.mild,one_pos,by positivity,mass,len,
      le_add_of_nonneg_right (by positivity),?_,?_⟩
    · rw [one_mul,one_div, le_inv_mul_iff₀ pos]
      have eq : τ.hi x = τ.lo x + 20 * τ.η := by rw [Dial.hi,Dial.lo]; ring
      have hi : 21 ≤ 10000 * τ.hi x := by linarith [τ.hi_low x]
      unfold Port.vol f
      linear_combination (p.m:ℝ) * close + ((p.m:ℝ) * d.share) * eq + ((p.m:ℝ) * d.share * τ.η) * hi
    · unfold Port.vol f
      linear_combination (p.m:ℝ) * τ.clip_high x c d + (p.m:ℝ) * w
  have toll := p.toll S ha (half_pos t).le (τ.mild Y x)
  have charge : τ.T/10 * (1/τ.hi x) ≤ τ.T/2 := by
    rw [← mul_div_assoc,div_le_iff₀ pos]
    nlinarith only [τ.hi_low x,t]
  refine le_trans (relay.transfer S ha (by positivity) (by linarith) charge ?_) ?_
  · intro q h
    have dirs : d.dirs ⊆ f.dirs := fun _ m => Sector.mem_dirs_meet.mpr
      (Or.inl (Sector.mem_dirs_meet.mpr (Or.inr m)))
    have mp := mul_pos p.pos ha
    have ha' : (p.band a (τ.source Y x)).a ≤ τ.lo x * (p.band a Y.target).a := by
      simp only [Port.band,stretch_a mp,Dial.source,Aspect.target]
      exact le_of_eq (by ring)
    have hb' : τ.hi x * (p.band a Y.target).b ≤ (p.band a (τ.source Y x)).b := by
      simp only [Port.band,stretch_b mp,Dial.source,Aspect.target]
      exact le_of_eq (by ring)
    obtain ⟨u,g,ep,b⟩ := S.turn h dirs (τ.lo_pos x) (τ.lo_hi x)
      (Sector.mem_dirs_meet.mpr (Or.inr (Sector.mem_dirs_slab.mpr (Or.inl rfl))))
      (Sector.mem_dirs_meet.mpr (Or.inr (Sector.mem_dirs_slab.mpr (Or.inr rfl))))
      ha' hb'
    refine ⟨u,g,b.trans_eq (one_mul _).symm,?_⟩
    rw [one_mul, one_div]
    have sd := S.pos
    have dv := p.vol_nonneg d
    exact ((inv_mul_le_iff₀ pos).mpr ep).trans (le_add_of_nonneg_right (by positivity))
  · rw [one_mul]
    exact add_le_add ((toll.meet_le ..).trans (toll.meet_le ..)) le_rfl

/-- Narrow target slab, in rotating frame. -/
structure Slit (τ : Dial) where
  e : Axis
  z : Axis
  orth : ⟪e.val,z.val⟫ = 0
  l : ℝ
  r : ℝ
  low : l ≤ 0
  high : 0 ≤ r
  lt : l < r
  narrow : r-l ≤ τ.η / 1000

namespace Slit
variable {τ : Dial} (s : Slit τ)

def δ := s.r - s.l

lemma pos : 0 < s.δ := sub_pos.mpr s.lt
lemma small : s.δ ≤ τ.η / 1000 := s.narrow
lemma abs_l : |s.l| < 1 := abs_lt.mpr (by constructor <;> linarith [s.low,s.high,s.narrow,τ.tiny])
lemma abs_r : |s.r| < 1 := abs_lt.mpr (by constructor <;> linarith [s.low,s.high,s.narrow,τ.tiny])

def atFrame (v : Frame) := Sector.slab (v.turn s.e) (v.turn s.z) s.l s.r

def share := (Sector.slab s.e s.z s.l s.r).share

lemma share_at (v) : (s.atFrame v).share = s.share := by
  have orth : ⟪(v.turn s.e).val,(v.turn s.z).val⟫ = 0 := (v.inner_map_map ..).trans s.orth
  rw [share,atFrame,Sector.share_slab orth,Sector.share_slab s.orth]

lemma share_ge : s.δ / 16 ≤ s.share :=
  Sector.share_slab_ge s.orth s.lt.le (abs_lt.mp s.abs_l).1.le (abs_lt.mp s.abs_r).2.le

lemma share_pos : 0 < s.share :=
  (div_pos s.pos (by norm_num)).trans_le s.share_ge

lemma around {v x c} (hit : τ.Hits x c (s.atFrame v)) :
    ∀ᶠ w in 𝓝 v, (τ.lo x - τ.η) * (s.atFrame w).share ≤
      (τ.clip x c (s.atFrame w)).share := by
  have lo : |τ.lo x| < 1 := by
    rw [abs_of_pos (τ.lo_pos x)]
    linarith [τ.lo_hi x,τ.hi_high x]
  have hi : |τ.hi x| < 1 := by
    rw [abs_of_pos (τ.hi_pos x)]
    linarith [τ.hi_high x]
  have h : Sector.Stable (fun w => τ.clip x c (s.atFrame w)) :=
    ((Sector.Stable.const c).slab (Frame.continuous_turn s.e) (Frame.continuous_turn s.z)
      s.abs_l s.abs_r).slab (Frame.continuous_turn s.e) continuous_const lo hi
  have cont := h.share c.axis fun _ => rfl
  have low := τ.clip_low _ _ _ hit
  rw [s.share_at] at low
  have lt := (mul_lt_mul_of_pos_right (sub_lt_self _ τ.η_pos) s.share_pos).trans_le low
  simp only [s.share_at]
  exact cont.continuousAt.eventually (le_mem_nhds lt)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Slit
