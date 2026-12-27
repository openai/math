module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Macro

@[expose] public section
noncomputable section

/-!
The source bills.

We will rotate out of a variable band with slightly more reach than
needed for the target band at that rotation. This band varies on an
absolute scale (to avoid endpoint concentration), sliding rather
than expanding, so we express it as intersection of two waves.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

open Real

namespace Port

variable {τ : Dial} (p : Port τ) (S : Surface) {a : ℝ}

/-- Submodularity with endpoint cancellation. -/
lemma intersection (ha : 0 < a) (e : Axis) {I J V : Band}
    (hi : Mild I) (hj : Mild J) (hv : Mild V)
    (l : I.a ≤ V.a) (r : V.b ≤ J.b) (va : V.a = J.a) (vb : V.b = I.b)
    (flank : J.b ≤ 1.95 * I.a) :
    p.bill S a (τ.T/2) V (.full e) ≤
      p.bill S a τ.T I (.full e) + p.bill S a τ.T J (.full e) + 10 * S.d * p.m := by
  let U : Band := ⟨I.a,J.b,I.pos,(l.trans_lt V.lt).trans_le r⟩
  have hu : Mild U := ⟨hi.lower,hj.upper,flank⟩
  have mass : V.mass + U.mass = I.mass + J.mass := by
    simp only [Band.mass,U,va,vb]; ring
  have len : V.len + U.len = I.len + J.len := by
    have formula (Z : Band) : Z.len = log Z.b - log Z.a := log_div Z.pos_b.ne' Z.pos.ne'
    simp only [formula,va,vb,U]
    ring
  -- surcharge at common price τ.T
  let c := Sector.full e
  let σ (Z : Band) := τ.T - Z.mass / S.d
  let ideal (Z : Band) := (p.req a Z c).U S.d
  have pm (Z) : S.floor (p.req a Z c) a + σ Z = τ.T := by
    rw [p.floor S ha]; unfold σ; ring
  have top (Z) : σ Z ≤ τ.T := sub_le_self _ (div_nonneg Z.mass_pos.le S.pos.le)
  have small {Z} (h : Mild Z) : Z.mass/S.d ≤ 4 :=
    (div_le_self Z.mass_pos.le S.one_le_d).trans h.mass_le
  have low {Z} (h : Mild Z) : τ.T/2 ≤ σ Z := by
    unfold σ; linarith [small h,τ.large]
  have half := (half_pos τ.pos).le
  have nn {Z} (h : Mild Z) : 0 ≤ σ Z := half.trans (low h)
  have cancel : σ V * ideal V + σ U * ideal U ≤
      σ I * ideal I + σ J * ideal J + 8 * p.m := by
    have pos (Z : Band) := mul_nonneg (div_nonneg Z.mass_pos.le S.pos.le) Z.len_pos.le
    have bound {Z} (h : Mild Z) := mul_le_mul (small h) h.len_le Z.len_pos.le (by norm_num)
    simp only [σ, ideal, p.ideal S ha,c,p.vol_full]
    linear_combination (p.m:ℝ) * pos I + (p.m:ℝ) * pos J +
      (p.m:ℝ) * bound hv + (p.m:ℝ) * bound hu -
      (τ.T * p.m) * len - (p.m * S.d * p.width / S.d) * mass
  -- merge near-optimal quotes
  have input {Z} (h : Mild Z) (ε : ℝ) (he : 0 < ε) :
      ∃ x, S.feasible (p.req a Z c) x ∧
        Φ a τ.T x + σ Z * ideal Z ≤ p.bill S a τ.T Z c + ε := by
    obtain ⟨x,hx,b⟩ := S.near_bill (r := p.req a Z c) a (σ Z) p.safe he
    rw [S.cost_regular hx (p.regular ha h c),pm] at b
    exact ⟨x,hx,b.trans (add_le_add (S.bill_mono ha.le (nn h) (top Z) p.safe) le_rfl)⟩
  have vi : V.sub I := ⟨l,vb.le⟩
  have vj : V.sub J := ⟨va.ge,r⟩
  have mp := mul_pos p.pos ha
  refine Surface.close (2+a) fun ε he => ?_
  obtain ⟨x,hx,b⟩ := input hi _ he
  obtain ⟨y,hy,g⟩ := input hj _ he
  obtain ⟨w,z,hw,hz,E,A⟩ := S.merge_band hx hy
    (V := p.band a V) (U := p.band a U) ((stretch_sub mp).mpr vi)
    ((stretch_sub mp).mpr vj)
    (by simp only [band,stretch_a mp]; exact le_rfl)
    (by simp only [band,stretch_b mp]; exact le_rfl)
    he
  change S.feasible (p.req a U c) z at hz
  have free := S.cost_nonneg ha.le (nn hu) hz
  rw [S.cost_regular hz (p.regular ha hu c),pm] at free
  have wfee := p.doubled S (c := c) ha (nn hv) hv hw
  rw [pm,Sector.share_full,mul_one] at wfee
  have fee := mul_le_mul_of_nonneg_right ((top V).trans p.large) S.pos.le
  apply (S.bill_mono ha.le half (low hv) p.safe).trans
  apply wfee.trans
  simp only [Φ,ideal,c] at *
  linear_combination cancel + b + g + free + 2*fee + a*A - τ.T * E + 8 * p.m * S.one_le_d

end Port

structure Aspect where
  y : ℝ
  lt : 1 < y
  le : y ≤ 1.85

def Aspect.target (Y : Aspect) : Band := ⟨1,Y.y,one_pos,Y.lt⟩

lemma Aspect.mild (Y : Aspect) : Mild Y.target := by
  constructor <;> simp only [Aspect.target] <;> linarith [Y.le]

/-- Central ratio at wave parameter. -/
def ratio (x : ℝ) := 0.5 + 0.001 * max 0 (min x 1)

lemma ratio_eq {x} (h : x ∈ Set.Icc 0 1) : ratio x = 0.5 + 0.001*x := by
  rw [ratio,min_eq_left h.2,max_eq_right h.1]

lemma continuous_ratio : Continuous ratio := by unfold ratio; fun_prop

lemma ratio_low (x) : 0.5 ≤ ratio x :=
  le_add_of_nonneg_right (by positivity)

lemma ratio_high (x) : ratio x ≤ 0.501 := by
  unfold ratio
  linarith [show max 0 (min x 1) ≤ 1 from max_le zero_le_one (min_le_right ..)]

namespace Dial
variable (τ : Dial)

def lo (x) := ratio x - 10*τ.η
def hi (x) := ratio x + 10*τ.η

lemma lo_low (x) : 0.499 ≤ τ.lo x := by rw [lo]; linarith [ratio_low x,τ.tiny]
lemma lo_hi (x) : τ.lo x ≤ τ.hi x := by rw [lo,hi]; linarith [τ.η_pos]
lemma hi_low (x) : 0.5 ≤ τ.hi x := by rw [hi]; linarith [τ.η_pos,ratio_low x]
lemma hi_high (x) : τ.hi x ≤ 0.502 := by rw [hi]; linarith [ratio_high x,τ.tiny]
lemma lo_pos (x) : 0 < τ.lo x := by linarith [τ.lo_low x]
lemma hi_pos (x) : 0 < τ.hi x := by linarith [τ.hi_low x]

def source (Y : Aspect) (x : ℝ) : Band where
  a := τ.lo x
  b := τ.hi x * Y.y
  pos := τ.lo_pos x
  lt := (τ.lo_hi x).trans_lt (lt_mul_of_one_lt_right (τ.hi_pos x) Y.lt)

lemma endpoint (Y : Aspect) (x) : τ.hi x * Y.y ≤ 0.93 := by
  apply (mul_le_mul (τ.hi_high x) Y.le (by linarith [Y.lt]) (by norm_num)).trans
  norm_num

lemma mild (Y : Aspect) (x) : Mild (τ.source Y x) := by
  constructor <;> dsimp only [source] <;> linarith [τ.lo_low x,τ.endpoint Y x]

lemma comparable (Y : Aspect) (x) :
    (τ.source Y x).mass ≤ (1 / τ.hi x) * Y.target.mass + 10000 * τ.η ∧
    (τ.source Y x).len ≤ Y.target.len + 10000 * τ.η := by
  have hp := τ.hi_pos x
  let I := stretch (τ.hi x) Y.target
  have left : I.a = τ.hi x := (stretch_a hp _).trans (mul_one _)
  have right : I.b = τ.hi x * Y.y := stretch_b hp _
  have mild : Mild I := by
    constructor <;> simp only [left,right] <;> linarith [τ.hi_low x,τ.endpoint Y x]
  have gap : τ.hi x = τ.lo x + 20*τ.η := by rw [hi,lo]; ring
  have pos := τ.η_pos
  have h := mild.widen (τ.mild Y x) (show 0 ≤ 20 * τ.η by positivity)
    (left.trans gap).le (by rw [right]; exact le_add_of_nonneg_right (by positivity))
  unfold I at h
  rw [stretch_mass hp,stretch_len hp] at h
  rw [div_mul_eq_mul_div,one_mul]
  constructor <;> linarith only [h,pos]

lemma waves (Y : Aspect) (e : Axis) {a} (ha : 0 < a) :
    ∃ f g : Wave,
      f.e = e ∧ f.a = a ∧ f.L = 2000 ∧
      g.e = e ∧ g.a = a ∧ g.L = 2000 ∧
      ∀ x ∈ Set.Icc 0 1,
        let I := f.I x
        let J := g.I (1-x)
        let V := τ.source Y x
        I.a ≤ V.a ∧ V.b ≤ J.b ∧ V.a = J.a ∧ V.b = I.b ∧ J.b ≤ 1.95 * I.a := by
  have L : (1:ℝ) ≤ 2000 := by norm_num
  have fast : 1 ≤ 0.001 * exp 2000 := by linarith [add_one_le_exp 2000]
  let s := 0.001 * Y.y
  have sl : 0.001 ≤ s := by unfold s; linarith [Y.lt]
  have su : s ≤ 0.00185 := by unfold s; linarith [Y.le]
  have endpoint := τ.endpoint Y 0
  have gap := (τ.lo_low 0).trans_lt (τ.source Y 0).lt
  change _ < τ.hi 0 * _ at gap
  obtain ⟨f,fe,fa,fl,hf⟩ := Wave.affine e ha L 0.49 (τ.hi 0 * Y.y) s (by linarith)
    (fast.trans (mul_le_mul_of_nonneg_right sl (exp_pos _).le))
    (by linarith) (by linarith) (by linarith) (by linarith)
  have a1 := τ.lo_low 1
  have a2 := (τ.lo_hi 1).trans (τ.hi_high 1)
  obtain ⟨g,ge,ga,gl,hg⟩ := Wave.affine e ha L (τ.lo 1) 0.93 0.001 (by norm_num)
    fast (by linarith) (by linarith) (by norm_num) (by linarith)
  refine ⟨f,g,fe,fa,fl,ge,ga,gl,?_⟩
  intro x hx
  have x0 := hx.1
  have x1 := hx.2
  obtain ⟨l,r⟩ := hf x ⟨x0,by linarith⟩
  obtain ⟨b,d⟩ := hg (1-x) ⟨by linarith, by linarith⟩
  dsimp only [source]
  rw [l,r,b,d]
  have sp : 0 ≤ s := by linarith
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [mul_nonneg x0 sp, τ.lo_low x]
  · linarith only [x1,τ.endpoint Y x]
  · rw [lo,lo,ratio_eq hx,ratio_eq ⟨zero_le_one,le_rfl⟩]
    ring
  · rw [hi,hi,ratio_eq hx,ratio_eq ⟨le_rfl,zero_le_one⟩]
    unfold s; ring
  · linarith only [x0,mul_le_of_le_one_left sp x1,su]

end Dial

open MeasureTheory intervalIntegral

def sourceCost (C : ℕ) := macroCost C + macroCost C + 10

lemma sourceCost_pos (C) : 0 < sourceCost C := by
  have := macroCost_pos C
  unfold sourceCost; positivity

lemma Port.Smooth.majorant {S : Surface} {τ : Dial} {p : Port τ} {C : ℕ} {R : ℝ}
    (h : p.Smooth S C R) (hr : 1 ≤ R) (Y : Aspect) (e : Axis) {a} (ha : 0 < a) :
    ∃ M : ℝ → ℝ, IntervalIntegrable M volume 0 1 ∧
      (∫ x in (0:ℝ)..1, M x) ≤ sourceCost C * S.d * R * p.m ∧
      ∀ x ∈ Set.Icc 0 1,
        p.bill S a (τ.T/2) (τ.source Y x) (.full e) ≤ M x := by
  obtain ⟨f,g,fe,fa,fl,ge,ga,gl,w⟩ := τ.waves Y e ha
  let F := f.B S p.m p.n τ.T
  let G := g.B S p.m p.n τ.T
  have i (j : Wave) := j.integral' S (l := 1) (by constructor <;> norm_num) τ.pos.le p.mp p.safe
  have iF : IntervalIntegrable F volume 0 1 := i f
  have iG : IntervalIntegrable (fun x => G (1-x)) volume 0 1 := by
    simpa using ((i g).comp_sub_left 1).symm
  refine ⟨fun x => F x + G (1-x) + 10*S.d*p.m,
    (iF.add iG).add intervalIntegrable_const, ?_, ?_⟩
  · rw [integral_add (iF.add iG) intervalIntegrable_const,integral_add iF iG,
      integral_comp_sub_left, sub_self, sub_zero,intervalIntegral.integral_const,sub_zero,one_smul]
    change f.total S 1 p.m p.n τ.T + g.total S 1 p.m p.n τ.T + _ ≤ _
    have d := S.pos
    unfold sourceCost
    linear_combination h f fl + h g gl + (10*S.d*p.m) * hr
  · intro x hx
    obtain ⟨l,r,va,vb,width⟩ := w x hx
    change _ ≤ p.bill S f.a τ.T (f.I x) (.full f.e) +
      p.bill S g.a τ.T (g.I (1-x)) (.full g.e) + _
    rw [fa,ga,fe,ge]
    exact p.intersection S ha e (f.mild _) (g.mild _) (τ.mild Y x) l r va vb width

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet
