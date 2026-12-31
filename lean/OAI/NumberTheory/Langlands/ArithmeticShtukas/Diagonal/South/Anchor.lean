module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Sampling
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South.Plate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South.Peak
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cross
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Partition
import OAI.NumberTheory.Langlands.Cyc.CycloBasic

/-! # Static overlap to moving overlap by a high-lag anchor -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South

open ArithmeticIntersections FundamentalCurve Cyc Filter Topology

variable [GenericKit.{0}]
variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
  [T.Valid] [SecondCountableTopology T.K] [LevelSourceAPI]
    [Evaluators T.K]
    {L : T.Lock} {s : Audio L} {A : T.Atlas} [A.Valid]

def Anchored (A : T.Atlas) [A.Valid] (s : Audio L) :=
  ∀ {w} (hw : 0 ≤ w) {i j : Box (1/50)} {r d : ℝ},
    0 ≤ r → i.mass+r ≤ w → j.mass ≤ w →
    0 < d → d ≤ j.lowerDepth s.d.p r →
    lint d (s.r.still (plate L A hw i)) (s.r.still (plate L A hw j))
      ≤ i.upperDepth s.d.p r * i.mass

omit [GenericKit] [LevelSourceAPI] in
private theorem shift_mass (i : Box (1/50)) (t) : (i.shift t).mass = i.mass := by
  simp [Box.mass, Box.shift, FBand.shift_len]

abbrev pin (s : Audio L) (k : ℤ) : Pt s.d.p := ⟨base _ k, good_base ..⟩

variable {e f} (h : s.Played A e f) (a : T.Z)

private def motion (s : Audio L) (a : T.Z) (k : ℤ) := (a * s.r.F ^ k).1.toAdd

private theorem shifted_pin {w} (hw : 0 ≤ w) (i : Box (1/50)) (k : ℤ) :
    s.r.swing (pin s k) (L.shift a (plate L A hw i)) =
    s.r.still (plate L A hw (i.shift (motion s a k))) := by
  rw [pin, s.r.sample, ← WireSys.RightAct.act_mul_app, shift]; rfl

include h

omit [B.Valid] [T.Valid] [SecondCountableTopology T.K] [LevelSourceAPI] [A.Valid] in
private theorem vh (k : ℤ) :
    Real.exp (motion s a k) * s.d.P =
      Real.exp a.1.toAdd * v (base s.d.p k) := by
  have pos : 0 < (s.d.p.val : ℝ) := by exact_mod_cast s.d.p.property.pos
  rw [v_base]
  have pow : Real.exp ((k:ℝ) * Real.log (s.d.p.val:ℝ)) = (s.d.p.val:ℝ) ^ k := by
    rw [← Real.log_zpow, Real.exp_log (zpow_pos pos k)]
  simp [Donor.P, motion, h.clock, s.d.time, Real.exp_add, pow, mul_assoc]

variable {t : ℝ}

omit [B.Valid] [T.Valid] [SecondCountableTopology T.K] [LevelSourceAPI] [A.Valid] in
private theorem high {j : Box (1/50)} (lt : j.age < t) :
    Tendsto (fun k => (j.shift (motion s a k)).lowerDepth s.d.p (t*s.d.P)) atTop atTop := by
  refine ((tendsto_v_base s.d.p).const_mul_atTop
    (show 0 < (t-j.age)*j.band.lower*Real.exp a.1.toAdd from
      mul_pos (mul_pos (sub_pos.mpr lt) j.band.lower_pos) (Real.exp_pos _))).congr ?_
  intro k
  change _ = max (t*s.d.P-j.age*s.d.P) 0 * (j.band.shift _).lower
  rw [FBand.shift_lower, ← sub_mul, max_eq_left
    (mul_nonneg (sub_nonneg.mpr lt.le) s.d.P_pos.le)]
  rw [mul_assoc, ← vh h]
  ring

variable (anchor : Anchored A s) {w} (hw : 0 ≤ w) {i j : Box (1/50)}
    (lt : j.age < t) (fits : i.mass + t*s.d.P ≤ w) (fit : j.mass ≤ w)

include anchor lt fits fit

private theorem point (k : ℤ) {d : ℝ} (hd : 0 < d) :
    ∃ z : Pt s.d.p, v (base s.d.p k) < v z.val ∧
      lint d (s.r.swing (pin s k) (L.shift a (plate L A hw i)))
             (s.r.swing z (L.shift a (plate L A hw j)))
        ≤ ((t+i.age)*i.band.upper*i.mass*Real.exp a.1.toAdd) * v (base s.d.p k) := by
  obtain ⟨m,vb,deep⟩ :=
    (((tendsto_v_base s.d.p).eventually (eventually_gt_atTop (v (base s.d.p k)))).and
      ((high h a lt).eventually (eventually_ge_atTop d))).exists
  refine ⟨pin s m, vb, ?_⟩
  rw [shifted_pin, shifted_pin]
  refine (anchor hw (mul_nonneg (j.pos.trans lt).le s.d.P_pos.le)
    (by rwa [shift_mass]) (by rwa [shift_mass]) hd deep).trans ?_
  rw [shift_mass]
  change (t*s.d.P+i.age*s.d.P) * (i.band.shift _).upper * _ ≤ _
  rw [FBand.shift_upper, mul_assoc (_ * i.mass), ← vh h]
  exact le_of_eq (by ring)

theorem lift (k : ℤ) {d Q c : ℝ} (hd : 0 < d) (hq : 0 < Q)
    (V : Vertex (base s.d.p k) (Q / Real.exp a.1.toAdd))
    (hc : (t+i.age)*i.band.upper < c) :
    ∀ᶠ z in (Pt.fog (base s.d.p k) V.r).f,
      lint (Q*d) (s.r.swing (pin s k) (L.shift a (plate L A hw i)))
                 (s.r.swing z (L.shift a (plate L A hw j)))
        ≤ (c*i.mass)*Q := by
  obtain ⟨z,hz,low⟩ := point h a anchor hw lt fits fit k (mul_pos hq hd)
  rw [h.swing z] at low
  obtain ⟨l,limit,u⟩ := peak h.warm (h.jump (L.shift a (plate L A hw j))) _
    (mul_pos hq hd) V hz low
  rw [mul_assoc, mul_div_cancel₀ _ (Real.exp_pos _).ne'] at u
  have : l < (c*i.mass)*Q := u.trans_lt (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right hc i.mass_pos) hq)
  filter_upwards [limit.eventually (ge_mem_nhds this)] with z hz
  rw [h.swing z]
  exact hz

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South
