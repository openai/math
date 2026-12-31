module

public import OAI.NumberTheory.Langlands.LatticeModifications.SkySample.Legato
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.HallScalar
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Spindle deformations give resonance. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open CategoryTheory.Langlands

open ArithmeticIntersections Arith Mixed FundamentalCurve

private def leg (i j : Box (1/50)) : SoloLeg :=
  ⟨i.band.lo, i.band.len, i.age, i.age - j.age⟩

variable {i j : Box (1/50)} {a : ℝ}

private lemma leg_fits (p : Nat.Primes) (hi : i.mass < a) (e : j.age < i.age) :
    (leg i j).Fits p a where
  pos := sub_pos.mpr e
  taper := sub_le_self _ j.pos.le
  len := i.band.len_pos
  short := i.band.len_le.trans (calc
    _ ≤ Real.log 2 := (by norm_num : (1:ℝ)/50 ≤ 0.6931471803).trans Real.log_two_gt_d9.le
    _ ≤ _ := Real.log_le_log (by norm_num) (by exact_mod_cast p.property.two_le))
  slack := by rw [mul_comm]; exact hi

private lemma back (i : Box (1/50)) {ε : ℝ} (p : 0 < ε) :
    ∃ j : Box (1/50), i.band = j.band ∧ j.age < i.age ∧ i.mass - j.mass ≤ ε := by
  obtain ⟨δ,d,q⟩ := exists_between (lt_min i.pos (div_pos p i.band.len_pos))
  obtain ⟨k,h⟩ := lt_min_iff.mp q
  refine ⟨⟨i.band, i.age - δ, sub_pos.mpr k⟩, rfl, sub_lt_self _ d, ?_⟩
  simpa [Box.mass, ← sub_mul] using ((lt_div_iff₀ i.band.len_pos).mp h).le

private lemma mass_le (b : i.band = j.band) (e : j.age < i.age) : j.mass ≤ i.mass := by
  rw [Box.mass,Box.mass,b]
  exact mul_le_mul_of_nonneg_right e.le j.band.len_pos.le

variable {B : Base} [B.R.Full] {k : Spindle B.R}

private lemma tine_rank (hk : k.Valid B.pal Set.univ 1)
    (h : (k.X a).Neutral) (hi : i.mass < a) : rk (tine B k i h) = i.mass := by
  have r := ((hk.holds (i.mass_pos.le.trans hi.le)).active
    (Set.mem_univ (⊥ : GField))).slot_rank i.profile
  rw [one_mul,i.mass_profile,min_eq_right hi.le] at r
  exact r

private lemma ramp (b : i.band = j.band) (h : (k.X a).Neutral) (p : ℕ) (m : ℤ) :
    let L := ((leg i j).ramp k p a m).level
    let t := m * Real.log p
    L 0 = tine B k (i.shift t) h ∧ L 1 = tine B k (j.shift t) h := by
  dsimp only [SoloLeg.ramp,leg]
  rw [mul_zero,mul_one,sub_zero,sub_sub_cancel,
    show i.band.lo + (m : ℝ) * Real.log p + i.band.len = i.band.hi + m * Real.log p by
      unfold FBand.len; ring]
  exact ⟨rfl,by rw [b]; rfl⟩

variable [B.Valid] {T : Tower B} [T.Valid] [TowerAPI] [Evaluators T.K]
  {d : Donor T.K}

private def ping (d : Donor T.K) (g : TuningFork (B := B) k) (ha : 0 ≤ a)
    (h : (k.X a).Neutral) (i) :=
  hum d (g.scalar i ha h)

private lemma ping_hall (g : TuningFork (B := B) k) (ha : 0 ≤ a)
    (h : (k.X a).Neutral) (i) :
    hall d (ping d g ha h i) = tine B k i h := hall_hum _

variable [HaveSys] [SlopeTensor B.R] [HaveCanSpec]
  [(B.prime d.p).Central]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  [Subsingleton (Eval C)]
  {s : _root_.OAI.NumberTheory.Langlands.LatticeModifications.SkySample (B.prime d.p) C} {w : Gig d s.projection} {M : Marking B}
  (vS : w.check.Valid) (hs : s.Portrays w.still)
  (vT : (s.tour M).Valid) (mix : w.toMixer = (s.tour M).mixer)
  (hk : k.Valid B.pal Set.univ 1) (g : TuningFork (B := B) k) (hf : Deforms k M)

include hs vT mix hf

private lemma separator (ha : 0 ≤ a) (h : (k.X a).Neutral)
    (b : i.band = j.band) (e : j.age < i.age) (hi : i.mass < a) :
    Nonempty (w.check.Slide ((i.age-j.age)*i.band.lower) (ping d g ha h j) (ping d g ha h i)) := by
  have fit := leg_fits d.p hi e
  obtain ⟨f⟩ := hf a d.p s.e (leg i j) fit
  refine ⟨{
    L := s.legato f
    window := fun _ ht => s.legato_window f ht _
    mood := fun ht => ?_
    sample := ?_
    close := fun hz hz' hc ht l => s.legato_close f hz hz' hc ht l
  }⟩
  · rw [show w.check.toMixer = _ from mix]
    exact s.legato_mood f fit.pos vT ht
  · intro m t ht
    have l := s.legato_sample f fit.pos ht m.1 (d.chi m.2)
    dsimp only at l
    obtain ⟨u,v⟩ := ramp b h d.p m.1
    rw [u,v] at l
    erw [print_sample hs,print_sample hs,ping_hall,ping_hall,
      move_scalar (g.scalar j ha h),move_scalar (g.scalar i ha h),
      g.translate i ha,g.translate j ha]
    exact l

variable [Rack.NatTransferWorks.{0,0}]

include vS hk

private lemma access (ha : 0 ≤ a) (h : (k.X a).Neutral) (hi : i.mass < a) :
    w.check.Has (ping d g ha h i) := by
  apply Soundcheck.Has.slide vS
  intro ε p
  obtain ⟨j,b,e,q⟩ := back i p
  refine ⟨_,_, ?_, separator hs vT mix g hf ha h b e hi⟩
  rw [← (hall d).rk_app (ping d g ha h i), ← (hall d).rk_app (ping d g ha h j),
    ping_hall,ping_hall,tine_rank hk h hi,tine_rank hk h ((mass_le b e).trans_lt hi)]
  exact q

include g

private lemma tone {c : ℝ} (p : 0 < c) {X} {u v : B.R.wires.pred X} (r : RingPair B k c u v) :
    w.Tone c u v := by
  cases r with
  | mk i j b q hi h =>
    have e := sub_pos.mp (pos_of_mul_pos_left (p.trans q) i.band.lower_pos.le)
    have ha := i.mass_pos.le.trans hi.le
    obtain ⟨l⟩ := separator hs vT mix g hf ha h b e hi
    refine ⟨_, _, ping_hall g ha h i, ping_hall g ha h j,
      access vS hs vT mix hk g hf _ _ hi,
      access vS hs vT mix hk g hf _ _ ((mass_le b e).trans_lt hi), ?_⟩
    intro f hshow z z' hz hz' Q t hc ht bd
    exact l.crosses vS hshow hz hz' hc ht (bd.trans
      (mul_lt_mul_of_pos_right q (pos_of_mul_pos_right (ht.trans bd) p.le)))

public theorem resonant : w.Resonant := by
  intro A hA full u m i j b c p q t hi h ε hp
  obtain ⟨X,x,y,r,f⟩ := g.tunes A hA full u m i j b c p q t hi h ε hp
  exact ⟨X,x,y,tone vS hs vT mix hk g hf p r,f⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
