module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod.Braidwater
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Swan
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Tune

/-! The common tape test, sound on the first prime. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod
open ArithmeticIntersections Arith ArithmeticIntersections.Toric FundamentalCurve.Toric Ripple
open scoped Ac

variable {B : Base} [Venue B] {L : ℝ} {G : Type} [Fintype G] {Y : Yard B L}
  {σ : Shirt Y G} {b : Bobbin σ Unit} {p q : Nat.Primes}
  (z : b.Pod p q) (I : Box L) (v : ℝ)

variable {H : Axes B.R} {w : ℝ}


open Cable

abbrev wake : z.tape.Voice := fun I v => (z.keel I v).row 1 buoy

variable (a : ℝ)

abbrev buoyTill : Till (z.hull I v) :=
  ⟨z.tape.T v,z.tape.emit I v,tone z.wake a v⟩

variable {v}

lemma clear_till (p : 0 ≤ v) : (z.buoyTill I v a).D.Clear (z.buoyTill I v a).y :=
  free_tone _ _ p

lemma hurt {s : Span B} (p : 0 ≤ v) (h : z.tape.Hears s I a) :
    s.sp _ ((z.keel I v).row 1 buoy) ≤ (z.buoyTill I v a).toll s := by
  have l := hear_tone z.wake a s I p le_rfl (by simpa)
  rw [sample_self _ _ _ p] at l
  exact Mor.push_le_iff.mp l

variable [ETape.DepthAPI] [B.Regular] [GroupingKit B.R]

lemma harmony : Smooth z.wake buoy := by
  let x : Set.Icc (0:ℝ) 1 := ⟨buoy,by norm_num [buoy]⟩
  have g := z.good.swan_rules z.d z.wire (b.grid.index ()) x
  have size (I) (v) : rk (z.wake I v) = z.tape.mass I * buoy := by
    exact (g.share I v false).trans (congrArg₂ _ (z.hull_rank I v) rfl)
  have kin (I) {r u w} (s : r ∈ z.tape.split) (p : 0 ≤ u) (h : u ≤ w) :
      ((z.tape.slot I).gen r u w).push (z.wake I w) = z.wake I u := by
    apply eq_of_le_of_rk_ge (g.motion I false s p h)
    change rk (((z.tape.slot I).gen r u w).push (z.wake I w)) ≥ rk (z.wake I u)
    rw [kept (z.tape.law.damped I s p h).iso.monic,size,size]
  exact {
    lft_eq := fun I => kin I z.hq
    rgt_eq := fun I => kin I z.hp
    size := fun I _ _ => size I _
    low := g.low false
    sub := g.sub false
    via := fun p big c _ => by
      obtain ⟨l,e,h⟩ := g.floats _ false p big c
      cases e
      exact h
  }

lemma narrow {a} (p : 0 ≤ a) (l : z.tape.mass I ≤ v) :
    v * rk (z.buoyTill I v a).demand ≤ z.tape.mass I * (a*buoy) := by
  have f := z.harmony
  have lo := f.law a
  have e := ends z.wake (a:=a) le_rfl
  have cap := fun {w} hw =>
    (lo.ends_le e (u:=w) hw p).trans (f.tone_size p le_rfl).le
  have t := tight lo (fun I => (f.gong p).echo I p e fun _ h =>
    ration h (free_tone z.wake a h)) (fun _ => cap)
  exact (t.scant I l).trans (mul_le_mul_of_nonneg_left
    (cap ((z.tape.mass_pos I).le.trans l)) (z.tape.mass_pos I).le)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod
