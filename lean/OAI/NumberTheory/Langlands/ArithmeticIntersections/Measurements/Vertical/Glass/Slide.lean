module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Grid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.GateAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Turn

/-!
Geometry of sliding a port at fixed length and slope.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

/-- Same lengths and prices. -/
structure Parallel (r r' : Port) : Prop where
  length : r'.row - r'.power = r.row - r.power
  gap : r'.bRow - r'.bPower = r.bRow - r.bPower

namespace Parallel

variable {r r' r'' : Port}

theorem refl (r) : Parallel r r := ⟨rfl,rfl⟩

theorem symm (h : Parallel r r') : Parallel r' r := ⟨h.1.symm,h.2.symm⟩

theorem trans (h : Parallel r r') (h' : Parallel r' r'') : Parallel r r'' :=
  ⟨h'.1.trans h.1,h'.2.trans h.2⟩

theorem rowFirst (h : Parallel r r') : r'.rowFirst = r.rowFirst := by
  have e : r'.row ≤ r'.power ↔ r.row ≤ r.power := by constructor <;> intro <;> linarith [h.1]
  simp only [Port.rowFirst,e]

theorem strict (h : Parallel r r') (hlt : r.bPower < r.bRow) : r'.bPower < r'.bRow := by
  linarith [h.2]

theorem price (h : Parallel r r') (f : Frame s) : cutPrice f r' = cutPrice f r := by
  have e (R : Port) : R.hi - R.lo = |R.row - R.power| := by
    unfold Port.hi Port.lo; grind
  simp only [cutPrice,e,h.1,h.2]

end Parallel

structure CenterPort (W : Weights) (r : Port) (y : Bool → Port) : Prop where
  par (i) : Parallel r (y i)
  power : W.mean (fun i ↦ (y i).power) = r.power
  bPower : W.mean (fun i ↦ (y i).bPower) = r.bPower

theorem Weights.affine {W : Weights} {f g : Bool → ℝ} {x} (h : W.mean f = x)
    (a b : ℝ) (e : ∀ i, g i = f i * a + b) : W.mean g = x * a + b := by
  subst x
  simp only [Weights.mean,e,mul_add, ←mul_assoc,finsum_eq_sum_of_fintype,
    Finset.sum_add_distrib,←Finset.sum_mul]
  rw [←finsum_eq_sum_of_fintype (f := W.w),W.sum,one_mul]

theorem CenterPort.center {W : Weights} {r : Port} {y : Bool → Port} (h : CenterPort W r y)
    (low : Bool) :
    W.mean (fun i ↦ (y i).time low) = r.time low ∧
    ∀ x, W.mean (fun i ↦ (y i).score none low x) = r.score none low x := by
  obtain ⟨k,hk⟩ : ∃ k : End, low = k.low r := by
    by_cases hl : low = r.rowFirst
    · exact ⟨.row,hl⟩
    exact ⟨.power,by simp only [End.low]; cases low <;> simp_all⟩
  have e i : low = k.low (y i) := by cases k <;> simp [hk,End.low,(h.par i).rowFirst]
  cases k
  · constructor
    · refine (Weights.affine h.power 1 (r.row-r.power) (fun i ↦ ?_)).trans ?_
      · rw [e i,End.time_eq]; dsimp [End.time]; linarith [(h.par i).1]
      · rw [hk,End.time_eq]; dsimp [End.time]; ring
    · intro x
      refine (Weights.affine h.bPower (-x) ((r.bPower-r.bRow)*x) (fun i ↦ ?_)).trans ?_
      · rw [e i,End.score_eq]; dsimp [End.cost]
        linear_combination -x * (h.par i).gap
      · rw [hk,End.score_eq]; dsimp [End.cost]; ring
  · constructor
    · refine (Weights.affine h.power 1 0 (fun i ↦ ?_)).trans ?_
      · rw [e i,End.time_eq,mul_one,add_zero]; rfl
      · rw [hk,End.time_eq,mul_one,add_zero]; rfl
    · intro x
      refine (Weights.affine h.bPower x 0 (fun i ↦ ?_)).trans ?_
      · rw [e i,End.score_eq,add_zero]; rfl
      · rw [hk,End.score_eq,add_zero]; rfl

variable {r : Port}

private def slide (r : Port) (t b c : ℝ) : Port where
  row := t + r.row - r.power
  power := t
  cut := c
  bRow := b + r.bRow - r.bPower
  bPower := b
  level := r.level
  base := min r.base (min (b + r.bRow - r.bPower) b - 2)

private theorem parallel (r t b c) : Parallel r (slide r t b c) := by
  constructor <;> dsimp [slide] <;> ring

private theorem slide_good (r t b c)
    (h : min (t+r.row-r.power) t < c)
    (h' : c < max (t+r.row-r.power) t) :
    (slide r t b c).Good := by
  refine ⟨⟨h,h'⟩,?_,?_⟩ <;> dsimp [slide] <;> grind

private def middle (r : Port) (t b : ℝ) := slide r t b (t+(r.row-r.power)/2)

private theorem middle_good (hr : r.Good) (t b) : (middle r t b).Good := by
  have := hr.ne
  apply slide_good <;> grind

private theorem mean_of_between {f : Bool → ℝ} {x}
    (h : min (f false) (f true) < x) (h' : x < max (f false) (f true)) :
    ∃ W : Weights, W.mean f = x := by
  by_cases h1 : f false < x
  · exact Weights.exists_mean h1 (by grind)
  obtain ⟨W,hw⟩ := Weights.exists_mean (f := fun i ↦ -f i) (a := -x) (by grind) (by grind)
  exact ⟨W,by simpa using Weights.affine hw (-1) 0 (g := f) (by simp)⟩

theorem slide_ends (hr : r.Good) :
    ∃ W y, CenterPort W r y ∧ ∀ i, (y i).Good ∧
      ∃ k : End, k.time (y i) = r.cut ∧ k.b (y i) = cutLine r r.cut := by
  let t : Bool → ℝ := fun i ↦ if i then r.cut else r.cut + r.power - r.row
  let m := (r.bPower-r.bRow)/(r.power-r.row)
  have e : m*(r.power-r.row) = (r.bPower-r.bRow) :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hr.ne.symm)
  have hs := hr.active
  unfold Port.Active Port.lo Port.hi at hs
  obtain ⟨W,h⟩ := mean_of_between (f := t) (x := r.power) (by dsimp [t]; grind)
    (by dsimp [t]; grind)
  refine ⟨W,fun i ↦ middle r (t i) (cutLine r (t i)), ⟨fun _ ↦ parallel ..,h,?_⟩,
    fun i ↦ ⟨middle_good hr ..,?_⟩⟩
  · refine (Weights.affine h m (r.bRow-r.row*m) (fun i ↦ ?_)).trans ?_
    · dsimp [middle,slide,m,cutLine]; ring
    · linarith
  · cases i
    · refine ⟨.row,?_,?_⟩
      · dsimp [End.time,middle,slide,t]; ring
      · dsimp [End.b,middle,slide,t,cutLine]
        unfold m at e
        linarith
    · exact ⟨.power,rfl,rfl⟩

def two {α : Type} (x y : α) (i : Bool) := if i then y else x

/-- Extrapolation for a lower bound at `r`. Price levels on the two
auxiliary slides can be arbitrarily low. -/
structure NearSlides (W : Weights) (r : Port) (x y : Port) : Prop where
  center : CenterPort W x (two y r)
  xgood : x.Good
  ygood : y.Good
  xcut : x.cut = r.cut
  ypower : y.power = r.cut
  xrate : x.bPower ≤ r.base + 2
  yrate : y.bPower ≤ r.base + 2
  xlevel : x.level = r.level
  xbase : x.base ≤ r.base

theorem near_slides (hr : r.Good) {t}
    (h : min r.cut r.power < t) (h' : t < max r.cut r.power) :
    ∃ W x y, NearSlides W r x y ∧ x.power = t := by
  obtain ⟨W,hw⟩ := mean_of_between (f := two r.cut r.power) h h'
  let b := min (r.base+2) ((r.base+2-W.w true*r.bPower)/W.w false)
  have hb : W.mean (two b r.bPower) ≤ r.base+2 := by
    have := (le_div_iff₀' (W.pos false)).mp
      (show b ≤ (r.base+2-W.w true*r.bPower)/W.w false from min_le_right ..)
    simp [Weights.mean,finsum_eq_sum_of_fintype,two]
    linarith
  let y := middle r r.cut b
  let x := slide r t (W.mean (two b r.bPower)) r.cut
  refine ⟨W,x,y,⟨⟨?_,?_,?_⟩,?_,middle_good hr ..,rfl,rfl,hb,min_le_left ..,rfl,min_le_left ..⟩,rfl⟩
  · have p : Parallel x r := (parallel ..).symm
    rintro (_|_)
    · exact p.trans (parallel ..)
    · exact p
  · exact (congrArg W.mean (show (fun i ↦ (two y r i).power) = two r.cut r.power by
      funext i; cases i <;> rfl)).trans hw
  · exact congrArg W.mean (show (fun i ↦ (two y r i).bPower) = two b r.bPower by
      funext i; cases i <;> rfl)
  · have hs := hr.active
    unfold Port.Active Port.lo Port.hi at hs
    apply slide_good <;> grind

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
