module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Edge.Mean
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.BoxLaw

/-!
Restriction to the cube, and reduction to pair packing for packets. No
gates needed for the packing argument itself.
Also here: constructing probes and their fine versions for thermal play,
with moment estimates and signed one-sided comparison to scaled targets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Edge

open SharedCat P2 P2.H Score _root_.CategoryTheory CategoryTheory
open scoped SimpleScore

variable {k : Knob} {A : Arith} {ι : Type*} [Fintype ι]
variable (s : Stage k)

abbrev Cube := Fin s.m → Bool

structure Packet (R : Region A ι) (V : A.C) where
  mass_one : mass V = 1
  weight_one : ∑ v, R.weight v = 1
  f : Option (Cube s) → ι → SimpleScore (Cut V)
  clean (l) : Clean s (f l)
  distinct (v) : ∃ S : Finset (SimpleScore (Cut V)),
    S.card ≤ Real.exp s.P ∧ ∀ i, f (some i) v ∈ S
  unit_local (i v) :
    |(f (some i) v).toScore.d₂ (f none v).toScore - 1| ≤ δ s / 20
  unit_Z (i) :
    |(Z s R (f (some i))).d₂ (Z s R (f none)) - 1| ≤ δ s / 20

variable {s} {R : Region A ι} {V : A.C}

def Packet.ClosePair (p : Packet s R V) : Prop :=
  ∃ i j : Cube s, i ≠ j ∧
    (Z s R (p.f (some i))).d₁ (Z s R (p.f (some j))) ≤ s.P ^ (-9:ℝ) + 4*ρ s


namespace Cube

theorem card (s : Stage k) : (Fintype.card (Cube s):ℝ) = 2^s.m := by
  simp [Cube]

def vector (i : Cube s) : Fin s.m → ℤ :=
  fun j => if i j then 1 else 0

theorem vector_small (i : Cube s) (j) : |vector i j| ≤ 1 := by
  simp only [vector]; split <;> norm_num

theorem vector_inj : Function.Injective (vector (s := s)) := by
  intro i i' h
  funext j
  have := congrFun h j
  simp only [vector] at this
  revert this
  cases i j <;> cases i' j <;> simp_all

theorem diff_small (i i' : Cube s) (j) : |(vector i - vector i') j| ≤ 1 := by
  simp only [Pi.sub_apply, vector]
  split_ifs <;> norm_num

end Cube

section Distance
variable (u : V ≅ V) {x y x' y' : Score (Cut V)}

private theorem slide_mono (h : x ≤ y) : u ▶ₛ x ≤ u ▶ₛ y := by
  rw [← inf_eq_left, ← slideIso_inf, inf_eq_left.mpr h]

private theorem slide_near (hx : Near x 0 s.P) : Near (u ▶ₛ x) 0 s.P := by
  rw [Near.zero_iff] at *
  constructor
  · simpa using slide_mono u hx.1
  · simpa using slide_mono u hx.2

private theorem of_near (hx : Near x 0 s.P) : x.Bounded := hx.symm.bounded Bounded.zero

private theorem d₂_tiny (hx : Near x 0 s.P) (hy : Near y 0 s.P)
    (h : x.d₁ y ≤ tiny s) : x.d₂ y ≤ δ s/100 := by
  have := δ_pos s
  apply le_of_sq_le_sq _ (by positivity)
  have n := hx.trans hy.symm
  refine (d₂_sq_le (of_near hx).l2 (of_near hy).l2 n.forth n.back).trans ?_
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (tiny_sq s)

private theorem unit_transfer (hx : Near x 0 s.P) (hy : Near y 0 s.P)
    (hx' : Near x' 0 s.P) (hxy : |x.d₂ y - 1| ≤ tiny s)
    (hx1 : (u ▶ₛ x).d₁ x' ≤ tiny s) (hy1 : (u ▶ₛ y).d₁ y ≤ tiny s) :
    |x'.d₂ y - 1| ≤ δ s/20 := by
  have n := slide_near u hx
  have m := slide_near u hy
  have h := (d₂_sub_le (of_near n) (of_near m) (of_near hx') (of_near hy)).trans
    (_root_.add_le_add (d₂_tiny n hx' hx1) (d₂_tiny m hy hy1))
  rw [d₂_slideIso, abs_le] at h
  rw [abs_le] at hxy ⊢
  constructor <;> linarith [tiny_small s, δ_pos s]

private theorem pair_transfer (hx : Near x 0 s.P) (hy : Near y 0 s.P)
    (hx' : Near x' 0 s.P) (hy' : Near y' 0 s.P)
    (hx1 : (u ▶ₛ x).d₁ x' ≤ tiny s) (hy1 : (u ▶ₛ y).d₁ y' ≤ tiny s) :
    x'.d₁ y' ≤ x.d₁ y + 2*tiny s := by
  have h := (d₁_sub_le (of_near (slide_near u hx)) (of_near (slide_near u hy))
    (of_near hx') (of_near hy')).trans (_root_.add_le_add hx1 hy1)
  rw [d₁_slideIso, abs_le] at h
  linarith

end Distance

namespace Good

variable {tag : (Fin s.m → ℤ) → ι → SimpleScore (Cut V)}
  {root : ι → SimpleScore (Cut V)}
variable (hg : Good s R tag root) (hw : ∑ v, R.weight v = 1)

include hg in
theorem unit_cube (i : Cube s) (v) :
    |(tag i.vector v).toScore.d₂ (root v).toScore - 1| ≤ δ s/20 := by
  obtain ⟨u,hu,ru⟩ := hg.gate i.vector i.vector_small
  have hu0 := hu 0 v
  rw [zero_add] at hu0
  exact unit_transfer u ((hg.tag_clean 0).near v) (hg.root_clean.near v)
    ((hg.tag_clean _).near v) (hg.unit_local v) hu0 (ru v)

variable [Neutral V]
include hg hw

theorem gate_Z (d) (hd : ∀ j, |d j| ≤ 1) :
    ∃ u : V ≅ V,
      (∀ e, (u ▶ₛ Z s R (tag e)).d₁ (Z s R (tag (e+d))) ≤ tiny s) ∧
      (u ▶ₛ Z s R root).d₁ (Z s R root) ≤ tiny s := by
  obtain ⟨u,hu,ru⟩ := hg.gate d hd
  refine ⟨u,fun e => ?_, ?_⟩
  · rw [← Z_slideIso s R u (hg.tag_clean e).rational]
    exact d₁_Z_le s R hw (fun v => ((hg.tag_clean e).rational v).slideIso u)
      (hg.tag_clean _).rational (hu e)
  · rw [← Z_slideIso s R u hg.root_clean.rational]
    exact d₁_Z_le s R hw (fun v => (hg.root_clean.rational v).slideIso u)
      hg.root_clean.rational ru

theorem unit_cube_Z (i : Cube s) :
    |(Z s R (tag i.vector)).d₂ (Z s R root) - 1| ≤ δ s/20 := by
  obtain ⟨u,hu,ru⟩ := hg.gate_Z hw i.vector i.vector_small
  have hu0 := hu 0
  rw [zero_add] at hu0
  exact unit_transfer u ((hg.tag_clean 0).near_Z R hw) (hg.root_clean.near_Z R hw)
    ((hg.tag_clean _).near_Z R hw) hg.unit_Z hu0 ru

def packet (hm : mass V = 1) : Packet s R V where
  mass_one := hm
  weight_one := hw
  f
    | none => root
    | some i => tag i.vector
  clean
    | none => hg.root_clean
    | some i => hg.tag_clean i.vector
  distinct v := by
    obtain ⟨S,hcard,h⟩ := hg.distinct v
    exact ⟨S,hcard,fun i => h i.vector⟩
  unit_local := hg.unit_cube
  unit_Z := hg.unit_cube_Z hw

theorem translate (d) (hd : ∀ j, |d j| ≤ 1) (e e') :
    (Z s R (tag (e+d))).d₁ (Z s R (tag (e'+d))) ≤
      (Z s R (tag e)).d₁ (Z s R (tag e')) + 2*tiny s := by
  obtain ⟨u,hu,_⟩ := hg.gate_Z hw d hd
  have n := fun e => (hg.tag_clean e).near_Z R hw
  exact pair_transfer u (n _) (n _) (n _) (n _) (hu _) (hu _)


theorem hit_of_pair (hm : mass V = 1)
    (h : (hg.packet hw hm).ClosePair) : Hit s R tag := by
  obtain ⟨i,j,hij,h⟩ := h
  change (Z s R (tag i.vector)).d₁ (Z s R (tag j.vector)) ≤ _ at h
  let e := i.vector - j.vector
  have he : ∀ k, |e k| ≤ 1 := Cube.diff_small i j
  refine ⟨e, sub_ne_zero.mpr (fun w => hij (Cube.vector_inj w)), he, fun c hc => ?_⟩
  have h0 : (Z s R (tag e)).d₁ (Z s R (tag 0)) ≤ s.P ^ (-9:ℝ) + 4*ρ s + 2*tiny s := by
    have k := hg.translate hw (-j.vector) (fun k => by simpa using j.vector_small k)
      i.vector j.vector
    rw [add_neg_cancel] at k
    exact k.trans (_root_.add_le_add h le_rfl)
  apply le_trans _ (multiply_error s hc)
  clear hc
  induction c with
  | zero => simp
  | succ c ih =>
    have hb := fun d => ((hg.tag_clean d).bounded R).l1
    rw [succ_nsmul, Nat.cast_succ]
    refine (d₁_triangle (hb _) (hb e) (hb 0)).trans ?_
    have k := hg.translate hw e he (c • e) 0
    rw [zero_add] at k
    linarith

end Good

namespace Packet

variable [Neutral V] (p : Packet s R V)

omit [Neutral V] in
include p in
theorem size_one : size (⊤ : Cut V) = 1 := (size_top _).trans p.mass_one

/-- Shifted into the positive score range. -/
def target (l) := (Z s R (p.f l)).shift (2*s.P)

/-- Scaled-window version. -/
def targetAt (l) (c) := (response s R c (p.f l)).shift (2*s.P)

/-- Shifted *local* score. -/
def letter (l) (v) := (p.f l v).shift (2*s.P)

theorem bounded (l) : (p.target l).Bounded := ((p.clean l).bounded R).shift _

theorem boundedAt (l c) : (p.targetAt l c).Bounded :=
  (bounded_response s R (p.clean l).rational c).shift _

theorem traceAt (l) {c} (hc : 0 < c) : (p.targetAt l c).trace = 2*s.P := by
  rw [targetAt, trace_shift (bounded_response s R (p.clean l).rational c).l1,
    (p.clean l).trace_response_eq R hc, p.size_one, mul_one, zero_add]

omit [Neutral V] in
theorem rational (l v) : (p.letter l v).Rational := ((p.clean l).rational v).shift _

theorem response_letter (l) {c} (hc : 0 < c) :
    response s R c (p.letter l) = p.targetAt l c :=
  response_shift s R p.weight_one (p.clean l).rational _ hc

omit [Neutral V] in
theorem trace_letter (l v) : (p.letter l v).trace = 2*s.P := by
  rw [letter, SimpleScore.trace_shift, (p.clean l).trace, p.size_one,mul_one,zero_add]

omit [Neutral V] in
theorem letter_sq (i v) :
    (p.letter (some i) v).toScore.d₂ (p.letter none v).toScore ^ 2 ≤ 1 + δ s := by
  rw [letter, letter, SimpleScore.toScore_shift, SimpleScore.toScore_shift,
    d₂_shift (SimpleScore.bounded_toScore _) (SimpleScore.bounded_toScore _)]
  exact (unit_sq s ((p.unit_local i v).trans (by linarith [δ_pos s]))).2

omit [Neutral V] in
private theorem simple_range {x : Score (Cut V)} {g : SimpleScore (Cut V)}
    (hx : Near x 0 s.P)
    (h : Near (x.shift (2*s.P)) g.toScore (2*ρ s)) :
    SimpleScore.const 1 ≤ g ∧ g ≤ SimpleScore.const (M s) := by
  have k := h.symm.trans (hx.shift _)
  rw [zero_shift] at k
  change Score.const 1 ≤ g.toScore ∧ g.toScore ≤ Score.const (M s)
  constructor
  · rw [← shift_le_shift (c := 2*ρ s + s.P), shift_const]
    exact (const_mono (by linarith [bigP s, rho_small s])).trans k.back
  · refine k.forth.trans ?_
    rw [shift_const]
    exact const_mono (by linarith [bigP s, rho_small s,M_big s])

omit [Neutral V] in
theorem letter_range (l v) :
    SimpleScore.const 1 ≤ p.letter l v ∧ p.letter l v ≤ SimpleScore.const (M s) := by
  apply simple_range ((p.clean l).near v)
  rw [letter, SimpleScore.toScore_shift]
  exact (Near.refl _).mono (by linarith [ρ_pos s])

theorem exists_G (l) :
    ∃ g : SimpleScore (Cut V), Near (p.target l) g.toScore (2*ρ s) ∧
      (p.target l).shift (ρ s) ≤ g.toScore := by
  obtain ⟨g,h,k⟩ := Near.round_hi ((p.bounded l).shift (ρ s)) (ρ_pos s)
  exact ⟨g, by rw [two_mul]; exact (Near.shift_right _ (ρ_pos s).le).trans h, k⟩

/-- Probe. -/
def G (l) := (p.exists_G l).choose

theorem near_G (l) : Near (p.target l) (p.G l).toScore (2*ρ s) :=
  (p.exists_G l).choose_spec.1

theorem le_G (l) : (p.target l).shift (ρ s) ≤ (p.G l).toScore :=
  (p.exists_G l).choose_spec.2

theorem G_range (l) :
    SimpleScore.const 1 ≤ p.G l ∧ p.G l ≤ SimpleScore.const (M s) :=
  simple_range ((p.clean l).near_Z R p.weight_one) (p.near_G l)

theorem d₂_G (l r) :
    |(Z s R (p.f l)).d₂ (Z s R (p.f r)) -
      (p.G l).toScore.d₂ (p.G r).toScore| ≤ 4*ρ s := by
  rw [← d₂_shift ((p.clean l).bounded R) ((p.clean r).bounded R) (2*s.P)]
  refine (d₂_sub_le (p.bounded l) (p.bounded r) (p.G l).bounded_toScore
    (p.G r).bounded_toScore).trans ?_
  have := ρ_pos s
  have k := fun l => (p.near_G l).d₂ p.size_one (p.bounded l) (by positivity)
  linarith [k l,k r]

theorem G_sq (i) :
    (1 - δ s ≤ (p.G (some i)).toScore.d₂ (p.G none).toScore ^ 2) ∧
    (p.G (some i)).toScore.d₂ (p.G none).toScore ^ 2 ≤ 2 := by
  have h : |(p.G (some i)).toScore.d₂ (p.G none).toScore - 1| ≤ δ s/10 := by
    have a := p.unit_Z i
    have b := p.d₂_G (some i) none
    rw [abs_le] at a b ⊢
    constructor <;> linarith [rho_slack s, δ_pos s]
  obtain ⟨h₁,h₂⟩ := unit_sq s h
  exact ⟨h₁,h₂.trans (by linarith [δ_lt s])⟩

theorem closePair_of_G {i j} (hne : i ≠ j)
    (h : (p.G (some i)).toScore.d₂ (p.G (some j)).toScore ^ 2 ≤ (s.P^(-9:ℝ))^2) :
    p.ClosePair := by
  refine ⟨i,j,hne,(d₁_le p.size_one ((p.clean _).bounded R)
    ((p.clean _).bounded R)).trans ?_⟩
  linarith [le_of_sq_le_sq h (by positivity),
    (abs_le.mp (p.d₂_G (some i) (some j))).2]

end Packet

/-- The global sign convention in thermal play: ordinary order on
endpoints, reversed on the root. -/
def Signed (l : Option (Cube s)) {L : Type*} [LE L] (x y : L) : Prop :=
  match l with
  | none => y ≤ x
  | some _ => x ≤ y

namespace Packet
variable [Neutral V] (p : Packet s R V)

structure Fine (l) (u c : ℝ) (g : SimpleScore (Cut V)) : Prop where
  lo : SimpleScore.const 1 ≤ g
  hi : g ≤ p.G l
  signed : Signed l g.toScore (p.targetAt l c)
  trace : |2*s.P - g.trace| ≤ u^2
  sq : (p.G l).toScore.d₂ 0 ^ 2 - g.toScore.d₂ 0 ^ 2 ≤ δ s

include p in
omit [Neutral V] in
private theorem norm_le {g : SimpleScore (Cut V)}
    (lo : SimpleScore.const 1 ≤ g) (hi : g ≤ SimpleScore.const (M s)) :
    g.toScore.d₂ 0 ≤ M s := by
  have hm := M_one s
  exact (Near.zero_iff.mpr ⟨(const_mono (by linarith : -M s ≤ 1)).trans lo, hi⟩).d₂
    p.size_one g.bounded_toScore (by linarith)

private theorem sq_diff {l} {g : SimpleScore (Cut V)}
    (h : Near (p.target l) g.toScore (2*ρ s))
    (lo : SimpleScore.const 1 ≤ g) (hi : g ≤ SimpleScore.const (M s)) :
    (p.G l).toScore.d₂ 0 ^ 2 - g.toScore.d₂ 0 ^ 2 ≤ δ s := by
  have k := (p.near_G l).symm.trans h
  have hr := ρ_pos s
  have d := k.d₂ p.size_one (p.G l).bounded_toScore (by positivity)
  have t := d₂_triangle (p.G l).bounded_toScore.l2 g.bounded_toScore.l2 Bounded.zero.l2
  rw [sq_sub_sq, mul_comm]
  refine le_trans ?_ ((probe_slack s).trans (by linarith [δ_pos s]))
  apply mul_le_mul
  · linarith
  · rw [two_mul]
    exact _root_.add_le_add (p.norm_le (p.G_range l).1 (p.G_range l).2)
      (p.norm_le lo hi)
  · exact add_nonneg (d₂_nonneg ..) (d₂_nonneg ..)
  · positivity

theorem exists_fine (l) {u j} (hu : Small s u) (hj : j ≤ steps s) :
    ∃ g, p.Fine l u (ratio s ^ j) g := by
  let c := ratio s ^ j
  have hc : 0 < c := pow_pos (ratio_pos s) j
  have hu2 : 0 < u^2 := pow_pos hu.pos _
  obtain ⟨g,n,k⟩ : ∃ g : SimpleScore (Cut V),
      Near (p.targetAt l c) g.toScore (u^2) ∧ Signed l g.toScore (p.targetAt l c) := by
    cases l
    · exact Near.round_hi (p.boundedAt _ _) hu2
    · exact Near.round_lo (p.boundedAt _ _) hu2
  have m : Near (p.target l) (p.targetAt l c) (ρ s/4) :=
    ((p.clean l).align R p.weight_one hj).shift _
  have r := ρ_pos s
  have a : Near (p.target l) g.toScore (ρ s) :=
    (m.trans n).mono (by linarith [hu.rounding])
  have b := a.mono (show ρ s ≤ 2*ρ s by linarith)
  obtain ⟨lo,hi⟩ := simple_range ((p.clean l).near_Z R p.weight_one) b
  refine ⟨g,lo,a.back.trans (p.le_G l),k,?_,p.sq_diff b lo hi⟩
  rw [← p.traceAt l hc, ← SimpleScore.trace_toScore]
  exact n.trace p.size_one (p.boundedAt l c) hu2.le

end Packet

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Edge
