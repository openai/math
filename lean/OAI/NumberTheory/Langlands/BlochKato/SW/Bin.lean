module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Profile

/-!
# Bins for a layout

Associate each possible left endpoint to a cell. Every pitch coordinate in
the band activates exactly one such seat; valid temperatures, even in
limits; effect on squared weight of moving in the bin.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter
open scoped Classical Topology
open Test

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {R A : Type} {d : Knobs B} (g : Layout d.input R A)

def edges (r : R) : Set ℝ :=
  {x | x ∈ (g.band r).span ∧ g.s.align x}

def bin (ρ : ℝ → ℝ) (r : R) (x : ℝ) : Seat :=
  let b := x * g.s.X
  cell ρ g.s.Δ (g.band r).side b ((g.band r).cap x)
    (Real.sqrt (g.s.T / (g.band r).target) * Real.exp ((1/2 + B.d)*b))

namespace Grid
variable {g} (h : g.Good) {r : R} {x : ℝ}
include h

lemma first (r) : (g.band r).lo ∈ edges g r :=
  ⟨⟨le_rfl,(h.band r).nonempty⟩,(h.band r).lo_grid⟩

lemma offset (hx : x ∈ edges g r) :
    ∃ i : ℕ, 0 < i ∧ x * g.s.X = i*g.s.Δ := by
  obtain ⟨i,e⟩ := hx.2
  have p : (0:ℝ) < i := e ▸ mul_pos
    (zero_lt_one.trans_le ((h.band r).lo.trans hx.1.1)) h.scale.N_cast_pos
  exact ⟨i,by exact_mod_cast p,by rw [← e,h.scale.XΔ]; ring⟩

lemma finite (r) : (edges g r).Finite := by
  obtain ⟨m,e⟩ := (h.band r).hi_grid
  apply ((Set.finite_Iio m).image (fun i : ℕ => (i:ℝ)/g.s.N)).subset
  intro x hx
  obtain ⟨i,ei⟩ := hx.2
  have t := mul_lt_mul_of_pos_right hx.1.2 h.scale.N_cast_pos
  rw [e,ei] at t
  exact ⟨i,Nat.cast_lt.mp t,(div_eq_iff h.scale.N_cast_pos.ne').mpr ei.symm⟩

lemma grid (hx : x ∈ edges g r) (ρ) : GridSeat ρ g.s.Δ (bin g ρ r x) := by
  obtain ⟨i,p,e⟩ := offset h hx
  refine fun _ => ⟨i,p,_,(h.band r).cap_ok _ hx.1,(g.band r).side,?_⟩
  rw [← e]; exact ⟨_,rfl⟩

lemma gap {y : ℝ} (hx : g.s.align x) (hy : g.s.align y) (l : x < y) :
    1 ≤ (y-x) * g.s.N := by
  have t := mul_lt_mul_of_pos_right l h.scale.N_cast_pos
  obtain ⟨i,hx⟩ := hx
  obtain ⟨j,hy⟩ := hy
  rw [hx,hy] at t
  rw [sub_mul,hx,hy,le_sub_iff_add_le,add_comm]
  exact_mod_cast Nat.succ_le_iff.mpr (Nat.cast_lt.mp t)

variable {ρ : ℝ → ℝ} {y : ℝ}

lemma dist :
    (g.band r).side.pitch y - x*g.s.X = ((loc g r y - x) * g.s.N) * g.s.Δ := by
  unfold loc
  rw [← coord_mul h.scale.X_pos]
  linear_combination (coord g.s (g.band r).side y - x) * h.scale.XΔ

lemma arc : y ∈ (bin g ρ r x).arc ↔
    (loc g r y - x) * g.s.N ∈ Set.Ico 0 1 := by
  change (g.band r).side.pitch y - _ ∈ Set.Ico _ _ ↔ _
  rw [dist h]
  rw [Set.mem_Ico,mul_nonneg_iff_of_pos_right h.scale.width.1]
  refine and_congr Iff.rfl ?_
  exact (by simpa using (mul_lt_mul_iff_left₀ h.scale.width.1
    (b:=(loc g r y-x)*g.s.N) (c:=1)))

lemma span (hx : x ∈ edges g r) (hy : y ∈ (bin g ρ r x).arc) :
    loc g r y ∈ (g.band r).span := by
  obtain ⟨l,u⟩ := (arc h).mp hy
  refine ⟨hx.1.1.trans (sub_nonneg.mp
    ((mul_nonneg_iff_of_pos_right h.scale.N_cast_pos).mp l)),?_⟩
  have d := gap h hx.2 (h.band r).hi_grid hx.1.2
  by_contra! j
  nlinarith [mul_le_mul_of_nonneg_right j h.scale.N_cast_pos.le]

lemma cover (hy : loc g r y ∈ (g.band r).span) :
    ∃! x, x ∈ edges g r ∧ y ∈ (bin g ρ r x).arc := by
  let i := ⌊loc g r y * g.s.N⌋₊
  let x := (i:ℝ)/g.s.N
  have xe : x*g.s.N = i := div_mul_cancel₀ _ h.scale.N_cast_pos.ne'
  have xa : g.s.align x := ⟨i,xe⟩
  have il : (i:ℝ) ≤ loc g r y * g.s.N := Nat.floor_le (mul_nonneg
    (zero_le_one.trans ((h.band r).lo.trans hy.1)) h.scale.N_cast_pos.le)
  have iu : loc g r y * g.s.N < i + 1 := Nat.lt_floor_add_one _
  have xl : x ≤ loc g r y := le_of_mul_le_mul_right (xe.trans_le il) h.scale.N_cast_pos
  refine ⟨x,⟨⟨⟨?_, xl.trans_lt hy.2⟩,xa⟩,(arc h).mpr ⟨by linarith,by linarith⟩⟩,?_⟩
  · by_contra! d
    linarith [gap h xa (h.band r).lo_grid d,
      mul_le_mul_of_nonneg_right hy.1 h.scale.N_cast_pos.le]
  · rintro z ⟨hz,az⟩
    obtain ⟨l,u⟩ := (arc h).mp az
    by_contra ne
    rcases lt_or_gt_of_ne ne with d|d
    · linarith [gap h hz.2 xa d]
    · linarith [gap h xa hz.2 d]

lemma core (hx : x ∈ edges g r) (hy : y ∈ (bin g ρ r x).arc)
    (c : loc g r y ∈ g.s.core) :
    (g.band r).side.pitch y - x*g.s.X ∈
      Set.Icc (g.s.φ*g.s.Δ) (g.s.Δ-g.s.φ*g.s.Δ) := by
  obtain ⟨i,e⟩ := hx.2
  obtain ⟨l,u⟩ := (arc h).mp hy
  obtain ⟨j,a,b⟩ := c
  have ij : (i:ℝ) < j+1 := by linarith [h.scale.fraction.1]
  have ji : (j:ℝ) < i+1 := by linarith [h.scale.fraction.1]
  have : i = j := le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast ij))
    (Nat.le_of_lt_succ (by exact_mod_cast ji))
  subst j
  rw [dist h]
  constructor
  · exact mul_le_mul_of_nonneg_right (by linarith) h.scale.width.1.le
  · rw [← one_sub_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) h.scale.width.1.le

omit h in
lemma glow :
    (bin g ρ r x).glow B y = Real.exp (-(B.d:ℝ) * (g.band r).side.pitch y) := by
  simp only [Seat.glow,Seat.color,bin,cell,ite_true]
  cases (g.band r).side <;> simp [expo,bit,Side.pitch]

lemma weight (k : Gear B) :
    g.s.T * g.s.S (loc g r y) * (bin g ρ r x).weight k y =
      Real.exp ((1+2*B.d)*((g.band r).side.pitch y - x*g.s.X)) * (g.band r).target := by
  have p := (h.band r).target_pos
  have t := h.scale.T_pos
  rw [Seat.weight,glow,loc,S_coord h.scale.X_pos,div_pow]
  simp only [bin,cell,Gear.m,Nat.cast_one,one_pow,mul_pow,Real.sq_sqrt (div_nonneg t.le p.le)]
  rw [← mul_div_assoc,mul_one,div_eq_iff (by positivity)]
  field_simp
  simp only [sq,← Real.exp_add]
  congr 1
  ring

variable (t : Taper g.s.Δ g.s.φ ρ)
include t

lemma nice (hx : x ∈ edges g r) {D : Deck}
    (b : |x*g.s.X| + g.s.Δ ≤ D.span) : (bin g ρ r x).Nice D := by
  have p := (h.band r).target_pos
  have tp := h.scale.T_pos
  unfold bin
  exact t.nice h.scale.width.2 _ _ ((h.band r).cap_ok _ hx.1) (by positivity) b

lemma band (k : Gear B) (hx : x ∈ edges g r) :
    BandSeat g k r (bin g ρ r x) where
  patch := rfl
  low := rfl
  span := span h hx
  valid m {y} hy := by
    let u (z) := (g.band r).side.pitch z - x*g.s.X
    have c : Continuous u := (continuous_pitch _).sub continuous_const
    have b : u y ∈ Set.Icc 0 g.s.Δ :=
      closure_minimal (fun _ hz => by exact ⟨hz.1.1,hz.1.2.le⟩)
        (isClosed_Icc.preimage c) hy
    have p := (h.band r).target_pos
    have a := ((h.band r).cap_ok _ hx.1).1
    constructor
    · exact closure_minimal (fun _ hz => by exact ⟨hz.2.1.1,hz.2.1.2.le⟩)
        (isClosed_Icc.preimage (continuous_loc ..)) hy
    · simp only [Seat.temp]
      rw [weight h]
      change Real.exp ((1+2*B.d)*u y) * (g.band r).target ∈ Set.Icc _
        (stretch B g.s.Δ * _)
      rw [stretch,abs_of_pos h.scale.width.1]
      exact ⟨le_mul_of_one_le_left p.le
        (Real.one_le_exp (mul_nonneg (by positivity) b.1)),
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left b.2 (by positivity))) p.le⟩
    · refine ⟨x,hx.1,?_,⟨mul_nonneg a.le (t.range _).1,
        mul_le_of_le_one_right a.le (t.range _).2⟩,?_⟩
      · rw [sub_mul,loc,coord_mul h.scale.X_pos]
        exact b
      · intro hm
        have d : u y ∈ Set.Icc (g.s.φ*g.s.Δ) (g.s.Δ-g.s.φ*g.s.Δ) :=
          closure_minimal (fun _ hz => core h hx hz.1 (hz.2.2 hm))
            (isClosed_Icc.preimage c) hy
        change (g.band r).cap x * ρ (u y) = _
        rw [t.core d,mul_one]

end Grid

end OAI.NumberTheory.Langlands.BlochKato.SW
