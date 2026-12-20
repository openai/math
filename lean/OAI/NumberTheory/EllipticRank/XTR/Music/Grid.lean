module
public import OAI.NumberTheory.EllipticRank.Desk.Score
public import OAI.NumberTheory.EllipticRank.XTR.Lanes
public import OAI.NumberTheory.RankCircuits.Flags.Mesh

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk.Music
open OAI.NumberTheory.RankCircuits XTR HX HX.Obj
open NSA Growth ScaleSeq
set_option synthInstance.maxSize 4096

abbrev depth := QN 508500000
abbrev step := (Q 508500000)⁻¹
abbrev limit := Q 502950000
abbrev price := Q 502925000

attribute [scoped trop_unfold] receipt accuracy precision price depth step limit certRadius

class Big (G : Scale) : Prop where
  bound : receipt ≤ G

@[scoped trop_trigger Scale.v]
theorem tall {G : Scale} [Big G] : Slack 600000000 ≼ₐ[G.v] 1 := by trop [Big.bound (G:=G)]

instance : Big receipt := ⟨le_rfl⟩

abbrev Track (p : Concert) := Lane p.I lanes
scoped instance (p : Concert) : Testable (Track p) :=
  Player.laneTest (by trop [p.size])

/-! ## Score grid, uniform across scales -/

abbrev halfGrid := QN 508000000 * depth

def grid (G : Scale) [Big G] :=
  Grain.line G (-certRadius) step (halfGrid + halfGrid)
    (by trop) (by trop) (by unfold halfGrid; push_cast; trop)

variable {p : Concert}
variable {G : Scale} [Big G] {k : HX.Sig G} {C : HX G k} {V : C.Obj}

private theorem odd : (halfGrid : ℝˢ)*step = certRadius := by
  unfold halfGrid depth step certRadius
  push_cast
  rw [QN_cast, QN_cast, mul_assoc, mul_inv_cancel₀ (by trop), mul_one]

theorem mesh : (grid G).HasMesh (-certRadius) certRadius step step := by
  unfold grid
  have e : -certRadius + ((halfGrid + halfGrid : ℕˢ) : ℝˢ)*step = certRadius := by
    rw [hnatCast_add,add_mul,odd]; ring
  conv => arg 3; rw [← e]
  exact Grain.line_mesh (by trop)

theorem grid_zero : 0 ∈ grid G := by
  unfold grid
  exact Grain.line_mem.mpr ⟨halfGrid, by standardize; simp, by rw [odd,neg_add_cancel]⟩

/-! ## Temperature/shift grid -/

abbrev width := QN 502950000 * depth
abbrev count := width + width
/-- Grid index for shifts or temperature components. -/
abbrev Key := HFin (count+1)

/-- Value at key. -/
@[internal] def note (i : Key) : ℝˢ := -limit + hval i * step
/-- Round down, clipping. -/
@[internal] def find (x : ℝˢ) : Key :=
  ★[n := count, y := (x+limit)/step]((⟨min n ⌊y⌋₊, Nat.lt_succ_of_le (min_le_left ..)⟩ : Fin (n+1)))

private theorem root : (width : ℝˢ)*step = limit := by
  unfold width depth step limit
  push_cast
  rw [QN_cast, QN_cast, mul_assoc, mul_inv_cancel₀ (by trop), mul_one]

private theorem span : (count : ℝˢ)*step = limit+limit := by
  unfold count; rw [hnatCast_add,add_mul,root]

@[scoped trop_trigger note] theorem note_range (i : Key) : |note i| ≤ limit := by
  have pos : 0 < step := by trop
  have t := span
  have v : (hval i : ℝˢ) ≤ count := by
    standardize; exact_mod_cast Nat.le_of_lt_succ i.isLt
  unfold note
  cash [mul_le_mul_of_nonneg_right v pos.le,show (0:ℝˢ) ≤ hval i from by standardize; positivity]

theorem finds {x} (m : precision.Mod x) : |x - note (find x)| ≤ step := by
  have pos : 0 < step := by trop
  have t := span
  have b : -limit ≤ x ∧ x ≤ limit := by trop
  have y : 0 ≤ (x+limit)/step ∧ (x+limit)/step ≤ count :=
    ⟨div_nonneg (by cash) pos.le, (div_le_iff₀ pos).mpr (by cash)⟩
  have aux (x : ℝ) (n : ℕ) (h : 0 ≤ x ∧ x ≤ n) :
      (min n ⌊x⌋₊ : ℕ) ≤ x ∧ x ≤ (min n ⌊x⌋₊ : ℕ) + (1:ℝ) := by
    have l := Nat.floor_le h.1
    rw [min_eq_right (by exact_mod_cast l.trans h.2)]
    exact ⟨l,(Nat.lt_floor_add_one _).le⟩
  have z : (hval (find x) : ℝˢ) ≤ (x+limit)/step ∧
      (x+limit)/step ≤ hval (find x) + 1 := by
    standardize with y; exact aux _ _ y
  unfold note
  rw [le_div_iff₀ pos, div_le_iff₀ pos] at z
  cash

theorem found {x} (h : x = 0 ∨ x = 1 ∨ x = -1) : note (find x) = x := by
  have r : (depth : ℝˢ)*step = 1 := by
    unfold depth step; rw [QN_cast, mul_inv_cancel₀ (by trop)]
  have pos : 0 < step := by trop
  have k := root
  have w : (depth : ℝˢ) ≤ width := by unfold width; push_cast; trop
  have : ∃ n : ℕˢ, (x+limit)/step = n := by
    rcases h with rfl|rfl|rfl
    · exact ⟨width, by rw [zero_add,div_eq_iff pos.ne',k]⟩
    · exact ⟨depth+width, by rw [hnatCast_add,div_eq_iff pos.ne',add_mul,k,r]⟩
    · have t : ((width-depth : ℕˢ) : ℝˢ) = width-depth := by
        standardize with w; exact Nat.cast_sub (by exact_mod_cast w)
      exact ⟨width-depth, by rw [t,div_eq_iff pos.ne',sub_mul,r,k]; ring⟩
  obtain ⟨n,en⟩ := this
  have v : (n : ℝˢ) ≤ count := by
    rw [← en,div_le_iff₀ pos,span]; trop
  have e : hval (find x) = n := by
    standardize with v en
    dsimp only
    rw [en,Nat.floor_natCast,min_eq_right (by exact_mod_cast v)]
  unfold note
  rw [e, ← en, div_mul_cancel₀ _ pos.ne']; ring

scoped instance : Testable Key := by
  have e : hcard Key = count+1 := by standardize; simp
  rw [testable_iff_card,e]
  unfold count width; push_cast; trop [show 0 < Cloud 590000000 by trop]

theorem test_of_exp (I : NSA.Obj.{0}) [HFinite I] (x : ℝˢ)
    (e : (hcard I : ℝˢ) ≤ hexp x) (m : receipt.Mod x) :
    Testable I := by
  have b : hexp x ≤ Cloud 590000000 := by
    have u : x ≤ Slack 590000000 := by trop
    unfold Cloud
    standardize with u; exact Real.exp_le_exp.mpr u
  rw [testable_iff_card]; trop

/-- Grid temperature. -/
abbrev Pad (p : Concert) := p.I ⟶ᵢ Key

scoped instance : Testable (Pad p) := by
  apply test_of_exp _ (hcard p.I * (count + (1:ℝˢ)))
  · have h : HFinite p.I := inferInstance
    standardize with h
    rw [Nat.card_fun,Nat.card_fin,Real.exp_nat_mul]
    push_cast
    exact pow_le_pow_left₀ (by positivity) ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _
  · unfold count width; push_cast; trop [p.size]

scoped instance : Testable p.I := by
  rw [testable_iff_card]; trop [p.size,show 0 < Cloud 590000000 by trop]

/-- Interpret. -/
@[internal] def play (v : Pad p) : Temp p.I := opack fun i => note (v i)
/-- Round. -/
@[internal] def round (v : Temp p.I) : Pad p := opack fun i => find (v i)

theorem play_eq (v : Pad p) (i) : play v i = note (v i) := by standardize; rfl

theorem play_mod (v : Pad p) (i) : accuracy.Mod (play v i) := by rw [play_eq]; trop

theorem spin_eq (v : Temp p.I) g :
    play (round (spin g v)) = spin g (play (round v)) := by standardize; rfl

theorem round_eq (v : Temp p.I) i : round v i = find (v i) := by standardize; rfl

theorem round_play (v : Temp p.I) (m : ∀ i, precision.Mod (v i)) (i) :
    v i =ₐ[precision.v] play (round v) i := by
  rw [play_eq,round_eq]; trop [finds (m i)]

theorem exact_play (v : Temp p.I) (h : ∀ i, v i = 0 ∨ v i = 1 ∨ v i = -1) :
    play (round v) = v := by
  have t (i) : play (round v) i = v i := by rw [play_eq,round_eq]; exact found (h i)
  standardize with t; exact funext t

theorem play_zero : play (round (tempZero p.I)) = tempZero p.I :=
  exact_play _ (by standardize; simp)

theorem play_indicator (s : HFinset p.I) {a} (h : a = 1 ∨ a = -1) :
    play (round (indicator s a)) = indicator s a := by
  apply exact_play
  standardize with h
  intro; dsimp only; split
  · right; exact h
  · left; rfl

scoped instance : Nonempty Key := ⟨find 0⟩
scoped instance : Nonempty (Pad p) := ⟨round (tempZero _)⟩
