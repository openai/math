module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon.Deep
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon.Hop
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon.Fueled.Fuel

/-!
# Budgeting at ignition

For input twist d in a chart at the wide budget, at the ignition
price with reserve. For a cable with b,g cuts, pay both offsets and
obtain the required concentration.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
open Scale Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream

variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G] [Stabilizers G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [HasContact G]
variable {I : Batch}

open HB Fabric

variable {p : Panel G} {x y z : ℕ} {T : Finset ℕ} {d : HD I G}
variable {S : Finset (Place ℚ)} {c : Cable I G}

open scoped Studio.RowGrowth Studio.Slices

section
omit [Stabilizers G] [SecondCountableTopology G] [HasContact G]

theorem Chart.fueled (h : Chart p y (insert x T) wide d) (ok : p.OK) :
    Fueled p (insert x (insert y T)) (d + night p y) where
  unary := by simp [night_unary,h.unary]
  light i := by
    have small := (h.cool_bound ok i).neg
    simpa [headroom,Panel.bed] using small.trans_pico
      (show (wide : HB I) ≪ₚ natScale ^ 29 from pico_via_mul fun _ => by row_growth [])
  spec {i} hi := by
    simp only [Finset.mem_insert, not_or] at hi
    unfold headroom
    rw [night_off hi.2.1]
    simpa [Panel.bed] using h.solid ok (by simp [hi.1,hi.2.2] : i ∉ insert x T)

theorem purse_chart (ne : z ≠ y) : Chart p y T wide (purse S z : HD I G) := by
  apply Chart.pike_tiny _ ne one_wide
  rw [abs_of_nonneg (pow_nonneg invScale_nonneg _)]
  exact pico_via_mul fun _ => by row_growth []

theorem ice_chart (ne : z ≠ y) : Chart p y T wide (ice S z : HD I G) := by
  have h : Chart p y T wide (coin S z : HD I G) := by
    apply Chart.pike_tiny _ ne one_wide
    rw [abs_of_nonneg (pow_nonneg invScale_nonneg _)]
    exact pico_via_mul fun _ => by row_growth []
  exact h.add h

theorem Cable.Rich.tab (r : c.Rich p) (ne : x ≠ y) :
    Chart p y T wide (pike S x c.fare) := by
  apply Chart.pike_tiny _ ne one_wide
  rw [r.fare, abs_of_nonneg cubeFee_nonneg]
  exact cubeFee_pico_one

theorem bay_chart (ne : x ≠ y) :
    Chart p y (insert x T) wide (bay S x : HD I G) := by
  refine (Chart.pike_in _ ne (Finset.mem_insert_self ..) one_wide ?_).neg
  rw [abs_of_nonneg (pow_nonneg natScale_nonneg _)]
  exact Nano.of_le (by row_growth []) wide_nonneg

theorem low_chart (ne : x ≠ y) (mem : x ∈ T) :
    Chart p y T wide (low S x : HD I G) := by
  apply Chart.pike_in _ ne mem one_wide
  rw [abs_of_nonneg (pow_nonneg natScale_nonneg _)]
  exact Nano.of_le (by row_growth []) wide_nonneg

end

/-- Given a price d at output of pop, the required PP input. -/
abbrev mend (b : Trip I G x y) (d : HD I G) :=
  d - b.fee + b.flag

omit [Stabilizers G] [SecondCountableTopology G] [HasContact G] in
theorem mend_fee (b : Trip I G x y) (d : HD I G) :
    mend b d + (b.fee - b.flag) = d := by
  unfold mend
  abel

variable [ForestTheorem] [PaletteAPI G] {K : Set (HD I G)}
variable {R : Type} [Ring R] {F : Fabric R (HD I G)}
local notation "s" => c.fuse S x y z
local notation "d₀" => d + night p y

theorem Cable.Rich.oil (r : c.Rich p) (ok : p.OK)
    (room : Room x y z) (out : y ∉ T) (fresh : z ∉ T)
    (h : Chart p y (insert x T) wide d)
    (u : p.Use F) {k} (cheap : k ≪ₙ 1)
    (st : F.Steer (p.bed I) (hRoad I G) true x K 0 T k)
    (good : (s).Good F K) :
    let e := mend (s).b (d₀) + (s).g.flag
    (F.slot ((s).b.add K) e).AtMost 0 ∧
      F.Reg ((s).both K) ∧ (F.slot ((s).both K) (e+(s).g.fee)).Pure 0 := by
  obtain ⟨a,small,guide⟩ := r.sample.broad.guided room.xy
  have plus := st.add_leaf (guide.ending u) out
  rw [zero_add] at plus
  have away : z ∉ insert y T := by simp [room.yz.symm,fresh]
  have h₁ : Chart p y (insert x T) wide (d - (s).b.fee) :=
    h.sub (r.tab room.xy)
  have h₂ : Chart p y (insert x T) wide (d - (s).b.fee + (s).g.fee) :=
    h₁.add (ice_chart room.yz.symm)
  have eq : mend (s).b (d₀) + (s).g.flag =
      d - (s).b.fee + night p y + ((s).b.flag + seam x z c.g) := by
    rw [flagG]
    unfold mend
    abel
  rw [eq]; dsimp only
  refine ⟨(h₁.fueled ok).hot u plus (cheap.add_left small) r.noise room.xz away, ?_⟩
  rw [add_right_comm, add_right_comm _ (night p y)]
  have pos := good.b.monic.nonneg
  have mon := good.g.monic
  rw [flagG] at mon
  unfold Fuse.both Trip.add
  rw [flagG]
  exact (h₂.fueled ok).pure u plus pos (cheap.add_left small) r.noise room.xz away mon

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
