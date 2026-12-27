module

public import Mathlib.Topology.MetricSpace.Isometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Term

/-!
# Section laws

Weak levels of marker predicates and the rank law in their score DSL.
Here the ambient lattice can be larger than the section room, which
need only be given by a cut. We work strictly on and below that cut.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set

namespace BSD.P2
open SharedCat

variable {M : Type*}
variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]

/-- The law on weak levels, specified for all expressions. The raw
data `d` are just the levels of primitive scores. -/
def Law (r : Term M → ℝ → ℝ) (K : X) (d : M → ℝ → X) : Prop :=
  ∃ f : M → Score (Iic K), (∀ m a, ((f m).level a : X) = d m a) ∧
    ∀ e a, size ((e.eval f).level a) = r e a

variable {r : Term M → ℝ → ℝ} {K : X} {d : M → ℝ → X}

def Law.scores (h : Law r K d) : M → Score (Iic K) := h.choose

lemma Law.level (h : Law r K d) (m a) : ((h.scores m).level a : X) = d m a :=
  h.choose_spec.1 m a

lemma Law.size_eval (h : Law r K d) (e a) : size ((e.eval h.scores).level a) = r e a :=
  h.choose_spec.2 e a

lemma Law.le (h : Law r K d) (m a) : d m a ≤ K := by
  rw [← h.level]
  exact ((h.scores m).level a).2

variable {Y : Type*} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]

open Filter in
/-- Transport the validity of weak levels by equality of their sizes. -/
lemma valid_of_rank_match {u : ℝ → X} (hu : Antitone u) (f : Score Y)
    (hr : ∀ a, size (u a) = size (f.level a))
    (ht : size (⊤ : X) = size (⊤ : Y)) : Score.Valid u := by
  apply Score.valid_of_limits hu
  · intro a
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine (tendsto_iff_dist_tendsto_zero.mp (f.tendsto_level_left a)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have h : b ≤ a := (mem_Iio.mp hb).le
    rw [dist_eq_size_sub (f.antitone h), dist_eq_size_sub (hu h), hr, hr]
  · apply tendsto_iff_dist_tendsto_zero.mpr
    refine (tendsto_iff_dist_tendsto_zero.mp f.tendsto_level_atBot).congr (fun a => ?_)
    rw [dist_comm,dist_comm (u _), dist_eq_size_sub le_top,dist_eq_size_sub le_top,ht,hr]
  · apply tendsto_iff_dist_tendsto_zero.mpr
    refine (tendsto_iff_dist_tendsto_zero.mp f.tendsto_level_atTop).congr (fun a => ?_)
    simp [hr]

/-- Length-preserving lattice map; need not send top to top. -/
structure RoomMap (φ : X → Y) : Prop where
  inf (x y) : φ (x ⊓ y) = φ x ⊓ φ y
  sup (x y) : φ (x ⊔ y) = φ x ⊔ φ y
  size_eq (x) : size (φ x) = size x

namespace RoomMap

variable {φ : X → Y}

omit [CompleteSpace X] [CompleteSpace Y] in
section

lemma mono (h : RoomMap φ) : Monotone φ :=
  fun _ _ hle => inf_eq_left.mp ((h.inf _ _).symm.trans (congrArg φ (inf_eq_left.mpr hle)))

lemma bot (h : RoomMap φ) : φ ⊥ = ⊥ :=
  size_eq_zero.mp ((h.size_eq _).trans size_bot)

lemma isometry (h : RoomMap φ) : Isometry φ := by
  apply Isometry.of_dist_eq
  intro x y
  rw [LengthLattice.dist_eq,LengthLattice.dist_eq,← h.sup,← h.inf,h.size_eq,h.size_eq]

lemma injective (h : RoomMap φ) : Function.Injective φ := h.isometry.injective

lemma le_iff (h : RoomMap φ) {x y} : φ x ≤ φ y ↔ x ≤ y := by
  rw [← inf_eq_left, ← h.inf, h.injective.eq_iff, inf_eq_left]

def initial (h : RoomMap φ) (K : X) (x : Iic K) : Iic (φ K) := ⟨φ x,h.mono x.2⟩

lemma initial_map (h : RoomMap φ) (K : X) : RoomMap (h.initial K) where
  inf _ _ := Subtype.ext (h.inf _ _)
  sup _ _ := Subtype.ext (h.sup _ _)
  size_eq x := h.size_eq x

end

lemma initial_isMap (h : RoomMap φ) (K : X) : Score.IsMap (h.initial K) :=
  .of_continuous (h.initial_map K).mono (h.initial_map K).isometry.continuous
    (h.initial_map K).bot rfl

theorem law_iff (h : RoomMap φ) :
    Law r (φ K) (fun m a => φ (d m a)) ↔ Law r K d := by
  have mapped (f : M → Score (Iic K)) (e : Term M) (a : ℝ) :
      size ((e.eval f).level a) =
        size ((e.eval fun m => (f m).map _ (h.initial_isMap K)).level a) := by
    rw [← e.map_eval _ _ _ (h.initial_map K).inf (h.initial_map K).sup]
    exact ((h.initial_map K).size_eq _).symm
  constructor
  · intro hh
    let u (m : M) (a : ℝ) : Iic K := ⟨d m a, h.le_iff.mp (hh.le m a)⟩
    have valid (m : M) : Score.Valid (u m) := by
      apply valid_of_rank_match _ (hh.scores m)
      · intro a
        rw [size_Iic,size_Iic,hh.level,h.size_eq]
      · exact (h.size_eq _).symm
      · intro a b hab
        apply (h.le_iff (x := d m b) (y := d m a)).mp
        rw [← hh.level, ← hh.level]
        exact (hh.scores m).antitone hab
    let f m := Score.ofValid _ (valid m)
    refine ⟨f, fun _ _ => rfl, fun e a => ?_⟩
    have he : (fun m => (f m).map _ (h.initial_isMap K)) = hh.scores := by
      exact funext fun m => Score.ext fun a => Subtype.ext (hh.level m a).symm
    rw [mapped, he, hh.size_eval]
  · intro hh
    refine ⟨fun m => (hh.scores m).map _ (h.initial_isMap K), fun m a => ?_, fun e a => ?_⟩
    · exact congrArg φ (hh.level m a)
    · rw [← mapped, hh.size_eval]

end RoomMap
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
