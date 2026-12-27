module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesControl

/-! A gauge criterion for controlled pole families: an integer stage
(staying bounded) and logarithmic height (of linear growth). -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

namespace Pole

def radius (p : Pole) : ℝ := sInf {B | p.BoundedBy B}

lemma boundedBy_radius (p : Pole) : p.BoundedBy p.radius where
  depth x := le_csInf p.exists_boundedBy (fun _ h => h.depth x)
  size hx := le_csInf p.exists_boundedBy (fun _ h => h.size hx)

lemma radius_le_iff {p : Pole} {B} : p.radius ≤ B ↔ p.BoundedBy B :=
  ⟨p.boundedBy_radius.mono,
    fun h => csInf_le ⟨0,fun _ h' => h'.nonneg⟩ h⟩

lemma radius_nonneg (p : Pole) : 0 ≤ p.radius := p.boundedBy_radius.nonneg

def height (p : Pole) : ℝ := ell p.radius

lemma height_nonneg (p : Pole) : 0 ≤ p.height := ell_nonneg _

lemma height_le {p : Pole} {B} (h : p.BoundedBy B) : p.height ≤ ell B :=
  ell_le_iff.mpr <| by
    rw [abs_of_nonneg p.radius_nonneg]
    exact (radius_le_iff.mpr h).trans (le_abs_self B)

lemma height_le_of_le {p q : Pole} (h : |p| ≤ |q|) : p.height ≤ q.height :=
  height_le (q.boundedBy_radius.of_le h)

lemma height_add_le (p q : Pole) : (p+q).height ≤ p.height + q.height :=
  (height_le (p.boundedBy_radius.add q.boundedBy_radius)).trans (ell_add ..)

@[simp] lemma height_neg (p : Pole) : (-p).height = p.height :=
  le_antisymm (height_le_of_le (by simp)) (height_le_of_le (by simp))

@[simp] lemma height_zero : (0 : Pole).height = 0 :=
  le_antisymm ((height_le BoundedBy.zero).trans (by simp)) (height_nonneg _)

@[simp] lemma exp_height (p : Pole) : Real.exp p.height = 1 + p.radius := by
  simp [height, abs_of_nonneg p.radius_nonneg]

end Pole

namespace Level

open Filter

def stageSeq : ℕ → Level :=
  (exists_seq_monotone_tendsto_atTop_atTop Level).choose

lemma stageSeq_mono : Monotone stageSeq :=
  (exists_seq_monotone_tendsto_atTop_atTop Level).choose_spec.1

lemma tendsto_stageSeq : Tendsto stageSeq atTop atTop :=
  (exists_seq_monotone_tendsto_atTop_atTop Level).choose_spec.2

lemma exists_le_stageSeq (F : Level) : ∃ n, F ≤ stageSeq n :=
  (tendsto_stageSeq.eventually (eventually_ge_atTop F)).exists

end Level

variable {I : Type} {u : I → ℝ} {p : I → Pole}

namespace Pole

def stage (p : Pole) : ℕ :=
  sInf {n | p.AtLevel (Level.stageSeq n)}

lemma atLevel_stage (p : Pole) : p.AtLevel (Level.stageSeq p.stage) := by
  obtain ⟨F,hF⟩ := p.exists_atLevel
  obtain ⟨n,h⟩ := F.exists_le_stageSeq
  exact Nat.sInf_mem (s := {n | p.AtLevel (Level.stageSeq n)}) ⟨n,hF.mono h⟩

lemma stage_le_iff {p : Pole} {n} : p.stage ≤ n ↔ p.AtLevel (Level.stageSeq n) :=
  ⟨fun h => p.atLevel_stage.mono (Level.stageSeq_mono h), fun h => Nat.sInf_le h⟩

lemma finite_range_stage_iff {I : Type*} {p : I → Pole} :
    (Set.range (fun i => (p i).stage)).Finite ↔ ∃ F, ∀ i, (p i).AtLevel F := by
  rw [Set.finite_iff_bddAbove]
  constructor
  · rintro ⟨n,h⟩; exact ⟨_,fun i => stage_le_iff.mp (h (Set.mem_range_self i))⟩
  · rintro ⟨F,h⟩
    obtain ⟨n,hn⟩ := F.exists_le_stageSeq
    exact ⟨n,Set.forall_mem_range.mpr fun i => stage_le_iff.mpr ((h i).mono hn)⟩

end Pole

lemma Controlled.pole_stage (hp : Controlled u p) :
    (Set.range (fun i => (p i).stage)).Finite :=
  Pole.finite_range_stage_iff.mpr hp.pole_level

lemma Controlled.pole_radius (hp : Controlled u p) :
    ExpLin u (fun i => (p i).radius) := by
  obtain ⟨_,hB,hb⟩ := hp.pole_bound
  exact hB.of_le' fun i => by rw [abs_of_nonneg (p i).radius_nonneg]; exact Pole.radius_le_iff.mpr (hb i)

lemma Controlled.pole_height (hp : Controlled u p) :
    Lin u (fun i => (p i).height) :=
  hp.pole_radius

lemma Pole.controlled_iff_height :
    Controlled u p ↔
      Lin u (fun i => (p i).height) ∧ (Set.range (fun i => (p i).stage)).Finite :=
  ⟨fun hp => ⟨hp.pole_height, hp.pole_stage⟩,
   fun hp => ⟨finite_range_stage_iff.mp hp.2, (fun i => (p i).radius), hp.1,
     fun i => (p i).boundedBy_radius⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
