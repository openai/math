module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery.Bridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery.Data.Eval
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Deriving the battery theorem

Combine finite trials, upgrade to independence, and realization.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery

open scoped Ac

theorem exact_of_rank {C D : Ac} [Abel C] [Abel D] [Measured C] [Measured D]
    (F : AF C D) (hl : ∀ X, len D (F X) = len C X)
    (hr : ∀ {X Y} (f : Mor X Y), (len D).rk (F.map f) = (len C).rk f) :
    F.Exact := by
  intro X Y Z f g h
  constructor
  · apply (len_faithful D).monic_of_rk
    rw [hr, hl, (len C).rk_monic h.monic]
  · apply (len_faithful D).exact_of_rk_add
    · rw [← F.map_seq, h.exact.seq_eq_zero, F.map_zero]
    · rw [hr, hr, hl, (len C).rk_add h.exact]
  · apply (len_faithful D).epic_of_rk
    rw [hr, hl, (len C).rk_epic h.epic]

abbrev Eps := {ε : ℝ // 0 < ε}

namespace Data

variable {C : Ac.{0}} [Tensor C] [Abel C] [Measured C]
variable {X Y Z : C} (d : Data Eps X Y Z)

def mass (L : d.D) := len C (d.base L)

def marks : Set (Mark d.D) :=
  {m | ∃ (U V : C) (a : Mor U V), m = ⟨_, _, d.incl.map a, (len C).rk a⟩}

def near : Prop :=
  ∀ e : Eps, (len C X - e.val) * len C (d.B e) < (len C).rk (d.f e ≫ₐ d.g e)

variable [TensorMeasured C]

theorem pos (hn : d.near) (e : Eps) : 0 < len C (d.B e) := by
  apply lt_of_le_of_ne ((len C).nonneg _)
  intro h
  have hp : _ < len C (d.B e ⊗ₒ X) := (hn e).trans_le ((len C).rk_le_src _)
  rw [len_tObj, ← h, mul_zero, zero_mul] at hp
  exact (lt_irrefl _ hp).elim

theorem finite_trial (read : Read) (hn : d.near) (e : Eps) :
    ∃ S ∈ trials d.mass d.marks,
      d.mass (d.incl X) - e.val < rk (S.map (d.F ≫ₐ d.G) ⊤) := by
  obtain ⟨T, _, hm, hr⟩ := read C
  have hp : 0 < T.mass (d.B e) := by rw [hm]; exact d.pos hn e
  refine ⟨d.wire T e hp, ⟨fun L => (d.mass_wire T e hp L).trans (hm _), ?_⟩, ?_⟩
  · rintro _ ⟨U, V, a, rfl⟩
    exact
      { ran := (d.rk_old_image T e hp a).trans (hr a)
        ran_central := fun p => d.even_old_image T e hp p a
        ker_central := fun p => d.even_old_ker T e hp p a }
  · rw [rk_image_wire, hr, hm]
    exact (lt_div_iff₀ (d.pos hn e)).mpr (hn e)

theorem extension (read : Read) (realize : Realize) (up : Upgrade)
    (hn : d.near) (hxz : len C X = len C Z) :
    ∃ (E : Ac.{0}) (_ : Tensor E) (_ : Abel E) (_ : Measured E) (_ : TensorMeasured E)
      (J : TFun d.D E),
      (d.inclT.seq J).toAF.Exact ∧
      (∀ U, len E ((d.inclT.seq J) U) = len C U) ∧
      (J.map d.F ≫ₐ J.map d.G).IsIso := by
  obtain ⟨S, ⟨mass,marks⟩, ind, full⟩ :=
    up d.D d.mass d.marks (d.F ≫ₐ d.G) hxz
      (fun ε hε => d.finite_trial read hn ⟨ε, hε⟩)
  obtain ⟨E, _, _, _, hE, J, len_eq, rank⟩ := realize _ S ind
  have hl (U) : len E ((d.inclT.seq J) U) = len C U :=
    (len_eq (d.incl U)).trans (mass _)
  refine ⟨E, _, _, _, hE, J, exact_of_rank _ hl ?_, hl, ?_⟩
  · intro U V a
    have mark : (⟨_,_, d.incl.map a, (len C).rk a⟩ : Mark d.D) ∈ d.marks :=
      ⟨_, _, a, rfl⟩
    exact (rank (d.incl.map a)).trans (marks _ mark).ran
  · rw [← J.map_seq, (len_faithful E).isIso_iff, rank, full, len_eq, len_eq, mass, mass]
    exact ⟨rfl, hxz⟩

end Data

public theorem conclude (read : Read) (realize : Realize) (up : Upgrade) : Law := by
  constructor
  · intro C _ _ _ _ X Y Z hxz h
    choose B f g ff fg gg hn using fun e : Eps => h e.1 e.2
    let d : Data Eps X Y Z := ⟨B, f, g, ff, fg, gg⟩
    obtain ⟨D, _, _, _, hD, J, h⟩ := d.extension read realize up hn hxz
    exact ⟨D, _, _, _, hD, d.inclT.seq J, J.map d.F, J.map d.G, h⟩
  · intro C _ _ _ _ X Y i Z hxz h
    choose B g gg hn using fun e : Eps => h e.1 e.2
    let d : Data Eps X Y Z := {
      B := B
      f := fun e => B e ◁ₐ i
      g := g
      ff := fun e => .passive_left (Active.spectate (B e)) i _
      fg := fun e => .passive_left (Active.spectate (B e)) i _
      gg := gg
    }
    obtain ⟨D, _, _, _, hD, J, h⟩ := d.extension read realize up hn hxz
    exact ⟨D, _, _, _, hD, d.inclT.seq J, J.map d.G, h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery
