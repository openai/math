module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Duet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.OrCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Length
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Exact


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2
open SharedCat H

variable {A : Arith} {V : A.C}

namespace H

variable {S : Subobject V} {a : ℝ}

/-- Toll of a cut on lattice S. -/
def latticeDeg (S : Subobject V) (X : Cut V) : ℝ := subdeg (S ⊓ sat X)

theorem latticeDeg_bot [Bundle V] (S : Subobject V) : latticeDeg S ⊥ = 0 := by
  simp [latticeDeg]

theorem latticeDeg_top (S : Subobject V) : latticeDeg S ⊤ = subdeg S := by
  simp [latticeDeg]

variable {X : Cut V} {s : ℝ}

private theorem subchi_lattice (hs : liftCut S = ⊤) (hx : Rational X) (t : ℝ) :
    subchi (S ⊓ sat X) t = latticeDeg S X + t * size X := by
  unfold subchi chi
  rw [← size_liftCut, liftCut_inf, hs, hx.liftCut_sat, top_inf_eq]
  rfl

private theorem win_tone (hs : liftCut S = ⊤) (hx : X = (tone S).level s) :
    subchi (S ⊓ sat X) (-s) = H0 (S : A.C) (-s) := by
  have hr : Rational X := hx.symm ▸ rational_level_tone hs s
  have hp : (sat X).pull S.arrow = geSub _ s := by
    rw [← hr.sat_pull, hx, level_tone hs, level_pitch, pullCut_pushCut_of_mono]
    rfl
  have e := subchi_push S.arrow ((sat X).pull S.arrow) (-s)
  rw [Subobject.push_pull, imageSubobject_mono, Subobject.mk_arrow, hp, subchi_geSub,
      show kernelSubobject S.arrow = ⊥ by rw [Subobject.kernel_eq_bot_iff]; infer_instance, inf_bot_eq] at e
  simpa using e.symm

theorem latticeDeg_tone (hs : liftCut S = ⊤) (hx : X = (tone S).level s)
    {Y} (hy : Rational Y) :
    latticeDeg S Y - latticeDeg S X ≤ s * (size Y - size X) := by
  have hr : Rational X := hx.symm ▸ rational_level_tone hs s
  have e := subchi_le_H0_sub (show S ⊓ sat Y ≤ S from inf_le_left) (-s)
  rw [← win_tone hs hx, subchi_lattice hs hr, subchi_lattice hs hy] at e
  linarith

theorem H0_lattice_tone (hs : liftCut S = ⊤) (hx : X = (tone S).level s)
    (ha : -s ≤ a) :
    H0 ((S ⊓ sat X : Subobject V) : A.C) a = a * size X + latticeDeg S X := by
  have hr : Rational X := hx.symm ▸ rational_level_tone hs s
  rw [add_comm, ← subchi_lattice hs hr]
  let M := S ⊓ sat X
  have h : H0 (M : A.C) (-s) ≤ chi (M : A.C) (-s) :=
    (H0_sub_mono inf_le_left _).trans_eq (win_tone hs hx).symm
  refine le_antisymm ?_ (chi_le_H0 ..)
  change H0 (M : A.C) a ≤ chi _ _
  unfold chi at *
  linarith [H0_sub_H0_le (M : A.C) ha]

end H

namespace Tape
variable [Shifts A] {T : Tape A} {K : Level} {a : ℝ}
  {S : Subobject V} {B : Cut (T.obj a ⊗ V)}

/-- Linear equation coupling between a modified lattice and a cut of sections. -/
def Lace (T : Tape A) (K : Level) (a : ℝ) (S : Subobject V) (B : Cut (T.obj a ⊗ V)) : Prop :=
  ∃ P : Finset (Knot K V), S = patch P 1 ∧ B = T.braid P a

theorem Lace.inf {S' B'} (h : T.Lace K a S B) (h' : T.Lace K a S' B') :
    T.Lace K a (S ⊓ S') (B ⊓ B') := by
  classical
  obtain ⟨P,rfl,rfl⟩ := h
  obtain ⟨P',rfl,rfl⟩ := h'
  exact ⟨P ∪ P', by rw [patch_union, braid_union]; constructor <;> rfl⟩

theorem Lace.finset_inf {ι : Type*} {s : Finset ι} {S : ι → Subobject V} {B}
    (h : ∀ i ∈ s, T.Lace K a (S i) (B i)) :
    T.Lace K a (s.inf S) (s.inf B) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert i s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert]
    exact (h _ (Finset.mem_insert_self ..)).inf (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

variable [Neutral V]

/-- Pin constraint modulo a clear cut, via projection to a neutral quotient. -/
theorem lace_pin (v : Place K) {d : ℝ} (hd : 0 < d) {s : Cut V} (hs : Clear s) :
    T.Lace K a (sat s ⊔ (A.shiftAt K v d).down V)
      (orCut (T.cut a (d • (Cell.place K v).pole)) s) := by
  have := hs.quot
  refine ⟨{⟨_, hs.quot, (sat s).proj, v, d, hd⟩}, ?_, ?_⟩
  · simp only [patch, Knot.place, Finset.inf_singleton, wind_one]
    rw [Depth.redMap_pull _ _ (saturated_image _), ← Subobject.pull_bot, Subobject.pull_proj_bot]
  · simp only [braid, Knot.pin, Finset.inf_singleton]
    rw [cylL, ← id_tensorHom, pullCut_tensor, pullCut_tensor_bot, pullCut_id, pullCut_id, pullCut_top,
      bot_tensorCut, bot_sup_eq, ← liftCut_bot, ← liftCut_pull, Subobject.pull_proj_bot,
      hs.rational.liftCut_sat, orCut, sup_comm]

theorem Lace.clear [T.Base] (h : T.Lace K a S B) : Clear B := by
  obtain ⟨P,rfl,rfl⟩ := h
  exact T.clear_braid _ _

variable [H.Good A] [T.Good] [T.Detection]

theorem Lace.core_tone (h : T.Lace K a S B) (t : ℝ) :
    T.Core K ((tone S).level t) := by
  obtain ⟨P,rfl,rfl⟩ := h
  exact T.core_tone_patch P t

theorem Lace.rank_tone (h : T.Lace K a S B) {s : ℝ} {X : Cut V}
    (hx : X = (tone S).level s) {m : Profile} (hm : m.Regular K)
    (ha : -s ≤ a - m.mu) :
    size (B ⊓ T.Γ a X ⊓ cylL (T.kernel a m) V) =
      (a - m.mu) * size X + latticeDeg S X := by
  have g : T.Core K X := hx.symm ▸ h.core_tone s
  obtain ⟨P,rfl,rfl⟩ := h
  have r : Rational X := hx.symm ▸ rational_level_tone (liftCut_patch P 1) _
  rw [inf_comm (T.braid P a), g.size_braid_wall r _ _ hm, inf_comm (sat X)]
  exact H0_lattice_tone (liftCut_patch ..) hx ha

end Tape
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
