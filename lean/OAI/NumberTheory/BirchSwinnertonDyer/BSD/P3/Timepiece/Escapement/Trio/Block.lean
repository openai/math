module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Block
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.CombSlot

/-!
# Commutation in leaf blocks
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
namespace Trio

open BSDSpec.Timepiece.Comb

variable {A : Type*} [Ring A]
variable {R I J K : Type}

/-- On fixing indices of spectator axes, matrices reduce to the axes
shared by their supports. Here is the indexing diagram. -/
structure Bridge (x : R ↪ I) (y : R ↪ J) (e : I ↪ K) (f : J ↪ K) : Prop where
  square (r) : e (x r) = f (y r)
  root (i j) : e i = f j → ∃ r, x r = i ∧ y r = j
  cover (k) : k ∈ Set.range e ∨ k ∈ Set.range f

variable {x : R ↪ I} {y : R ↪ J} {e : I ↪ K} {f : J ↪ K}
variable (h : Bridge x y e f)
section
include h

private theorem over (i : I) : e i ∈ Set.range f ↔ i ∈ Set.range x :=
  ⟨by
      rintro ⟨j, eq⟩
      obtain ⟨r, rfl, -⟩ := h.root _ _ eq.symm
      exact ⟨r, rfl⟩,
    by
      rintro ⟨r, rfl⟩
      exact ⟨_, (h.square r).symm⟩⟩

private theorem relabel (a : Cell K) (b : Cell J) :
    plug f a b ∘ e = plug x (a ∘ e) (b ∘ y) := by
  funext i
  by_cases hi : i ∈ Set.range x
  · obtain ⟨r, rfl⟩ := hi
    simp [h.square]
  · rw [Function.comp_apply, off_plug _ _ _ _ (mt (over h i).mp hi), off_plug _ _ _ _ hi]
    rfl

theorem Bridge.symm : Bridge y x f e := by
  refine ⟨fun r => (h.square r).symm, fun j i eq => ?_, fun k => (h.cover k).symm⟩
  exact (h.root i j eq.symm).imp (fun _ => And.symm)

private theorem cut (a c : Cell K) (b d : Cell J) :
    Off e (plug f a b) (plug f c d) ↔ Off y b d := by
  constructor
  · intro k j hj
    simpa using k _ (mt (over h.symm j).mp hj)
  · intro k i hi
    obtain ⟨j, rfl⟩ := (h.cover i).resolve_left hi
    simpa using k _ (mt (over h.symm j).mpr hi)

theorem Bridge.change (S : LM I A) (a c : Cell K) :
    (onAxes e S).block f a c = onAxes y (S.block x (a ∘ e) (c ∘ e)) := by
  classical
  ext b d
  simp only [LM.entry_block, LM.entry_onAxes, cut h, relabel h]

omit h in
private theorem splitTest (f : J ↪ K) (P : LM K A) (T : LM J A) :
    Commute P (onAxes f T) ↔ ∀ a c, Commute (P.block f a c) T := by
  constructor
  · intro k a c
    have g := congrArg (fun M => LM.block M f a c) k.eq
    change P.block f a c * T = T * P.block f a c
    simpa only [LM.block_mul_onAxes, LM.block_onAxes_mul] using g
  · intro g
    exact LM.block_ext f (fun a c => by rw [LM.block_mul_onAxes, LM.block_onAxes_mul, (g a c).eq])

/-- Fixing indices outside the axes intersection, test commutation over that intersection. -/
theorem Bridge.comm (S : LM I A) (T : LM J A) :
    Commute (onAxes e S) (onAxes f T) ↔
      ∀ a c b d, Commute (S.block x a c) (T.block y b d) := by
  rw [splitTest]
  simp only [h.change]
  refine ⟨fun g a c b d => ?_, fun g a c =>
    ((splitTest ..).mpr (fun b d => (g _ _ b d).symm)).symm⟩
  have k := g (plug e 0 a) (plug e 0 c)
  rw [plug_comp, plug_comp] at k
  exact ((splitTest ..).mp k.symm b d).symm

end

def twig (i : Bool) : Unit ↪ Bool := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩

private theorem root : Bridge (twig true) (twig false) xy yz := by
  constructor
  · intro; rfl
  · decide
  · simp only [Set.mem_range]
    decide

theorem leaf_blocks (S T : LM Bool A) :
    Commute (onAxes xy S) (onAxes yz T) ↔
      ∀ a c b d, Commute (S.block (twig true) a c) (T.block (twig false) b d) :=
  root.comm ..

end Trio

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
