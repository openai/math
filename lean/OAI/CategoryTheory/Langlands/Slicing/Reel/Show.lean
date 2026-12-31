module

public import OAI.CategoryTheory.Langlands.Slicing.Panel
public import OAI.CategoryTheory.Langlands.Slicing.Projector
public import OAI.CategoryTheory.Langlands.Slicing.Tape

/-!
# From finite tapes to a projector
-/

@[expose] public noncomputable section
namespace OAI.CategoryTheory.Langlands.Slicing

open NumberTheory.Langlands

open _root_.MeasureTheory Set Filter Topology
open Skew Depths
open scoped Ac NNReal

set_option autoImplicit false

variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
variable {M : ∀ i, J i → Model} {B : Batch M} {U : UFrame I}

structure Reel (U : UFrame I) (X : Tube M) where
  pos : 0 < X.rank
  grid : I → Grid
  fine : Tendsto (fun i => (grid i).width) U.f (𝓝 0)
  tape : ∀ i j, Tape (X.raw i j) X.rank (grid i)

namespace Reel

variable {X : Tube M}

omit [∀ i, Fintype (J i)] in
lemma can (U : UFrame I) [U.CI] (pos : 0 < X.rank)
    (h : ∀ i j g, Nonempty (Tape (X.raw i j) X.rank g)) :
    Nonempty (Reel U X) := by
  obtain ⟨f,hf⟩ := UFrame.CI.exists_tendsto U
  refine ⟨⟨pos, fun i => ⟨f i + 1, Nat.succ_pos _⟩, ?_, fun i j => (h ..).some⟩⟩
  change Tendsto (fun i => 1 / ((f i + 1 : ℕ) : ℝ)) U.f (𝓝 0)
  simpa only [Nat.cast_add, Nat.cast_one, Function.comp_def] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hf

variable (r : Reel U X)

/-- Amplifier. -/
def aux : Tube M where
  raw i j := (r.tape i j).aux
  rank := 1
  size_eq i j := (r.tape i j).size_aux

abbrev Cards := ∀ a : Sigma J, Set (r.grid a.1).Cell

def buttons (s : r.Cards) : X.Buttons r.aux :=
  fun i j => (r.tape i j).map (s ⟨i,j⟩)

def address (z : Batch.Sample M) : Sigma J := ⟨z.1, z.2.1⟩

variable [Serre.Available.{0}] (L : B.Limit U)

def deck : Deck (Sigma J) L.N.w.Ω where
  grid a := r.grid a.1
  hear e := (L.read e).f.map address
  fine e := tendsto_map'_iff.mpr (r.fine.comp (L.read e).fst)

lemma test (e : L.N.w.Ω) (s : r.Cards) (cap : ℝ)
    (h : Tendsto ((r.deck L).fraction s) ((r.deck L).hear e) (𝓝 cap))
    (d : ℝ≥0) (V : Sb (win d (X.limit L))) (t : ℝ) (ht : 0 ≤ t) :
    see e (screen (X.press r.aux L (r.buttons s)) V) t =
      min (see e V t) (cap * X.rank) := by
  have hf : Tendsto (fun z : Batch.Sample M =>
      (r.grid z.1).fraction (s (address z))) (L.read e).f (𝓝 cap) :=
    tendsto_map'_iff.mp h
  have hs : Tendsto Prod.snd ((𝓝[>] t).curry (L.read e).f) (L.read e).f :=
    tendsto_snd.mono_left curry_le_prod
  obtain ⟨v,rfl⟩ := L.P.subPi_surjective (X.W L d) V
  rw [← X.press_screen r.aux L (r.buttons s) d v]
  have : ((𝓝[>] t).curry (L.read e).f).NeBot := by
    constructor
    intro b
    have n : ∀ᶠ _ in (𝓝[>] t).curry (L.read e).f, False := b.symm ▸ eventually_bot
    obtain ⟨_,n⟩ := (eventually_curry_iff.mp n).exists
    exact n.exists.choose_spec
  exact to_limit r.pos
    (g := fun z : ℝ × Batch.Sample M => r.grid z.2.1)
    (s := fun z => s (address z.2))
    (r.fine.comp ((L.read e).fst.comp hs))
    (hf.comp hs)
    (L.tendsto_profile_sub e (X.W L d) v ht)
    (L.tendsto_profile_sub e (X.board r.aux L d)
      (fun i j => screen (d := d) (r.buttons s i j) (v i j)) ht)
    (fun z => (r.tape z.2.1 z.2.2.1).test z.2.2.2 _ d _ z.1)

def showTape : Projector (X.limit L) X.rank (r.deck L) where
  pos := r.pos
  size_X := X.size_limit L
  aux := r.aux.limit L
  size_aux := r.aux.size_limit L
  map s := X.press r.aux L (r.buttons s)
  top := by
    rw [← X.press_aid]
    exact congrArg _ (funext fun i => funext fun j => (r.tape i j).top)
  compl s := by
    rw [← X.press_aid, ← X.press_sub]
    exact congrArg _ (funext fun i => funext fun j => (r.tape i j).compl (s ⟨i,j⟩))
  inf s t := by
    rw [← X.press_seq]
    exact congrArg _ (funext fun i => funext fun j => (r.tape i j).inf (s ⟨i,j⟩) (t ⟨i,j⟩))
  test := r.test L

end Reel

end OAI.CategoryTheory.Langlands.Slicing
