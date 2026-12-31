module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Absolute
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lander
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Path

/-!
# Connecting recuts and parking
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {s : Stage g.d.N}
  {I : Type} {u : UFrame I} {d : Donor K} {a : Vista g K}

namespace Vista.Safe

variable {f : Fold g.d.Leg}

private lemma chart (h : a.Safe d f) :
    ∃ t : g.d.Chart g.clock a.B d.p, t.fold = f :=
  Lists.Chart.exists_fold g.clock d.p.property.one_lt a.half_le h.alcove h.bound

lemma fits (h : a.Safe d f) : ∃ t, (a.cut d f).Fits t := by
  obtain ⟨x, rfl⟩ := chart h
  exact ⟨_, cut_fits.mpr ⟨⟨x.range, x.rat⟩, x.chamber⟩⟩

/-- To show a folded reading is constant, walk between folds.
There is no bound on the length of the walk. -/
lemma recut {α : Sort*} (v : Fold g.d.Leg → α)
    (wall : ∀ {l r}, a.Safe d l → a.Safe d r → l.Wall r → v l = v r)
    (rotate : ∀ {l r}, a.Safe d l → a.Safe d r → l.Rotate r → v l = v r)
    {l r} (hl : a.Safe d l) (hr : a.Safe d r) :
    v l = v r := by
  obtain ⟨x, rfl⟩ := hl.chart
  obtain ⟨y, rfl⟩ := hr.chart
  clear hl hr
  have h := Lists.Chart.connected d.p.property.one_lt a.half_le x y
  induction h with
  | rel x y h =>
    have hl : a.Safe d x.fold := ⟨x.alcove, x.bound⟩
    have hr : a.Safe d y.fold := ⟨y.alcove, y.bound⟩
    rcases h with e|hw|⟨_, hr'⟩
    · rw [e]
    · exact wall hl hr hw
    · exact rotate hl hr hr'
  | refl => rfl
  | symm _ _ _ e => exact e.symm
  | trans _ _ _ _ _ e e' => exact e.trans e'

end Vista.Safe

namespace Lander

variable {x y : Lander g K s I} {i : I} {w : I → Vista g K}

lemma Room.safe (h : x.Room i a) (kn : 0 ≤ x.turns i) (km : Monotone (x.turns i)) :
    a.Safe x.d (x.fold i) where
  alcove := Lists.alcove_highFold kn km
  bound j := lt_of_lt_of_le (lt_add_of_pos_left _ (by norm_num)) (h.room j)

lemma OK.safe (h : x.OK u) (hr : ∀ᶠ i in u.f, x.Room i (w i)) :
    ∀ᶠ i in u.f, (w i).Safe x.d (x.fold i) := by
  filter_upwards [hr, h.escapes.eventually_nonneg, h.visit.mono] with i hi kn km
  exact hi.safe (fun _ => kn _) km

lemma Parks.safe (h : x.Parks y u w) : ∀ᶠ i in u.f, (w i).Safe x.d (x.fold i) :=
  h.primary.safe h.left

end Lander
end OAI.NumberTheory.Langlands.ArithmeticShtukas
