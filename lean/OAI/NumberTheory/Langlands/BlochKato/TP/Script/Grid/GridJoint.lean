module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridBasic
public import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Jointly injective columns and division

Used to factor actor columns landing in designated line subobjects.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid

open scoped Ac

variable {C : Ac.{0}} [Abel C] {P : Type} [SemilatticeSup P] [Nonempty P]
  {g : Grid C P} {J : Type} {c : J → g.Actor}

/-- Joint injectivity. -/
def Joint (c : J → g.Actor) : Prop :=
  ∀ ⦃x y⦄, (∀ j, c j x = c j y) → x = y

theorem Joint.of_eq_zero (h : ∀ x, (∀ j, c j x = 0) → x = 0) : Joint c := by
  intro x y hxy
  exact sub_eq_zero.mp (h _ fun j => by rw [map_sub, sub_eq_zero, hxy])

theorem Joint.of_one (j) (h : Function.Injective (c j)) : Joint c :=
  fun _ _ hxy => h (hxy j)

theorem Joint.cancel (hc : Joint c) {a b} (h : ∀ j, c j * a = c j * b) : a = b :=
  Actor.ext fun x => hc fun j =>
    by rw [← Actor.mul_apply, ← Actor.mul_apply, h]

variable [Finite J] {p q : P}

def bundle (h : ∀ j, (c j).Sends p q) :
    Mor (g.obj p) (bipro (fun _ : J => g.obj q)) :=
  bipro.lift (fun j => (h j).mor)

@[simp] theorem incl_bundle (h : ∀ j, (c j).Sends p q) (x j) :
    g.incl q ((bipro.proj (fun _ : J => g.obj q) j) (bundle h x)) =
      c j (g.incl p x) := by
  simp [bundle]

theorem Joint.monic (hc : Joint c) (h : ∀ j, (c j).Sends p q) :
    (bundle h).Monic := by
  intro x y e
  exact g.incl_injective _ (hc fun j => by rw [← incl_bundle h, ← incl_bundle h, e])

private theorem Joint.local_lift (hc : Joint c) {r}
    (h : ∀ j, (c j).Sends q r) (a : J → g.Actor)
    (hr : ∀ x ∈ g.wire p, ∃ y ∈ g.wire q, ∀ j, c j y = a j x) :
    ∃ f : Mor (g.obj p) (g.obj q), ∀ x j, c j (g.incl q (f x)) = a j (g.incl p x) := by
  have k j : (a j).Sends p r := by
    intro x hx
    obtain ⟨y, hy, e⟩ := hr x hx
    rw [← e]
    exact h j hy
  have le : (bundle k).range ≤ (bundle h).range := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hr _ (g.incl_mem p x)
    exact ⟨y, bipro.el_ext fun j => g.incl_injective _ (by rw [incl_bundle, incl_bundle, hy])⟩
  obtain ⟨f, hf⟩ := (hc.monic h).exists_lift _ le
  exact ⟨f, fun x j => by rw [← incl_bundle h, ← Mor.seq_apply (f := f), hf, incl_bundle]⟩

/-- If a column of actors lies, pointwise, in the image of a jointly injective column,
factor through that column as actors with the predicted shift. -/
theorem Joint.factor [Add P] (hc : Joint c) {s}
    (h : ∀ j, (c j).Shifts s) (a : J → g.Actor) (t)
    (hr : ∀ p, ∀ x ∈ g.wire p, ∃ y ∈ g.wire (p + t), ∀ j, c j y = a j x) :
    ∃ b, (∀ j, c j * b = a j) ∧ b.Shifts t := by
  choose f hf using fun p => hc.local_lift (fun j => h j _) a (hr p)
  have hn : g.Natural (· + t) f := by
    intro p q hpq
    exact Mor.ext fun x => g.incl_injective _ (hc fun j => by
      simp only [Mor.seq_apply, incl_inc, hf])
  refine ⟨g.actor (· + t) f hn, fun j => ?_, g.actor_sends (· + t) f hn⟩
  exact Actor.ext_incl fun p x => by rw [Actor.mul_apply, actor_incl, hf]

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
