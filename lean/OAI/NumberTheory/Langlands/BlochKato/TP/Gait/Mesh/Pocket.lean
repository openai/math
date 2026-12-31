module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh.Coin
import OAI.NumberTheory.Langlands.BlochKato.TP.TanShift.Associate

/-!
# Keeping a copy on hand

Passing witnesses through the copied transfer.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh

open Filter

section

variable {E : Point} (T : TanShift E)
  {X : Type} [AddCommGroup X] [Module E.R X]
  {Y : Type} [AddCommGroup Y] [Module E.R Y]

def Pocket (f : T.Ω → X) : Prop :=
  ∃ x : T.copy X, T.rep x =ᶠ[T.env] f

variable {T} {f : T.Ω → X}

namespace Pocket

lemma map (h : Pocket T f) (g : X →ₗ[E.R] Y) :
    Pocket T (fun ω => g (f ω)) := by
  obtain ⟨x,e⟩ := h
  refine ⟨T.extend g x,?_⟩
  filter_upwards [T.rep_extend g x,e] with ω p a
  rw [p,a]

lemma pair (h : Pocket T f) {g : T.Ω → Y} (k : Pocket T g) :
    Pocket T (fun ω => (f ω,g ω)) := by
  obtain ⟨x,a⟩ := h
  obtain ⟨y,b⟩ := k
  refine ⟨T.pair x y,?_⟩
  filter_upwards [T.rep_pair x y,a,b] with ω p a b
  rw [p,a,b]

lemma fst {f : T.Ω → X × Y} (h : Pocket T f) : Pocket T (fun ω => (f ω).1) :=
  h.map (.fst ..)
lemma snd {f : T.Ω → X × Y} (h : Pocket T f) : Pocket T (fun ω => (f ω).2) :=
  h.map (.snd ..)

lemma get {J : Type} {f : T.Ω → J → X} (h : Pocket T f) (j : J) :
    Pocket T (fun ω => f ω j) :=
  h.map (.proj j)

lemma pi {J : Type} [Finite J] {f : J → T.Ω → X} (h : ∀ j, Pocket T (f j)) :
    Pocket T (fun ω j => f j ω) := by
  choose x e using h
  use (T.copyPi J _).symm x
  filter_upwards [T.rep_copyPi_symm x, eventually_all.mpr e] with ω p q
  exact funext fun j => (p j).trans (q j)

lemma solve (h : Pocket T f) (S : Set (X × Y)) (s : E.Stable S)
    (p : ∀ᶠ ω in T.env, ∃ y, (f ω,y) ∈ S) :
    ∃ g, Pocket T g ∧ ∀ᶠ ω in T.env, (f ω,g ω) ∈ S := by
  obtain ⟨x,a⟩ := h
  obtain ⟨y,b⟩ := T.solve _ (.of_forall fun _ => s) x
    (by filter_upwards [a,p] with ω e h; rwa [e])
  exact ⟨_, ⟨_,EventuallyEq.refl _ _⟩, (a.and b).mono fun ω ⟨e,h⟩ => e ▸ h⟩

end Pocket

end

open Studio Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {D : Cadre K} {dye : D.Pigment} (B : Braid D dye) {T : TanShift D.E}
  {m : ℕ} [NeZero m]

variable {B} in
lemma Tab.pocket {d z f} (h : Tab B T m (d := d) z f) : Pocket T f := by
  obtain ⟨x,rfl,e⟩ := h
  let π := (D.X _ d).subtype.comp ((D.tower d).proj m)
  refine ⟨T.extend π x,?_⟩
  filter_upwards [T.rep_extend π x,e] with ω p e
  exact p.trans e

lemma Pocket.tab {d} {f : T.Ω → D.M (.pair m)}
    (h : Pocket T f) (a : ∀ᶠ ω in T.env, f ω ∈ D.X _ d) :
    ∃ z, Tab B T m (d := d) z f := by
  obtain ⟨x,e⟩ := h
  let π := (D.X _ d).subtype.comp ((D.tower d).proj m)
  let S := {p : D.M (.pair m) × (D.tower d).Full | π p.2 = p.1}
  have s : D.E.Stable S := fun g p h => (D.E.equivar_linearMap π g p.2).trans
    (congrArg (g • ·) h)
  obtain ⟨y,b⟩ := T.solve _ (.of_forall fun _ => s) x (by
    filter_upwards [a,e] with ω h e
    obtain ⟨y,b⟩ := (B.bass_ok d).onto m ⟨_,h⟩
    exact ⟨y,(congrArg Subtype.val b).trans e.symm⟩)
  exact ⟨_,y,rfl,(b.and e).mono fun ω ⟨b,e⟩ => Eq.trans b e⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh
