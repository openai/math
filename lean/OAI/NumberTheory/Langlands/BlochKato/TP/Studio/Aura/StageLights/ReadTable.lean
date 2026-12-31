module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.Spectrum
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Ember
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Raw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Chart

/-!
# Reading the table
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Aura.StageLights

variable {A : Aura K} {R : Rates K} (h : A.StageLights R)
include h

variable {I : ℕ → Type} {d : HD I K} {f : ∀ n, I n → Paint K}

def eqv {R V W : Type} [Ring R] [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module R W] (f : V →ₗ[R] W) (hf : Function.Injective f)
    {A : Submodule R V} {B : Submodule R W} (e : A.map f = B) :
    A ≃ₗ[R] B :=
  LinearEquiv.ofBijective
    (f.restrict fun _ hx => e.le ⟨_,hx,rfl⟩)
    ⟨fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)), by
      intro y
      obtain ⟨x,hx,g⟩ := e.ge y.property
      exact ⟨⟨x,hx⟩,Subtype.ext g⟩⟩

def toPool (d : HD I K) :
    (A.ink.F I).W d ≃ₗ[A.Z.R] (A.ink.pool I).W d :=
  eqv _ (A.ink.migrate_injective I) (h.ink_ok.map_W d)

def readTable (_q : QBatch I) (g : Draw d f) :
    (A.ink.F I).W d ≃ₗ[A.Z.R] A.T.Obj (A.plates f) :=
  (h.toPool d).trans (A.T.WChart _ g)

variable (q : QBatch I) (g : Draw d f) (x : (A.ink.F I).W d)

abbrev page (ω : A.T.Ω) : A.plates f (A.T.idx ω) :=
  A.T.rep (h.readTable q g x) ω

lemma readTable_ambient : ∀ᶠ ω in A.T.env, ∀ i,
    (A.T.rep (h.readTable q g x) ω i).val =
      A.T.rep ((A.ink.migrate I).f x.val) ω i :=
  A.T.rep_WChart _ g (h.toPool d x)

lemma readTable_eta {z : A.ink.ambient I} (hx : x.val = Lens.eta _ _ z) :
    ∀ᶠ ω in A.T.env, ∀ i, (A.T.rep (h.readTable q g x) ω i).val =
      A.eta _ (A.T.rep z ω i) := by
  have t := h.readTable_ambient q g x
  rw [hx, A.ink.migrate_eta] at t
  filter_upwards [t, A.T.rep_flock (fun n _ => Lens.eta _ (A.ink.M n)) z] with ω e r i
  exact (e i).trans (r i)

end Aura.StageLights

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
