module

public import OAI.NumberTheory.BSD.C11.C.Gauge.Defs

/-!
# Integral frames for the initial gauge data

`G.Badged p` uses a *predicate* on endomorphisms (for instance,
membership in an integral subring). Integral frames are required to
include integral splittings for inj/surj bundle arrows.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.C11

open AG AuxGeom ShaFiniteness Stage Obj

variable {C : Stage} {W : C.Obj} {ι : Type} [Fintype ι]

namespace Gauge

variable (G : Gauge W ι)

abbrev Trivializations :=
  ∀ U, G.F.obj U ≅ₒ C.copies U.vb.ι W

def InFrames (p : W.End → Prop) (tr : G.Trivializations)
    (U V : (powChart ι).Obj) (f : G.F.obj U ⟶ₒ G.F.obj V) : Prop :=
  ∀ i j, p (((tr V).hom ∘ₒ f ∘ₒ (tr U).symm.hom).entry i j)

/-- Integral frames. -/
structure Badge (p : W.End → Prop) where
  tr : G.Trivializations
  map (U V : (powChart ι).Obj) (f : U.vb ⟶ᵥ V.vb) :
    G.InFrames p tr U V (G.F.map U V f)
  inj (U V : (powChart ι).Obj) (f : U.vb ⟶ᵥ V.vb) : f.Inj →
    ∃ g, G.InFrames p tr V U g ∧ g ∘ₒ G.F.map U V f = (G.F.obj U).id
  surj (U V : (powChart ι).Obj) (f : U.vb ⟶ᵥ V.vb) : f.Surj →
    ∃ g, G.InFrames p tr V U g ∧ G.F.map U V f ∘ₒ g = (G.F.obj V).id
  gauge_hom (t : ι → Tors) (j : Unit) :
    p ((G.gauge t).hom ∘ₒ (tr (.ofVB (taut t).vb)).symm.hom ∘ₒ
      single (fun _ : Unit => W) j)
  gauge_inv (t : ι → Tors) (i : Unit) :
    p (eval (fun _ : Unit => W) i ∘ₒ (tr (.ofVB (taut t).vb)).hom ∘ₒ
      (G.gauge t).symm.hom)

def Badged (p : W.End → Prop) : Prop := Nonempty (G.Badge p)

lemma Badged.mono {G : Gauge W ι} {p q : W.End → Prop}
    (hp : G.Badged p) (h : ∀ f, p f → q f) : G.Badged q := by
  obtain ⟨b⟩ := hp
  refine ⟨⟨b.tr, fun U V f i j => h _ (b.map U V f i j), ?_, ?_,
    fun t j => h _ (b.gauge_hom t j), fun t i => h _ (b.gauge_inv t i)⟩⟩
  · intro U V f hf
    obtain ⟨g,hg,e⟩ := b.inj U V f hf
    exact ⟨g, fun i j => h _ (hg i j), e⟩
  · intro U V f hf
    obtain ⟨g,hg,e⟩ := b.surj U V f hf
    exact ⟨g, fun i j => h _ (hg i j), e⟩

end Gauge
end OAI.NumberTheory.BSD.C11
