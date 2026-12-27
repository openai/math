module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.LogDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Support


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log

/-- The indices on which a bundle lives. Families specialize pointwise and
reindex along any dominated change of parameter. -/
structure Scope (X : Type*) where
  Good : X → Prop
  Fam : ∀ {ι : Type}, Budget ι → (ι → X) → Prop
  good : ∀ {ι : Type} {b : Budget ι} {x : ι → X}, Fam b x → ∀ i, Good (x i)
  reindex : ∀ {ι κ : Type} {b : Budget ι} {x : ι → X} {c : Budget κ},
    Fam b x → ∀ f : κ → ι, (b.comp f).Le c → Fam c (fun i => x (f i))

variable {A X : Type*} {ι κ : Type} {b : Budget ι}

namespace Scope

/-- A scope can be used with any assignment of basic supports. `Fits`
expresses both admissibility of the family and sufficiency of a support. -/
structure Fits (G : Scope X) (live : X → Set A) (b : Budget ι) (Ω : ι → Set A)
    (x : ι → X) : Prop where
  fam : G.Fam b x
  span : ∀ i, live (x i) ⊆ Ω i

variable {G : Scope X} {live : X → Set A} {Ω : ι → Set A} {x : ι → X}

lemma Fits.good (h : G.Fits live b Ω x) (i) : G.Good (x i) := G.good h.fam i

lemma Fits.reindex (h : G.Fits live b Ω x) (f : κ → ι) {c : Budget κ} (hf : (b.comp f).Le c) :
    G.Fits live c (fun i => Ω (f i)) (fun i => x (f i)) :=
  ⟨G.reindex h.fam _ hf, fun _ => h.span _⟩

lemma Fits.enlarge (h : G.Fits live b Ω x) {Ω' : ι → Set A} (h' : Ω ≤ Ω') :
    G.Fits live b Ω' x :=
  ⟨h.fam, fun i => (h.span i).trans (h' i)⟩

lemma fits_self (h : G.Fam b x) : G.Fits live b (fun i => live (x i)) x :=
  ⟨h, fun _ => subset_rfl⟩

/-- Pull back a scope. -/
def comap {Y : Type*} (G : Scope X) (g : Y → X) : Scope Y where
  Good y := G.Good (g y)
  Fam b y := G.Fam b (fun i => g (y i))
  good h := G.good h
  reindex h f hf := G.reindex h f hf

/-- Simultaneously impose two plots. -/
def prod {Y : Type*} (G : Scope X) (H : Scope Y) : Scope (X × Y) where
  Good x := G.Good x.1 ∧ H.Good x.2
  Fam b x := G.Fam b (fun i => Prod.fst (x i)) ∧ H.Fam b (fun i => Prod.snd (x i))
  good h i := ⟨G.good h.1 i, H.good h.2 i⟩
  reindex h f hf := ⟨G.reindex h.1 f hf, H.reindex h.2 f hf⟩

/-- Inclusion of scopes. -/
structure Sub (G H : Scope X) : Prop where
  good : ∀ ⦃x⦄, G.Good x → H.Good x
  fam : ∀ {ι : Type} {b : Budget ι} {x}, G.Fam b x → H.Fam b x

namespace Sub

variable {H K : Scope X}

lemma refl (G : Scope X) : Sub G G := ⟨fun _ => id, id⟩

lemma trans (h : Sub G H) (k : Sub H K) : Sub G K :=
  ⟨fun _ a => k.good (h.good a), fun a => k.fam (h.fam a)⟩

lemma fits (h : Sub G H) (hx : G.Fits live b Ω x) : H.Fits live b Ω x :=
  ⟨h.fam hx.fam, hx.span⟩

end Sub

end Scope
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
