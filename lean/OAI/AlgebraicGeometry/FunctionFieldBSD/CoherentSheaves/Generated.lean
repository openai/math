module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module
public import OAI.NumberTheory.Transcendence.Geo.QC.Finite
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Tensor
import OAI.NumberTheory.Transcendence.Geo.QC.Push

/-! # Global generation and free modules -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function Set

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y : Scheme.{0}} {M N : X.Mod}

lemma Generated.of_surjective (h : M.Generated) (u : M.Hom N)
    (hu : ∀ x, Surjective (u x)) : N.Generated :=
  GeneratedOn.of_surjective h (u.homRegOn _) (fun x _ => hu x)

lemma Generated.of_equiv (h : M.Generated) (e : M.Equiv N) : N.Generated :=
  h.of_surjective e.toHom (fun x => (e x).surjective)

lemma generated_iff_sections :
    M.Generated ↔ ∀ x : X, Submodule.span (X.𝒪 x)
      (range fun s : M.Sections => s x ()) = ⊤ := by
  constructor
  · intro h x
    refine top_unique ((h x trivial).ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨M.sheets.mkGlobal s (Sheets.global_of_regAt (fun _ => hs trivial)), rfl⟩
  · intro h x _
    refine top_unique ((h x).ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨s,rfl⟩
    exact ⟨_, s.isGlobal.regOn _, rfl⟩

lemma Generated.exists_surjection [CompactSpace X] (h : M.Generated) (hM : M.FT) :
    ∃ (n : ℕ) (u : (X.𝒪.free (Fin n)).Hom M), ∀ x, Surjective (u x) := by
  obtain ⟨n, v,hv,hs⟩ := GeneratedOn.finite_genOn h isCompact_univ (fun x _ => hM x)
  exact ⟨n,hv.hom,fun x => hs x trivial⟩

lemma Map.IsBC.generated {f : Y ⟶ X} {P : Y.Mod}
    {u : Map f.map𝒪 M P} (hu : u.IsBC) (h : M.Generated) : P.Generated :=
  hu.isPullOn.generatedOn (mapsTo_univ ..) h

lemma Generated.pb (h : M.Generated) (f : Y ⟶ X) : (M.pb f).Generated :=
  (M.isBC_unit f).generated h

lemma Generated.tensor (h : M.Generated) (h' : N.Generated) :
    (M.tensor N).Generated := by
  apply generated_iff_sections.mpr
  intro x
  -- compare Generates.tensor in seed
  have e := Submodule.map₂_span_span (X.𝒪 x) (TensorProduct.mk _ (M x) (N x))
    (range fun s : M.Sections => s x ()) (range fun s : N.Sections => s x ())
  rw [generated_iff_sections.mp h x, generated_iff_sections.mp h' x,
    TensorProduct.map₂_mk_top_top_eq_top] at e
  refine top_unique (e.le.trans (Submodule.span_mono ?_))
  rintro _ ⟨_,⟨s,rfl⟩,_,⟨t,rfl⟩,rfl⟩
  exact ⟨(tmul M N).sections s t, rfl⟩

/-- A family of sections as a map out of a free module. -/
def fromFree {ι : Type} (s : ι → M.Sections) : (X.𝒪.free ι).Hom M :=
  (homRegOn_linearCombination (s := fun x i => s i x ())
    (fun i => (s i).isGlobal.regOn univ)).hom

lemma fromFree_stalk {ι : Type} (s : ι → M.Sections) (x : X) :
    fromFree s x = Finsupp.linearCombination (X.𝒪 x) (fun i => s i x ()) := rfl

end OAI.NumberTheory.Transcendence.ModSh
