module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PatchLocal

/-!
# Common projective coordinates

Think A = ℤ[1/Np], B = ℤ_p (p not dividing N), F = ℚ_p.
An abelian scheme over A with a projective embedding, also
extending (after base change to F) as an abelian scheme over B.
We can choose a projective embedding which works on both.
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.Patch
open IsLocalRing LineBundle

variable {A B F : Type} [CommRing A] [CommRing B] [Field F]

structure Balanced (φ : A →+* F) (ψ : B →+* F) : Prop where
  inj : Function.Injective φ
  add (x : F) : ∃ a b, x = φ a + ψ b
  clear {b : B} (h : b ≠ 0) : ∃ (a : Aˣ) (c : B), ψ (c * b) = φ ↑a

universe u

lemma span_compatible {φ : A →+* F} {ψ : B →+* F}
    (h : Balanced φ ψ)
    {M N V : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup V]
    [Module A M] [Module B N] [Module F V]
    (f : M →ₛₗ[φ] V) (g : N →ₛₗ[ψ] V)
    (hf : Submodule.span F (Set.range f) = ⊤)
    (hg : ∀ v, ∃ b : B, b ≠ 0 ∧ ∃ y, g y = ψ b • v) :
    ∃ (I : Type u) (s : I → M) (t : I → N),
      (∀ i, f (s i) = g (t i)) ∧
      Submodule.span A (Set.range s) = ⊤ ∧
      Submodule.span B (Set.range t) = ⊤ := by
  let I := {z : M × N // f z.1 = g z.2}
  let s (i : I) := i.val.1
  let t (i : I) := i.val.2

  have aux (x : M) : ∃ (a : A) (i : I), x = a • s i := by
    obtain ⟨b,hb,y,hy⟩ := hg (f x)
    obtain ⟨a,c,e⟩ := h.clear hb
    have : f (a.val • x) = g (c • y) := by
      rw [f.map_smulₛₗ,g.map_smulₛₗ,hy,← e,map_mul,mul_smul]
    exact ⟨↑(a⁻¹),⟨(_, _),this⟩,(inv_smul_smul a x).symm⟩

  let W := Submodule.span B (Set.range t)
  have parts {v} (hv : v ∈ Submodule.span F (Set.range f)) (r : F) :
      ∃ x y, y ∈ W ∧ r • v = f x + g y := by
    induction hv using Submodule.span_induction generalizing r with
    | mem v hv =>
      obtain ⟨x,rfl⟩ := hv
      obtain ⟨a,i,rfl⟩ := aux x
      obtain ⟨p,q,e⟩ := h.add (r * φ a)
      refine ⟨p • s i,q • t i,W.smul_mem q (Submodule.subset_span ⟨_,rfl⟩),?_⟩
      rw [f.map_smulₛₗ,← mul_smul,e,add_smul,f.map_smulₛₗ,g.map_smulₛₗ,
        show f (s i) = g (t i) from i.property]
    | zero => exact ⟨0,0,W.zero_mem,by simp⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨x,y,hy,e⟩ := h₁ r
      obtain ⟨x',y',hy',e'⟩ := h₂ r
      exact ⟨x+x',y+y',W.add_mem hy hy',
        by rw [smul_add,e,e',map_add,map_add,add_add_add_comm]⟩
    | smul _ _ _ ih => rw [← mul_smul]; exact ih _
  refine ⟨I,s,t,fun i => i.property, top_unique (fun x _ => ?_), top_unique (fun y _ => ?_)⟩
  · obtain ⟨a,i,rfl⟩ := aux x
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨_,rfl⟩)
  · obtain ⟨x,z,hz,e⟩ := parts (v := g y) (by rw [hf]; trivial) 1
    rw [one_smul] at e
    have : f x = g (y - z) := by rw [map_sub,e,add_sub_cancel_right]
    exact sub_add_cancel y z ▸
      W.add_mem (Submodule.subset_span ⟨(⟨(x,y-z),this⟩ : I),rfl⟩) hz

variable {G : GS A} {H : GS B} {n : ℕ}

open ModelExtension in
lemma span_field [IsDomain A] [IsPrincipalIdealRing A]
    (h : G.AbDim n) (L : LineBundle G.space)
    {φ : A →+* F} (inj : Function.Injective φ) :
    Submodule.span F (Set.range (L.bcSection φ)) = ⊤ := by
  let K := FractionRing A
  let a := algebraMap A K
  have := h.isSmooth
  have := ft h
  have := (h.bc a).isAV
  have : IsProper (G.space.bc a).scheme.hom := (h.bc a).proper
  let i : K →+* F := IsFractionRing.lift inj
  let := i.toAlgebra
  rw [← show i.comp a = φ from RingHom.ext (IsFractionRing.lift_algebraMap inj)]
  change Submodule.span F (Set.range (fun s : L.Section => (L.bc a).bcSection i (s.bc a))) = ⊤
  refine top_unique ?_
  rw [← (L.bc a).span_bc_qc F, Submodule.span_le]
  rintro _ ⟨s,rfl⟩
  obtain ⟨r,hr,t,e⟩ := section_clear K G L s
  have nr : a r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hr
  have : s = (a r)⁻¹ • t.bc a := by rw [e]; exact (inv_smul_smul₀ nr _).symm
  rw [this, LinearMap.map_smulₛₗ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t,rfl⟩)

section
variable {X Y : Sch A}

-- as Pivot.roundTrip
open Function in
lemma roundTrip (L : LineBundle Y) (e : X ≅ Y) :
    Bijective (⇑((L.pull e.hom).pullSection e.inv) ∘ L.pullSection e.hom) := by
  change Bijective (L.pullSection (e.inv ≫ e.hom))
  rw [e.inv_hom_id]
  exact bijective_id

lemma pulls (L : LineBundle Y) (e : X ≅ Y) :
    Function.Surjective (L.pullSection e.hom) := by
  intro s
  obtain ⟨t,h⟩ := (roundTrip L e).surjective ((L.pull e.hom).pullSection e.inv s)
  exact ⟨t, (roundTrip (L.pull e.hom) e.symm).injective.of_comp h⟩

lemma toPS_iso {L M : LineBundle X} {I : Type} {s : I → L.Section} {t : I → M.Section}
    (hs : Generated s) (ht : Generated t)
    (e : L.Iso M) (h : ∀ i, e.sections (s i) = t i) :
    hs.toPS = ht.toPS := by
  ext S _ f x
  obtain ⟨u,hu⟩ := hs.rep x
  refine PS.Point.Rep.unique ?_ (ht.rep x)
  exact ⟨u.trans (e.app x),fun i => by beta_reduce; rw [LinearEquiv.trans_apply, hu, ← h]; rfl⟩

end

variable [IsDomain A] [IsPrincipalIdealRing A]
variable [IsDomain B] [IsDiscreteValuationRing B] [Algebra B F] [IsFractionRing B F]
variable {φ : A →+* F}
local notation "β" => algebraMap B F

lemma big_family (h : Balanced φ β) (hG : G.AbDim n) (hH : H.AbDim n)
    (i : H.space.bc β ≅ G.space.bc φ)
    (L : LineBundle G.space) (M : LineBundle H.space)
    (hL : L.IsVeryAmpleClosed) (hM : M.IsVeryAmpleClosed)
    (e : ((L.bc φ).pull i.hom).Iso (M.bc β)) :
    ∃ (I : Type 1) (s : I → L.Section) (t : I → M.Section),
      (∀ j, e.sections (((s j).bc φ).pull i.hom) = (t j).bc β) ∧
      Separates s ∧ Separates t := by
  let u := e.sections.toLinearMap.comp ((L.bc φ).pullSection i.hom)
  let f := u.comp (L.bcSection φ)
  have span : Submodule.span F (Set.range f) = ⊤ := by
    have onto : Function.Surjective u := e.sections.surjective.comp (pulls _ i)
    rw [show Set.range f = u '' Set.range (L.bcSection φ) from Set.range_comp u (L.bcSection φ),
      ← Submodule.map_span,span_field hG L h.inj,
      Submodule.map_top,LinearMap.range_eq_top.mpr onto]

  have := hH.isSmooth
  have := ft hH
  have := (hH.bc β).isAV
  obtain ⟨I,s,t,hst,hs,ht⟩ := span_compatible h f (M.bcSection β) span
    (ModelExtension.section_clear F H M)
  exact ⟨I,s,t,hst,hL.separates.of_span _ (by rw [hs]; exact fun _ => trivial),
    hM.separates.of_span _ (by rw [ht]; exact fun _ => trivial)⟩

variable [PerfectField (ResidueField B)] [IsAdicComplete (maximalIdeal B) B]

theorem projective (h : Balanced φ β) (hG : G.AbDim n) (hH : H.AbDim n)
    (i : H.space.bc β ≅ G.space.bc φ)
    (L : LineBundle G.space) (hL : L.IsVeryAmpleClosed) :
    ∃ (d : ℕ) (j : G.space ⟶ PS A (Fin (d+1))) (k : H.space ⟶ PS B (Fin (d+1))),
      IsClosedImmersion j.scheme.left ∧ IsClosedImmersion k.scheme.left ∧
      i.hom ≫ j.bc φ = k.bc β := by
  classical
  obtain ⟨M,p,m,hm,a⟩ := ample_extend F hH ((hL.bc φ).pull_iso i.hom)
  obtain ⟨e⟩ : Nonempty ((((L ^ m).bc φ).pull i.hom).Iso ((M ^ m).bc β)) :=
    cl_eq.mp (by simpa [cl_bc,cl_pull] using congrArg (m • ·) p.symm)
  obtain ⟨I,s,t,eq,vs,vt⟩ := big_family h hG hH i _ _ (hL.pow m hm) a e

  have : IsProper G.space.scheme.hom := hG.proper
  have : IsProper H.space.scheme.hom := hH.proper
  obtain ⟨S,hS⟩ := vs.exists_finite
  obtain ⟨T,hT⟩ := vt.exists_finite
  obtain ⟨(_|d),⟨r⟩⟩ := Finite.exists_equiv_fin ↥(S ∪ T)
  · obtain ⟨i,-⟩ := Generated.exists_spansAt hT.generated (0 : H.pts B)
    exact Fin.elim0 (r ⟨i,Finset.mem_union_right _ i.property⟩)
  have u : Separates (fun j => s (r.symm j)) :=
    hS.of_subset _ fun x => ⟨r ⟨x,Finset.mem_union_left _ x.property⟩,by simp⟩
  have v : Separates (fun j => t (r.symm j)) :=
    hT.of_subset _ fun x => ⟨r ⟨x,Finset.mem_union_right _ x.property⟩,by simp⟩
  exact ⟨d,_,_,u.closed,v.closed,toPS_iso
    (Generated.pull (Generated.bc u.generated φ) i.hom)
    (Generated.bc v.generated β) e (fun j => eq (r.symm j))⟩

end BSD.Common.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
