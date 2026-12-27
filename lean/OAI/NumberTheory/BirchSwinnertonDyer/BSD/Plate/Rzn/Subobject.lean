module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Hom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Raw.RawProof

/-!
# Subquotients of realizations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ
open scoped Topology

namespace Rzn

variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {W : Type} [AddCommGroup W] [Module ℚ W]
  {T : Type} [AddCommGroup T] [Module ℚ T]

variable {X : Rzn V} {Y : Rzn W} {Z : Rzn T}
  {l : Filter (GalAbs ℚ)}

/-! ## Pull and push -/

theorem Stable.hom_pull {f : W →ₗ[ℚ] V} (h : X.Stable f.range l)
    (hf : Injective f) (h₀) :
    (X.pull f hf h₀).Hom X f l where
  d _ hx := hx
  mh := ⟨fun _ _ hx => hx, fun _ _ hx => hx, fun _ _ hx => hx⟩
  gal := Raw.pull_gal X f hf h

theorem Stable.hom_push {f : V →ₗ[ℚ] W} (h : X.Stable f.ker l)
    (hf : Surjective f) (h₀) :
    X.Hom (X.push f hf h₀) f l where
  d _ hx := ⟨_,hx,rfl⟩
  mh := ⟨fun _ _ hx => ⟨_,hx,rfl⟩, fun _ _ hx => ⟨_,hx,rfl⟩, fun _ _ hx => ⟨_,hx,rfl⟩⟩
  gal := Raw.push_gal X f hf h

variable (X) in
theorem hom_map_symm (e : V ≃ₗ[ℚ] W) :
    (X.map e).Hom X e.symm.toLinearMap l := by
  have h : X.Stable e.symm.toLinearMap.range l := by
    rw [LinearMap.range_eq_top.mpr e.symm.surjective]
    exact X.stable_top
  exact h.hom_pull _ _

variable (X) in
theorem hom_map (e : V ≃ₗ[ℚ] W) : X.Hom (X.map e) e.toLinearMap l :=
  (X.hom_map_symm e).symm

variable {p : Submodule ℚ V}

theorem Stable.hom_subtype (h : X.Stable p l) (h₀) :
    (X.sub p h₀).Hom X p.subtype l := by
  have h' : X.Stable p.subtype.range l := by rwa [Submodule.range_subtype]
  exact h'.hom_pull _ _

theorem Stable.hom_mkQ (h : X.Stable p l) (h₀) :
    X.Hom (X.quot p h₀) p.mkQ l := by
  have h' : X.Stable p.mkQ.ker l := by rwa [Submodule.ker_mkQ]
  exact h'.hom_push _ _

theorem hom_subtype (h : X.Stable p) : (X.sub p h).Hom X p.subtype :=
  h.hom_subtype _

theorem hom_mkQ (h : X.Stable p) : X.Hom (X.quot p h) p.mkQ :=
  h.hom_mkQ _

variable {f : V →ₗ[ℚ] W}

theorem Hom.codRestrict (hf : X.Hom Y f l) {q : Submodule ℚ W}
    (h : Y.Stable q l) (h₀) (hr : ∀ x, f x ∈ q) :
    X.Hom (Y.sub q h₀) (f.codRestrict q hr) l := by
  apply (h.hom_subtype _).cancel_inj q.subtype_injective
  exact hf

theorem Hom.rangeRestrict (hf : X.Hom Y f l) (h₀) :
    X.Hom (Y.sub f.range h₀) f.rangeRestrict l :=
  hf.codRestrict hf.range _ _

theorem Hom.liftQ (hf : X.Hom Y f l)
    (h : X.Stable p l) (h₀) (hk : p ≤ f.ker) :
    (X.quot p h₀).Hom Y (p.liftQ f hk) l := by
  apply (h.hom_mkQ _).cancel_surj p.mkQ_surjective
  exact hf

theorem Hom.quotKerEquivRange (hf : X.Hom Y f l) (hk hr) :
    (X.quot f.ker hk).Hom (Y.sub f.range hr) f.quotKerEquivRange.toLinearMap l := by
  apply (hf.ker.hom_mkQ _).cancel_surj f.ker.mkQ_surjective
  exact hf.rangeRestrict _

theorem Hom.desc_inj (hf : X.Hom Y f l) (inj : Injective f)
    {g : T →ₗ[ℚ] W} (hg : Z.Hom Y g l) (le : g.range ≤ f.range) :
    ∃ i : T →ₗ[ℚ] V, Z.Hom X i l ∧ f ∘ₗ i = g := by
  have he : f ∘ₗ f.leftInverse ∘ₗ g = g := by
    ext z
    obtain ⟨x,hx⟩ := le (LinearMap.mem_range_self _ z)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hx,
      LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj)]
  exact ⟨_, hf.cancel_inj inj (by rwa [he]), he⟩

theorem Hom.desc_surj (hf : X.Hom Y f l) (surj : Surjective f)
    {g : V →ₗ[ℚ] T} (hg : X.Hom Z g l) (le : f.ker ≤ g.ker) :
    ∃ p : W →ₗ[ℚ] T, Y.Hom Z p l ∧ p ∘ₗ f = g := by
  obtain ⟨s,hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  have he : (g ∘ₗ s) ∘ₗ f = g := by
    ext x
    change g (s (f x)) = g x
    rw [← sub_eq_zero, ←map_sub, ←LinearMap.mem_ker]
    apply le
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact DFunLike.congr_fun hs _
  exact ⟨_,hf.cancel_surj surj (by rwa [he]),he⟩

/-! ## Piece calculus -/

theorem Hom.piece_inj (hf : X.Hom Y f) (inj : Injective f) : X.Piece Y :=
  ⟨X.pack, _, LinearMap.id, hf, Hom.id, inj, fun x => ⟨x,rfl⟩⟩

theorem Hom.piece_surj (hf : X.Hom Y f) (surj : Surjective f) : Y.Piece X :=
  ⟨X.pack, LinearMap.id, _, Hom.id, hf, fun _ _ h => h, surj⟩

@[refl] theorem Piece.refl (X : Rzn V) : X.Piece X :=
  Hom.id.piece_inj (fun _ _ h => h)

theorem piece_sub (h : X.Stable p) : (X.sub p h).Piece X :=
  (hom_subtype h).piece_inj p.subtype_injective

theorem piece_quot (h : X.Stable p) : (X.quot p h).Piece X :=
  (hom_mkQ h).piece_surj p.mkQ_surjective

/-- Exhibit subquotient with inclusion of actual subspace. -/
theorem Piece.exists_sub (h : Y.Piece X) :
    ∃ (p : Submodule ℚ V) (hp : X.Stable p) (f : p →ₗ[ℚ] W),
      (X.sub p hp).Hom Y f ∧ Surjective f := by
  obtain ⟨A,i,j,hi,hj,ii,sj⟩ := h
  obtain ⟨f,hf,e⟩ := (hi.rangeRestrict hi.range).desc_surj
    (LinearMap.range_eq_top.mp i.range_rangeRestrict) hj (by
      rw [LinearMap.ker_eq_bot_of_injective]
      · exact bot_le
      · exact fun _ _ he => ii (congrArg Subtype.val he))
  rw [← e] at sj
  exact ⟨_,_,f,hf,Surjective.of_comp sj⟩

theorem Piece.trans (h₁ : X.Piece Y) (h₂ : Y.Piece Z) : X.Piece Z := by
  obtain ⟨p,hp,f,hf,sf⟩ := h₁.exists_sub
  obtain ⟨A,i,g,hi,hg,ii,sg⟩ := h₂
  have hq := hp.comap hg
  have hj := (hg.comp (hom_subtype hq)).codRestrict hp hp (fun x => x.2)
  refine ⟨(A.X.sub _ hq).pack,_,_,hi.comp (hom_subtype hq),hf.comp hj,
    ii.comp (Submodule.subtype_injective _), sf.comp ?_⟩
  intro y
  obtain ⟨x,hx⟩ := sg y.1
  exact ⟨⟨x, (show g x ∈ p from hx.symm ▸ y.2)⟩,Subtype.ext hx⟩

instance : Trans (Piece (V := V) (W := W)) (Piece (V := W) (W := T)) Piece := ⟨Piece.trans⟩

/-! ## Equality of realizations -/

theorem Hom.id_eq {X Y : Rzn V} (h : X.Hom Y LinearMap.id ⊤) : X = Y := by
  have inj : Injective (LinearMap.id : V →ₗ[ℚ] V) := fun _ _ e => e
  apply Rzn.ext
  · ext x; simpa using (h.mem_D inj x).symm
  · apply Hodge.ext
    · ext i x; simpa using (h.mem_W inj i x).symm
    · ext i x; simpa using (h.mem_F inj i x).symm
    · ext i x; simpa using (h.mem_G inj i x).symm
  · funext g; apply LinearMap.ext; intro x; simpa using h.gal_all g x

theorem map_eq_iff (e : V ≃ₗ[ℚ] W) :
    X.map e = Y ↔ X.Hom Y e.toLinearMap ⊤ := by
  refine ⟨by rintro rfl; exact X.hom_map e, fun he => Hom.id_eq ?_⟩
  have h := he.comp (X.hom_map_symm e)
  rwa [show e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id by ext; simp] at h

end Rzn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
