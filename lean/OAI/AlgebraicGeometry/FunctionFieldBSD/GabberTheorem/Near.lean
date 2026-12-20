module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GabberTheorem.Semilocal
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Refine
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Push


@[expose] public noncomputable section

open _root_.AlgebraicGeometry Scheme TB Matrix
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber
variable {X : Scheme.{0}}
variable {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

open CategoryTheory OAI.NumberTheory.Transcendence
variable {Y : Scheme.{0}}

def Near (g : X.Gerb) (S : Set X) : Prop :=
  ∃ U : X.Opens, S ⊆ U ∧ ExistsOn g U

variable {g : X.Gerb} {S : Set X}

lemma Near.open_immersion (f : Y ⟶ X) [IsOpenImmersion f] (hs : S ⊆ Set.range f)
    (h : Near (f.gerbMap g) (f ⁻¹' S)) : Near g S := by
  obtain ⟨V,v,i,_,_,_,A,h⟩ := h
  let U := (V.ι ≫ f).opensRange
  have sub : Set.range U.ι ⊆ Set.range (V.ι ≫ f) := by rw [U.range_ι]; exact le_rfl
  have e := IsOpenImmersion.lift_fac _ _ sub
  refine ⟨U,?_,?_⟩
  · intro x hx
    obtain ⟨y,rfl⟩ := hs hx
    exact ⟨⟨y,v hx⟩,rfl⟩
  · exact existsOn (by
      rw [band, ← e,Hom.gerbMap_comp,Hom.gerbMap_comp]
      exact h.pull _)

variable [EtIntegralBC.{0}] [EtIntegralBC.{1}]

lemma Near.push (f : Y ⟶ X) [IsFinite f] [Flat f]
    {d : ℕ} (pos : 0 < d) (rank : ∀ x, f.finrank x = d)
    (h : Near (f.gerbMap g) (f ⁻¹' S)) : Near g S := by
  obtain ⟨V,v,t⟩ := h
  let U : X.Opens := ⟨(f '' (V : Set Y)ᶜ)ᶜ,
    (f.isClosedMap _ V.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨U,?_,?_⟩
  · rintro x hx ⟨y,ne,rfl⟩
    exact ne (v hx)
  have le : f ⁻¹ᵁ U ≤ V := fun y hy => by_contra fun ne => hy ⟨y,ne,rfl⟩
  obtain ⟨i,_,_,_,A,h⟩ := t.mono le
  have pb := (isPullback_morphismRestrict f U).flip
  obtain ⟨B,_,b⟩ := A.exists_isPush fun u =>
    (Hom.finrank_of_isPullback _ _ _ _ pb u).trans (rank _)
  have : NeZero d := ⟨pos.ne'⟩
  refine existsOn (A := B) (b.charge_iff.mpr ?_)
  rw [band, ← Hom.gerbMap_comp, ← pb.w, Hom.gerbMap_comp]
  exact h

variable {n : ℕ}

lemma near_sp {R : Type} [CommRing R] {g : (Sp R).Gerb}
    (hn : 1 < n) (hg : g^n = 1) {S : Set (Sp R)} (hf : S.Finite) : Near g S := by
  rcases subsingleton_or_nontrivial R with em|ne
  · have : IsEmpty (Sp R) := inferInstanceAs (IsEmpty (PrimeSpectrum R))
    exact ⟨⊥,fun x => isEmptyElim x,exists_bot g⟩
  obtain ⟨T,_,_,_,_,_,split⟩ := EtRefine.zar
    (fun {Y} f => ∃ t : Y.TL, t.curv = f.gerbMap g)
    (fun k _ h =>
      let ⟨t,e⟩ := h
      ⟨k.tlMap t, by rw [Hom.curv_tlMap,e,Hom.gerbMap_comp]⟩)
    (fun x =>
      let ⟨U,f,h,a,b⟩ := g.exists_local x
      ⟨U,f,h,b,a⟩)
  let f := Sp.map (algebraMap R T)
  have : IsFinite f := (IsFinite.SpecMap_iff _).mpr
    (RingHom.finite_algebraMap.mpr inferInstance)
  have : Flat f := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have rank (x) : f.finrank x = Module.finrank R T := by
    change PrimeSpectrum R at x
    refine (Hom.finrank_SpecMap_algebraMap R T x).trans ?_
    rw [Module.rankAtStalk_eq_finrank_of_free]
    simp
  refine Near.push f ((Module.finrank_pos_iff_of_free R T).mpr inferInstance)
    rank (semilocal hn (by rw [← map_pow,hg,map_one]) (fun x => ?_) (f.finite_preimage hf))
  obtain ⟨U,i,o,⟨t,e⟩,a⟩ := split x
  exact ⟨U,i,o,a,t,(e.trans (Hom.gerbMap_comp ..))⟩

lemma near (hn : 1 < n) (hg : g^n = 1) {L : X.Line} (amp : L.IsAmple)
    (hf : S.Finite) : Near g S := by
  obtain ⟨U,a,u,_⟩ := amp.exists_affine_finite hf (U := ⊤) (Set.subset_univ S)
  exact Near.open_immersion a.fromSpec (a.range_fromSpec.symm ▸ u)
    (near_sp hn (by rw [← map_pow,hg,map_one])
      (hf.preimage a.fromSpec.isOpenEmbedding.injective.injOn))

end OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber
