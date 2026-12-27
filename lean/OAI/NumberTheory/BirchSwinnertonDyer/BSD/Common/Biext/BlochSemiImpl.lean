module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bloch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BiextSmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ShortExact

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace Biext

open CategoryTheory
set_option autoImplicit false

variable {R : Type} [CommRing R] {G H : GS R} {ι : Type}
  (P : Biext G H) (q : ι → H.pts R)

private def framed {S : Type} [CommRing S] {f : R →+* S} (x : G.pt f) (j : ι) :=
  ∃ z : (P.obj f).E, (P.obj f).fst z = x ∧ (P.obj f).snd z = H.map f rfl (q j)

private lemma framed_map {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} (i : S →+* T) (h : i.comp f = g)
    {x : G.pt f} {j : ι} (hx : P.framed q x j) : P.framed q (G.map i h x) j := by
  obtain ⟨z,a,b⟩ := hx
  refine ⟨P.map i h z, by rw [fst_map, a], ?_⟩
  rw [snd_map, b]
  exact H.map_map_eq h (q j)

private lemma framed_lift {S : Type} [CommRing S] {f : R →+* S} (x : G.pt f) (j : ι) :
    ∃ (T : Type) (_ : CommRing T) (i : S →+* T), i.FaithfullyFlat ∧
      P.framed q (G.map (g := i.comp f) i rfl x) j := by
  obtain ⟨T,_,i,h,z,e⟩ := Sch.fpqcEpi_smooth P.proj (f := f) (x,H.map f rfl (q j))
  exact ⟨_,_,_,h,z,congrArg Prod.fst e,
    (congrArg Prod.snd e).trans (H.map_map_eq rfl _)⟩

private lemma framed_finite {S : Type} [CommRing S] {f : R →+* S} (x : G.pt f) (s : Finset ι) :
    ∃ (T : Type) (_ : CommRing T) (i : S →+* T), i.FaithfullyFlat ∧
      ∀ j ∈ s, P.framed q (G.map (g := i.comp f) i rfl x) j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_,_,_,ff_id _,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨_,_,i,h,e⟩ := ih
    obtain ⟨_,_,k,t,d⟩ := P.framed_lift q (G.map (g := i.comp f) i rfl x) j
    refine ⟨_,_,_,ff_comp h t,fun n hn => ?_⟩
    erw [← G.map_map (g := i.comp f) i rfl k rfl x]
    rcases Finset.mem_insert.mp hn with rfl|hn
    · exact d
    · exact P.framed_map q _ _ (e n hn)

variable [Finite ι]

theorem fpqcExact_impl : GS.FpqcExact (P.blochIncl q) (P.blochProj q) where
  injective := P.blochIncl_injective q
  exact f x := ⟨P.bloch_exists_incl q x,by rintro ⟨t,rfl⟩; rfl⟩
  fpqcEpi := by
    intro S _ f x
    let := Fintype.ofFinite ι
    obtain ⟨_,_,i,h,d⟩ := P.framed_finite q x Finset.univ
    choose z hz ez using fun j => d j (Finset.mem_univ _)
    exact ⟨_,_,_,h,⟨_,z,hz,ez⟩,rfl⟩

theorem smoothExact_impl : GS.SmoothExact (P.blochIncl q) (P.blochProj q) :=
  (P.fpqcExact_impl q).smooth

theorem bloch_isSplitSemiAV_impl {K : Type} [Field K] {G H : GS K} [G.IsAV]
    (P : Biext G H) (q : ι → H.pts K) :
    (P.bloch q).IsSplitSemiAV :=
  GS.SmoothExact.isSplitSemiAV (A := ⟨G,inferInstance⟩) (P.smoothExact_impl q)

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
