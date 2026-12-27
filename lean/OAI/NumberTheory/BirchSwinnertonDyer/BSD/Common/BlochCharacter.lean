module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CharacterClass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochSemi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorusMap

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory
set_option autoImplicit false

variable {R : Type} [CommRing R]

namespace GS.FpqcExact

lemma iso_middle_of_comm {T G G' A : GS R}
    {i : T ⟶ G} {π : G ⟶ A} {i' : T ⟶ G'} {π' : G' ⟶ A}
    (h : FpqcExact i π) (h' : FpqcExact i' π')
    (f : G ⟶ G') (l : i ≫ f = i') (r : f ≫ π' = π) : IsIso f := by
  subst i' π
  have mono : Mono f.space := by
    apply (Sch.mono_iff_app _).mpr
    intro S _ a
    change Function.Injective (f.app a)
    apply (injective_iff_map_eq_zero _).mpr
    intro x e
    obtain ⟨t,rfl⟩ := (h.exact a x).mp (by rw [comp_app,e,map_zero])
    have t0 := h'.injective a (show (i ≫ f).app a t = (i ≫ f).app a 0 by rw [map_zero]; exact e)
    rw [t0,map_zero]
  suffices s : Sch.FpqcEpi f.space from
    (isIso_iff_app _).mpr ((Sch.isIso_iff_app _).mp s.isIso_of_mono)
  intro S _ a y
  obtain ⟨U,_,j,k,x,e⟩ := h.fpqcEpi (π'.app _ y)
  let b := j.comp a
  let z : G'.pt b := G'.map j rfl y
  have eq : π'.app _ (f.app _ x) = π'.app _ z :=
    e.trans (π'.naturality _ _ _).symm
  obtain ⟨t,ht⟩ := (h'.exact b (z - f.app _ x)).mp (by rw [map_sub,eq,sub_self])
  refine ⟨_,_,_,k,i.app b t + x,?_⟩
  change f.app b (i.app b t + x) = z
  rw [map_add, ← comp_app,ht,sub_add_cancel]

end GS.FpqcExact

namespace Biext

variable {A B : GS R} (P : Biext A B)
variable {ι κ : Type} [Finite κ]

section
variable [Finite ι]
variable (q : ι → B.pts R)

def blochSplitting (k : ι) : P.Splitting (P.blochProj q) (q k) where
  val x := x.frame k
  fst x := x.fst k
  snd x := x.snd k
  naturality _ _ _ := rfl
  add _ _ := rfl

lemma bloch_character (k : ι) :
    (P.smoothExact q).fpqc.charClass (GS.piπ (fun _ => GS.Gm R) k) = P.pointClass (q k) :=
  (P.blochSplitting q k).char_eq _ (fun _ => rfl)

variable {P q} {G : GS R} {i : GS.splitTorus R ι ⟶ G} {π : G ⟶ A}

def assemble (u : ∀ k, P.Splitting π (q k)) : G ⟶ P.bloch q where
  app f := AddMonoidHom.mk'
    (fun x => ⟨π.app f x, fun k => (u k).val x, fun k => (u k).fst x, fun k => (u k).snd x⟩)
    (fun _ _ => P.bloch_ext q (map_add ..) fun k => (u k).add ..)
  naturality _ _ _ := P.bloch_ext q (π.naturality ..) fun k => ((u k).naturality ..).symm

lemma exists_iso_bloch (rigid : Function.Injective ((A.prod A).eval (0 : (A.prod A).pts R)))
    (h : GS.FpqcExact i π)
    (e : ∀ k, h.charClass (GS.piπ (fun _ => GS.Gm R) k) = P.pointClass (q k)) :
    ∃ g : G ≅ P.bloch q, i ≫ g.hom = P.blochIncl q ∧ g.hom ≫ P.blochProj q = π := by
  choose u k using fun k => exists_splitting h _ rigid (e k)
  let f := assemble (q := q) u
  have l : i ≫ f = P.blochIncl q :=
    GS.hom_ext fun a x => P.bloch_ext q ((h.exact a _).mpr ⟨x,rfl⟩) (fun j => k j x)
  have := h.iso_middle_of_comm (P.smoothExact q).fpqc f l rfl
  exact ⟨asIso f,l,rfl⟩

lemma of_point_surjective (rigid : Function.Injective ((A.prod A).eval (0 : (A.prod A).pts R)))
    (h : GS.FpqcExact i π)
    (s : ∀ c, A.Primitive c → ∃ y, P.pointClass y = c) :
    ∃ (q : ι → B.pts R) (g : G ≅ P.bloch q),
      i ≫ g.hom = P.blochIncl q ∧ g.hom ≫ P.blochProj q = π := by
  choose y hy using fun k => s _ (h.primitive (GS.piπ (fun _ => GS.Gm R) k))
  exact ⟨y,exists_iso_bloch rigid h fun k => (hy k).symm⟩

end

variable {P} [Fintype ι] {A' B' : GS R} {Q : Biext A' B'}

lemma IsAdjoint.bloch_compat {f : A ⟶ A'} {g : B' ⟶ B} (h : P.IsAdjoint Q f g)
    {q : ι → B.pts R} {r : κ → B'.pts R}
    {M : Matrix κ ι ℤ} {u : P.bloch q ⟶ Q.bloch r}
    (l : P.blochIncl q ≫ u = GS.torusMap R M ≫ Q.blochIncl r)
    (t : u ≫ Q.blochProj r = P.blochProj q ≫ f) (j) :
    P.pointClass (g.app _ (r j)) = P.pointClass (∑ k, M j k • q k) := by
  rw [h.pointClass,← Q.bloch_character,
    (P.smoothExact q).fpqc.pull_charClass (Q.smoothExact r).fpqc _ u _ l t]
  change (P.smoothExact q).fpqc.charClass (GS.torusChar R (M j)) = _
  simp_rw [GS.torusChar_sum,map_sum,map_zsmul,bloch_character]

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
