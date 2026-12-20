module

public import OAI.NumberTheory.BSD.C07.Spin.Push
public import OAI.NumberTheory.BSD.C07.Spin.Axes
public import OAI.NumberTheory.BSD.C07.Pair.Plus.VoiceBuild
public import OAI.NumberTheory.BSD.C06.Lex.WidthPush

/-!
# Duet equivalence

A Duet determines a LexMod up to isomorphism.
Here we organize some uses of `Score` and the detection theorem.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open C07

variable {C D : Stage} {E : Geo} {K : C.Scalars Kalg}
variable {X Y Z : ℚ → ℚ → C.Obj} {u : Duet X} {v : Duet Y} {w : Duet Z}
variable {p p' r r' : Set ℚ}

/-- Isomorphic actions on the rectangle. -/
def Hear (E : Geo) (p r : Set ℚ) (u : Duet X) (v : Duet Y) : Prop :=
  ∃ f, u.Intertwines v E x z p r f ∧ ∀ d ∈ p, ∀ e ∈ r, Bijective (f d e)

namespace Hear

theorem refl : Hear E p r u u :=
  ⟨_, .refl, fun _ _ _ _ => Function.bijective_id⟩

/-- Criterion by agreement of actions. -/
theorem id {v : Duet X}
    (a : ∀ {d d' e s}, d ∈ p → d' ∈ p → e ∈ r → s ∈ marks E (x.w (d'-d)) →
      (u.a e).op d d' s = (v.a e).op d d' s)
    (b : ∀ {d e e' s}, d ∈ p → e ∈ r → e' ∈ r → s ∈ marks E (z.w (e'-e)) →
      (u.b d).op e e' s = (v.b d).op e e' s) :
    Hear E p r u v :=
  ⟨fun d e => (X d e).id, ⟨fun he _ hd _ hd' _ hs => a hd hd' he hs,
    fun hd _ he _ he' _ hs => b hd he he' hs⟩, fun _ _ _ _ => Function.bijective_id⟩

theorem trans (h : Hear E p r u v) (k : Hear E p r v w) :
    Hear E p r u w :=
  let ⟨_,hf,ff⟩ := h
  let ⟨_,hg,gg⟩ := k
  ⟨_, hg.comp hf, fun d hd e he => (gg d hd e he).comp (ff d hd e he)⟩

theorem symm (h : Hear E p r u v) : Hear E p r v u := by
  classical
  obtain ⟨f,hf,ff⟩ := h
  let i d hd e he : X d e ≅ₒ Y d e := ⟨f d e,ff d hd e he⟩
  let g d e := if H : d ∈ p ∧ e ∈ r then (i d H.1 e H.2).symm.hom else 0
  have hg d hd e he : g d e = (i d hd e he).symm.hom := dite_eq_left ⟨hd,he⟩
  refine ⟨g, ⟨?_,?_⟩, ?_⟩
  · intro e he d hd d' hd' s hs
    dsimp only
    rw [hg d hd e he, hg d' hd' e he]
    exact (Sq.vinv ((hf.a he).sq hd hd' hs)).w
  · intro d hd e he e' he' s hs
    rw [hg d hd e he, hg d hd e' he']
    exact (Sq.vinv ((hf.b hd).sq he he' hs)).w
  · intro d hd e he; rw [hg d hd e he]; exact Iso.bijective _

theorem mono (h : Hear E p r u v) (hp : p' ⊆ p) (hr : r' ⊆ r) :
    Hear E p' r' u v :=
  let ⟨_,hf,ff⟩ := h
  ⟨_, hf.mono hp hr, fun d hd e he => ff d (hp hd) e (hr he)⟩

theorem push (h : Hear E p r u v) (F : AddFun C D) :
    Hear E p r (u.push F) (v.push F) :=
  let ⟨_,hf,ff⟩ := h
  ⟨_, hf.push F, fun d hd e he => F.map_bijective (ff d hd e he)⟩

variable {M N : LexMod (widthChart E {x,z}) C}

theorem of_score {f} (h : u.Score E K x z p r M f) :
    Hear E p r (M.duet x z) u :=
  ⟨_, h.inter, fun _ hd _ he => h.bij hd he⟩

theorem of_valid [VoiceBuildAPI] (hu : u.Valid E K x z p r) :
    Hear E p r ((u.build E K x z p r).duet x z) u :=
  of_score (hu.score ne_xz)

theorem iso (h : Hear E p r (M.duet x z) (N.duet x z))
    (det : Duet.Detector x z p r) :
    Nonempty (M.Iso N) :=
  let ⟨_,hf,ff⟩ := h
  let ⟨t,_⟩ := det.iso hf ff
  ⟨t⟩

private theorem desc_bij {A B T : C.Obj} {f : A ⟶ₒ T} {g : B ⟶ₒ T}
    (h : Injective f ∧ Injective g ∧ Disjoint f.range g.range ∧ f.range ⊔ g.range = ⊤) :
    Bijective (f.desc g) := by
  obtain ⟨hf,hg,dis,top⟩ := h
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨a,b⟩ hab
    change f a + g b = 0 at hab
    have ha : f a = 0 := by
      rw [← Cut.mem_bot, ← dis.eq_bot, Cut.mem_inf]
      exact ⟨Hom.mem_range.mpr ⟨_,rfl⟩, Hom.mem_range.mpr ⟨-b, by
        rw [map_neg, ← eq_neg_of_add_eq_zero_left hab]⟩⟩
    rw [ha, zero_add] at hab
    exact Prod.ext (hf (ha.trans (map_zero _).symm)) (hg (hab.trans (map_zero _).symm))
  · intro y
    have : y ∈ f.range ⊔ g.range := top.symm ▸ Cut.mem_top
    simp only [Cut.mem_sup, Hom.mem_range] at this
    obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,hab⟩ := this
    exact ⟨(a,b), hab⟩

private theorem desc_nat {A B T A' B' T' : C.Obj} {f : A ⟶ₒ T} {g : B ⟶ₒ T}
    {f' : A' ⟶ₒ T'} {g' : B' ⟶ₒ T'} {i : A ⟶ₒ A'} {j : B ⟶ₒ B'} {k : T ⟶ₒ T'}
    (hf : f' ∘ₒ i = k ∘ₒ f) (hg : g' ∘ₒ j = k ∘ₒ g) :
    f'.desc g' ∘ₒ i.prodMap j = k ∘ₒ f.desc g :=
  Hom.ext fun t => (congrArg₂ (· + ·)
    (DFunLike.congr_fun hf t.1) (DFunLike.congr_fun hg t.2)).trans (map_add k _ _).symm

theorem prod (hu : Hear E p r (M.duet x z) u) (hv : Hear E p r (N.duet x z) v)
    {f g} (hf : u.Intertwines w E x z p r f) (hg : v.Intertwines w E x z p r g)
    (split : ∀ d ∈ p, ∀ e ∈ r,
      Injective (f d e) ∧ Injective (g d e) ∧
      Disjoint (f d e).range (g d e).range ∧
      (f d e).range ⊔ (g d e).range = ⊤) :
    Hear E p r ((M.prod N).duet x z) w := by
  obtain ⟨i,hi,ii⟩ := hu
  obtain ⟨j,hj,jj⟩ := hv
  have hi' := hf.comp hi
  have hj' := hg.comp hj
  refine ⟨fun d e => (f d e ∘ₒ i d e).desc (g d e ∘ₒ j d e), ⟨?_, ?_⟩, ?_⟩
  · intro e he d hd d' hd' s hs
    exact desc_nat (hi'.a he hd hd' hs) (hj'.a he hd hd' hs)
  · intro d hd e he e' he' s hs
    exact desc_nat (hi'.b hd he he' hs) (hj'.b hd he he' hs)
  · intro d hd e he
    exact (desc_bij (split d hd e he)).comp ((ii d hd e he).prodMap (jj d hd e he))

end Hear
end OAI.NumberTheory.BSD.Spin
