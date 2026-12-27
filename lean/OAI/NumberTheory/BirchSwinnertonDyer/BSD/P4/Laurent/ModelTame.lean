module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Model

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
namespace BSD.P4.Laurent
open Wide

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]


variable {V : Type}



namespace Model
section

variable {T : TameSys C} [T.Law] {I J : Type} {u u' : I → ℝ} {w : J → ℝ}
  {k l : I → ℤ}
  {h : V → ℝ} {s : I → Finset V} {a b : I → Pole V} {X : I → Wide V C}
  {c : ∀ i, (X i).Coords} {M : ∀ i, Model (c i) (s i) (a i)}

structure Tame (T : TameSys C) (h : V → ℝ) (u : I → ℝ)
    (M : ∀ i, Model (c i) (s i) (a i)) : Prop where
  coords : Coords.Tame T h u c
  ms : SmallSet h u s
  ma : SmallPole h u a
  mH : Moderate u fun i => (M i).H
  incl : DSeq.Tame T u (fun i => (M i).incl)
  ret : DSeq.Tame T u (fun i => (M i).ret)
  proj : DSeq.Tame T u (fun i => (M i).proj)
  sec : DSeq.Tame T u (fun i => (M i).sec)
  generators : ∀ ⦃J : Type⦄ ⦃w : J → ℝ⦄ (r : J → I), Poly w (fun j => u (r j)) →
    ∀ (x : ∀ j, (M (r j)).Γ.ι), (Moderate w fun j => (M (r j)).Γ.d (x j)) →
      T.GoodMap w (fun j => (M (r j)).gen (x j))

end

namespace Tame

variable {T : TameSys C}

lemma obj [T.Law] {I : Type} {u : I → ℝ} {h : V → ℝ}
    {s : I → Finset V} {a : I → Pole V} {X : I → Wide V C} {c : ∀ i, (X i).Coords}
    {M : ∀ i, Model (c i) (s i) (a i)} (hM : Tame T h u M) :
    Wide.Tame T h u X :=
  hM.coords.obj

lemma LA [T.Law] {I : Type} {u : I → ℝ} {h : V → ℝ}
    {s : I → Finset V} {a : I → Pole V} {X : I → Wide V C} {c : ∀ i, (X i).Coords}
    {M : ∀ i, Model (c i) (s i) (a i)} (hM : Tame T h u M) :
    RTame T u (fun i => (X i).LA (s i)) :=
  hM.incl.target

lemma Γ [T.Law] {I : Type} {u : I → ℝ} {h : V → ℝ}
    {s : I → Finset V} {a : I → Pole V} {X : I → Wide V C} {c : ∀ i, (X i).Coords}
    {M : ∀ i, Model (c i) (s i) (a i)} (hM : Tame T h u M) :
    RTame T u (fun i => (M i).Γ) :=
  hM.incl.source

lemma Y [T.Law] {I : Type} {u : I → ℝ} {h : V → ℝ}
    {s : I → Finset V} {a : I → Pole V} {X : I → Wide V C} {c : ∀ i, (X i).Coords}
    {M : ∀ i, Model (c i) (s i) (a i)} (hM : Tame T h u M) :
    RTame T u (fun i => (M i).Y) :=
  hM.proj.target

lemma fill [T.Law] {I : Type} {u : I → ℝ} {h : V → ℝ}
    {s : I → Finset V} {a : I → Pole V} {X : I → Wide V C} {c : ∀ i, (X i).Coords}
    {M : ∀ i, Model (c i) (s i) (a i)} (hM : Tame T h u M) {z}
    (mz : Moderate u z) : SmallPole h u (fun i => fill (s i) (a i) (z i)) :=
  hM.ma.fill hM.ms mz

lemma width [T.Law] {I : Type} {u : I → ℝ} {h : V → ℝ}
    {s : I → Finset V} {a : I → Pole V} {X : I → Wide V C} {c : ∀ i, (X i).Coords}
    {M : ∀ i, Model (c i) (s i) (a i)} (hM : Tame T h u M)
    (x : ∀ i, (M i).Γ.ι) (mx : Moderate u fun i => (M i).Γ.d (x i)) :
    Moderate u fun i => (M i).width (x i) :=
  (hM.mH.int_max mx.int_neg).congr fun i => by rw [(M i).width_eq]

lemma gen [T.Law] {I : Type} {u : I → ℝ} {h : V → ℝ}
    {s : I → Finset V} {a : I → Pole V} {X : I → Wide V C} {c : ∀ i, (X i).Coords}
    {M : ∀ i, Model (c i) (s i) (a i)} (hM : Tame T h u M)
    (x : ∀ i, (M i).Γ.ι) (mx : Moderate u fun i => (M i).Γ.d (x i)) :
    T.GoodMap u (fun i => (M i).gen (x i)) :=
  hM.generators id (.refl _) x mx

variable [T.Law] {I J : Type} {u u' : I → ℝ} {w : J → ℝ}
  {h : V → ℝ} {s : I → Finset V} {a b : I → Pole V} {X : I → Wide V C}
  {c : ∀ i, (X i).Coords} {M : ∀ i, Model (c i) (s i) (a i)}

variable (hM : Tame T h u M)
include hM

lemma test (r : J → I) (e : Poly w fun j => u (r j)) : Tame T h w (fun j => M (r j)) where
  coords := hM.coords.test r e
  ms := (hM.ms.comp r).mono e
  ma := (hM.ma.comp r).mono e
  mH := (hM.mH.comp r).mono e
  incl := hM.incl.test r e
  ret := hM.ret.test r e
  proj := hM.proj.test r e
  sec := hM.sec.test r e
  generators _ _ p g := hM.generators (fun _ => r (p _)) (g.trans (e.comp p))

lemma reindex (r : J → I) : Tame T h (fun j => u (r j)) (fun j => M (r j)) :=
  hM.test r (.refl _)

lemma mono (e : Poly u' u) : Tame T h u' M :=
  hM.test id e

variable (x : ∀ i, (M i).Γ.ι) (mx : Moderate u fun i => (M i).Γ.d (x i))
include mx

lemma genPole : SmallPole h u (fun i => (M i).genPole (x i)) :=
  hM.fill (hM.width x mx)

lemma coreMap_gen : DSeq.Tame T u (fun i => coreMap ((M i).gen (x i))) :=
  .coreMap (hM.Γ.get x mx) (hM.obj.here.E (hM.genPole x mx) (fun i => (M i).genHigh _)) (hM.gen x mx)

omit mx

lemma embed (mb : SmallPole h u b) (hb : ∀ i, (X i).High (b i))
    (g : ∀ i, Covers (s i) (a i) (b i)) :
    DSeq.Tame T u (fun i => (M i).embed (hb i) (g i)) :=
  (hM.coords.expandAll hM.ms mb hb).comp hM.ret

end Tame
end Model

/-! ## Template and construction goal -/

abbrev shellLayout (X : Wide V C) (s : Finset V) (a : Pole V) (hs : s.Nonempty)
    (coreY : C) : Layout X s a where
  nonempty := hs
  H := radius X s a
  pos := radius_pos ..
  high := radius_high X a hs
  low := radius_low X a hs
  Γobj := Option.rec (X.E (fill s a (radius X s a))) (fun i => (X.LA s).obj i.1)
  Yobj := Option.rec coreY (fun i => (X.LA s).obj i.1)
  Γ_some _ := rfl
  Y_some _ := rfl

namespace Model

variable {X : Wide V C}

structure Shell (c : X.Coords) (s : Finset V) (a : Pole V) (hs : s.Nonempty) where
  coreY : C
  content : Content c (shellLayout X s a hs coreY)
  gen_none : content.gen none = 𝟙 _

variable {c : X.Coords} {s : Finset V} {a : Pole V} {hs : s.Nonempty}

abbrev Shell.model (S : Shell c s a hs) : Model c s a :=
  ⟨_,S.content⟩

lemma Shell.embed_none (S : Shell c s a hs) :
    S.model.embed S.model.high (covers_fill ..) = S.model.Γ.ιCore none := by
  have h : S.model.gen none = 𝟙 _ := S.gen_none
  have e := S.model.gen_embed none
  rw [h,coreMap_id,Category.id_comp] at e
  exact e

/-- Conclusion of the Laurent model construction, uniform wrt every tame system. -/
structure Builder (V : Type) (C : Type u₀) [Category.{v} C] [Preadditive C]
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] (P : Pack C) where
  build {X : Wide V C} (c : X.Coords) (F : X.Frame) (s : Finset V) (a : Pole V) (hs : s.Nonempty) :
    Shell c s a hs
  tame {T : TameSys C} [T.Law] [T.Packs P]
    {h : V → ℝ} {I : Type} {u : I → ℝ} {X : I → Wide V C}
    {c : ∀ i, (X i).Coords} {F : ∀ i, (X i).Frame} {s : I → Finset V} {a : I → Pole V}
    (hc : Coords.Tame T h u c) (hF : Frame.Tame T h u F)
    (ms : SmallSet h u s) (ma : SmallPole h u a) (hs : ∀ i, (s i).Nonempty) :
    Tame T h u (fun i => (build (c i) (F i) (s i) (a i) (hs i)).model)

end Model
end BSD.P4.Laurent

end OAI.NumberTheory.BirchSwinnertonDyer
