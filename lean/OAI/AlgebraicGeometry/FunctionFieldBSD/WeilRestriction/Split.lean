module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Sheets
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Projection

/-! Weil restriction over split sheets. -/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRes

open Res

variable {X Y T U : Scheme.{0}} {f : Y ⟶ X}
  {R : AGp X} {G : AGp Y} {I : Type}

/-- Sections on a disjoint union. -/
private lemma bijective_coprod {q : U ⟶ Y} {u : I → (T ⟶ Y)}
    (j : I → (T ⟶ U)) (e : ∀ i, j i ≫ q = u i)
    (h : IsColimit (Cofan.mk U j)) :
    Function.Bijective (fun s : Sec G q => fun i => Sec.pull _ (e i) s) := by
  constructor
  · intro s s' l
    exact Sec.ext (h.hom_ext fun i => congrArg Sec.hom (congrFun l i.as))
  · intro x
    let c := Cofan.mk _ fun i => (x i).hom
    refine ⟨⟨h.desc c, h.hom_ext ?_⟩, funext fun i => Sec.ext (h.fac c ⟨i⟩)⟩
    rintro ⟨i⟩
    refine (h.fac_assoc c ⟨i⟩ G.alg.π).trans ?_
    exact (x i).over.trans (e i).symm

private lemma bij_congr {A B : Type} {f g : A → B} (h : Function.Bijective f)
    (e : ∀ a, f a = g a) : Function.Bijective g := funext e ▸ h

variable (r : WeilRes f R G) {t : T ⟶ X} {u : I → (T ⟶ Y)}

lemma bijective_sheets [Etale f] (s : Sheets f t u)
    (e : ∀ i, 𝟙 _ ≫ t = u i ≫ f) :
    Function.Bijective (fun a : Sec R t => fun i => r.proj (𝟙 _) (e i) a) := by
  let sq := IsPullback.of_hasPullback t f
  let j (i) := pullback.lift _ _ (e i)
  have hf (i) : j i ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst ..
  have hs (i) : j i ≫ pullback.snd _ _ = u i := pullback.lift_snd ..
  obtain ⟨h⟩ := s.coproduct sq j hf hs
  refine bij_congr ((bijective_coprod (G := G) j hs h).comp (r.bijective sq)) ?_
  intro a; funext i
  dsimp only [Function.comp_apply]
  rw [pull_proj, r.proj_congr (hf i)]

lemma bijective_projections [Etale f] (s : Sheets f t u)
    {R' : AGp T} {G' : I → AGp T}
    (c : AGp.Cart t R' R) (d : ∀ i, AGp.Cart (u i) (G' i) G)
    {A : Type} [CommRing A] (z : T.pt A) :
    Function.Bijective
      (fun x : R'.pt z => fun i => (r.projection c (d i) (s.over i)).pt z x) := by
  have h : ∀ i, 𝟙 _ ≫ z.hom ≫ t = (z.hom ≫ u i) ≫ f := by
    intro i; rw [Category.id_comp, Category.assoc, s.over]
  have h1 := (r.bijective_sheets (s.comp z.hom) h).comp
    ((Sec.cart c rfl).bijective.comp (Sec.ofPt (q := z)).bijective)
  have h2 := Function.Bijective.piMap (fun i =>
    ((Sec.cart (d i) rfl).bijective.comp (Sec.ofPt (q := z)).bijective))
  refine (h2.of_comp_iff' _).mp (bij_congr h1 ?_)
  intro x; funext i
  dsimp only [Function.comp_apply, Pi.map]
  rw [ofPt_map, projection_map]

end OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRes
