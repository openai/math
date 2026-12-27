module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Land.Ink.InkPic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Units
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Coloring

/-!
# Pic as H¹ of units

The transition functions of a line bundle form a Čech 1-cocycle
with values in the unit sheaf. Its class `hue` identifies Pic with
H¹ of that sheaf. Compatibility with pullback is `pb_hue`.
-/

/-!
## Picard groups of discrete lands
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Moon

namespace Land
open CategoryTheory AlgebraicGeometry Common
variable {X : Land}

private lemma pic_zero_of_affine (x : X.absolute.Arg)
    [Finite (MaximalSpectrum x)] (d : X.scm ⟶ Spec (.of x)) (e : d ≫ x.x = 𝟙 _)
    (p : X.Pic) : p = 0 := by
  induction p using Sch.Pics.induction with
  | _ L =>
    have h : EtCov (𝟙 X) := ⟨Et.id _,fun z => ⟨z,rfl⟩⟩
    have : Module.Free x (L.modAt x) := inferInstance
    obtain ⟨f⟩ := Module.Invertible.free_iff_linearEquiv.mp this
    let r := Ink.recipeAlong h L x d (by rw [e,id_scm]) (.ofEquiv f.symm)
    obtain ⟨z,hz⟩ := Ink.code_surjective h r.weight
    rw [← Ctx.Code.cl_weight r, ← hz, ← Ink.cl_def]
    have eq : z = 0 := by
      apply Ink.ext
      intro _ a b k
      have : a = b := k
      subst b
      simp
    rw [eq,map_zero]

lemma pic_zero_of_discrete [DiscreteTopology X.scm] (p : X.Pic) : p = 0 := by
  have : Finite X.scm := finite_of_compact_of_discrete
  let x : X.absolute.Arg := .of (f := algebraMap ℤ X.Sec) X.scm.isoSpec.inv
  have : Finite (PrimeSpectrum x) :=
    Finite.of_injective X.scm.isoSpec.inv X.scm.isoSpec.inv.homeomorph.injective
  have : Finite (MaximalSpectrum x) := Finite.of_injective _ MaximalSpectrum.toPrimeSpectrum_injective
  exact pic_zero_of_affine x X.scm.isoSpec.hom X.scm.isoSpec.hom_inv_id p

lemma pic_zero_of_et_field {K : Type} [Field K] [Countable K] {f : X ⟶ spec K} (h : Et f)
    (p : X.Pic) : p = 0 := by
  have : LocallyQuasiFinite f.scm := h.lqf
  have : DiscreteTopology X.scm :=
    isDiscrete_univ_iff.mp (f.scm.isDiscrete_preimage (isDiscrete_univ_iff.mpr
      (inferInstanceAs (DiscreteTopology (Spec (.of K))))))
  exact pic_zero_of_discrete p

end Land
end BSD.Moon

/-!
## Picard classes in degree one
-/

namespace BSD.Moon

namespace Box
open CategoryTheory Land Plate

variable {X Y Z X' Y' : Land} {f : Y ⟶ X}

namespace Tie

lemma app_swap (t : (Gm X).Tie f) (g : Z ⟶ X) (a b : Z ⟶ Y) (ha : a ≫ f = g)
    (hb : b ≫ f = g) :
    gmUnit (b ≫ f) (t.ap _ _ _ (ha.trans hb.symm) rfl) =
    gmUnit g (t.ap g a b ha hb) := by cases hb; rfl

/-- Read a Čech cocycle for the units as a transition function. -/
def ink : (Gm X).Tie f →+ Ink f where
  toFun t := {
    app := fun _ _ h => gmUnit _ (t.ap _ _ _ h rfl)
    naturality := by intros; rw [← gmUnit_res,t.res]; rfl
    cocycle := by
      intro _ a b c h k
      rw [app_swap t (c ≫ f) a b (h.trans k) k, ← gmUnit_add,t.three]
  }
  map_zero' := Ink.ext (by intros; simp)
  map_add' := fun _ _ => Ink.ext (by intros; simp)

lemma ink_ap (t : (Gm X).Tie f) (g : Z ⟶ X) (a b : Z ⟶ Y)
    (ha : a ≫ f = g) (hb : b ≫ f = g) :
    (ink t).app a b (ha.trans hb.symm) = gmUnit g (t.ap g a b ha hb) :=
  app_swap ..

lemma ink_injective (hf : Et f) : Function.Injective (ink (f := f)) :=
  fun _ _ e => ext_et hf (fun g hg a b ha hb => (gmUnit_bij hg).1 (by
    rw [← ink_ap, ← ink_ap, e]))

lemma ink_δ (s : (pull f (Gm X)).sec) :
    ink (δ _ f s) = Ink.δ f (gmUnit f s) := by
  refine Ink.ext fun a b h => ?_
  rw [ink_ap _ _ _ _ h rfl, δ_ap, gmUnit_sub, gmUnit_restrict, gmUnit_restrict, Ink.δ_app]

lemma ink_base {g : Y' ⟶ X'} {k : Y' ⟶ Y} {l : X' ⟶ X}
    (w : k ≫ f = g ≫ l) (t : (Gm X).Tie f) :
    ink (map (gmMap l) (base w t)) = Ink.restrict k l w (ink t) := by
  refine Ink.ext fun a b h => ?_
  rw [ink_ap _ _ _ _ h rfl, map_ap, gmUnit_map, Ink.restrict_app]
  exact (ink_ap _ _ _ _ (after w h) (after w rfl)).symm

/-- To check a cocycle condition, factor a triple through a triple on an
étale test. -/
private lemma triple (hf : Et f) (g : Z ⟶ X) (a b c : Z ⟶ Y)
    (ha : a ≫ f = g) (hb : b ≫ f = g) (hc : c ≫ f = g) :
    ∃ (T : Land) (d : T ⟶ X), Et d ∧
      ∃ i : Z ⟶ T, i ≫ d = g ∧ ∃ j k l : T ⟶ Y,
        j ≫ f = d ∧ k ≫ f = d ∧ l ≫ f = d ∧
        i ≫ j = a ∧ i ≫ k = b ∧ i ≫ l = c := by
  obtain ⟨P,p,q,hp⟩ := hf.ft.pb f
  obtain ⟨r,rfl,rfl⟩ := hp.exists_lift a b (ha.trans hb.symm)
  obtain ⟨T,l,s,h⟩ := hf.ft.pb (q ≫ f)
  obtain ⟨i,rfl,rfl⟩ := h.exists_lift c r (by rw [hc, ← Category.assoc,hb])
  exact ⟨T,s ≫ q ≫ f,(hf.bc h).comp ((hf.bc hp).comp hf),
    i,hb,s ≫ p,s ≫ q,l,by rw [Category.assoc,hp.w],rfl,h.w,rfl,rfl,rfl⟩

lemma ink_surjective (hf : Et f) : Function.Surjective (ink (f := f)) := by
  intro t
  obtain ⟨P,p,q,h⟩ := hf.ft.pb f
  obtain ⟨s,e⟩ := (gmUnit_bij ((hf.bc h).comp hf)).2 (t.app p q h.w)
  let ap {Z} (g : Z ⟶ X) (a b : Z ⟶ Y) (ha : a ≫ f = g) (hb : b ≫ f = g) :=
    (Gm X).restrict (g := g) (h.lift a b (ha.trans hb.symm))
      (by rw [← Category.assoc,h.lift_snd,hb]) s
  have res {Z} (g : Z ⟶ X) a b ha hb {W} (k : W ⟶ Z) :
      (pull g (Gm X)).res k (ap g a b ha hb) =
        ap (k ≫ g) (k ≫ a) (k ≫ b)
          (by rw [Category.assoc, ha]) (by rw [Category.assoc, hb]) := by
    unfold ap; rw [res_restrict]
    congr 2
    exact h.hom_ext (by simp) (by simp)
  have ok {Z} (g : Z ⟶ X) a b ha hb :
      gmUnit g (ap g a b ha hb) = t.app a b (ha.trans hb.symm) := by
    unfold ap; rw [gmUnit_restrict,e,t.naturality]
    simp
  refine ⟨⟨@ap,@res,?_⟩,?_⟩
  · intro Z g a b c ha hb hc
    obtain ⟨T,d,hd,i,rfl,j,k,l,hj,hk,hl,rfl,rfl,rfl⟩ := triple hf g a b c ha hb hc
    rw [← res _ j k hj hk, ← res _ k l hk hl, ← res _ j l hj hl]
    refine (map_add ((pull d (Gm X)).res i) (ap d j k hj hk) (ap d k l hk hl)).symm.trans
      (congrArg ((pull d (Gm X)).res i) ?_)
    apply (gmUnit_bij hd).1
    rw [gmUnit_add,ok d j k hj hk, ok d k l hk hl, ok d j l hj hl,t.cocycle]
  · exact Ink.ext (fun a b ha => ok _ a b ha rfl)

/-- Read a transition function as a Čech cocycle. -/
def wet (hf : Et f) : Ink f ≃+ (Gm X).Tie f :=
  (AddEquiv.ofBijective ink ⟨ink_injective hf,ink_surjective hf⟩).symm

lemma ink_wet (hf : Et f) (p : Ink f) : ink (wet hf p) = p :=
  (wet hf).symm_apply_apply p

lemma wet_ink (hf : Et f) (t : (Gm X).Tie f) : wet hf (ink t) = t :=
  (wet hf).apply_symm_apply t

lemma coboundary_wet (hf : Et f) (p : Ink f) :
    (∃ s, δ _ _ s = wet hf p) ↔ ∃ u, Ink.δ f u = p := by
  constructor
  · rintro ⟨s,e⟩; exact ⟨_,by rw [← ink_δ s,e,ink_wet]⟩
  · rintro ⟨u,rfl⟩
    obtain ⟨s,rfl⟩ := (gmUnit_bij hf).2 u
    exact ⟨s,by rw [← ink_δ s,wet_ink]⟩

abbrev ColorGroup (X) : AddSubgroup (constant X ℤ ⟶ Gm X) :=
  ((constant X ℤ).D (Gm X)).slice 1

def draw (hf : EtCov f) : Ink f →+ ColorGroup X :=
  (((cl (single_Gm X) hf.et hf.surj).comp (wet hf.et).toAddMonoidHom)).codRestrict _
    (fun p => deg_cl _ _ _ (wet _ p))

lemma draw_nat (hf : EtCov f) {g : Y' ⟶ X'} (hg : EtCov g) {k : Y' ⟶ Y} {l : X' ⟶ X}
    (w : k ≫ f = g ≫ l) (p : Ink f) :
    pb l (draw hf p).val ≫ dcl (gmMap l) = (draw hg (Ink.restrict k l w p)).val := by
  refine (cl_natural (single_Gm X) hf.et hf.surj (single_Gm X') hg.et hg.surj
    w (closed_gmMap l) (wet hf.et p)).trans (congrArg _ ?_)
  apply ink_injective hg.et
  rw [ink_base,ink_wet]
  exact (ink_wet _ _).symm

def presentation (X : Land) : Ink.Presentation X (ColorGroup X) where
  val := draw
  refine hf hg i e p := Subtype.ext (by
    rw [← draw_nat hf hg, id_pb, gmMap_id]
    change (draw hf p).val ≫ dcl (rid (Gm X)) = (draw hf p).val
    rw [dcl_rid, Category.comp_id])
  exact hf p := by
    rw [← coboundary_wet hf.et, ← cl_zero (single_Gm X) hf.et hf.surj, Subtype.ext_iff]
    rfl
  surj z := by
    obtain ⟨Y,f,hf,hs,t,e⟩ := cl_surj (single_Gm X) (z := z.val) z.property
    obtain ⟨p,rfl⟩ := (wet hf).surjective t
    exact ⟨Y,f,⟨hf,hs⟩,p,Subtype.ext e⟩

def color (X : Land) : X.Pic ≃+ ColorGroup X :=
  (Ink.comparePic (presentation X)).choose

end Tie

/-- Picard classes realize as degree-one classes with coefficients
in the multiplicative group. -/
def hue : X.Pic →+ (constant X ℤ ⟶ Gm X) :=
  (Tie.ColorGroup X).subtype.comp (Tie.color X).toAddMonoidHom

theorem deg_hue (L : X.Pic) : Deg 1 (hue L) :=
  (Tie.color X L).property

theorem hue_injective (X : Land) : Function.Injective (hue (X := X)) :=
  fun _ _ e => (Tie.color X).injective (Subtype.ext e)

theorem hue_surj {z : constant X ℤ ⟶ Gm X} (d : Deg 1 z) :
    ∃ L, hue L = z := by
  obtain ⟨L,e⟩ := (Tie.color X).surjective ⟨z,d⟩
  exact ⟨L,congrArg Subtype.val e⟩

theorem hue_cl (hf : EtCov f) (p : Ink f) :
    hue (Ink.cl hf p) = (Tie.draw hf p).val :=
  congrArg Subtype.val ((Ink.comparePic (Tie.presentation X)).choose_spec hf p)

theorem pb_hue (l : X' ⟶ X) (L : X.Pic) :
    pb l (hue L) ≫ dcl (gmMap l) = hue (l.pic L) := by
  obtain ⟨Y,f,hf,p,rfl⟩ := Ink.exists L
  obtain ⟨_,k,g,b⟩ := hf.et.ft.pb l
  rw [hue_cl, ← Ink.cl_restrict hf (hf.bc b) k l b.w, hue_cl]
  exact Tie.draw_nat _ _ _ _

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
