module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Land.InkCode
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CharacterClass

/-!
Presentation of Pic by Čech units cocycles.
Main API `Ink.cl`, `Ink.cl_restrict`, `Ink.cl_zero`, `Ink.exists` and
`Ink.picPresentation`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Moon.Land
open Common

variable {X Y Z V X' Y' : Land} {f : X ⟶ Y} {g : X' ⟶ Y'}
variable {p q : Y.absolute.Arg}

namespace Ink

/-- Class of a units cocycle. -/
def cl (hf : EtCov f) : Ink f →+ Y.Pic where
  toFun z := (code hf z).cl
  map_zero' := by rw [code_zero, Ctx.Code.cl_one]
  map_add' _ _ := by rw [code_add, Ctx.Code.cl_mul]

lemma cl_def (hf : EtCov f) (z : Ink f) :
    cl hf z = (code hf z).cl := rfl

lemma cl_restrict (hf : EtCov f) (hg : EtCov g) (i : X' ⟶ X) (j : Y' ⟶ Y)
    (e : i ≫ f = g ≫ j) (z : Ink f) :
    cl hg (restrict i j e z) = j.pic (cl hf z) := by
  rw [cl_def, code_restrict hf, Ctx.Code.cl_restrict, Ctx.Code.cl_pull]
  rfl

/-! ### Frames of the trivial line -/

variable (hf : EtCov f)

/-- Change the trivial recipe by a unit on X. -/
def changeOne (u : X.Secˣ) : hf.paper.Recipe 1 where
  app s := X.stain s.val u • (Ctx.Recipe.one _).app s
  naturality i s := by rw [hf.stroke_map, stain_map, LineMod.Trans.frame_smul,
    Ctx.Recipe.naturality]

lemma weight_changeOne (u : X.Secˣ) : (changeOne hf u).weight = code hf (δ f u) := by
  refine Ctx.Recipe.weight_eq _ _ (fun p s t => ?_)
  unfold changeOne
  dsimp only
  rw [code_δ_app, ← mul_smul, div_mul_cancel]
  rfl

lemma stain_desc_lift (w : ∀ p, hf.paper p → pˣ)
    (h : ∀ {p q} (i : p ⟶ q) (s : hf.paper p),
      w q (hf.paper.map i s) = Units.map i.φ.toMonoidHom (w p s)) :
    ∃ u : X.Secˣ, ∀ p (s : hf.paper p), X.stain s.val u = w p s := by
  obtain ⟨u, hu⟩ := stain_desc (X := X) (fun x => w _ (hf.selfLift x))
    (fun {x y} i => by
      have hi : hf.paper.map (i.push f.absolute) (hf.selfLift x) = hf.selfLift y :=
        Subtype.ext i.comm
      rw [← hi, h]; rfl)
  refine ⟨u, ?_⟩
  rintro ⟨A, y⟩ ⟨x, e⟩
  change Spec (.of A) ⟶ X.scm at x
  change x ≫ f.scm = y at e
  subst y
  exact hu ⟨A, x⟩

lemma changeOne_surjective : Function.Surjective (changeOne hf) := by
  intro v
  let o := Ctx.Recipe.one hf.paper
  obtain ⟨u, hu⟩ := stain_desc_lift hf (fun _ s => (v.app s).ratio (o.app s))
    (fun i s => Eq.symm <| (LineMod.Frame.eq_ratio_iff ..).mpr (by
      rw [← v.naturality, ← o.naturality, ← LineMod.Trans.frame_smul, LineMod.Frame.ratio_smul]))
  exact ⟨u, Ctx.Recipe.ext (fun p s => (LineMod.Frame.eq_ratio_iff ..).mp (hu p s))⟩

@[simp] lemma cl_δ (u : X.Secˣ) : cl hf (δ f u) = 0 := by
  rw [cl_def, ← weight_changeOne, Ctx.Code.cl_weight]; rfl

lemma cl_zero (z : Ink f) : cl hf z = 0 ↔ ∃ u, δ f u = z := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := (code hf z).exists_recipe (L := 1) h
    obtain ⟨u, rfl⟩ := changeOne_surjective hf v
    exact ⟨u, code_injective hf (by rw [← weight_changeOne]; exact hv)⟩
  · rintro ⟨u, rfl⟩; exact cl_δ hf u

/-! ### Every line bundle has a trivialization on some cover

Take an affine atlas trivializing the line, so we have a (possibly infinite)
sum of probes of the frame bundle forming an étale cover downstairs.
Using quasi-compactness, refine by a single probe.
-/

open Limits in
lemma single_frame {R : Type} [CommRing R] {S : Sch R} [CompactSpace S.scheme.left]
    (L : LineBundle S) :
    ∃ (x : S.Arg), Etale (S.probe x.x) ∧ Surjective (S.probe x.x) ∧
      Nonempty (L.modAt x).Frame := by
  obtain ⟨I, c, hc, h⟩ := L.exists_frame_atlas
  let x (i : I) : L.frames.pt (c i).a := ⟨(c i).pt, (h i).some⟩
  let T (i : I) := Spec (.of (c i).S)
  let a := Sigma.desc fun i => S.probe (c i).pt
  let b := Sigma.desc fun i => L.frames.probe (x i)
  have be : b ≫ L.framesProj.scheme.left = a := by
    unfold b a
    ext1
    rw [← Category.assoc, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc, ← Sch.probe_app]
    rfl
  have : Etale a := IsZariskiLocalAtSource.sigmaDesc (fun _ => inferInstance)
  have : Surjective a := by
    refine ⟨fun s => ?_⟩
    obtain ⟨i, t, ht⟩ := hc s
    exact ⟨Sigma.ι T i t, by unfold a T; rw [← Scheme.Hom.comp_apply, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc]; exact ht⟩
  obtain ⟨A, u, he, hs⟩ := LocalLift.refine_affine (@Etale) a inferInstance (.inr a.isOpenMap)
  obtain ⟨k, v, hv⟩ := Sch.exists_probe (u ≫ b)
  have vu : S.probe (L.framesProj.app k v) = u ≫ a := by
    rw [Sch.probe_app, hv, Category.assoc, be]
  rw [← vu] at he hs
  exact ⟨.of (L.framesProj.app k v), he, hs, ⟨v.frame⟩⟩

def alongLift (x : Y.absolute.Arg) (d : X.scm ⟶ Spec (.of x)) (hd : d ≫ x.x = f.scm)
    (s : hf.paper p) : x ⟶ p where
  base := ⟨spPreimage (s.val ≫ d), Subsingleton.elim _ _⟩
  comm := by
    change spMap (spPreimage _) ≫ x.x = p.x
    rw [spMap_spPreimage, Category.assoc, hd, hf.stroke]

lemma alongLift_map (x : Y.absolute.Arg) (d : X.scm ⟶ Spec (.of x)) (hd : d ≫ x.x = f.scm)
    (i : p ⟶ q) (s : hf.paper p) :
    alongLift hf x d hd (hf.paper.map i s) = alongLift hf x d hd s ≫ i :=
  Sch.Arg.hom_ext (spMap_injective (by
    change spMap (spPreimage _) = spMap (i.φ.comp (spPreimage _))
    rw [spMap_comp, spMap_spPreimage, spMap_spPreimage, hf.stroke_map, Category.assoc]))

def recipeAlong (L : LineBundle Y.absolute) (x : Y.absolute.Arg)
    (d : X.scm ⟶ Spec (.of x)) (hd : d ≫ x.x = f.scm)
    (e : (L.modAt x).Frame) : hf.paper.Recipe L where
  app s := (L.transport (alongLift hf x d hd s)).frame e
  naturality i s := by
    rw [alongLift_map]
    exact LineMod.Frame.ext (L.transport_transport _ _ e.val)

lemma cover_recipe (L : LineBundle Y.absolute) :
    ∃ (X : Land) (f : X ⟶ Y) (hf : EtCov f), Nonempty (hf.paper.Recipe L) := by
  have := QuasiCompact.compactSpace_of_compactSpace Y.absoluteIso.hom
  obtain ⟨x, he, hs, ⟨e⟩⟩ := single_frame L
  let y : Spec (.of x) ⟶ Y.scm := x.x
  have : Etale y := by unfold y; rw [← absoluteIso_probe x.x]; infer_instance
  have : Surjective y := by unfold y; rw [← absoluteIso_probe x.x]; infer_instance
  have := quasiCompact_of_compactSpace y
  let f : Y.over y ⟶ Y := arrow y
  have hf : EtCov f := by
    have ef : Et f := by unfold Et f; rw [arrow_scm]; exact ‹Etale y›
    refine ⟨ef, fun z => (ef.ft.mem_range z).mpr ?_⟩
    rw [arrow_scm]
    exact y.surjective _
  exact ⟨_, f, hf, ⟨recipeAlong hf L x (𝟙 _) (by rw [arrow_scm, Category.id_comp]) e⟩⟩

lemma «exists» (x : Y.Pic) :
    ∃ (X : Land) (f : X ⟶ Y) (hf : EtCov f) (z : Ink f), cl hf z = x := by
  induction x using Sch.Pics.induction with
  | _ L =>
    obtain ⟨_, _, hf, ⟨u⟩⟩ := cover_recipe L
    obtain ⟨z, hz⟩ := code_surjective hf u.weight
    exact ⟨_, _, hf, z, by rw [cl_def, hz, Ctx.Code.cl_weight]⟩

def picPresentation (Y : Land) : Presentation Y Y.Pic where
  val := cl
  refine hf hg i e z := by rw [cl_restrict hf, id_pic]
  exact := cl_zero
  surj := «exists»

/-- Identify any group with this presentation. -/
lemma comparePic {H : Type*} [AddCommGroup H] (Q : Presentation Y H) :
    ∃ e : Y.Pic ≃+ H, ∀ {X : Land} {f : X ⟶ Y} (hf : EtCov f) (z : Ink f),
      e (cl hf z) = Q.val hf z := (picPresentation Y).compare Q

end Ink
end BSD.Moon.Land

end OAI.NumberTheory.BirchSwinnertonDyer
