module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Beacon.Beam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Up.UpSat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers

/-!
# Beacon on the actual panels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Raw.Beacon
open SharedCat
variable {J : Finset ℝ}

open Opposite Common P4 Wide
variable {C : Context} {X : Subsets J ⥤ Wide (Place ℚ) (Curr C)}
variable (h : Static X)

/-- Cube on actual panel. -/
abbrev actual (p : Panel) : Subsets J ⥤ Curr C where
  obj s := p.obj (X.obj s)
  map f := p.map _ (p.ready (h.fits f))
  map_id s := (p.congr_map (X.map_id s) _).trans (p.map_id _)
  map_comp f g := (p.congr_map (X.map_comp f g) _).trans
    (Panel.map_map (p.ready (h.fits f)) (p.ready (h.fits g))).symm

section
variable (S : Finset Nat.Primes) (v : SPlace ℚ S)

def actLoc : actual h (.mero S) ⟶ actual h (.laur v.val) where
  app s := (X.obj s).loc _ v.val
  naturality _ _ f := (X.map f).mapM_loc ((h.fits f).integral _) _

def actQuo : actual h (.laur v.val) ⟶ actual h (.prin S) where
  app s := component (X.obj s) v
  naturality _ _ f := (component_map _ ((h.fits f).integral _) v).symm

def actPost (a : Range X S) : h.E a.val a.property.1 ⟶ actual h (.mero S) where
  app s := (X.obj s).ofE _ (a.property.1 s) a.property.2.allowed
  naturality _ _ f := ((X.map f).ofE_mapM
    ((h.fits f).integral _) _ _ _ _ ((h.fits f).refl _)).symm

lemma actSES : RowSES (actLoc h S) (actQuo h S) := by
  refine .of_app fun s => ?_
  let W := X.obj s
  let f (v : SPlace ℚ S) := W.loc (Splaces ℚ S) v.val
  let g (v : SPlace ℚ S) := component W v
  change RowSES f g
  let p := adeleParts W S
  have i : p.lift f = W.diag (Splaces ℚ S) :=
    p.π_ext fun v => (p.lift_π _ _).trans (W.diag_π _ v).symm
  have q : p.desc g = cokernel.π (W.diag (Splaces ℚ S)) :=
    p.ι_ext fun v => p.ι_desc _ _
  exact .of p (by rw [i,q]; exact .cokernel _)

end

section
variable (v : Place ℚ) (d : ℝ)

def actInlet : actual h (.jet v d) ⟶ actual h (.laur v) where
  app s := ((X.obj s).band v).jetι d
  naturality _ _ f := (((X.map f).localMap v).jetι_mapL ((h.fits f v).refl d)).symm

def actProj (l : ℝ) : actual h (.jet v d) ⟶ h.B v d l where
  app s := ((X.obj s).band v).jetπ d l
  naturality _ _ f := ((X.map f).localMap v).mapJ_π _ ((h.fits f v).refl l)

/-- Tower of band cubes. -/
abbrev mast : ℝᵒᵖ ⥤ (Subsets J ⥤ Curr C) where
  obj l := h.B v d l.unop
  map f := h.tr v le_rfl (leOfHom f.unop)
  map_id _ := h.tr_refl ..
  map_comp _ _ := (h.tr_tr ..).symm

abbrev actMast : Cone (mast h v d) :=
  Cone.mk (actual h (.jet v d)) {
    app l := actProj h v d l.unop
    naturality _ _ f := (Category.id_comp _).trans
      (NatTrans.ext (funext fun s =>
        (((X.obj s).band v).jetπ_tr _ (leOfHom f.unop)).symm)) }

lemma signal_ray {A : Type*} [Category* A] [Abelian A]
    [HasCountableLimits A] [CountableAB4Star A] [Replete A]
    {D : ℝᵒᵖ ⥤ Subsets J ⥤ A} {c : Cone D} (t : IsLimit c)
    (e : ∀ i s, Epi ((c.π.app i).app s))
    (p : ∀ i, Signal (D.obj i)) : Signal c.pt := by
  have m : Monotone (fun n : ℕ => (n:ℝ)) := fun _ _ h => Nat.cast_le.mpr h
  have : m.functor.Final := m.final_functor_iff.mpr fun l => by
    obtain ⟨n,w⟩ := exists_nat_gt l
    exact ⟨n,w.le⟩
  let F := m.functor.op
  exact signal_replete (c := c.whisker F)
    ((Functor.Initial.isLimitWhiskerEquiv F c).symm t)
    (fun n => (NatTrans.epi_iff_epi_app (c.π.app (F.obj n))).mpr (e (F.obj n)))
    (fun n => p (F.obj n))

def actMast_limit : IsLimit (actMast h v d) :=
  evaluationJointlyReflectsLimits _
    (fun s => ((X.obj s).band v).jetIsLimit d)

lemma signal_jet (p : Light h) : Signal (actual h (.jet v d)) :=
  signal_ray (c := actMast h v d) (actMast_limit h v d)
    (fun l s => inferInstanceAs (Epi (((X.obj s).band v).jetπ d l.unop)))
    (fun l => p.band v d l.unop)

end

abbrev actCourse : Course h (𝟭 _) (actual h) where
  loc := actLoc h
  quo := actQuo h
  ses := actSES h
  inlet v d := actInlet h v d.unop
  post := actPost h
  proj := actProj h
  view _ a v s := (X.obj s).jetRead v.val (a.property.1 s) le_rfl
  commute _ _ v s := (X.obj s).ofE_loc _ _ _ v.val le_rfl
  reading _ _ _ _ s := (X.obj s).jetRead_π ..
  laur v := Reach.of_app fun s =>
    Reach.of_isColimit ((X.obj s).band v).laurIsColimit
      (fun l => inferInstanceAs (Mono (((X.obj s).band v).jetι l.unop)))
  mero S := Reach.of_app fun s =>
    (Reach.of_isColimit ((X.obj s).openIsColimit (Splaces ℚ S))
      (fun a => inferInstanceAs (Mono ((X.obj s).ofE _ a.property.1 a.property.2.allowed)))).final
      (Range.openAt s)

lemma Light.actual {h : Static X} (p : Light h) (q) : Signal (actual h q) :=
  (actCourse h).signal p (fun _ _ => signal_jet h _ _ p) q

end BSD.P3.Raw.Beacon

end OAI.NumberTheory.BirchSwinnertonDyer
