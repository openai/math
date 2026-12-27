module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BaseEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Class
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PathsSpec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Single
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.ClassOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Arrows

/-! # Base change along a rectangle of rings -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory


open Common Sch Mesh Cord
open scoped Common.Analytic

variable {k k' R R' V V' : Type}
variable [CommRing k] [CommRing k'] [CommRing R] [CommRing R']
variable {a : k →+* R} {a' : k' →+* R'} {σ : k →+* k'}

theorem Cord.Hom.twistAcross {G G' : Mesh} {X : Cord G} {Y : Cord G'} {j : G'.Map G} {f}
    (hf : (X.restrict j).Hom Y f) (m : ℤ) :
    ((X.twist m).restrict j).Hom (Y.twist m) f :=
  (hf.twist m).comp (over_restrict_twist X j m)

/-- A square of ring maps. -/
structure BaseRect (a : k →+* R) (a' : k' →+* R') (σ : k →+* k') where
  ρ : R →+* R'
  comm : ρ.comp a = a'.comp σ

namespace BaseRect

variable (q : BaseRect a a' σ) (ha : a.Smooth) (ha' : a'.Smooth)
variable {e : k →+* ℂ} {e' : k' →+* ℂ} (p : e'.comp σ = e)
variable (b : V → k →+* Qbar) (b' : V' → k' →+* Qbar)
  (j : V' → V) (h : ∀ v, (b' v).comp σ = b (j v))


variable {A : Type} [CommRing A]

/-- Underlying point map. -/
def go {r : k →+* A} {r' : k' →+* A} (p : r'.comp σ = r)
    (x : (spec a').pt r') : (spec a).pt r :=
  ⟨x.1.comp q.ρ, by rw [RingHom.comp_assoc, q.comm, ← RingHom.comp_assoc, x.2, p]⟩

def goHom : spec a' ⟶ (spec a).bc σ where
  app _ := q.go rfl
  naturality := by intros; rfl

def base : QP.spec a' ha' ⟶ (QP.spec a ha).bc σ :=
  ⟨q.goHom⟩


theorem continuous_go : Continuous (q.go p) := by
  subst e
  exact q.goHom.continuous_app e'

/-- Pullback in H¹. -/
abbrev pullBase := (Sing.bPull (q.continuous_go p) ℚ).sliceQ 1

theorem pullBase_eq {r : k →+* Qbar} {r' : k' →+* Qbar} (hr : r'.comp σ = r) :
    q.pullBase (congrArg arch hr) =
      (q.base ha ha').pullHOne (arch r') ∘ₗ
        (Sing.ribbonN ((QP.spec a ha).seam σ hr) 1).toLinearMap := by
  subst r
  have h := congrArg (fun u => DG.Hom.sliceQ u 1)
    (Sing.bPull_comp (f := q.go (r':=arch r') rfl) continuous_id (q.continuous_go rfl) ℚ)
  unfold QP.seam
  rw [QP.ptTransport_rfl]
  exact h

/-- Total spaces map over the rectangle. -/
def totalNat :
    QP.baseChange q.ρ ⋙ QP.restrictFunctor a' ha' ⟶
      QP.restrictFunctor a ha ⋙ QP.baseChange σ where
  app _ := ⟨{
    app := fun _ x => ⟨q.go rfl x.1, x.2⟩
    naturality := by intros; rfl
  }⟩
  naturality _ _ _ := rfl

variable (D : Dia (QP R))

abbrev totalArrow :
    (D.bc q.ρ).restrict a' ha' ⟶ᵈ (D.restrict a ha).bc σ :=
  D.nat (q.totalNat ha ha')


local notation "s" => Param.spec a e
local notation "s'" => Param.spec a' e'
local notation "D'" => Dia.bc D (ρ q)

def goTotalNat :
    QP.baseChange q.ρ ⋙ QP.totalFunctor s' ⟶ QP.totalFunctor s where
  app X := TopCat.ofHom ⟨fun x => ⟨q.go p x.1,x.2⟩, by
    apply (X.space.topPB_backTotal s).continuous
    · exact X.space.continuous_backTotal ((s').pre q.ρ)
    · exact (q.continuous_go p).comp ((X.bc q.ρ).space.continuous_projTotal s')⟩
  naturality _ _ _ := rfl

abbrev goTotal :
    (D').total s' ⟶ᵈ D.total s :=
  D.nat (q.goTotalNat p)


theorem ptIncl_goTotal (x) :
    (D').ptIncl s' x ≫ᵈ q.goTotal p D = D.ptIncl s (q.go p x) :=
  (D.nat_comp (Functor.whiskerLeft (QP.baseChange q.ρ) (QP.ptIncl s' x))
    (q.goTotalNat p)).symm

theorem over_goTotal :
    (((D').baseLand s').post (TopCat.ofHom ⟨_,q.continuous_go p⟩)).Over
      (D.baseLand s) (q.goTotal p D) :=
  D.land_nat (q.goTotalNat p) fun _ => rfl

abbrev pullTotal := (q.goTotal p D).B ℚ

theorem pullTotal_baseCup (x y) :
    q.pullTotal p D (D.baseCup s x y) =
      (D').baseCup s' (Sing.bPull (q.continuous_go p) ℚ x) (q.pullTotal p D y) :=
  ((q.over_goTotal p D).bAct₀ x y).trans (Dia.Land.bAct_post ..)

theorem toFiber_pullTotal (x y) :
    (D').toFiber s' ℚ x (q.pullTotal p D y) = D.toFiber s ℚ (q.go p x) y := by
  have h := congrArg (fun i => Dia.Hom.ev i (Sing ℚ) y) (q.ptIncl_goTotal p D x)
  rw [Dia.Hom.ev_post] at h
  exact h


/-- Criterion for a cross-base map on cohomology. -/
private theorem cord_of_map {X : Dia (QP k)} {Y : Dia (QP k')}
    (f : Y ⟶ᵈ X.bc σ)
    (g : ∀ {e} {e' : k' →+* ℂ}, e'.comp σ = e → (Y.pt e' ⟶ᵈ X.pt e))
    (hg : ∀ e', f.pt e' = g rfl) :
    ((X.cord b).restrict (along b' b σ j h)).Hom (Y.cord b')
      (fun v => ((g (congrArg arch (h v))).B ℚ).overQ) := by
  have hh {r} {r' : k' →+* Qbar} (hr : r'.comp σ = r) :
      f.pt (arch r') ≫ᵈ (X.seam σ hr).hom = g (congrArg arch hr) := by
    subst r
    rw [X.seam_rfl]
    exact (Dia.Hom.post_id _).trans (hg _)
  apply ((f.cord_B b').comp (X.cord_along σ b' b j h)).congr_apply
  intro v x
  have u := congrArg (fun t => Dia.Hom.ev t (Sing ℚ) x) (hh (h v))
  rw [Dia.Hom.ev_post] at u
  exact u

theorem cord_pullTotal :
    ((D.cordTotal a ha b).restrict (along b' b σ j h)).Hom ((D').cordTotal a' ha' b')
      (fun v => (q.pullTotal (congrArg arch (h v)) D).overQ) :=
  cord_of_map b b' j h (q.totalArrow ha ha' D) (fun p => q.goTotal p D) (fun _ => rfl)


theorem cord_pullTotal_slice (i n : ℤ) :
    (((D.cordTotalN a ha b i).twist n).restrict (along b' b σ j h)).Hom
      (((D').cordTotalN a' ha' b' i).twist n)
      (fun v => (q.pullTotal (congrArg arch (h v)) D).sliceQ i) :=
  (((D.cordTotalKit a ha b).restrict (along b' b σ j h)).sliceQ
    ((D').cordTotalKit a' ha' b') _ (q.cord_pullTotal ha ha' b b' j h D) i).twistAcross (X := D.cordTotalN a ha b i) n

variable {D}

include p in
theorem threaded (t : D.Threaded s) : (D').Threaded s' :=
  (t.of_map ((s').pre q.ρ) (q.go p) (.id _) (fun _ => rfl)
    (q.continuous_go p) continuous_id).bc _ _

lemma toFiber_pullTotal_slice (i) (x : (spec a').pt e') (z) :
    ((D').toFiber s' ℚ x).sliceQ i ((q.pullTotal p D).sliceQ i z) =
    (D.toFiber s ℚ (q.go p x)).sliceQ i z :=
  Subtype.ext (q.toFiber_pullTotal p D x z)

variable {ha ha'}

/-- Every cross-base morphism of strict bases arises from a rectangle. -/
theorem exists_base (f : QP.spec a' ha' ⟶ (QP.spec a ha).bc σ) :
    ∃ q : BaseRect a a' σ, q.base ha ha' = f := by
  let x := f.hom.app a' ⟨.id _, rfl⟩
  refine ⟨⟨x.1,x.2⟩, QP.hom_ext (Sch.hom_ext ?_)⟩
  intro _ _ _ y
  exact (f.hom.naturality y.1 y.2 ⟨.id _, rfl⟩).symm

end BaseRect
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
