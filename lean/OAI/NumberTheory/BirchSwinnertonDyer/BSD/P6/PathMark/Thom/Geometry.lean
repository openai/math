module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.ProjPlots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Projectivization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Matrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VI


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common CategoryTheory

namespace BSD.P6.PathMark.Thom

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth) (r : ℕ)

/-! ### The pair over ℚ -/

abbrev B0 := QP.ps ℚ (Fin (k+1))
abbrev L0 : VB (B0 k) := VB.psHyper _
abbrev V0 := VB.free (B0 k) (Fin r)
abbrev E0 := (V0 k r).prod (L0 k)

abbrev projB : (L0 k).Proj := VB.Proj.refl (VB.ps_rank _)
abbrev projH : (V0 k r).Proj := VB.proj _
abbrev projQ : (E0 k r).Proj := VB.proj _

abbrev H0 := (projH k r).space
abbrev Q0 := (projQ k r).space
abbrev bH0 : H0 k r ⟶ B0 k := (projH k r).π
abbrev bQ0 : Q0 k r ⟶ B0 k := (projQ k r).π

abbrev LH0 := (projH k r).hyper
abbrev LQ0 := (projQ k r).hyper

lemma surj_fst : VB.Surj (VB.fst (V0 k r) (L0 k)) := fun _ x => ⟨(x,0), rfl⟩
lemma surj_snd : VB.Surj (VB.snd (V0 k r) (L0 k)) := fun _ x => ⟨(0,x), rfl⟩

/-- Hyperplane. -/
def hyp0 : H0 k r ⟶ Q0 k r :=
  (projH k r).along (projQ k r) (surj_fst k r)

/-- Opposite section. -/
def sec0 : B0 k ⟶ Q0 k r :=
  (projB k).along (projQ k r) (surj_snd k r)

lemma along_hyp0 : (projH k r).Along (projQ k r) (VB.fst _ _) (hyp0 k r) :=
  (projH k r).along_spec (projQ k r) (surj_fst k r)

lemma along_sec0 : (projB k).Along (projQ k r) (VB.snd _ _) (sec0 k r) :=
  (projB k).along_spec (projQ k r) (surj_snd k r)

lemma hyp0_bQ0 : hyp0 k r ≫ bQ0 k r = bH0 k r := (along_hyp0 k r).base
lemma sec0_bQ0 : sec0 k r ≫ bQ0 k r = 𝟙 _ := (along_sec0 k r).base

def isoHyp0 : (LQ0 k r).pull (hyp0 k r) ≅ LH0 k r := (along_hyp0 k r).shows.iso.symm
def isoSec0 : (LQ0 k r).pull (sec0 k r) ≅ L0 k := (along_sec0 k r).shows.iso.symm

/-! ### Matrix action -/

abbrev B := (B0 k).bc a
abbrev B' := (B k a).restrict a ha
abbrev oB := (B0 k).restrictCounit a ha
abbrev L' := (L0 k).pull (oB k a ha)
abbrev V' := (V0 k r).pull (oB k a ha)
abbrev E' := (E0 k r).pull (oB k a ha)

variable {r} {s n : ℕ}
open scoped Matrix

/-- Ordinary (covariant) matrix action. -/
def act (g : Matrix (Fin s) (Fin r) R) : V' k a ha r ⟶ V' k a ha s :=
  (VB.matrix a ha g).pull ((B k a).projRestrict a ha)

lemma act_one : act k a ha (1 : Matrix (Fin r) (Fin r) R) = 𝟙 _ :=
  congrArg (VB.Hom.pull · ((B k a).projRestrict a ha)) (VB.matrix_one a ha _)

lemma act_mul (g : Matrix (Fin n) (Fin s) R) (h : Matrix (Fin s) (Fin r) R) :
    act k a ha (g * h) = act k a ha h ≫ act k a ha g :=
  congrArg (VB.Hom.pull · ((B k a).projRestrict a ha)) (VB.matrix_mul a ha g h)

/-! ### Equivariant bundles at fixed rank -/

open Functor

abbrev Bfun (R : Type) [CommRing R] (r : ℕ) := SingleObj (Matrix (Fin r) (Fin r) R)ˣ

variable (r)
abbrev BT := (const (Bfun R r)).obj (B' k a ha)
abbrev projBT : BT k a ha r ⟶ (const _).obj (QP.spec a ha) :=
  (const _).map ((B k a).projRestrict a ha)
abbrev oBT : BT k a ha r ⟶ (const _).obj (B0 k) := (const _).map (oB k a ha)

@[instance_reducible]
def V : VRep (BT k a ha r) := (VRep.matrix a ha r).pull (projBT k a ha r)

@[instance_reducible]
def L : VRep (BT k a ha r) := (VRep.psHyper _ _).pull (oBT k a ha r)

abbrev E := (V k a ha r).prod (L k a ha r)

lemma rank_V : (V k a ha r).Rank r := (VRep.matrix_rank a ha r).pull _
lemma rank_L : (L k a ha r).Rank 1 := (VRep.ps_rank _ _).pull _
lemma rank_E : (E k a ha r).Rank (r+1) := (rank_V k a ha r).prod (rank_L k a ha r)

variable {r} {i j : Bfun R r}

lemma arrow_L (g : i ⟶ j) : (L k a ha r).arrow g = 𝟙 _ := rfl
lemma arrow_V (g : i ⟶ j) : (V k a ha r).arrow g = act k a ha (Units.val g) := rfl

def actE (g : Matrix (Fin s) (Fin r) R) : E' k a ha r ⟶ E' k a ha s :=
  (act k a ha g).prod (𝟙 (L' k a ha))

lemma arrow_E (g : i ⟶ j) : (E k a ha r).arrow g = actE k a ha (Units.val g) := rfl

lemma actE_one : actE k a ha (1 : Matrix (Fin r) (Fin r) R) = 𝟙 _ := by
  rw [actE,act_one]; rfl

lemma actE_mul (g : Matrix (Fin n) (Fin s) R) (h : Matrix (Fin s) (Fin r) R) :
    actE k a ha (g * h) = actE k a ha h ≫ actE k a ha g := by
  rw [actE,act_mul]; rfl

/-! ### From matrix action to VI functor -/

variable {x y : VI R}

/-- Package an ordinary covariant matrix action on a sequence of bundles
over a base-changed space. -/
structure Action {Z : QP ℚ} (F : ℕ → VB Z) where
  on {m n : ℕ} : Matrix (Fin m) (Fin n) R →
    ((F n).pull (Z.restrictCounit a ha) ⟶ (F m).pull (Z.restrictCounit a ha))
  one {n : ℕ} : on (1 : Matrix (Fin n) (Fin n) R) = 𝟙 _
  mul {m n l : ℕ} (g : Matrix (Fin m) (Fin n) R) (h : Matrix (Fin n) (Fin l) R) :
    on (g * h) = on h ≫ on g

namespace Action

variable {a ha} {Z : QP ℚ} {F : ℕ → VB Z} (A : Action a ha F)
variable (P : ∀ r, (F r).Proj)

lemma surj (g : x ⟶ y) : VB.Surj (A.on g.matᵀ) := by
  obtain ⟨h,w⟩ := g.split
  have e : A.on hᵀ ≫ A.on g.matᵀ = 𝟙 _ := by
    rw [← A.mul,← Matrix.transpose_mul,w,Matrix.transpose_one,A.one]
  exact fun t v => ⟨_,congrArg (fun u => u.atPt t v) e⟩

def trans (g : x ⟶ y) : (P x.rank).space.bc a ⟶ (P y.rank).space.bc a :=
  (P x.rank).above (P y.rank) a ha (A.surj g)

lemma above (g : x ⟶ y) :
    (P x.rank).Above (P y.rank) a ha (A.on g.matᵀ) (A.trans P g) :=
  (P x.rank).above_spec (P y.rank) a ha (A.surj g)

/-- VI functor into relative QPs by transposing and projectivizing. -/
@[instance_reducible]
def spaces : VI R ⥤ QP R where
  obj x := (P x.rank).space.bc a
  map := A.trans P
  map_id x := by
    apply (A.above P _).unique
    rw [VI.id_mat,Matrix.transpose_one,A.one]
    exact VB.Proj.above_id ..
  map_comp g h := by
    apply (A.above P _).unique
    rw [VI.comp_mat,Matrix.transpose_mul,A.mul]
    exact (A.above P g).comp (A.above P h)

@[instance_reducible]
def base : A.spaces P ⟶ (const _).obj (Z.bc a) where
  app x := (P x.rank).π.bc a
  naturality _ _ g := (A.above P g).base

/-- On a GL element, the action defining the map of spaces is
projection of the inverse linear action. -/
lemma cancel (g : i ⟶ j) :
    A.on (Units.val g) ≫ A.on ((VI.gl R r).map g).matᵀ = 𝟙 _ := by
  rw [VI.gl_map_mat,Matrix.transpose_transpose,← A.mul,Units.inv_val,A.one]
  rfl

end Action

/-! ### Thom pair -/

def actionV : Action a ha (V0 k) :=
  ⟨act k a ha,act_one k a ha,act_mul k a ha⟩

def actionE : Action a ha (E0 k) :=
  ⟨actE k a ha,actE_one k a ha,actE_mul k a ha⟩

abbrev H := (actionV k a ha).spaces (projH k)
abbrev Q := (actionE k a ha).spaces (projQ k)
abbrev bH := (actionV k a ha).base (projH k)
abbrev bQ := (actionE k a ha).base (projQ k)

lemma aboveH (g : x ⟶ y) :
    (projH k x.rank).Above (projH k y.rank) a ha (act k a ha g.matᵀ)
      ((H k a ha).map g) :=
  (actionV k a ha).above (projH k) g

lemma aboveQ (g : x ⟶ y) :
    (projQ k x.rank).Above (projQ k y.rank) a ha (actE k a ha g.matᵀ)
      ((Q k a ha).map g) :=
  (actionE k a ha).above (projQ k) g

@[instance_reducible]
def hyp : H k a ha ⟶ Q k a ha where
  app x := (hyp0 k x.rank).bc a
  naturality x y g :=
    have h := ((along_hyp0 k x.rank).above a ha).comp (aboveQ k a ha g)
    ((aboveH k a ha g).comp ((along_hyp0 k y.rank).above a ha)).unique h

@[instance_reducible]
def sec : (const _).obj (B k a) ⟶ Q k a ha where
  app x := (sec0 k x.rank).bc a
  naturality x y g :=
    have h := ((along_sec0 k x.rank).above a ha).comp (aboveQ k a ha g)
    ((along_sec0 k y.rank).above a ha).unique h

lemma hyp_bQ : hyp k a ha ≫ bQ k a ha = bH k a ha :=
  NatTrans.ext (funext fun x =>
    congrArg (QP.Hom.bc · a) (hyp0_bQ0 k x.rank))

lemma sec_bQ : sec k a ha ≫ bQ k a ha = 𝟙 _ :=
  NatTrans.ext (funext fun x =>
    congrArg (QP.Hom.bc · a) (sec0_bQ0 k x.rank))

/-! ### Absolute diagram on GL -/

variable (r)

abbrev HT := VI.gl R r ⋙ H k a ha ⋙ QP.restrictFunctor a ha
abbrev QT := VI.gl R r ⋙ Q k a ha ⋙ QP.restrictFunctor a ha

abbrev bHT : HT k a ha r ⟶ BT k a ha r :=
  whiskerLeft (VI.gl R r) (whiskerRight (bH k a ha) (QP.restrictFunctor a ha))

abbrev bQT : QT k a ha r ⟶ BT k a ha r :=
  whiskerLeft (VI.gl R r) (whiskerRight (bQ k a ha) (QP.restrictFunctor a ha))

abbrev hypT : HT k a ha r ⟶ QT k a ha r :=
  whiskerLeft (VI.gl R r) (whiskerRight (hyp k a ha) (QP.restrictFunctor a ha))

abbrev secT : BT k a ha r ⟶ QT k a ha r :=
  whiskerLeft (VI.gl R r) (whiskerRight (sec k a ha) (QP.restrictFunctor a ha))

lemma hypT_bQT : hypT k a ha r ≫ bQT k a ha r = bHT k a ha r :=
  congrArg (fun f => whiskerLeft (VI.gl R r) (whiskerRight f (QP.restrictFunctor a ha))) (hyp_bQ k a ha)

lemma secT_bQT : secT k a ha r ≫ bQT k a ha r = 𝟙 _ :=
  congrArg (fun f => whiskerLeft (VI.gl R r) (whiskerRight f (QP.restrictFunctor a ha))) (sec_bQ k a ha)

/-! ### Projective-bundle property -/

abbrev overH := (projH k r).over a ha
abbrev overQ := (projQ k r).over a ha

@[instance_reducible]
def modelsH : VRep.Models (V k a ha r) (bHT k a ha r) :=
  ⟨fun _ => (overH k a ha r).hyper,fun _ => (overH k a ha r).quotient,
    fun _ => (overH k a ha r).universal⟩

lemma compatibleH : (modelsH k a ha r).Compatible := by
  apply VRep.Models.compatible_of_along
  exact fun g => ⟨act k a ha ((VI.gl R r).map g).matᵀ,
    (actionV k a ha).cancel g,(aboveH k a ha ((VI.gl R r).map g)).along⟩

@[instance_reducible]
def LH := (modelsH k a ha r).hyper (compatibleH k a ha r)
def tautH : (V k a ha r).pull (bHT k a ha r) ⟶ LH k a ha r :=
  (modelsH k a ha r).taut (compatibleH k a ha r)

lemma classifiesH : VRep.Classifies _ _ (tautH k a ha r) :=
  (modelsH k a ha r).classifies_taut _

@[instance_reducible]
def modelsQ : VRep.Models (E k a ha r) (bQT k a ha r) :=
  ⟨fun _ => (overQ k a ha r).hyper,fun _ => (overQ k a ha r).quotient,
    fun _ => (overQ k a ha r).universal⟩

lemma compatibleQ : (modelsQ k a ha r).Compatible := by
  apply VRep.Models.compatible_of_along
  exact fun g => ⟨actE k a ha ((VI.gl R r).map g).matᵀ,
    (actionE k a ha).cancel g,(aboveQ k a ha ((VI.gl R r).map g)).along⟩

@[instance_reducible]
def LQ := (modelsQ k a ha r).hyper (compatibleQ k a ha r)
def tautQ : (E k a ha r).pull (bQT k a ha r) ⟶ LQ k a ha r :=
  (modelsQ k a ha r).taut (compatibleQ k a ha r)

lemma classifiesQ : VRep.Classifies _ _ (tautQ k a ha r) :=
  (modelsQ k a ha r).classifies_taut _

def pullIdIso {C : Type} [Category C] {X : C ⥤ QP ℚ} (A : VRep X) :
    A.pull (𝟙 _) ≅ A := .refl _

lemma showsHyp :
    VRep.Shows _ _ (tautQ k a ha r) (bHT k a ha r)
      ((VRep.fst (V k a ha r) (L k a ha r)).pull (bHT k a ha r) ≫ tautH k a ha r)
      (hypT k a ha r) :=
  fun _ => ((along_hyp0 k r).above a ha).along.shows

lemma showsSec :
    VRep.Shows _ _ (tautQ k a ha r) (𝟙 _)
      ((VRep.snd (V k a ha r) (L k a ha r)).pull (𝟙 _)) (secT k a ha r) :=
  fun _ => ((along_sec0 k r).above a ha).along.shows

def isoHyp : (LQ k a ha r).pull (hypT k a ha r) ≅ LH k a ha r :=
  ((showsHyp k a ha r).iso
    (((VRep.surj_fst (V k a ha r) (L k a ha r)).pull (bHT k a ha r)).comp (classifiesH k a ha r).surj)).symm

def isoSec : (LQ k a ha r).pull (secT k a ha r) ≅ L k a ha r :=
  ((showsSec k a ha r).iso ((VRep.surj_snd (V k a ha r) (L k a ha r)).pull (𝟙 _))).symm ≪≫
    pullIdIso (L k a ha r)

lemma LH_obj (i) :
    (LH k a ha r).obj i = (LH0 k r).pull ((H0 k r).restrictCounit a ha) := rfl

lemma LQ_obj (i) :
    (LQ k a ha r).obj i = (LQ0 k r).pull ((Q0 k r).restrictCounit a ha) := rfl

/-! ### Coordinates over ℚ -/

abbrev S0 := QP.ps ℚ (Fin (r + (k+1)))

def coords : VB.free _ (Fin (r + (k+1))) ⟶ E0 k r :=
  VB.blocks (𝟙 (V0 k r)) (VB.psQuot _)

lemma surj_coords : VB.Surj (coords k r) :=
  (VB.surj (𝟙 _)).blocks (VB.ps_surj _)

/-- Ambient projective coordinates. The first r coordinates come from the
trivial summand, and the rest record (up to coincidence at scalar zero)
the base projective coordinates. -/
def q0 : Q0 k r ⟶ S0 k r := (projQ k r).plot (surj_coords k r)

lemma plotsQ : (projQ k r).Plots (coords k r) (q0 k r) :=
  (projQ k r).plot_spec _

lemma plotsH : (projH k r).Plots (coords k r ≫ VB.fst _ _) (hyp0 k r ≫ q0 k r) :=
  (plotsQ k r).along (along_hyp0 k r)

lemma plotsB : (projB k).Plots (coords k r ≫ VB.snd _ _) (sec0 k r ≫ q0 k r) :=
  (plotsQ k r).along (along_sec0 k r)

def isoQ0 : (VB.psHyper _).pull (q0 k r) ≅ LQ0 k r := (plotsQ k r).ps.iso.symm

variable {Y : QP ℚ}

lemma extQ {f g : Y ⟶ Q0 k r}
    (b : f ≫ bQ0 k r = g ≫ bQ0 k r) (e : f ≫ q0 k r = g ≫ q0 k r) : f = g :=
  (plotsQ k r).ext (surj_coords k r) b e

lemma extH {f g : Y ⟶ H0 k r}
    (b : f ≫ bH0 k r = g ≫ bH0 k r)
    (e : f ≫ hyp0 k r ≫ q0 k r = g ≫ hyp0 k r ≫ q0 k r) : f = g :=
  (plotsH k r).ext ((surj_coords k r).comp (surj_fst k r)) b e

variable (u : Y ⟶ B0 k) (w : Y ⟶ S0 k r)

lemma liftQ :
    (∃ f, f ≫ bQ0 k r = u ∧ f ≫ q0 k r = w) ↔
      ∀ y z x t, PS.Point.Coords (u.hom.allApp y).pt z →
        PS.Point.Coords (w.hom.allApp y).pt (Fin.append x t) →
          ∃ c : ℂ, t = c • z := by
  apply (plotsQ k r).lift_blocks (surj_coords k r)
  intro b z x t hz
  rw [coords,VB.range_blocks,VB.range_psQuot b hz]
  exact and_iff_right ((VB.row_id _ b).surjective x)

lemma liftH :
    (∃ f, f ≫ bH0 k r = u ∧ f ≫ hyp0 k r ≫ q0 k r = w) ↔
      ∀ y z x t, PS.Point.Coords (u.hom.allApp y).pt z →
        PS.Point.Coords (w.hom.allApp y).pt (Fin.append x t) →
          (∃ c : ℂ, t = c • z) ∧ t = 0 := by
  apply (plotsH k r).lift_blocks ((surj_coords k r).comp (surj_fst k r))
  intro b z x t _
  rw [coords,VB.range_blocks_fst]
  exact ⟨fun h => ⟨⟨0,h.2.trans (zero_smul ℂ z).symm⟩,h.2⟩,
    fun h => ⟨(VB.row_id _ b).surjective x,h.2⟩⟩

lemma liftB :
    (∃ f, f ≫ 𝟙 (B0 k) = u ∧ f ≫ sec0 k r ≫ q0 k r = w) ↔
      ∀ y z x t, PS.Point.Coords (u.hom.allApp y).pt z →
        PS.Point.Coords (w.hom.allApp y).pt (Fin.append x t) →
          (∃ c : ℂ, t = c • z) ∧ x = 0 := by
  apply (plotsB k r).lift_blocks ((surj_coords k r).comp (surj_snd k r))
  intro b z x t hz
  rw [coords,VB.range_blocks_snd,VB.range_psQuot b hz,and_comm]

/-! ### Coordinates of the VI action -/

lemma row_action (g : x ⟶ y) (b : (B' k a ha).space.All)
    (ℓ : (E' k a ha x.rank).fiber b →ₗ[ℂ] ℂ) (p q)
    (d : VB.row ((coords k x.rank).pull (oB k a ha)) b ℓ = Fin.append p q) :
    VB.row ((coords k y.rank).pull (oB k a ha) ≫ actE k a ha g.matᵀ) b ℓ =
      Fin.append
        (g.mat.map (((B k a).projRestrict a ha).hom.allApp b).pt.val *ᵥ p) q :=
  VB.row_pull_blocks (VB.psQuot _) _ (act k a ha g.matᵀ) b _
    (fun v => VB.matrix_atPt a ha g.matᵀ _ v) ℓ p q d

abbrev Q' := ((Q0 k r).bc a).restrict a ha
abbrev q' : Q' k a ha r ⟶ S0 k r := (Q0 k r).restrictCounit a ha ≫ q0 k r

lemma plotsQ' : (overQ k a ha r).Plots ((coords k r).pull (oB k a ha)) (q' k a ha r) :=
  (plotsQ k r).over a ha

lemma actionQ (g : x ⟶ y) (z : (Q' k a ha x.rank).space.All) (p q)
    (c : PS.Point.Coords ((q' k a ha x.rank).hom.allApp z).pt (Fin.append p q)) :
    PS.Point.Coords
      ((((Q k a ha).map g).restrict a ha ≫ q' k a ha y.rank).hom.allApp z).pt
      (Fin.append
        (g.mat.map ((((Q k a ha).obj x).projRestrict a ha).hom.allApp z).pt.val *ᵥ p) q) :=
  (plotsQ' k a ha x.rank).coords_of
    ((plotsQ' k a ha y.rank).along (aboveQ k a ha g).along)
    z (Fin.append p q) _
    (fun ℓ => row_action k a ha g ((overQ k a ha x.rank).π.hom.allApp z) ℓ p q)
    c

end BSD.P6.PathMark.Thom

end OAI.NumberTheory.BirchSwinnertonDyer
