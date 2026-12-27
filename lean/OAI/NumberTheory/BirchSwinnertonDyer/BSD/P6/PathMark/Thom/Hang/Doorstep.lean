module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Motion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.MotionCup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Edge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphCup

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang.Laneway
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang.Orientation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Visit

/-!
# Desuspending the Thom pair, and compatibilities
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

/-!
# Motion
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.PathMark.Thom.Hang

open CategoryTheory Plate Common

open Dia Function
open scoped Common.Analytic

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth) (x : R →+* Qbar)
variable {x} {y : R →+* Qbar} (p : PathQ (loomPoint a ha x) (loomPoint a ha y))

abbrev Flat (D : Dia (QP R)) := D.Threaded (.spec a archQ)

section
variable {a ha} {D E : Dia (QP R)} (d : Flat a D) (e : Flat a E)

abbrev roll : (fiber x D).Hom (fiber y D) := d.motionQ ℚ (a := loomPoint a ha x) (b := loomPoint a ha y) p

lemma roll_side {n : ℤ} (f : D.Hom E n) (z) :
    roll p d (side x f z) = side y f (roll p e z) :=
  d.motionQ_natural e ℚ f p z

lemma roll_lower (z) :
    roll p d (lower a ha x D z) = lower a ha y D z :=
  d.motionQ_toFiber ℚ p z

end

lemma flat_bc (D : Dia (QP ℚ)) : Flat a (D.bc a) := by
  apply Threaded.bc
  -- Spec coordinates restricted along a are constant; cf. threaded_bc_spec.
  exact (D.fibered_const archQ).threaded.of_eq _ _root_.id (fun t => t.2) continuous_id

section
variable (D : Dia (Door R)) (s : ℕ)

lemma flat_rooms : Flat a (Rooms k a ha D) :=
  fun j => flat_bc a (of (view k (D.X j)).P.space) ()

lemma flat_fire : Flat a (Fires a s) :=
  flat_bc a (of _)

lemma flat_yards : Flat a (Yards k a ha D s) :=
  fun j => (flat_fire a s ()).prod (flat_rooms k a ha D j)

lemma flat_halls : Flat a (Halls k a ha D s) :=
  fun j => flat_bc a (of ((view k (D.X j)).top s).space) ()

lemma flat_loft : Flat a (Loft k a ha D s) :=
  flat_rooms k a ha (D.map (up s))

lemma roll_fire (i : ℕ) :
    roll p (flat_fire a s) (fire a ha x s i) = fire a ha y s i := by
  rw [fire_eq,fire_eq,seam_lower a ha,seam_lower a ha]
  exact roll_lower ..

lemma roll_rakeIn (i : ℕ) (z) :
    roll p (flat_yards k a ha D s) (rakeIn k a ha x D s i z) =
      rakeIn k a ha y D s i (roll p (flat_rooms k a ha D) z) := by
  unfold rakeIn
  erw [tine_eq a ha x (Rooms k a ha D) s i z,
    tine_eq a ha y (Rooms k a ha D) s i, rake, rake,
    roll_side p _ ((flat_fire a s).tensor (flat_rooms k a ha D)), ← roll_fire a ha p s i]
  exact congrArg _ ((flat_fire a s).motionQ_cup (flat_rooms k a ha D) ℚ p _ _)

lemma roll_lane (i : ℕ) (z) :
    roll p (flat_halls k a ha D s) (lane k a ha x D i s z) =
      lane k a ha y D i s (roll p (flat_rooms k a ha D) z) := by
  refine congrFun (unique k a ha y D i (z := roll p (flat_rooms k a ha D) z)
    (y := fun t => roll p (flat_halls k a ha D t) (lane k a ha x D i t z)) ⟨?_,?_⟩) s
  · intro u t h
    refine (roll_side p (flat_halls k a ha D u) (flat_halls k a ha D t)
      (D.nat (step k a ha h)) _).symm.trans ?_
    exact congrArg _ (lane_step k a ha x D i h z)
  · intro t
    refine (roll_side p (flat_yards k a ha D t) (flat_halls k a ha D t)
      (D.nat (exc k a ha t)) _).symm.trans ?_
    rw [← roll_rakeIn]
    exact congrArg _ (lane_exc k a ha x D i t z)

lemma roll_comb (z) :
    roll p (flat_rooms k a ha D) (comb k a ha x D s z) =
      comb k a ha y D s (roll p (flat_halls k a ha D s) z) := by
  obtain ⟨w,rfl⟩ := (mosa k a ha x D s).surjective z
  rw [comb_mosa,mosa_sum,map_sum]
  simp only [roll_lane]
  exact (comb_mosa k a ha y D s (fun i => roll p _ (w i))).symm

lemma roll_swing (z) :
    roll p (flat_rooms k a ha D) (swing k a ha x D s z) =
      swing k a ha y D s (roll p (flat_loft k a ha D s) z) := by
  rw [swing_eq,swing_eq,roll_comb]
  exact congrArg _ (roll_side p _ (flat_loft k a ha D s) _ _)

end

end BSD.P6.PathMark.Thom.Hang

/-!
# Geometric cords
-/

namespace BSD.P6.PathMark.Thom.Hang

open CategoryTheory Plate Common

open Character Cord Mesh
open Dia Function
open scoped Common.Analytic

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth)
variable {V : Type} (b : V → R →+* Qbar) (D : Dia (Door R)) (s : ℕ)

lemma fixed_fire (i : ℕ) :
    (((Fires a s).cord b).twist i).Fixed (fun v => fire a ha (b v) s i) := by
  let P := of (Space s)
  have f : (P.cordQ.twist i).Fixed (fun _ => (Space.slice s i).eval) :=
    (Space.pure_slice s i).cord.fixed ((QP.trivial ℚ).cord_bOne placeQ)
  have g := ((P.cord_toQ a b).twist i).fixed
    ((over_restrict_twist P.cordQ (toQ b) i).fixed (f.restrict (toQ b)))
  simp only [fire_eq]
  exact g

lemma hom_rakeIn (i : ℕ) :
    ((Rooms k a ha D).cord b).Hom (((Yards k a ha D s).cord b).twist i)
      (fun v => (rakeIn k a ha (b v) D s i).overQ) :=
  let c := (((Fires a s).cord_ptCup (Rooms k a ha D) b).twistLeft i).left (fixed_fire a ha b s i)
  (((ofTensor _ _).inv.cord_B b).twist i).comp c

open Filter

lemma hom_lane (i : ℕ) :
    ((Rooms k a ha D).cord b).Hom (((Halls k a ha D s).cord b).twist i)
      (fun v => (lane k a ha (b v) D i s).overQ) := by
  refine (((Rooms k a ha D).cordKit b).iff_sliceMapQ
    (((Halls k a ha D s).cordKit b).twist i) (fun v => lane k a ha (b v) D i s)).mpr ?_
  intro n
  let m : ℤ := n + 2*i
  obtain ⟨t,h,e⟩ := ((eventually_ge_atTop s).and (exc_high k a ha D m)).exists
  have f : ((Rooms k a ha D).cordN b n).Hom (((Halls k a ha D t).cordN b m).twist i)
      (fun v => (lane k a ha (b v) D i t).sliceMapQ n m rfl) := by
    apply (((D.nat (exc k a ha t)).cord_B_slice b m).twist i).of_injective
      (fun v => (e (b v)).1)
    have r := ((Rooms k a ha D).cordKit b).sliceMapQ
      (((Yards k a ha D t).cordKit b).twist i) (fun v => rakeIn k a ha (b v) D t i)
      (hom_rakeIn k a ha b D t i) n m rfl
    exact r.congr_apply (fun v z => Subtype.ext (lane_exc k a ha (b v) D i t z.val).symm)
  exact ((((D.nat (step k a ha h)).cord_B_slice b m).twist i).comp f).congr_apply
    (fun v z => Subtype.ext (lane_step k a ha (b v) D i h z.val))

open ExtQ

lemma hom_after_split {G : Mesh} {X Y : Cord G} {f : ∀ v, X v →ₗ[ℚ] Y v}
    {I : Type} [Fintype I] (U : I → Cord G)
    (r : ∀ i v, (U i) v →ₗ[ℚ] X v)
    (b : ∀ v, Surjective (fun z : ∀ i, (U i) v => ∑ i, r i v (z i)))
    (h : ∀ i, (U i).Hom X (r i))
    (g : ∀ i, (U i).Hom Y (fun v => f v ∘ₗ r i v)) :
    X.Hom Y f := by
  apply hom_of_emb
  intro v w e z
  obtain ⟨t,rfl⟩ := b v z
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← baseChange_emb, ← (h i).comm,
    ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,(g i).comm,baseChange_emb]
  rfl

lemma hom_comb :
    ((Halls k a ha D s).cord b).Hom (((Rooms k a ha D).cord b).twist (-(s:ℤ)))
      (fun v => (comb k a ha (b v) D s).overQ) := by
  refine hom_after_split
    (fun i : Fin (s+1) => ((Rooms k a ha D).cord b).twist (-(i.val:ℤ)))
    (fun i v => (lane k a ha (b v) D i.val s).overQ)
    (fun v => (mosa k a ha (b v) D s).surjective) ?_ ?_
  · exact fun i => (over_twist_zero _).comp ((hom_lane k a ha b D s i.val).raise _ _ (by simp))
  · intro i
    by_cases h : i = Fin.last s
    · subst i
      exact (hom_id _).congr_apply (fun v z => (comb_lane k a ha (b v) D s z).symm)
    · exact (hom_zero _ _).congr_apply (fun v z => (comb_low k a ha (b v) D s i h z).symm)

lemma hom_swing :
    ((Loft k a ha D s).cord b).Hom (((Rooms k a ha D).cord b).twist (-(s:ℤ)))
      (fun v => (swing k a ha (b v) D s).overQ) :=
  (hom_comb k a ha b D s).comp ((D.nat (fall k a ha s)).cord_B b)

end BSD.P6.PathMark.Thom.Hang

/-!
# Bringing the swing back to VI
-/

namespace BSD.P6.PathMark.Thom.Hang

open CategoryTheory Plate Common

open Dia

/-! ## Applying a functor to both rows before or after forming the cone -/

section
open DMat
variable {A B C : Type*} [Category A] [Category B] [Category C]
  {H₀ Q₀ : A ⥤ B} (α : H₀ ⟶ Q₀) (G : B ⥤ C)
  (β : H₀ ⋙ G ⟶ Q₀ ⋙ G)
  (h : Functor.whiskerRight α G = β)
variable {D E : Dia A} {n : ℤ}

def seamCone (D : Dia A) : ((Banner.hull α D).map G).Iso (Banner.hull β D) :=
  h ▸ ((Banner.v α D).map G).iso (Banner.v (Functor.whiskerRight α G) D)

lemma seamCone_ι (D : Dia A) :
    (Banner.v α D).ι.map G ≫ᵈ (seamCone α G β h D).hom = (Banner.v β D).ι := by
  subst β
  exact ((Banner.v α D).map G).ι_iso (Banner.v (Functor.whiskerRight α G) D)

lemma seamCone_natural (f : D.Hom E n) :
    (Banner.map α f).map G ≫ᵈ (seamCone α G β h E).hom =
      (Banner.map β f).pre (seamCone α G β h D).hom := by
  let V (D) := (Banner.v α D).map G
  have c (D) : (V D).inl ≫ₘ (seamCone α G β h D).hom.mat = (Banner.v β D).inl := by
    subst β
    exact (V D).inl_iso (Banner.v (Functor.whiskerRight α G) D)
  apply (V D).hom_ext
  · have e : (V D).inl ≫ₘ ((Banner.map α f).map G).mat =
        sg n • f.mat.map (H₀ ⋙ G) ≫ₘ (V E).inl := by
      have t := congrArg (fun m => DMat.map m G) (Banner.inl α f.mat n)
      simpa only [DMat.map_seq,DMat.map_zsmul] using! t
    rw [Hom.mat_post,Hom.mat_pre, after e, after (c D),zsmul_seq,DMat.seq_assoc,c,Banner.mat,Banner.inl]
  · have d (D) : (V D).inr ≫ₘ (seamCone α G β h D).hom.mat = (Banner.v β D).inr :=
      congrArg Hom.mat (seamCone_ι α G β h D)
    have e : (V D).inr ≫ₘ ((Banner.map α f).map G).mat =
        f.mat.map (Q₀ ⋙ G) ≫ₘ (V E).inr := by
      have t := congrArg (fun m => DMat.map m G) (Banner.inr α f.mat n)
      simpa only [DMat.map_seq] using! t
    rw [Hom.mat_post,Hom.mat_pre, after e, after (d D),DMat.seq_assoc,d,Banner.mat,Banner.inr]

end

open scoped Common.Analytic

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth) (x : R →+* Qbar) {D E : Dia (VI R)} {n : ℤ}
variable (F : VI R ⥤ VI R)

abbrev entry (D : Dia (VI R)) := Banner.hull through D
abbrev entryMap (f : D.Hom E n) := Banner.map through f
abbrev court := drift F ⋙ rooms k a ha

lemma court_hyp :
    Functor.whiskerRight through (court k a ha F) =
      Functor.whiskerLeft F (hyp k a ha) :=
  NatTrans.ext (funext (rooms_through k a ha F))

def threshold (D : Dia (VI R)) :
    ((entry D).map (court k a ha F)).Iso (space k a ha (D.map F)) :=
  seamCone _ _ _ (court_hyp k a ha F) D

lemma threshold_ι (D : Dia (VI R)) :
    (Banner.v through D).ι.map (court k a ha F) ≫ᵈ (threshold k a ha F D).hom =
      (pair k a ha (D.map F)).ι :=
  seamCone_ι _ _ _ (court_hyp k a ha F) D

lemma threshold_natural (f : D.Hom E n) :
    (entryMap f).map (court k a ha F) ≫ᵈ (threshold k a ha F E).hom =
      (Thom.through k a ha (f.map F)).pre (threshold k a ha F D).hom :=
  seamCone_natural _ _ _ (court_hyp k a ha F) f

abbrev sweep (D : Dia (VI R)) := side x (threshold k a ha F D).hom

lemma sweep_visit (f : D.Hom E n) (z) :
    sweep k a ha x F D (visit k a ha x (f.map F) z) =
      run x (court k a ha F) (entryMap f) (sweep k a ha x F E z) := by
  unfold sweep visit run
  rw [← across, threshold_natural,before]

lemma sweep_forget (v : VI R) (z) :
    run x (court k a ha F) (Banner.v through (of v)).ι (sweep k a ha x F (of v) z) =
      forget k a ha x (F.obj v) z := by
  unfold sweep run
  rw [← side_post,threshold_ι]
  rfl

/-! ## Desuspension -/

variable (s : ℕ)

def shrink (D : Dia (VI R)) :
    (vista k a ha x (D.map (VI.plus s))).Hom (vista k a ha x D) (-(2*s)) :=
  (side x (threshold k a ha (𝟭 _) D).inv).composeLeft
    ((swing k a ha x (entry D) s).composeRight (sweep k a ha x (VI.plus s) D))

lemma sweep_shrink (D : Dia (VI R)) (z) :
    sweep k a ha x (𝟭 _) D (shrink k a ha x s D z) =
      swing k a ha x (entry D) s (sweep k a ha x (VI.plus s) D z) :=
  side_inv x (threshold k a ha (𝟭 _) D) _

lemma shrink_natural (f : D.Hom E n) (z) :
    visit k a ha x f (shrink k a ha x s E z) =
      shrink k a ha x s D (visit k a ha x (f.map (VI.plus s)) z) := by
  apply (side_iso x (threshold k a ha (𝟭 _) D)).1
  refine (sweep_visit k a ha x (𝟭 _) f _).trans (Eq.trans ?_ (sweep_shrink k a ha x s D _).symm)
  rw [sweep_shrink,sweep_visit]
  exact swing_run k a ha x (entry D) s (entryMap f) _

lemma shrink_cell (v : VI R) {i : ℕ} (h : v.rank ≤ i) :
    shrink k a ha x s (of v) (ori k a ha x ((VI.plus s).obj v) (s+i)) = ori k a ha x v i := by
  apply forget_inj
  rw [forget_ori k a ha x v h]
  refine (sweep_forget k a ha x (𝟭 _) v _).symm.trans ?_
  rw [sweep_shrink]
  refine (swing_run k a ha x _ s _ _).trans (Eq.trans ?_
    (swing_cell k a ha x i s ((row true).obj v)))
  exact congrArg _ ((sweep_forget k a ha x _ v _).trans
    (forget_ori k a ha x ((VI.plus s).obj v) (Nat.add_le_add_left h s)))

lemma shrink_hom {V : Type} (b : V → R →+* Qbar) (D : Dia (VI R)) :
    ((space k a ha (D.map (VI.plus s))).cord b).Hom (((space k a ha D).cord b).twist (-(s:ℤ)))
      (fun v => (shrink k a ha (b v) s D).overQ) :=
  (((threshold k a ha (𝟭 _) D).inv.cord_B b).twist (-(s:ℤ))).comp
    ((hom_swing k a ha b (entry D) s).comp ((threshold k a ha (VI.plus s) D).hom.cord_B b))

lemma shrink_travel {x y} (p : PathQ (loomPoint a ha x) (loomPoint a ha y))
    {D : Dia (VI R)} (d : Flat a (space k a ha D)) (e : Flat a (space k a ha (D.map (VI.plus s)))) (z) :
    roll p d (shrink k a ha x s D z) = shrink k a ha y s D (roll p e z) := by
  refine (roll_side p d (flat_rooms k a ha (entry D)) (threshold k a ha (𝟭 _) D).inv _).trans ?_
  exact congrArg (side y (threshold k a ha (𝟭 _) D).inv) ((roll_swing k a ha p (entry D) s _).trans
    (congrArg (swing k a ha y (entry D) s) (roll_side p _ e (threshold k a ha (VI.plus s) D).hom z)))

end BSD.P6.PathMark.Thom.Hang

end OAI.NumberTheory.BirchSwinnertonDyer
