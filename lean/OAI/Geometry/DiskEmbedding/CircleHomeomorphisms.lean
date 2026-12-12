import OAI.Geometry.DifferentialTopology.Circle
import OAI.Geometry.DiskEmbedding.TowerReduction
import OAI.Topology.Cell.RadialHomeomorphism

/-!
Parametrize the square circle and lift a based homeomorphism to the punctured interval.
Interpolation connects an increasing lift to the identity and reflection handles the other
orientation.
-/

namespace OAI.Geometry.DiskEmbedding

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open Replication

abbrev CircleHomeo := Topology.Cell.SquareCircle ≃ₜ Topology.Cell.SquareCircle

namespace CircleHomeo

def toContinuousMap (f : CircleHomeo) : C(Topology.Cell.SquareCircle, Topology.Cell.SquareCircle) :=
  ⟨f, f.continuous⟩
scoped instance topology: TopologicalSpace CircleHomeo:=induced toContinuousMap inferInstance
scoped instance : ContinuousEval CircleHomeo Topology.Cell.SquareCircle Topology.Cell.SquareCircle where
  continuous_eval := (continuous_induced_dom (f := toContinuousMap)|>.comp continuous_fst).eval continuous_snd

theorem continuous_of_uncurry {X : Type}[TopologicalSpace X] {f : X→CircleHomeo}
    (h : Continuous fun p : X×Topology.Cell.SquareCircle => f p.1 p.2) : Continuous f :=
 continuous_induced_rng.mpr (ContinuousMap.continuous_of_continuous_uncurry _ h)

@[fun_prop] lemma continuous_trans :
    Continuous fun p : CircleHomeo×CircleHomeo => p.1.trans p.2 := by
 apply continuous_of_uncurry
 exact continuous_fst.snd.eval (continuous_fst.fst.eval continuous_snd)

@[fun_prop] lemma continuous_symm : Continuous fun b : CircleHomeo => b.symm := by
 apply continuous_of_uncurry
 rw[continuous_iff_isClosed]
 intro s h
 let K := {z:(CircleHomeo×Topology.Cell.SquareCircle)×Topology.Cell.SquareCircle | z.2∈s ∧ z.1.1 z.2=z.1.2}
 have m : IsClosed K := (h.preimage continuous_snd).inter (isClosed_eq
    (continuous_fst.fst.eval continuous_snd) continuous_fst.snd)
 convert! isClosedMap_fst_of_compactSpace _ m using 1
 ext ⟨b, x⟩
 constructor
 · intro a; exact ⟨((b, x), b.symm x), ⟨a, b.apply_symm_apply _⟩, rfl⟩
 rintro ⟨⟨z, y⟩, ⟨a, h⟩, (rfl : z = _)⟩
 change b.symm x ∈ s; rwa [←show b y = x from h, b.symm_apply_apply]

end CircleHomeo
open scoped CircleHomeo

def radialExtension (b : CircleHomeo) : Topology.Cell.Plane ≃ₜ OAI.Topology.Cell.Plane :=
 Topology.Cell.RadialHomeomorphism.cone ((squareSphereHomeo.symm.trans b).trans squareSphereHomeo)

@[simp] lemma radialExtension_symm (b : CircleHomeo) :
    (radialExtension b).symm = radialExtension b.symm := rfl

@[simp] lemma norm_radialExtension(b : CircleHomeo) (x : Topology.Cell.Plane) :
    ‖radialExtension b x‖ = ‖x‖ :=
  Topology.Cell.RadialHomeomorphism.norm_cone ..

@[simp] lemma radialExtension_circle (b : CircleHomeo) (x : Topology.Cell.SquareCircle) :
    radialExtension b (circleVec x) = circleVec (b x) :=
 Topology.Cell.RadialHomeomorphism.cone_dir _ (squareSphereHomeo x)

lemma radialExtension_ray (b : CircleHomeo) (x : Topology.Cell.SquareCircle) (r : ℝ) (k : 0 ≤ r) :
    radialExtension b (r•circleVec x) = r•circleVec (b x) :=
 Topology.Cell.RadialHomeomorphism.cone_smul _ (squareSphereHomeo x) r k

@[simp] lemma radialExtension_refl (x : Topology.Cell.Plane) :
    radialExtension (Homeomorph.refl _) x = x := by
 rcases eq_or_ne x 0 with rfl|n
 · exact Topology.Cell.RadialHomeomorphism.ofPolar_zero _
 rw [radialExtension, Topology.Cell.RadialHomeomorphism.norm_smul_dir n,
     Topology.Cell.RadialHomeomorphism.cone_smul _ _ _ (norm_nonneg _)]
 rfl

@[fun_prop] lemma continuous_radialExtension :
    Continuous fun p : CircleHomeo×Topology.Cell.Plane => radialExtension p.1 p.2 := by
 unfold radialExtension
 exact Topology.Cell.RadialHomeomorphism.continuous_cone_family (g := fun b :
     CircleHomeo => (squareSphereHomeo.symm.trans b).trans squareSphereHomeo)
   (squareSphereHomeo.continuous.comp (continuous_fst.eval
       (squareSphereHomeo.symm.continuous.comp continuous_snd)))

end

end OAI.Geometry.DiskEmbedding

namespace OAI.Geometry.DiskEmbedding

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

local notation "J" => Icc (0:ℝ) 1
def SameCircleTime (s t : ℝ) : Prop :=
  s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0

structure CircleParam {X : Type}[TopologicalSpace X] (f : ℝ→X) : Prop where
 cont : ContinuousOn f J
 eq_iff {s t} : s ∈ J → t ∈ J → (f s = f t ↔ SameCircleTime s t)
 surj (x : X) : ∃s ∈ J, f s = x

variable {X Y : Type}[TopologicalSpace X][TopologicalSpace Y] [T2Space X][T2Space Y]
 {f : ℝ→X} {g : ℝ→Y}
namespace CircleParam
variable (a : CircleParam f) (b : CircleParam g)
include a

omit [T2Space X] in
lemma endpoints_eq : f 0 = f 1 := a.eq_iff (by simp) (by simp)|>.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

omit [T2Space Y] in

theorem continuous_of_comp {j : X→Y} (p : ContinuousOn (fun t => j (f t)) J) : Continuous j := by
 let l : unitInterval→X := (J).domRestrict f
 have k : Continuous l := continuousOn_iff_continuous_domRestrict.mp a.cont
 exact (k.isClosedMap.isQuotientMap k
    (by intro x;obtain ⟨t,i,u⟩:=a.surj x; exact ⟨⟨t,i⟩,u⟩)).continuous_iff.mpr
      (continuousOn_iff_continuous_domRestrict.mp p)

def time (x : X) : ℝ := (a.surj x).choose

def descend (m : ℝ→Y) (x : X) : Y := m (a.time x)

omit [TopologicalSpace Y] [T2Space X] [T2Space Y] in
lemma descend_apply (m : ℝ→Y) (e : m 0 = m 1) {t} (i : t ∈ J) : a.descend m (f t) = m t := by
 unfold descend
 rcases (a.eq_iff (a.surj (f t)).choose_spec.1 i).mp (a.surj _).choose_spec.2 with h | h | h
 · rw[show a.time _ = t from h]
 · rw[show a.time (f t) = 0 from h.1, h.2, e]
 rw[show a.time (f t) = 1 from h.1, h.2, e]

omit [T2Space Y] in
lemma continuous_descend (m : ℝ→Y) (e : m 0 = m 1) (c : ContinuousOn m J) :
    Continuous (a.descend m) :=
 a.continuous_of_comp (c.congr (fun _ i => a.descend_apply _ e i))

omit [T2Space Y] in
lemma continuous_descend_family {Q : Type}[TopologicalSpace Q][CompactSpace Q][T2Space Q]
    {m : Q→ℝ→Y}
   (e : ∀q, m q 0 = m q 1)
   (c : ContinuousOn (uncurry m) (univ×ˢJ)) :
   Continuous fun p : Q×X => a.descend (m p.1) p.2 := by
 let k := univ (α := Q) ×ˢ J
 let := isCompact_iff_compactSpace.mp
    (show IsCompact k from isCompact_univ.prod isCompact_Icc)
 let l : k → Q×X := k.domRestrict (fun x => (x.1, f x.2))
 have h : Continuous l := continuousOn_iff_continuous_domRestrict.mp
    (continuous_fst.continuousOn.prodMk (a.cont.comp continuous_snd.continuousOn (fun _ i => i.2)))
 exact (h.isClosedMap.isQuotientMap h
     (by rintro ⟨q,x⟩; obtain ⟨t,j,rfl⟩:=a.surj x; exact ⟨⟨(q,t),⟨trivial,j⟩⟩,rfl⟩)).continuous_iff.mpr
     ((continuousOn_iff_continuous_domRestrict.mp c).congr (fun x => (a.descend_apply _ (e _) x.prop.2).symm))

include b
omit [T2Space X] [T2Space Y] in
lemma descend_inverse (x : X) : b.descend f (a.descend g x) = x := by
 obtain ⟨t, i, rfl⟩ := a.surj x
 rw [a.descend_apply _ b.endpoints_eq i, b.descend_apply _ a.endpoints_eq i]

def homeo : X≃ₜ Y := ⟨⟨a.descend g, b.descend f, a.descend_inverse b, b.descend_inverse a⟩,
    a.continuous_descend _ b.endpoints_eq b.cont, b.continuous_descend _ a.endpoints_eq a.cont⟩

lemma homeo_apply {t} (i : t ∈ J) : a.homeo b (f t) = g t := a.descend_apply _ b.endpoints_eq i

end CircleParam

open HandleStages DifferentialTopology

lemma param_eq_inverse (t : ℝ) :
    TowerReduction.squareParam t = squareCircleHomeo.symm (circleParam t) := by
 unfold TowerReduction.squareParam TowerReduction.turnHomeo; congr 1
 erw[AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
 unfold circleParam Real.fourierChar
 simp only [div_one]
 rfl

@[fun_prop] theorem continuous_circleParam : Continuous circleParam :=
  continuous_iff_continuousAt.mpr fun x => (smoothAt_circleParam x).cont

structure IncreasingLift (h : ℝ→ℝ) : Prop where
  cont : ContinuousOn h J
  mono : StrictMonoOn h J
  period : h 1 = h 0+1

namespace IncreasingLift
variable {m : ℝ→ℝ} (a : IncreasingLift m)
include a

lemma endpoints_eq :
    DifferentialTopology.circleParam (m 1) = DifferentialTopology.circleParam (m 0) := by
  rw[a.period, circleParam_add, circleParam_one, mul_one]

theorem circleParam : CircleParam (fun r => DifferentialTopology.circleParam (m r)) := by
 have lo : (0:ℝ)∈J:=by simp
 have hi : (1:ℝ)∈J:=by simp
 have i := a.mono
 refine ⟨continuous_circleParam.comp_continuousOn a.cont, ?_, ?_⟩
 · intro s t l k
   have q := i.monotoneOn lo l l.1;have u := i.monotoneOn l hi l.2
   have v := i.monotoneOn lo k k.1;have w := i.monotoneOn k hi k.2
   have p := a.period
   constructor
   · rcases lt_trichotomy |m s-m t| 1 with h|h|h
     · exact fun p => Or.inl (i.injOn l k ((circleParam_eq_of_close h).mp p))
     · intro _
       refine Or.inr ?_
       by_cases e : 0 ≤ m s-m t
       · rw [abs_of_nonneg e] at h
         exact Or.inr ⟨i.injOn l hi (by linarith), i.injOn k lo (by linarith)⟩
       rw [abs_of_nonpos (le_of_not_ge e)] at h
       exact Or.inl ⟨i.injOn l lo (by linarith), i.injOn k hi (by linarith)⟩
     exfalso; rcases lt_abs.mp h with h|h<;>linarith
   rintro (rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
   · rfl
   · exact a.endpoints_eq.symm
   exact a.endpoints_eq
 intro x
 obtain ⟨y, j, rfl⟩ := circleParam_Ico (m 0) x
 obtain ⟨z, k, d⟩ := intermediate_value_Icc (a := 0) (b := 1)
    zero_le_one a.cont (show y ∈ _ from ⟨j.1, a.period.symm ▸ j.2.le⟩)
 exact ⟨z, k, by rw [d]⟩

theorem squareParam : CircleParam (fun r => TowerReduction.squareParam (m r)) := by
 refine ⟨TowerReduction.continuous_squareParam.comp_continuousOn a.cont, fun {s t} h u => ?_,
     fun x => ?_⟩
 ·
   erw [param_eq_inverse, param_eq_inverse, squareCircleHomeo.symm.injective.eq_iff]
   exact a.circleParam.eq_iff h u
 obtain ⟨t, h, y⟩ := a.circleParam.surj (squareCircleHomeo x)
 exact ⟨t, h, by rw[param_eq_inverse, y, squareCircleHomeo.symm_apply_apply]⟩

end IncreasingLift

lemma increasingLift_translate (k : ℝ) : IncreasingLift (fun t => k+t) :=
  ⟨by fun_prop, (strictMono_id.const_add k).strictMonoOn _, by ring⟩

end

end OAI.Geometry.DiskEmbedding

namespace OAI.Geometry.DiskEmbedding

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open Replication
local notation "J" => Icc (0:ℝ) 1

lemma circleVec_injective : Injective circleVec := fun _ _ g => Subtype.ext (Subtype.ext g)

@[fun_prop] lemma continuous_circleVec : Continuous circleVec :=
 continuous_subtype_val.comp continuous_subtype_val

namespace SquareParam

def clamp (t : ℝ) := min 1 (max 0 t)

def sideFraction (k : ℝ) (t : ℝ) := clamp (4*t-k)

def progress (t : ℝ) (k : ℝ) := sideFraction k t - sideFraction (k+2) t

def coords (t : ℝ) : OAI.Topology.Cell.Plane := (-1+2*progress t 0, -1+2*progress t 1)

@[fun_prop] lemma continuous_clamp : Continuous clamp := by unfold clamp; fun_prop

lemma monotone_sideFraction(k : ℝ) : Monotone (sideFraction k) := by
  intro _ _ h; unfold sideFraction clamp;gcongr

variable {r s t : ℝ}

@[simp] lemma clamp_left (h : t ≤ 0) : clamp t = 0 := by
  rw [clamp, max_eq_left h, min_eq_right zero_le_one]

lemma clamp_right (h : 1 ≤ t) : clamp t = 1 := by rw[clamp, min_eq_left (le_max_of_le_right h)]

lemma clamp_eq_self (h : t ∈ J) : clamp t = t := by rw[clamp, max_eq_right h.1, min_eq_right h.2]

lemma clamp_mem (t : ℝ) : clamp t ∈ J := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma sideFraction_eq {k : ℝ} (h : k ≤ 4*t) (m : 4*t ≤ k+1) : sideFraction k t = 4*t-k :=
  clamp_eq_self ⟨by linarith, by linarith⟩

lemma sideFraction_zero {k : ℝ} (h : 4*t ≤ k) : sideFraction k t = 0 := clamp_left (by linarith)

lemma sideFraction_one {k : ℝ} (h : k+1 ≤ 4*t) : sideFraction k t = 1 := clamp_right (by linarith)

lemma coords_bottom (l : 0 ≤ 4*t) (h : 4*t ≤ 1) : coords t = (8*t-1, -1) := by
 unfold coords progress
 rw[sideFraction_eq l (by linarith), sideFraction_zero (by linarith),
     sideFraction_zero (by linarith), sideFraction_zero (by linarith)]
 congr 1 <;> ring

lemma coords_right (l : 1 ≤ 4*t) (h : 4*t ≤ 2) : coords t = (1, 8*t-3) := by
 unfold coords progress
 rw[sideFraction_one (by linarith), sideFraction_zero (by linarith), sideFraction_eq (by linarith)
     (by linarith), sideFraction_zero (by linarith)]
 congr 1 <;> ring

lemma coords_top (l : 2 ≤ 4*t) (h : 4*t ≤ 3) : coords t = (5-8*t, 1) := by
 unfold coords progress
 rw[sideFraction_one (by linarith), sideFraction_eq (by linarith) (by linarith),
     sideFraction_one (by linarith), sideFraction_zero (by linarith)]
 congr 1 <;> ring

lemma coords_left (l : 3 ≤ 4*t) (h : 4*t ≤ 4) : coords t = (-1, 7-8*t) := by
 unfold coords progress
 rw[sideFraction_one (by linarith), sideFraction_one (by linarith), sideFraction_one (by linarith),
     sideFraction_eq (by linarith) (by linarith)]
 congr 1 <;> ring

lemma quarters(t) (h : t ∈ J) : (0 ≤ 4*t ∧ 4*t ≤ 1) ∨ (1 ≤ 4*t ∧ 4*t ≤ 2) ∨
                        (2 ≤ 4*t ∧ 4*t ≤ 3) ∨ (3 ≤ 4*t ∧ 4*t ≤ 4) := by
 rw[mem_Icc] at h;grind

lemma coords_cases(t) (h : t ∈ J) :
  (0 ≤ 4*t ∧ 4*t ≤ 1 ∧ coords t = (8*t-1, -1)) ∨
  (1 ≤ 4*t ∧ 4*t ≤ 2 ∧ coords t = (1, 8*t-3)) ∨
  (2 ≤ 4*t ∧ 4*t ≤ 3 ∧ coords t = (5-8*t, 1)) ∨
  (3 ≤ 4*t ∧ 4*t ≤ 4 ∧ coords t = (-1, 7-8*t)) :=
 (quarters t h).imp (fun ⟨a, b⟩ => ⟨a, b, coords_bottom a b⟩)
   fun d => d.imp (fun ⟨a, b⟩ => ⟨a, b, coords_right a b⟩)
    fun m => m.imp (fun ⟨a, b⟩ => ⟨a, b, coords_top a b⟩) fun ⟨a, b⟩ => ⟨a, b, coords_left a b⟩

lemma norm_eq_one_iff (u w : ℝ) : ‖((u, w) : Topology.Cell.Plane)‖ = 1 ↔
    ((u = -1 ∨ u = 1) ∧ w ∈ Icc (-1) 1) ∨ ((w = -1 ∨ w = 1) ∧ u ∈ Icc (-1) 1) := by
 simp only[Prod.norm_def, Real.norm_eq_abs, mem_Icc, max_eq_iff, abs_eq (zero_le_one : (0 : ℝ) ≤ 1),
     abs_le]
 grind

lemma norm_coords (h : t ∈ J) : ‖coords t‖ = 1 := by
 rcases coords_cases t h with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
 all_goals rw [c, norm_eq_one_iff, mem_Icc, mem_Icc];grind

def param(t : ℝ) : Topology.Cell.SquareCircle := squareSphereHomeo.symm ⟨coords (clamp t),
      mem_sphere_zero_iff_norm.mpr (norm_coords (clamp_mem t))⟩

lemma vec_param (h : t ∈ J) : circleVec (param t) = coords t := congrArg coords (clamp_eq_self h)

@[fun_prop] lemma continuous_param : Continuous param := by
 unfold param
 refine squareSphereHomeo.symm.continuous.comp (Continuous.subtype_mk ?_ _)
 unfold coords progress sideFraction;fun_prop

def bottomTime (x : ℝ) := (1+x)/8

lemma param_bottom {x : ℝ} (h : x ∈ Icc (-1) 1) :
   bottomTime x ∈ J ∧ circleVec (param (bottomTime x)) = (x, -1) := by
 unfold bottomTime
 rcases h with ⟨u, v⟩
 refine ⟨⟨by linarith, by linarith⟩, ?_⟩
 rw[vec_param ⟨by linarith, by linarith⟩, coords_bottom (by linarith) (by linarith)]
 congr 1;ring

def rightTime (x : ℝ) := (3+x)/8

lemma param_right {x : ℝ} (h : x ∈ Icc (-1) 1) :
   rightTime x ∈ J ∧ circleVec (param (rightTime x)) = (1, x) := by
 unfold rightTime
 rcases h with ⟨u, v⟩
 refine ⟨⟨by linarith, by linarith⟩, ?_⟩
 rw[vec_param ⟨by linarith, by linarith⟩, coords_right (by linarith) (by linarith)]
 congr 1;ring

def topTime (x : ℝ) := (5-x)/8

lemma param_top {x : ℝ} (h : x ∈ Icc (-1) 1) :
   topTime x ∈ J ∧ circleVec (param (topTime x)) = (x, 1) := by
 unfold topTime
 rcases h with ⟨u, v⟩
 refine ⟨⟨by linarith, by linarith⟩, ?_⟩
 rw[vec_param ⟨by linarith, by linarith⟩, coords_top (by linarith) (by linarith)]
 congr 1;ring

def leftTime (x : ℝ) := (7-x)/8

lemma param_left {x : ℝ} (h : x ∈ Icc (-1) 1) :
   leftTime x ∈ J ∧ circleVec (param (leftTime x)) = (-1, x) := by
 unfold leftTime
 rcases h with ⟨u, v⟩
 refine ⟨⟨by linarith, by linarith⟩, ?_⟩
 rw[vec_param ⟨by linarith, by linarith⟩, coords_left (by linarith) (by linarith)]
 congr 1;ring

theorem circleParam : CircleParam param := by
 refine ⟨continuous_param.continuousOn, ?_, ?_⟩
 · intro s t i j
   rw [← circleVec_injective.eq_iff, vec_param i, vec_param j]
   unfold SameCircleTime
   have b1 := coords_cases s i; have b2 := coords_cases t j
   grind
 intro q
 rcases q with ⟨⟨⟨u, v⟩, _⟩, m⟩
 rcases (norm_eq_one_iff u v).mp m with ⟨rfl|rfl,h⟩|⟨rfl|rfl,h⟩
 · exact ⟨_, (param_left h).1, circleVec_injective (param_left h).2⟩
 · exact ⟨_, (param_right h).1, circleVec_injective (param_right h).2⟩
 · exact ⟨_, (param_bottom h).1, circleVec_injective (param_bottom h).2⟩
 exact ⟨_, (param_top h).1, circleVec_injective (param_top h).2⟩

open DifferentialTopology

def toCircle : Topology.Cell.SquareCircle ≃ₜ UnitCircle :=
  SquareParam.circleParam.homeo (increasingLift_translate (1/8)).circleParam

lemma toCircle_param (h : t ∈ J) : toCircle (param t) = DifferentialTopology.circleParam (1/8+t) :=
 SquareParam.circleParam.homeo_apply _ h

lemma toCircle_bottom {z : Topology.Cell.SquareCircle} {x : ℝ} (h : x ∈ Icc (-1) 1)
    (e : circleVec z = (x, -1)) :
    toCircle z = DifferentialTopology.circleParam (1/4+x/8) := by
 rw [← circleVec_injective ((param_bottom h).2.trans e.symm), toCircle_param (param_bottom h).1]
 unfold bottomTime
 congr 1;ring

lemma toCircle_right {z : Topology.Cell.SquareCircle} {x : ℝ} (h : x ∈ Icc (-1) 1)
    (e : circleVec z = (1, x)) :
    toCircle z = DifferentialTopology.circleParam (1/2+x/8) := by
 rw [← circleVec_injective ((param_right h).2.trans e.symm), toCircle_param (param_right h).1]
 unfold rightTime
 congr 1;ring

lemma toCircle_top {z : Topology.Cell.SquareCircle} {x : ℝ} (h : x ∈ Icc (-1) 1)
    (e : circleVec z = (x, 1)) :
    toCircle z = DifferentialTopology.circleParam (3/4-x/8) := by
 rw [← circleVec_injective ((param_top h).2.trans e.symm), toCircle_param (param_top h).1]
 unfold topTime
 congr 1;ring

lemma toCircle_left {z : Topology.Cell.SquareCircle} {x : ℝ} (h : x ∈ Icc (-1) 1)
    (e : circleVec z = (-1, x)) :
    toCircle z = DifferentialTopology.circleParam (-x/8) := by
 rw [← circleVec_injective ((param_left h).2.trans e.symm), toCircle_param (param_left h).1]
 unfold leftTime
 refine circleParam_eq.mpr ⟨1, ?_⟩;rw[Int.cast_one];ring

private def concentrateParam (p : unitInterval) (t : ℝ) :=
  param (p.val*t+(1-p.val)*sideFraction 3 t)

private lemma concentrate_endpoints (p) : concentrateParam p 0 = concentrateParam p 1 := by
 simp only [concentrateParam, sideFraction_zero (by norm_num : 4*(0 : ℝ) ≤ 3),
     sideFraction_one (by norm_num : 3+1 ≤ 4*(1 : ℝ)), mul_zero, mul_one, add_zero,
     add_sub_cancel]
 exact SquareParam.circleParam.endpoints_eq

def concentrateLeft (p : unitInterval) : Topology.Cell.SquareCircle→Topology.Cell.SquareCircle :=
  SquareParam.circleParam.descend (concentrateParam p)

@[fun_prop] lemma continuous_concentrateLeft : Continuous (uncurry concentrateLeft) :=
 SquareParam.circleParam.continuous_descend_family concentrate_endpoints (by unfold uncurry concentrateParam sideFraction;fun_prop)

lemma concentrateLeft_param (p) (i : t ∈ J) :
    concentrateLeft p (param t) = param (p.val*t+(1-p.val)*sideFraction 3 t) :=
 SquareParam.circleParam.descend_apply _ (concentrate_endpoints p) i

@[simp] lemma concentrateLeft_one (x : Topology.Cell.SquareCircle) : concentrateLeft 1 x = x := by
 obtain ⟨t, i, rfl⟩ := SquareParam.circleParam.surj x
 rw[concentrateLeft_param 1 i];simp

lemma mem_left_edge {x : Topology.Cell.SquareCircle} (h : concentrateLeft 0 x ≠ param 0) :
    (circleVec x).1= -1 ∧ |(circleVec x).2|<1:=by
 obtain ⟨t, i, rfl⟩ := SquareParam.circleParam.surj x
 rw [concentrateLeft_param 0 i] at h
 simp at h
 have l : 3 < 4*t := lt_of_not_ge fun u => h (by rw [sideFraction_zero u])
 have k : 4*t < 4 := lt_of_not_ge fun u => h (by rw [sideFraction_one (show 3+1 ≤ 4*t by linarith)];exact SquareParam.circleParam.endpoints_eq.symm)
 rw [vec_param i, coords_left l.le k.le]
 exact ⟨rfl, abs_lt.mpr (by dsimp;constructor<;>linarith)⟩

end SquareParam

end

end OAI.Geometry.DiskEmbedding

/-! Paths of homeomorphisms in `CircleHomeo`. -/

namespace OAI.Geometry.DiskEmbedding

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open scoped CircleHomeo
local notation "J" => Icc (0:ℝ) 1
local notation "K" => Ioo (0:ℝ) 1

open DifferentialTopology HandleStages TowerReduction

namespace CircleHomeo

variable {f g r h : CircleHomeo}

lemma joined_trans (p : Joined f g) (q : Joined r h) : Joined (f.trans r) (g.trans h) := by
 let a := p.somePath
 let b := q.somePath
 refine ⟨{
     toFun := fun t => (a t).trans (b t)
     continuous_toFun := continuous_trans.comp (a.continuous.prodMk b.continuous)
     source':=by simp
     target':=by simp }⟩

lemma joined_symm (p : Joined f g) : Joined f.symm g.symm :=
  ⟨p.somePath.map CircleHomeo.continuous_symm⟩

private def toCircle : Topology.Cell.SquareCircle ≃ₜ DifferentialTopology.UnitCircle := squareCircleHomeo

private def rotation (k : ℝ) : CircleHomeo := CircleHomeo.toCircle.trans
     ((Homeomorph.mulLeft (circleParam k)).trans CircleHomeo.toCircle.symm)

private lemma continuous_rotation : Continuous rotation := by
 apply continuous_of_uncurry
 exact CircleHomeo.toCircle.symm.continuous.comp ((continuous_circleParam.comp continuous_fst).mul
     (CircleHomeo.toCircle.continuous.comp continuous_snd))

private lemma rotation_zero : rotation 0 = Homeomorph.refl Topology.Cell.SquareCircle := by
 ext x : 1
 change CircleHomeo.toCircle.symm ((circleParam 0) * CircleHomeo.toCircle x) = x
 simp

private lemma joined_fixes_base (base : Topology.Cell.SquareCircle) (f : CircleHomeo) :
    ∃g : CircleHomeo, Joined f g ∧ g base = base := by
 obtain ⟨k, h⟩ := circleParam_surj (CircleHomeo.toCircle base*(CircleHomeo.toCircle (f base))⁻¹)
 refine ⟨f.trans (rotation k), ?_, ?_⟩
 · have u : Joined (rotation 0) (rotation k) :=
     ⟨(PathConnectedSpace.somePath 0 k).map continuous_rotation⟩
   rw [rotation_zero] at u
   exact joined_trans (Joined.refl f) u
 change CircleHomeo.toCircle.symm (circleParam k * CircleHomeo.toCircle (f base)) = base
 simp [h]

private def basedParam(k t : ℝ) := squareParam (k+t)

private lemma isCircleParam(k) : CircleParam (basedParam k) :=
  (increasingLift_translate k).squareParam

variable {k : ℝ} {v w : ℝ→ℝ}

private structure PuncturedLift (k : ℝ) (f : CircleHomeo) (v : ℝ→ℝ) : Prop where
  base : f (basedParam k 0) = basedParam k 0
  maps : MapsTo v K K
  commutes(x : ℝ) : x ∈ K → f (basedParam k x) = basedParam k (v x)

private lemma injOn_basedParam (k) : InjOn (basedParam k) K := by
 intro s i t l h
 have a := ((isCircleParam k).eq_iff (Ioo_subset_Icc_self i) (Ioo_subset_Icc_self l)).mp h
 exact a.resolve_right (by rw[mem_Ioo] at i;grind)

private lemma toCircle_basedParam (x) :
    CircleHomeo.toCircle (basedParam k x) = circleParam (k+x) := by
 rw [basedParam, param_eq_inverse]
 exact CircleHomeo.toCircle.apply_symm_apply _

private lemma ne_base {t} (i : t ∈ K) : CircleHomeo.toCircle (basedParam k t) ≠ circleParam k := by
 rw[toCircle_basedParam, circleParam_add]
 have a : t ≠ 0 := i.1.ne'
 intro h
 have r : (k+t) = k := (circleParam_eq_of_close (abs_lt.mpr (by rw[mem_Ioo] at i;constructor<;>linarith))).mp
     (circleParam_add k t|>.trans h)
 grind

private lemma exists_lift {f : CircleHomeo} (b : f (basedParam k 0) = basedParam k 0) :
   ∃ v, PuncturedLift k f v ∧ ContinuousOn v K := by
 have n {t}(i : t ∈ K) : CircleHomeo.toCircle (f (basedParam k t)) ≠ circleParam k := by
   intro q
   have u :=
     f.injective (show f (basedParam k t) = f (basedParam k 0) from CircleHomeo.toCircle.injective
         (by rw[b, q, toCircle_basedParam, add_zero]))
   exact ne_base i (by rw [u, toCircle_basedParam, add_zero])
 let v := fun t => angle k (CircleHomeo.toCircle (f (basedParam k t)))-k
 refine ⟨v, ⟨b, ?_, ?_⟩, ?_⟩
 · intro t i
   have u := angle_gt (n i)
   exact ⟨sub_pos.mpr u.1, by unfold v;linarith [u.2]⟩
 · intro t _
   exact CircleHomeo.toCircle.injective (by rw[toCircle_basedParam]; simp only [v, add_sub_cancel, circleParam_angle])
 intro t i

 have a : ContinuousAt (basedParam k) t :=
   (isCircleParam k).cont.continuousAt (mem_interior_iff_mem_nhds.mp (by rw [interior_Icc];exact i))
 have c := (smoothAt_angle (n i)).cont.comp_of_eq
   (CircleHomeo.toCircle.continuous.continuousAt.comp_of_eq (f.continuous.continuousAt.comp a) (y := f (basedParam k t)) rfl)
   rfl
 exact (c.sub (continuousAt_const (y := k))).continuousWithinAt

private lemma PuncturedLift.inj (p : PuncturedLift k f v) : InjOn v K := by
 intro t i s j u
 exact injOn_basedParam k i j (f.injective (by rw [p.commutes t i, p.commutes s j, u]))

private lemma PuncturedLift.onto (p : PuncturedLift k f v) : SurjOn v K K := by
 intro y h
 obtain ⟨w, q, -⟩ := exists_lift (f := f.symm)
    ((congrArg f.symm p.base.symm).trans (f.symm_apply_apply _))
 refine ⟨w y, q.maps h, injOn_basedParam k (p.maps (q.maps h)) h ?_⟩
 rw [← p.commutes _ (q.maps h), ← q.commutes y h, f.apply_symm_apply]

private theorem exists_increasingLift (p : PuncturedLift k f v) (a : StrictMonoOn v K) :
    ∃q : ℝ→ℝ, IncreasingLift q ∧ q 0 = 0 ∧ ∀t ∈ J, f (basedParam k t) = basedParam k (q t) := by
 let l := fun x : ℝ => if x ∈ K then v x else x
 have e {x}(h : x ∈ K) : l x = v x := ite_eq_left h
 have z : l 0 = 0 := ite_eq_right (by simp)
 have u : l 1 = 1 := ite_eq_right (by simp)
 have n {x}(j:x∈J) : x∈K ∨ x=0 ∨ x=1:=by rw[mem_Icc] at j;rw[mem_Ioo];grind
 have i : StrictMonoOn l J := by
    intro t m s b g
    rcases n m with h|rfl|rfl <;>rcases n b with k|rfl|rfl
    · rw [e h, e k]; exact a h k g
    · exact (not_lt_of_ge m.1 g).elim
    · rw[e h, u];exact (p.maps h).2
    · rw[z, e k];exact (p.maps k).1
    · exact (lt_irrefl _ g).elim
    · rwa[z, u]
    all_goals exact (b.2.not_gt g).elim
 have h : MapsTo l J J := by
   intro t j
   rcases n j with d|rfl|rfl
   · rw[e d]; exact Ioo_subset_Icc_self (p.maps d)
   · rwa [z]
   rwa[u]
 let a := fun x : J => (⟨l x.val, h x.prop⟩:↥(J))
 have surj : Surjective a := by
    rintro ⟨x, t⟩
    rcases n t with y|rfl|rfl
    · obtain ⟨y, r, d⟩ := p.onto y
      exact ⟨⟨y, Ioo_subset_Icc_self r⟩, Subtype.ext ((e r).trans d)⟩
    · exact ⟨⟨0, t⟩, Subtype.ext z⟩
    exact ⟨⟨1, t⟩, Subtype.ext u⟩

 refine ⟨l, ⟨continuousOn_iff_continuous_domRestrict.mpr ?_, i, by rw[u, z, zero_add]⟩, z, ?_⟩
 · exact continuous_subtype_val.comp
    (StrictMono.orderIsoOfSurjective a (fun x y o => i x.prop y.prop o) surj).continuous
 intro t j
 rcases n j with l|rfl|rfl
 · rw[e l, p.commutes _ l]
 · rw[z, p.base]
 rw[u, ← (isCircleParam k).endpoints_eq, p.base]

/-- Convex combination. -/
def interpolate (ℓ : unitInterval) (s t : ℝ) := (1-ℓ.val)*s+ℓ.val*t

@[simp] lemma interpolate_zero (x y) : interpolate 0 x y = x := by simp [interpolate]

@[simp] lemma interpolate_one (x y) : interpolate 1 x y = y := by simp [interpolate]

@[simp] lemma interpolate_self (ℓ x) : interpolate ℓ x x = x := by unfold interpolate;ring

@[fun_prop] lemma continuous_interpolate :
    Continuous fun p : (↥unitInterval×ℝ)×ℝ => interpolate p.1.1 p.1.2 p.2 := by
  unfold interpolate;fun_prop

lemma interpolate_lt {ℓ : unitInterval} (p : 0<ℓ.val) {x x' y y' : ℝ} (a : x ≤ x') (b : y < y') :
    interpolate ℓ x y < interpolate ℓ x' y' :=
 add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr ℓ.prop.2))
   (mul_lt_mul_of_pos_left b p)

lemma interpolate_strict (ℓ : unitInterval) {x x' y y' : ℝ} (a : x < x') (b : y < y') :
    interpolate ℓ x y < interpolate ℓ x' y' := by
 rcases ℓ.prop.1.eq_or_lt with h|h
 · obtain rfl : ℓ = 0 := Subtype.ext h.symm
   simpa
 exact interpolate_lt h a.le b

private lemma joined_refl (p : PuncturedLift k f v) (a : StrictMonoOn v K) :
   Joined f (Homeomorph.refl Topology.Cell.SquareCircle) := by
 obtain ⟨l, r, t, u⟩ := exists_increasingLift p a
 have i : l 1 = 1 := r.period.trans (by rw[t, zero_add])
 have x (d : unitInterval) : IncreasingLift fun s => k+interpolate d (l s) s :=
   ⟨by have q:=r.cont;unfold interpolate;fun_prop, fun _ h _ g m=>by

     exact add_lt_add_right (interpolate_strict d (r.mono h g m) m) k, by rw[t,i];simp⟩
 let g(d : unitInterval) : CircleHomeo := (isCircleParam k).homeo (x d).squareParam
 refine ⟨{
   toFun := g
   continuous_toFun := continuous_of_uncurry ((isCircleParam k).continuous_descend_family (m := fun d t => squareParam (k+interpolate d (l t) t))
       (fun d => (x d).squareParam.endpoints_eq) ?_)
   source' := ?_
   target' := ?_
 }⟩
 · have q : ContinuousOn (fun p : unitInterval×ℝ => l p.2) (univ×ˢJ) :=
        r.cont.comp continuous_snd.continuousOn (fun _ m => m.2)
   exact continuous_squareParam.comp_continuousOn (continuousOn_const.add
       (continuous_interpolate.comp_continuousOn
       ((continuous_fst.continuousOn.prodMk q).prodMk continuous_snd.continuousOn)))
 · ext y : 1
   obtain ⟨b, j, rfl⟩ := (isCircleParam k).surj y
   unfold g
   rw [CircleParam.homeo_apply _ (x _|>.squareParam) j, interpolate_zero, u b j]
   rfl
 · ext y : 1
   obtain ⟨b, j, rfl⟩ := (isCircleParam k).surj y
   unfold g
   rw[CircleParam.homeo_apply _ (x _|>.squareParam) j, interpolate_one];rfl

structure Reflection (r : CircleHomeo) : Prop where
 fixed : ∃x, r x = x
 nontrivial : ∃x, r x ≠ x
 involutive : Involutive r

private lemma not_strictMonoOn_lift (p : Reflection f) (g : PuncturedLift k f v) :
     ¬StrictMonoOn v K := by
 intro m
 obtain ⟨x, h⟩ := p.nontrivial
 obtain ⟨t, i, rfl⟩ := (isCircleParam k).surj x
 have j : t ∈ K := by
   refine ⟨i.1.lt_of_ne (by rintro rfl;exact h g.base), i.2.lt_of_ne (by rintro rfl;rw [← (isCircleParam k).endpoints_eq] at h;exact h g.base)⟩
 have a : v (v t) = t := injOn_basedParam k (g.maps (g.maps j)) j
   (by rw[←g.commutes _ (g.maps j), ←g.commutes _ j, p.involutive])
 rcases lt_trichotomy (v t) t with b|b|b
 · have z := m (g.maps j) j b;rw[a] at z;exact z.not_ge b.le
 · exact h (by rw[g.commutes _ j, b])
 have z := m j (g.maps j) b
 rw[a] at z
 exact z.not_ge b.le

theorem joined_refl_or_reflect (p : Reflection r) (f : CircleHomeo) :
   Joined f (Homeomorph.refl Topology.Cell.SquareCircle) ∨ Joined (r.trans f)
     (Homeomorph.refl Topology.Cell.SquareCircle) := by
 obtain ⟨y, h⟩ := p.fixed
 obtain ⟨k, -, j⟩ := surjOn_squareParam y
 have a: r (basedParam k 0)=basedParam k 0:=by rw[basedParam,add_zero,j,h]
 obtain ⟨b, c, t⟩ := joined_fixes_base (basedParam k 0) f
 obtain ⟨v, d, v'⟩ := exists_lift t
 rcases ContinuousOn.strictMonoOn_of_injOn_Ioo zero_lt_one v' d.inj with ℓ|ℓ
 · exact Or.inl (c.trans (joined_refl d ℓ))
 obtain ⟨w, e, w'⟩ := exists_lift a
 have u :=
   (ContinuousOn.strictMonoOn_of_injOn_Ioo zero_lt_one w' e.inj).resolve_left
     (not_strictMonoOn_lift p e)
 have q : PuncturedLift k (r.trans b) (v ∘ w) :=
   ⟨by simp [e.base,d.base],fun _ i=>d.maps (e.maps i), fun x i=>
      (congrArg b (e.commutes x i)).trans (d.commutes _ (e.maps i))⟩
 exact Or.inr ((joined_trans (Joined.refl _) c).trans (joined_refl q
      (fun _ i _ j l => ℓ (e.maps j) (e.maps i) (u i j l))))

/-- Any two circle homeomorphisms are joined by a path after possibly composing one with a
reflection. -/
theorem either_joined (p : Reflection r) (f g : CircleHomeo) :
   Joined f g ∨ Joined (r.trans f) g := by
 have e (b : CircleHomeo) :
     Joined (b.trans g.symm) (Homeomorph.refl Topology.Cell.SquareCircle) → Joined b g := by
    intro u
    have k: (b.trans g.symm).trans g=b:=by ext:1; simp
    rw [←k];exact joined_trans u (Joined.refl g)
 exact (joined_refl_or_reflect p (f.trans g.symm)).imp (e f) (e (r.trans f))

end CircleHomeo

end

end OAI.Geometry.DiskEmbedding
