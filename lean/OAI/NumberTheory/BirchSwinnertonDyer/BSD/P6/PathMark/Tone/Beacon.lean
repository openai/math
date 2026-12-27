module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Played
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Tensor

/-!
# The trivial tone played by actual bundles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open CategoryTheory Common Sch Plate Filter Topology


namespace Tone
open Function
open scoped TensorProduct
variable {X : QP ℚ} {A B C : Tone X}

/-- Include into the trivial line when lit. -/
structure Beacon (A : Tone X) where
  obj : VB X
  inc : obj ⟶ VB.one X
  lit : A.lit → IsIso inc
  off : ¬ A.lit → Limits.IsZero obj

open Classical in
def beacon (A : Tone X) : Beacon A :=
  if h : A.lit then ⟨VB.one X,𝟙 _, fun _ => by infer_instance, fun k => (k h).elim⟩
  else ⟨VB.nil X,0,fun k => (h k).elim,fun _ => VB.isZero_nil X⟩

abbrev beam (A : Tone X) := A.beacon.obj
def scan (A : Tone X) : beam A ⟶ VB.one X := A.beacon.inc

def read (A : Tone X) (x : X.space.All) : (beam A).fiber x →ₗ[ℂ] ℂ := (scan A).atPt x

theorem scan_iso (h : A.lit) : IsIso (scan A) := A.beacon.lit h
theorem zero (h : ¬ A.lit) : Limits.IsZero (beam A) := A.beacon.off h

theorem subsingleton (h : ¬ A.lit) (x) : Subsingleton ((beam A).fiber x) :=
  Module.finrank_zero_iff.mp (VB.isZero_iff.mp (zero h) x)

theorem mute (h : ¬ A.lit) {x} (v : (beam A).fiber x) : A.read x v = 0 := by
  rw [(subsingleton h x).elim v 0,map_zero]

theorem reads (A : Tone X) (x) : Injective (A.read x) := by
  by_cases h : A.lit
  · have := scan_iso h
    exact VB.inj A.scan x
  · exact fun _ _ _ => (subsingleton h x).elim ..

open Classical in
def home (A : Tone X) : VB.one X ⟶ beam A :=
  if h : A.lit then have := scan_iso h; inv A.scan else 0

theorem home_lit (h : A.lit) : A.home = have := scan_iso h; inv A.scan := _root_.dite_eq_left h

theorem read_home (h : A.lit) (x) (v : ℂ) : A.read x (A.home.atPt x v) = v := by
  have := scan_iso h
  rw [home_lit h]
  exact congrArg (fun f => VB.Hom.atPt f x v) (IsIso.inv_hom_id A.scan)

def strike (f : A ⟶ B) : beam A ⟶ beam B :=
  A.scan ≫ ⟨fun x => f.val x • (LinearMap.id : ℂ →ₗ[ℂ] ℂ),
    fun h => (f.alg _).mul h⟩ ≫ B.home

theorem read_strike (f : A ⟶ B) (x) (v) :
    B.read x ((strike f).atPt x v) = f.val x * A.read x v := by
  by_cases h : B.lit
  · exact read_home h x _
  · rw [mute h,right_van f h,Pi.zero_apply,zero_mul]

@[instance_reducible] def play : Tone X ⥤ VB X where
  obj := beam
  map := strike
  map_id A := VB.hom_ext fun x v =>
    A.reads x <| (read_strike _ _ _).trans (show _ = A.read x v by
      by_cases h : A.lit
      · rw [id_val,bit_lit h, Pi.one_apply, one_mul]
      · rw [mute h,mul_zero])
  map_comp {A B C} f g := VB.hom_ext fun x v =>
    C.reads x (by rw [VB.comp_atPt, LinearMap.comp_apply,
      read_strike,comp_val,read_strike,read_strike,
      Pi.mul_apply,mul_comm (f.val x),mul_assoc])

def played : Played (play ⋙ VB.toFabric X) where
  ribbon A := (beam A).ribbon
  inc A := A.scan.fabric
  val := read_strike
  «on» A h := by
    have := scan_iso h
    change IsIso ((VB.toFabric X).map A.scan)
    infer_instance
  quiet _ := subsingleton

theorem short_play {f : A ⟶ B} {g : B ⟶ C} (h : (aces X).short f g) :
    VB.Short (play.map f) (play.map g) :=
  ⟨fun _ => (played.ses h _).1,fun _ => (played.ses h _).2,fun _ => (played.ses h _).3⟩

def duet (A B : Tone X) : (beam A).tensor (beam B) ⟶ beam (A*B) :=
  A.scan.tensor B.scan ≫ (VB.leftUnit _).hom ≫ (A*B).home

theorem read_duet (A B : Tone X) (x) (v : (beam A).fiber x) (w : (beam B).fiber x) :
    (A*B).read x ((duet A B).atPt x (v ⊗ₜ w)) = A.read x v * B.read x w := by
  by_cases h : (A*B).lit
  · exact read_home h x _
  · rw [mute h]
    by_cases ha : A.lit
    · rw [mute (A := B) (fun hb => h ⟨ha,hb⟩),mul_zero]
    · rw [mute ha, zero_mul]

instance (A B : Tone X) : IsIso (duet A B) := by
  by_cases h : (A*B).lit
  · have i := scan_iso h
    have iA := scan_iso h.1
    have iB := scan_iso h.2
    have iAB : IsIso (A.scan.tensor B.scan) :=
      (VB.tensorIso (asIso A.scan) (asIso B.scan)).isIso_hom
    rw [duet,home_lit h]; infer_instance
  · refine Limits.IsZero.isIso ?_ (zero h) _
    by_cases ha : A.lit
    · exact (VB.leftTensor _).map_isZero (zero (A := B) (fun hb => h ⟨ha,hb⟩))
    · exact (VB.rightTensor _).map_isZero (zero ha)

attribute [local instance_reducible] tensor

/-- Compatibility up to natural isomorphism is enough here. -/
def playTensor :
    play.prod play ⋙ VB.tensorF X ≅ tensor ⋙ play :=
  NatIso.ofComponents (fun p => (asIso (duet p.1 p.2) :
      (beam p.1).tensor (beam p.2) ≅ beam (p.1 * p.2))) (by
    intro p q f
    refine VB.tensor_ext fun x v w => (q.1*q.2).reads x ?_
    change (q.1*q.2).read x ((duet _ _).atPt x
      ((strike f.1).atPt x v ⊗ₜ (strike f.2).atPt x w)) =
      (q.1*q.2).read x ((strike (tensor.map f)).atPt x ((duet _ _).atPt x (v ⊗ₜ w)))
    refine Eq.trans ?_ (read_strike (tensor.map f) x
      ((duet p.1 p.2).atPt x (v ⊗ₜ w))).symm
    rw [read_duet, read_strike, read_strike, tensor_val, Pi.mul_apply]
    rw [mul_mul_mul_comm]
    exact congrArg (_ * ·) (read_duet p.1 p.2 x v w).symm)

def playTop : play.obj (top X) ≅ VB.one X :=
  have := scan_iso (lit_top (X := X))
  asIso (top X).scan

theorem intertwine (f : top X ⟶ top X) (g : VB.one X ⟶ VB.one X)
    (h : g.value = f.val) :
    play.map f ≫ playTop.hom = playTop.hom ≫ g :=
  VB.hom_ext fun x v =>
    (read_strike f x v).trans (by
      rw [VB.comp_atPt,LinearMap.comp_apply,VB.atPt_eq,h]
      exact mul_comm ..)

end Tone


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
