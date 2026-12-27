module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.PathAlgebra
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.March
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Move
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Stable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.FiberedOps

/-!
# Seeing fibers in total paths
-/

@[expose] public noncomputable section

/-! ## Linearized conjugation -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate
open CategoryTheory

open Common TruncPath

namespace Conjugate

section
variable {X : Type} [TopologicalSpace X] {x y z : X} (d : ℕ)

def apply (p : Arc x y) : P ℚ d x x →ₗ[ℚ] P ℚ d y y :=
  (comp (cls ℚ d p.symm)).comp (comp.flip (cls ℚ d p))

lemma apply_trans (p : Arc x y) (q : Arc y z) (u) :
    apply d (p.trans q) u = apply d q (apply d p u) := by
  simp [apply,symm_comp,← comp_cls,TruncPath.comp_assoc]

lemma nil :
    NilIndex (fun p : Arc x x => (apply d p).toAddMonoidHom) (d+1) := by
  suffices key : ∀ n m : ℕ, n+m=d+1 → ∀ u ∈ length m,
      NilDeg (fun p : Arc x x => (apply d p).toAddMonoidHom) n u from fun u => key _ 0 rfl u trivial
  intro n
  induction n with
  | zero =>
    intro m e u h
    simpa [show m=d+1 by omega,length_end] using h
  | succ n ih =>
    intro m e u h
    refine nilDeg_succ.mpr fun p => ih (m+1) (by omega) _ ?_
    change cls ℚ d p.symm * (u * cls ℚ d p) - u ∈ _
    have h1 := mul_length h (show cls ℚ d p ∈ length 0 from trivial)
    have h2 := mul_length (cls_sub_one p.symm) h1
    have h3 := mul_length h (cls_sub_one p)
    rw [Nat.add_zero,add_comm 1] at h2
    simpa [sub_mul,mul_sub] using (length (m+1)).add_mem h2 h3

def lin : P ℚ d x y →ₗ[ℚ] P ℚ d x x →ₗ[ℚ] P ℚ d y y :=
  (march d (apply d)).flip

lemma cls_lin (p : Arc x y) (u) :
    lin d (cls ℚ d p) u = comp (cls ℚ d p.symm) (comp u (cls ℚ d p)) :=
  march_cls _ (apply d) (nil d) (fun g p u => apply_trans d g p u) ..

end

open QP
variable {k V : Type} [Field k]
    (X : QP k) [X.Linked] (b : V → k →+* Qbar) (d : ℕ) (x y : X.Seat)

lemma cord :
    (X.path b d x y).Pair (X.path b d x x) (X.path b d y y) (fun _ => lin d) := by
  have front := (X.path_comp b d y x y).pre (X.path_rev b d x y)
  have rear := (X.path_comp b d x x y).flip
  have chain := (Cord.pair_comp _ _ _).compl₁₂ front.curry rear.curry
  apply (X.path_trunc b (d+d) x y (Nat.le_add_right ..)).pair_of_surjective (fun _ => trunc_surjective _)
  apply Cord.Hom.uncurry
  apply (chain.lift.comp (X.path_duplicate b d d x y)).congr
  intro v
  ext p : 1

  rw [LinearMap.comp_apply]
  erw [LinearMap.comp_apply, duplicate_cls,trunc_cls,TensorProduct.lift.tmul]
  refine LinearMap.ext fun u => ?_
  change comp (rev (cls ℚ d p)) (comp u (cls ℚ d p)) = _
  rw [rev_cls,cls_lin]

end Conjugate
end BSD.Plate

/-! ## Path-connected total space -/

namespace BSD.Plate
open CategoryTheory

open Common
open scoped Common.Analytic
open Function TopologicalSpace _root_.Path.Homotopic.Quotient Path.Homotopic.Quotient PathQ

namespace QP

variable {R : Type} [CommRing R] {Y : QP R} {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {σ : Param R B} {x y z : B}

private lemma push {f : A → B} (hf : Continuous f) {x y} (h : Joined x y) :
    Joined (f x) (f y) := ⟨h.somePath.map hf⟩

lemma Threaded.joined_over (t : Y.Threaded σ) (p : PathQ x y)
    (u : Y.space.pt (σ y)) :
    ∃ v, Joined (Y.space.incl σ x v) (Y.space.incl σ y u) := by
  induction p using PathSys.path_induction with
  | step f hf =>
    obtain ⟨e,he,h⟩ := (t f hf).trivialize 1
    obtain ⟨⟨a,v⟩,hv⟩ := e.surjective (0,u)
    have ha := he ⟨a,v⟩
    rw [hv] at ha
    change 0 = a at ha
    subst a
    refine ⟨v,?_⟩
    have k : Joined (e ⟨0,v⟩) (e ⟨1,u⟩) := by
      rw [hv,h]
      exact push (continuous_id.prodMk continuous_const) (PathConnectedSpace.joined ..)
    have k' := push e.symm.continuous k
    rw [e.symm_apply_apply,e.symm_apply_apply] at k'
    exact push (Y.space.continuous_pullTotal σ f hf) k'

lemma Threaded.connected_total (t : Y.Threaded σ) [PathConnectedSpace B]
    (x : B) (h : PathConnectedSpace (Y.space.pt (σ x))) :
    PathConnectedSpace (Y.space.total σ) := by
  obtain ⟨u⟩ := h.nonempty
  have j (w : Y.space.total σ) : Joined (Y.space.incl σ x u) w := by
    obtain ⟨y,v⟩ := w
    obtain ⟨z,e⟩ := t.joined_over (PathQ.some x y) v
    exact (push (Y.space.continuous_incl σ x) (h.joined u z)).trans e
  exact ⟨⟨⟨x,u⟩⟩,fun _ _ => (j _).symm.trans (j _)⟩

end QP
end BSD.Plate

/-! ## Detecting fiber paths in the total space -/

namespace BSD.Plate
open CategoryTheory

open Common
open scoped Common.Analytic
open Function TopologicalSpace _root_.Path.Homotopic.Quotient Path.Homotopic.Quotient PathQ

namespace QP

variable {R : Type} [CommRing R] {Y : QP R} {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {σ : Param R B} {x y z : B}

namespace Threaded
open TruncPath
variable (t : Y.Threaded σ) (s : Y.Seat) (d : ℕ) (q : PathQ x y)

local notation "P" x:arg => Y.tPath (σ x) d s s

abbrev Whole (s : Y.Seat) (σ : Param R B) (d : ℕ) (x : B) :=
  TruncPath.P ℚ d (rail s σ x) (rail s σ x)

abbrev upstairs (s : Y.Seat) (σ : Param R B) (d : ℕ) (x : B) :
    Y.tPath (σ x) d s s →ₗ[ℚ] Whole s σ d x :=
  TruncPath.map ⟨_, Y.space.continuous_incl σ x⟩

lemma upstairs_cls (g) :
    upstairs s σ d x (cls ℚ d g) = cls ℚ d (rise Y σ x g) :=
  map_cls ..

variable (x)
local notation "L" => PathQ (rail s σ x) (rail s σ x)

/-- Total-loop action on the fiber path module. -/
def act (p : L) : P x →ₗ[ℚ] P x :=
  (comp.flip (cls ℚ d (t.factor s p).choose)).comp (t.tilt s d (lower Y p))

lemma act_eq (p : L) (u) :
    t.act x s d p u = t.tilt s d (lower Y p) u * cls ℚ d (t.factor s p).choose := rfl

lemma act_cls (p : L) (g) :
    t.act x s d p (cls ℚ d g) = cls ℚ d ((t.ride s).along p g) := by
  rw [act_eq, tilt_cls, TruncPath.mul_def, comp_cls]
  conv => rhs; rw [(t.factor s p).choose_spec]
  erw [PathSys.along_trans,ride_fiber]

lemma act_trans (p q : L) (u) :
    t.act x s d (p.trans q) u = t.act x s d q (t.act x s d p u) := by
  induction u using TruncPath.P.inductionOn with
  | cls => rw [act_cls,act_cls,act_cls,PathSys.along_trans]
  | _ => simp_all

lemma detect {A : Type} [AddCommGroup A] [Module ℚ A] (f : P x →ₗ[ℚ] A)
    (F : ℕ → Submodule ℚ (P x)) (top : F 0 = ⊤) (anti : Antitone F)
    (kill : ∀ u, u ∈ F (d+1) → f u = 0)
    (post : ∀ i u, u ∈ F i → ∀ g, u * cls ℚ d g - u ∈ F (i+1))
    (vary : ∀ i u, u ∈ F i → ∀ q : PathQ x x, t.tilt s d q u - u ∈ F (i+1)) :
    ∃ v : Whole s σ d x →ₗ[ℚ] A, ∀ u, v (upstairs s σ d x u) = f u := by
  have stable {i} {u v} (h : u ∈ F i) (k : v - u ∈ F (i+1)) : v ∈ F i := by
    simpa using (F i).add_mem (anti (Nat.le_succ _) k) h
  have nil (p : L) (i u) (h : u ∈ F i) : t.act x s d p u - u ∈ F (i+1) := by
    have v := vary i u h (lower Y p)
    simpa [act_eq] using! (F (i+1)).add_mem (post i _ (stable h v) (t.factor s p).choose) v
  have ord (n i : ℕ) (e : n + i = d+1) (u) (h : u ∈ F i) :
      Order n (fun p => f (t.act x s d p u)) := by
    induction n generalizing i u with
    | zero =>
      have : i = d+1 := by omega
      subst i
      exact order_zero.mpr (fun p => kill _ (stable h (nil p _ _ h)))
    | succ n ih =>
      rw [order_succ]
      intro p
      simpa only [map_sub,act_trans] using ih (i+1) (by omega) _ (nil p i u h)
  refine ⟨lift ℚ d _ (ord (d+1) 0 rfl (cls ℚ d (.refl _)) (by rw [top]; trivial)), fun u => ?_⟩
  induction u using TruncPath.P.inductionOn with
  | cls =>
    rw [upstairs_cls,lift_cls,act_cls]
    erw [ride_fiber,refl_trans]
  | _ => simp_all

end Threaded
end QP
end BSD.Plate

/-! ## Transport via conjugation -/

namespace BSD.Plate
open CategoryTheory

open Common
open scoped Common.Analytic
open Function TopologicalSpace _root_.Path.Homotopic.Quotient Path.Homotopic.Quotient PathQ

namespace QP

variable {R : Type} [CommRing R] {Y : QP R} {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {σ : Param R B} {x y z : B}

namespace Threaded
open TruncPath
variable (t : Y.Threaded σ) (s : Y.Seat) (d : ℕ) (q : PathQ x y)

local notation "P" x:arg => Y.tPath (σ x) d s s

abbrev sectionP (s : Y.Seat) (σ : Param R B) (d : ℕ) (x y : B) :
    TruncPath.P ℚ d x y →ₗ[ℚ] TruncPath.P ℚ d (rail s σ x) (rail s σ y) :=
  TruncPath.map ⟨_,continuous_rail s σ⟩

lemma sectionP_cls : sectionP s σ d x y (cls ℚ d q) = cls ℚ d (railQ s σ q) :=
  map_cls ..

abbrev shift (s : Y.Seat) (σ : Param R B) (d : ℕ) (x y : B) :
    TruncPath.P ℚ d x y →ₗ[ℚ] Y.tPath (σ x) d s s →ₗ[ℚ] Whole s σ d y :=
  (Conjugate.lin d).compl₁₂ (sectionP s σ d x y) (upstairs s σ d x)

lemma shift_cls (p) :
    shift s σ d x y (cls ℚ d q) p = upstairs s σ d y (t.tilt s d q p) := by
  induction p using TruncPath.P.inductionOn with
  | cls g =>
    rw [tilt_cls,upstairs_cls]
    rw [shift, LinearMap.compl₁₂_apply, upstairs_cls,sectionP_cls,Conjugate.cls_lin,
      comp_cls,comp_cls]
    exact congrArg _ ((symm_left ..).mpr (t.slide s q g))
  | _ => simp_all

include t in
lemma shift_mem (p u) : shift s σ d x y p u ∈ (upstairs s σ d y).range := by
  induction p with
  | cls q => exact ⟨_,(shift_cls t s d q u).symm⟩
  | zero => simp
  | add _ _ h k => rw [map_add]; exact (upstairs s σ d y).range.add_mem h k
  | smul n _ h => rw [map_smul]; exact (upstairs s σ d y).range.smul_mem n h

end Threaded
end QP
end BSD.Plate

/-! ## Factor through image -/

namespace BSD.Plate

namespace Cord

variable {G : Mesh} {X Y Z W H : Cord G}

lemma Hom.through {g i} (hg : X.Hom Y g) (hi : Z.Hom Y i)
    (mem : ∀ v x, g v x ∈ (i v).range)
    (f : ∀ v, Y v →ₗ[ℚ] W v) (hf : Z.Hom W (fun v => (f v).comp (i v))) :
    X.Hom W (fun v => (f v).comp (g v)) := by
  have h : (Y.sub _ hi.range).Hom W (fun v => (f v).domRestrict _) :=
    hi.rangeRestrict.of_surjective (fun _ => LinearMap.surjective_rangeRestrict _) hf
  exact h.comp (hg.codRestrict hi.range mem)

lemma Pair.through {g i} (hg : X.Pair H Y g) (hi : Z.Hom Y i)
    (mem : ∀ v x h, g v x h ∈ (i v).range)
    (f : ∀ v, Y v →ₗ[ℚ] W v) (hf : Z.Hom W (fun v => (f v).comp (i v))) :
    X.Pair H W (fun v => (g v).compr₂ (f v)) := by
  have h := hg.lift.through hi (by
    intro v x
    induction x using _root_.TensorProduct.inductionOn with
    | tmul => erw [TensorProduct.lift.tmul]; exact mem ..
    | add _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k) f hf
  apply h.curry.congr_apply
  intro v x y
  exact congrArg (f v) (TensorProduct.lift.tmul ..)

end Cord
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
