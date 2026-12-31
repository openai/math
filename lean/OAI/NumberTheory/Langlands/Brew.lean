module

public import OAI.NumberTheory.Langlands.UFrame.Raw
public import OAI.NumberTheory.Langlands.UFrame.StorageUltra
public import OAI.NumberTheory.Langlands.Stored.Induces

/-!
# Brewing clouds

A measured ultralimit operation for clouds (rich running wire systems with
storage/handles, and optionally central scalars).

For `P : I → Cloud`, `U : UFrame I`, the cloud `U.brew P` consists of

* wires: sequences of bounded rank, `U.Spool P`. Raw sequences (cf.
  `U.pass P`, `U.feed P`, `U.bconst`).
* modules: measured ultralimit, uniformly bounded width and prefix growth.
  Use the usual measured ultralimit API at `U.jar P`. In particular the
  representative of each free window is the expected sequence.
* store: ultraproduct.

Sequences of through matrices give through matrices on the brew,
by `U.bmat P`.

This is the API file; `Brew` states the existence theorem.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac Topology
open Filter

variable [Serre.Available.{0}]

namespace UFrame

variable [DepthStepping.{0,0}]
variable {I : Type} (U : UFrame I) (P : I → Cloud)

/-- Compatibility conditions on a running structure on the brewed wires. -/
structure JarRunning (R : (U.jarW P).Running (U.store fun i => (P i).S)) : Prop where
  handles : R.HasHandles
  wr_map (d : ℝ) (X Y : U.Spool P)
      (f : ∀ i, Mor ((P i).W.eval d (U.pass P i X)) ((P i).W.eval d (U.pass P i Y)))
      (Z : U.Spool P) :
      (R.activeAt d).wr ((U.jar P).map
        ((U.jarW P).eval d X) ((U.jarW P).eval d Y) f) Z =
      (U.jar P).map _ _ fun i => ((P i).R.activeAt d).wr (f i) (U.pass P i Z)
  move_map (d : ℝ) (X Y : U.Spool P)
      (m : ∀ i, (P i).S.Move)
      (f : ∀ i, Mor ((P i).W.eval d (U.pass P i X)) ((P i).W.eval d (U.pass P i Y))) :
      (R.storedAt d).move (U.cls m) ((U.jar P).map
        ((U.jarW P).eval d X) ((U.jarW P).eval d Y) f) =
      (U.jar P).map _ _ fun i => ((P i).R.storedAt d).move (m i) (f i)
  isHandle (E : U.Spool P) (t : ∀ i, (P i).S.Region)
      (s : ∀ i, (P i).W.Mat (U.pass P i E) (U.pass P i E))
      (h : ∀ᶠ i in U.f, (P i).R.stored.IsHandle (t i) (s i)) :
      R.stored.IsHandle (U.cls t) (U.jarMat P E E s)
  induces (E : U.Spool P) (m : ∀ i, (P i).S.Move)
      (s : ∀ i, (P i).W.Mat (U.pass P i E) (U.pass P i E))
      (h : ∀ᶠ i in U.f, (P i).R.stored.Induces (m i) (s i)) :
      R.stored.Induces (U.cls m) (U.jarMat P E E s)

end UFrame

/-- Existence theorem for brewing clouds. -/
class Brew : Prop extends DepthStepping.{0,0} where
  jarRich {I : Type} (U : UFrame I) (P : I → Cloud) : (U.jarW P).Rich
  fractions {I : Type} (U : UFrame I) (P : I → Cloud) : U.JarFractions P
  hasRunning {I : Type} (U : UFrame I) (P : I → Cloud) : ∃ R, U.JarRunning P R

namespace UFrame

variable [Brew]
variable {I : Type} (U : UFrame I) (P : I → Cloud)

instance : U.JarFractions P := Brew.fractions U P

/-- Brew clouds along an ultrafilter. -/
@[instance_reducible]
def brew : Cloud where
  N := U.Spool P
  C := (U.jar P).cat
  W := U.jarW P
  rich := Brew.jarRich ..
  S := U.store fun i => (P i).S
  directed := U.directed_store _
  R := (Brew.hasRunning U P).choose
  handles := (Brew.hasRunning U P).choose_spec.handles

/-- Class of a sequence of moves. -/
@[instance_reducible]
def bmove (m : ∀ i, (P i).S.Move) : (U.brew P).S.Move := U.cls m

theorem brew_rep (d : ℝ) (X : (U.brew P).N) (i : I) :
    ((U.brew P).W.eval d X).rep i = (P i).W.eval d (U.pass P i X) := rfl

theorem brew_transfers : (U.jar P).Transfers (fun i => len (P i).C) (len (U.brew P).C) :=
  U.jar_transfers P

theorem tendsto_brew_rank (X : (U.brew P).N) :
    Tendsto (fun i => (P i).W.rank (U.pass P i X)) U.f (𝓝 ((U.brew P).W.rank X)) :=
  U.tendsto_spoolRank P X

theorem brew_map (d : ℝ) {X Y : (U.brew P).N} (f : Mor X Y) :
    ((U.brew P).W.eval d).map f = (U.jar P).map _ _
      fun i => ((P i).W.eval d).map ((U.pass P i).map f) := rfl

theorem brew_down {d e : ℝ} (h : e ≤ d) (X : (U.brew P).N) :
    (U.brew P).W.down h X = (U.jar P).map _ _ fun i => (P i).W.down h (U.pass P i X) := rfl

theorem brew_running : U.JarRunning P (U.brew P).R :=
  (Brew.hasRunning U P).choose_spec

/-- Pass matrix sequences to the brew. -/
def bmat (X Y : (U.brew P).N) (f : ∀ i, (P i).W.Mat (U.pass P i X) (U.pass P i Y)) :
    (U.brew P).W.Mat X Y :=
  U.jarMat P X Y f

/-- Clearing in through matrices over the brew. -/
theorem bmat_clear (X Y : (U.brew P).N) (f : (U.brew P).W.Mat X Y) :
    ∃ a b, (U.bmat P X X a).IsIso ∧ U.bmat P X X a ≫ₐ f = U.bmat P X Y b :=
  JarFractions.fraction X Y f

theorem coeff_bmat (X Y : (U.brew P).N)
    (f : ∀ i, (P i).W.Mat (U.pass P i X) (U.pass P i Y)) (d : ℝ) :
    (U.brew P).W.coeff (U.bmat P X Y f) d =
    (U.jar P).map _ _ fun i => (P i).W.coeff (f i) d := rfl

theorem brew_wr_map (d : ℝ) (X Y : (U.brew P).N)
    (f : ∀ i, Mor ((P i).W.eval d (U.pass P i X)) ((P i).W.eval d (U.pass P i Y)))
    (Z : (U.brew P).N) :
    ((U.brew P).R.activeAt d).wr ((U.jar P).map
      ((U.brew P).W.eval d X) ((U.brew P).W.eval d Y) f) Z =
    (U.jar P).map _ _ fun i => ((P i).R.activeAt d).wr (f i) (U.pass P i Z) :=
  (U.brew_running P).wr_map d X Y f Z

theorem brew_move_map (d : ℝ) (X Y : (U.brew P).N)
    (m : ∀ i, (P i).S.Move)
    (f : ∀ i, Mor ((P i).W.eval d (U.pass P i X)) ((P i).W.eval d (U.pass P i Y))) :
    ((U.brew P).R.storedAt d).move (U.cls m) ((U.jar P).map
      ((U.brew P).W.eval d X) ((U.brew P).W.eval d Y) f) =
    (U.jar P).map _ _ fun i => ((P i).R.storedAt d).move (m i) (f i) :=
  (U.brew_running P).move_map d X Y m f

theorem brew_isHandle (E : (U.brew P).N) (t : ∀ i, (P i).S.Region)
    (s : ∀ i, (P i).W.Mat (U.pass P i E) (U.pass P i E))
    (h : ∀ᶠ i in U.f, (P i).R.stored.IsHandle (t i) (s i)) :
    (U.brew P).R.stored.IsHandle (U.cls t) (U.bmat P E E s) :=
  (U.brew_running P).isHandle E t s h

theorem brew_induces (E : (U.brew P).N) (m : ∀ i, (P i).S.Move)
    (s : ∀ i, (P i).W.Mat (U.pass P i E) (U.pass P i E))
    (h : ∀ᶠ i in U.f, (P i).R.stored.Induces (m i) (s i)) :
    (U.brew P).R.stored.Induces (U.cls m) (U.bmat P E E s) :=
  (U.brew_running P).induces E m s h

section

variable (X Y Z : (U.brew P).N)
  (f g : ∀ i, (P i).W.Mat (U.pass P i X) (U.pass P i Y))

theorem bmat_wire (a : Mor X Y) :
    U.bmat P X Y (fun i => (P i).W.wire.map ((U.pass P i).map a)) =
    (U.brew P).W.wire.map a :=
  U.jarMat_wire P X Y a

theorem bmat_seq (k : ∀ i, (P i).W.Mat (U.pass P i Y) (U.pass P i Z)) :
    U.bmat P X Z (fun i => f i ≫ₐ k i) = U.bmat P X Y f ≫ₐ U.bmat P Y Z k :=
  U.jarMat_seq P X Y Z f k

theorem bmat_add :
    U.bmat P X Y (fun i => f i + g i) = U.bmat P X Y f + U.bmat P X Y g :=
  U.jarMat_add P X Y f g

@[simp] theorem bmat_aid :
    U.bmat P X X (fun i => aid ((P i).W.wire (U.pass P i X))) =
    aid ((U.brew P).W.wire X) :=
  U.jarMat_aid P X

@[simp] theorem bmat_zero : U.bmat P X Y (fun _ => 0) = 0 :=
  U.jarMat_zero P X Y

theorem bmat_congr (h : ∀ i, f i = g i) : U.bmat P X Y f = U.bmat P X Y g :=
  U.jarMat_congr P X Y f g h

theorem bmat_congr_ae (h : ∀ᶠ i in U.f, f i = g i) : U.bmat P X Y f = U.bmat P X Y g :=
  U.jarMat_congr_ae P X Y f g h

theorem bmat_wr :
    U.bmat P (X ⊗ₒ Z) (Y ⊗ₒ Z) (fun i => (P i).R.active.wr (f i) (U.pass P i Z)) =
    (U.brew P).R.active.wr (U.bmat P X Y f) Z := by
  apply Wires.coeff_ext
  intro d
  rw [Wires.Running.coeff_wr, coeff_bmat, coeff_bmat, brew_wr_map]
  exact (U.jar P).map_congr _ _ fun i => (P i).R.coeff_wr ..

theorem bmat_move (m : ∀ i, (P i).S.Move) :
    U.bmat P X Y (fun i => (P i).R.stored.move (m i) (f i)) =
    (U.brew P).R.stored.move (U.cls m) (U.bmat P X Y f) := by
  apply Wires.coeff_ext
  intro d
  rw [Wires.Running.coeff_move, coeff_bmat, coeff_bmat, brew_move_map]
  exact (U.jar P).map_congr _ _ fun i => (P i).R.coeff_move ..

theorem supports_bmat (t : ∀ i, (P i).S.Region)
    (h : ∀ᶠ i in U.f, (P i).R.stored.Supports (t i) (f i)) :
    (U.brew P).R.stored.Supports (U.cls t) (U.bmat P X Y f) := by
  intro m' n' e
  obtain ⟨m,rfl⟩ := U.cls_surjective m'
  obtain ⟨n,rfl⟩ := U.cls_surjective n'
  rw [← bmat_move, ← bmat_move]
  exact U.bmat_congr_ae P _ _ _ _ ((h.and ((U.store_agree _ _ _ _).mp e)).mono fun i hi => hi.1 hi.2)

theorem tendsto_crk_bmat (d : ℝ) :
    Tendsto (fun i => (P i).W.crk d (f i)) U.f
      (𝓝 ((U.brew P).W.crk d (U.bmat P X Y f))) :=
  U.tendsto_crk_jarMat P X Y f d

end

section

variable [∀ i, (P i).Central]

/-- Optional central scalars from the inputs. -/
instance : (U.brew P).Central where
  tau s X := (U.jar P).map _ _ fun i => tau s (X.rep i)
  tau_nonpos hs X := by
    rw [← (U.jar P).map_aid]
    exact (U.jar P).map_congr _ _ fun i => tau_nonpos hs _
  tau_add hs ht X := by
    rw [← ULPlan.map_seq]
    exact (U.jar P).map_congr _ _ fun i => tau_add hs ht _
  tau_nat s X Y f := by
    symm
    refine (U.jar P).natural (.id _) (.id _)
      (fun X => (U.jar P).map X X fun i => tau s (X.rep i)) ?_ f
    intro A B g
    simp only [AF.id]
    rw [← ULPlan.map_seq, ← ULPlan.map_seq]
    exact (U.jar P).map_congr _ _ fun i => (tau_nat s _).symm
  tau_range' s X := by
    change ((U.jar P).map X X _).range = _
    rw [← ULPlan.sub_range, ← (U.jar_preservesDepth P).sub_D]
    exact (U.jar P).sub_congr _ fun i => tau_range ..
  tau_ker' s X := by
    change ((U.jar P).map X X _).ker = _
    rw [← ULPlan.sub_ker, ← (U.jar_preservesDepth P).sub_K]
    exact (U.jar P).sub_congr _ fun i => tau_ker ..
  wr' d s X Y := by
    rw [brew_wr_map]
    exact (U.jar P).map_congr _ _ fun i => Cloud.Central.wr' ..
  move' d s m X := by
    obtain ⟨m,rfl⟩ := U.cls_surjective m
    rw [brew_move_map]
    exact (U.jar P).map_congr _ _ fun i => Cloud.Central.move' ..

theorem brew_tau (s : ℝ) (X : (U.brew P).C) :
    tau s X = (U.jar P).map _ _ fun i => tau s (X.rep i) := rfl

theorem bmat_scalar (s : ℝ) (X : (U.brew P).N) :
    U.bmat P X X (fun i => (P i).W.scalar s (U.pass P i X)) =
    (U.brew P).W.scalar s X := by
  apply Wires.coeff_ext
  intro d
  rw [Wires.coeff_scalar, brew_tau, coeff_bmat]
  exact (U.jar P).map_congr _ _ fun i => (P i).W.coeff_scalar ..

end

end UFrame
end OAI.NumberTheory.Langlands
