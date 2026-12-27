module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.CohomPlaces
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Tower.Etale

/-!
# The full tower modules
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato

open Common _root_.CategoryTheory CategoryTheory Function P6.Patch
open BSDSpec.Kato (Tower Shelf Layer)
open scoped BSDSpec.Kato
open Nat (Primes)
open scoped Matrix

/-- Untwisted coefficient lattice. -/
structure Lattice (p : Primes) (ι : Type) [Fintype ι] [DecidableEq ι] where
  ρ : RepMat Γ ι ℤ_[p]
  cont : Continuous ρ

variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : Lattice p ι) (W : Tower p)

def universal : Γ →* W.Ω :=
  (Units.coeHom _).comp (W.ψ.comp (cyc ℚ p))

namespace Lattice

def twist : RepMat Γ ι W.Ω :=
  twistM (universal W) (pushM (algebraMap _ _) L.ρ)

lemma cont_twist : Continuous (L.twist W) :=
  (Units.continuous_val.comp (W.continuous_ψ.comp (cyc_continuous ℚ p))).smul
    (continuous_matrix fun i j =>
      (continuous_algebraMap _ _).comp (L.cont.matrix_elem i j))

variable (A : Type) [AddCommGroup A] [TopologicalSpace A] [Module W.Ω A]
    [IsTopologicalAddGroup A] [ContinuousSMul W.Ω A]

abbrev rep : CRep W.Ω Γ := .of (W := ι → A)
  { toFun := fun g => actL A (L.twist W g)
    map_one' := by rw [map_one]; exact LinearMap.ext fun x => one_act x
    map_mul' := fun _ _ => by rw [map_mul]; exact LinearMap.ext fun x => mul_act _ _ x }
  (continuous_pi fun i => continuous_finsetSum _ fun j _ =>
    (((L.cont_twist W).matrix_elem i j).comp continuous_fst).smul
      ((continuous_apply j).comp continuous_snd))

abbrev full := L.rep W W.Ω

variable {A} {B : Type} [AddCommGroup B] [TopologicalSpace B] [Module W.Ω B]
    [IsTopologicalAddGroup B] [ContinuousSMul W.Ω B]

def repMap (f : A →ₗ[W.Ω] B) (hf : Continuous f) :
    L.rep W A ⟶ L.rep W B where
  hom := LinearMap.piMap fun _ => f
  comm _ _ := map_act ..
  cont := continuous_pi fun i => hf.comp (continuous_apply i)

structure Hom (L L' : Lattice p ι) where
  mat : Matrix ι ι ℤ_[p]
  square (g) : mat * L.ρ g = L'.ρ g * mat

variable {L} {L' : Lattice p ι}

variable (A) in
def Hom.rep (h : L.Hom L') : L.rep W A ⟶ L'.rep W A where
  hom := actL A (h.mat.map (algebraMap _ _))
  comm g x := by
    change act _ (act (L.twist W g) x) = act (L'.twist W g) (act _ x)
    rw [← mul_act, ← mul_act, twist, twist, twistM_apply, twistM_apply, mul_smul_comm, smul_mul_assoc]
    change act (_ • ((algebraMap _ W.Ω).mapMatrix _ * (algebraMap _ W.Ω).mapMatrix _)) _ =
      act (_ • ((algebraMap _ W.Ω).mapMatrix _ * (algebraMap _ W.Ω).mapMatrix _)) _
    rw [← map_mul, ← map_mul, h.square]
  cont := continuous_pi fun _ => continuous_finsetSum _ fun j _ =>
    continuous_const.smul (continuous_apply j)

abbrev Hom.full (h : L.Hom L') : L.full W ⟶ L'.full W := h.rep W W.Ω

local instance finiteLayer (n) : Finite (Layer p n) :=
  Finite.of_injective _ MonoidAlgebra.coeff_injective

local instance layerTop (n) : TopologicalSpace (Layer p n) := ⊥
local instance layerDisc (n) : DiscreteTopology (Layer p n) := ⟨rfl⟩

local instance moduleLayer (n) : Module W.Ω (Layer p n) :=
  Module.compHom _ (W.π n).toRingHom

local instance ctsLayer (n) : ContinuousSMul W.Ω (Layer p n) :=
  ⟨((W.lc_π n).continuous.comp continuous_fst).mul continuous_snd⟩

def plin (n) : W.Ω →ₗ[W.Ω] Layer p n where
  toFun := W.π n
  map_add' := map_add _
  map_smul' := map_mul _

def tlin (n) : Layer p (n+1) →ₗ[W.Ω] Layer p n where
  toFun := W.step (Nat.le_succ _)
  map_add' := map_add _
  map_smul' r x := by
    change W.step _ (W.π _ r * x) = _
    rw [map_mul, W.step_π]; rfl

variable (L) in
def spool : (L.full W).Spool where
  obj n := L.rep W (Layer p n)
  finite n := inferInstanceAs (Finite (ι → Layer p n))
  disc n := inferInstanceAs (DiscreteTopology (ι → Layer p n))
  f n := L.repMap W (plin W n) (W.lc_π n).continuous
  t n := L.repMap W (tlin W n) continuous_of_discreteTopology
  onto n := fun y => by
    choose x hx using fun i => W.surj_π n (y i)
    exact ⟨x,funext hx⟩
  sep h := funext fun i => W.separate fun n => congrFun (h n) i
  step _ _ := funext fun _ => W.step_π _ _

def Hom.level (h : L.Hom L') (n) : (L.spool W).obj n ⟶ (L'.spool W).obj n :=
  h.rep W (Layer p n)

lemma Hom.commutes (h : L.Hom L') (n) (x) :
    h.level W n ((L.spool W).f n x) = (L'.spool W).f n (h.full W x) :=
  (map_act (plin W n) _ x).symm

lemma Hom.level_inclusion (h : L.Hom L') (n) :
    (h.level W n).hom.toAddMonoidHom = Tower.inclusion h.mat n := by
  apply DFunLike.ext
  intro x
  funext i
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (· * x j) ((W.π n).commutes _)

variable (L) (s : Shelf p)

/-- Cohomology module (bundle for opacity). -/
structure Store (i : ℕ) where
  H : Type
  [add : AddCommGroup H]
  [mod : Module W.Ω H]
  coil : Coil s (L.spool W) i H

attribute [instance] Store.add Store.mod

opaque store (i : ℕ) : Store L W s i :=
  ⟨_,Coil.canonical s (L.spool W) i⟩

abbrev H (i : ℕ) := (L.store W s i).H
abbrev coil (i : ℕ) := (L.store W s i).coil

def proj (i n : ℕ) :
    L.H W s i →+ s.H (W.atLevel (L.twist W) n) i :=
  ((L.coil W s i).proj n).toAddMonoidHom

lemma isLimit (i : ℕ) : W.IsLimit s (L.twist W) i (L.proj W s i) := by
  let C := L.coil W s i
  refine ⟨fun x n => ⟨((L.spool W).t n).comm, C.limit.comm n x⟩,
    fun v h => ?_, fun n r x => ?_⟩
  · obtain ⟨x,hx⟩ := C.limit.exists_lift v (fun n => by obtain ⟨_,hn⟩ := h n; exact hn)
    exact ⟨x,hx,fun y hy => C.limit.ext fun n => (hy n).trans (hx n).symm⟩
  · exact ⟨(r • 𝟙 ((L.spool W).obj n)).comm, (map_smul (C.proj n) r x).symm⟩

def two : W.Two s (L.twist W) where
  H := L.H W s 2
  proj := L.proj W s 2
  limit := L.isLimit W s 2

variable {s} (r : Cabinet.Reading W.Ω s)

abbrev panel : Panel p (L.full W) (L.H W s 1) :=
  (L.coil W s 1).panel r

attribute [local instance] CRep.Spool.finite CRep.Spool.disc

def one : W.One s (L.twist W) placesQ where
  Z := calls p (L.full W)
  mem_Z _ := Iff.rfl
  H := L.H W s 1
  classOf := (L.panel W r).cls
  onto := (L.panel W r).onto
  kernel := (L.panel W r).zero
  proj := L.proj W s 1
  limit := L.isLimit W s 1
  records z n := by
    change s.Records (Cabinet.act ((L.spool W).obj n)) _
      ((L.coil W s 1).proj n (((L.coil W s 1).panel r).cls z))
    rw [Coil.panel_cls]
    exact r.panel_records (callL ((L.spool W).f n) z)

variable {L}

def Hom.linear (h : L.Hom L') :
    L.H W s 1 →ₗ[W.Ω] L'.H W s 1 :=
  (L.panel W r).linear (L'.panel W r) (h.full W)

lemma Hom.on_one (h : L.Hom L') (x) (n : ℕ) :
    ∃ proof, s.map 1 (Tower.inclusion h.mat n) proof ((L.one W r).proj n x) =
      (L'.one W r).proj n (h.linear W r x) := by
  rw [← h.level_inclusion W n]
  exact ⟨(h.level W n).comm,
    (L.coil W s 1).panel_linear r (L'.coil W s 1) (h.full W)
      (h.level W n) (h.commutes W n) x⟩

end Lattice
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
