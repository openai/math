module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Efface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Layers.Tableau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ram
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace

/-!
# Arithmetic tableau on S-places

This file packages the data used to prescribe cyclotomic layers and
finite coefficient tests: levels and class numbers of their fixed fields,
cyclotomic characters, etc.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common
open BSDSpec.Laurent.Layers

open BSDSpec.Laurent Raw

namespace Provision

variable {G : Type} [Group G] [TopologicalSpace G]

/-- Same as `Spec.Hub.coeff` (with lighter dependencies). -/
abbrev probe (M : FRep G) : Impact.Coeff G where
  B := M.ab.obj
  act g := (M.spin g).hom
  one := by rw [FRep.spin_one]; rfl
  mul g h := by rw [FRep.spin_mul]; rfl
  lc := M.lc_spin.comp (fun f => f.hom)
  discrete := ⟨M.obj.top, M.discrete.eq_bot⟩

open Topology

private def nu (L : Type) [Field L] [CharZero L] (e : ℕ) :
    GalAbs L →ₜ* (ZMod e)ˣ :=
  if he : e ≠ 0 then
    letI : NeZero e := ⟨he⟩
    ⟨cycMod L e, by
      apply continuous_of_continuousAt_one (cycMod L e)
      rw [ContinuousAt, nhds_discrete (α := (ZMod e)ˣ), map_one, Filter.tendsto_pure]
      exact (cycMod_open_ker L e).mem_nhds (map_one _)⟩
  else 1

private lemma nu_apply {L : Type} [Field L] [CharZero L] (e : ℕ) [NeZero e]
    (g : GalAbs L) : nu L e g = cycMod L e g := by
  rw [nu, _root_.dite_eq_left (NeZero.ne _)]
  rfl

open Classical

variable (K : Type) [Field K] [NumberField K] [Places K] (S : Finset Nat.Primes)

private def mu (e : ℕ) : GalS K S →ₜ* (ZMod e)ˣ :=
  if he : SupportedOn S e then
    letI : NeZero e := ⟨he.ne_zero⟩
    GalRam.lift (nu K e) fun v hv g hg =>
      (nu_apply e g).trans (cycMod_inertia v (mt (he v.p) hv) hg)
  else 1

/-- The character controlling the tower at p. -/
@[expose] def beam (m : (e : ℕ) → G →ₜ* (ZMod e)ˣ) (p : Nat.Primes) (k : ℕ) :
    G →ₜ* (ZMod (p.val ^ (k+2)))ˣ :=
  ⟨(powMonoidHom (p.val * (p.val - 1))).comp (m _).toMonoidHom,
    (m _).continuous.pow _⟩

private def lease (l : Lease S) : Level (GalS K S) where
  toSubgroup := ⨅ p : S, (beam (mu K S) p.val (l p)).toMonoidHom.ker
  isOpen' := by
    change IsOpen (↑(⨅ p : S, _ : Subgroup (GalS K S)) : Set (GalS K S))
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun p =>
      (isOpen_discrete {1}).preimage (beam (mu K S) p.val (l p)).continuous
  isNormal' := Subgroup.normal_iInf_normal (fun _ => inferInstance)

variable {K S}

@[expose] def Sized (J : Level (GalS K S)) (m : ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Places L) (_ : Algebra K L)
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L),
    FieldUnram K L S ∧ (GalS.restrict S i).range = J.toSubgroup ∧
    m = NumberField.classNumber L

private lemma exists_sized (J : Level (GalS K S)) : ∃ m, Sized J m := by
  obtain ⟨L,_,_,_,_,i,h,hr,-⟩ := GalRam.exists_extension J.toSubgroup J.isOpen'
  exact ⟨_,L,_,_,_,_,i,h,hr,rfl⟩

abbrev HasTwo (S : Finset Nat.Primes) :=
  (⟨2, Nat.prime_two⟩ : Nat.Primes) ∈ S

end Provision

open Provision

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}

def tableau (_two : HasTwo S) (r : Ref K) :
    Tableau S (fun v : SPlace K S => GalS.loc S r v.val) where
  arch v := ∃ u, v.val = .infinite u
  mu := mu K S
  nu v := nu v.val.Completion
  size J := (exists_sized J).choose
  lease := lease K S

variable (two : HasTwo S) (r : Ref K)

lemma tableau_arch (v : SPlace K S) :
    (tableau two r).arch v ↔ ∃ u, v.val = .infinite u :=
  Iff.rfl

lemma tableau_size (J) : Sized J ((tableau two r).size J) :=
  (exists_sized J).choose_spec

lemma tableau_mu {e : ℕ} [NeZero e] (he : SupportedOn S e) (g) :
    (tableau two r).mu e (GalS.proj K S g) = cycMod K e g := by
  change mu K S e _ = _
  rw [mu, _root_.dite_eq_left he]
  exact nu_apply e g

lemma tableau_nu (v : SPlace K S) (e : ℕ) [NeZero e] (g) :
    (tableau two r).nu v e g = cycMod v.val.Completion e g :=
  nu_apply e g

lemma tableau_loc {e : ℕ} (he : SupportedOn S e) (v : SPlace K S) (g) :
    (tableau two r).mu e (GalS.loc S r v.val g) = (tableau two r).nu v e g := by
  have : NeZero e := ⟨he.ne_zero⟩
  rw [tableau_nu, ← cycMod_galRestrict e (r v)]
  exact tableau_mu two r he _

lemma tableau_lease (l : Lease S) (g) :
    g ∈ (tableau two r).lease l ↔
      ∀ p : S, beam (tableau two r).mu p.val (l p) g = 1 :=
  Subgroup.mem_iInf


/-- Properties needed to use the tableau in layers:
effacement in the indicated degrees. -/
structure Provision.Claims : Prop where
  supply : (tableau two r).Supply

  localTest {d : ℤ} (v : SPlace K S) (M : FRep (GalAbs v.val.Completion)) {N} :
    d = 2 ∨ d = 3 →
    (tableau two r).LocalTest d v (probe M) N →
    (M.obj.tableUnit N.quotient).H (d-1) = 0

  test_two (M : FRep (GalS K S)) {N} :
    (tableau two r).GlobalTest 2 (probe M) N →
    (M.obj.tableUnit N.quotient).H 2 = 0

  test_three (M : FRep (GalS K S)) {N} :
    (tableau two r).GlobalTest 3 (probe M) N →
    (M.obj.tableUnit N.quotient).Hc r 3 = 0

  safe_compact (M : FRep (GalS K S)) {N} :
    (tableau two r).Safe (probe M) N →
    (M.obj.tableUnit N.quotient).Hc r 3 = 0
  safe_local (M : FRep (GalS K S)) {N} :
    (tableau two r).Safe (probe M) N →
    ∀ v, ¬ (tableau two r).arch v →
      ((M.obj.tableUnit N.quotient).loc r v.val).H 2 = 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers
