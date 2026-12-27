module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Inertia.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.SourceImpl.Cover
import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Prism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.AmbientMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.TameAPI

/-!
# Arithmetic cochains as Frobenius fiber

Use ambient cochains. We prove the short exact sequence even for
compact coefficients separated by finite ones; surjectivity by
lifting the normalized solution of the Frobenius difference equation.

We read off the relevant part of the LES using prism (compatibility of
Frobenius on ambient and ordinary cochains).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Inertia
open Common Modular Function _root_.CategoryTheory CategoryTheory

variable {R : Type} [CommRing R] {q : Nat.Primes} (M : CRep R (Gq q))

/-- Separated by finite coefficients. -/
def Detect : Prop :=
  ∃ (N : ℕ → CRep R (Gq q)) (f : ∀ i, M ⟶ N i),
    (∀ i, Finite (N i)) ∧ (∀ i, DiscreteTopology (N i)) ∧
      ∀ x y : M, (∀ i, f i x = f i y) → x = y

namespace Ambient

open P3.Deck.SourceImpl

local notation "j" => incl q

abbrev row := (res M).ambient j

local notation "X" => row M
local notation "F" => Fq q

private def inc : M.homogeneous ⟶ X :=
  CRep.ambientMap j (𝟙 _) (.id _) (fun _ _ => rfl)

private def right : C(Gq q, Gq q) := ⟨fun x => x * F, by fun_prop⟩

private lemma right_mul (x) (k : Iq q) :
    right (x * j k) = right x * j (rotate q k) := by
  change x * k * F = x * F * (F⁻¹ * k * F)
  simp [mul_assoc]

private def act : X ⟶ X :=
  CRep.ambientMap (rotate q) (arrow M) right right_mul

local notation "r" => ρ M (ContinuousMonoidHom.id _)
variable {n : ℕ}

private lemma inert (x : (X).X n) (g) (hg : g ∈ Iq q) : r g x.1 = x.1 :=
  (fixed_iff ..).mpr fun t => x.2 t ⟨g, hg⟩

private lemma kernel [T2Space M] (x : (X).X n)
    (e : (act M - 𝟙 _).f n x = 0) :
    ∃ y, (inc M).f n y = x := by
  have h (g : Gq q) : r g x.1 = x.1 := by
    induction g using GalAbs.local_induction with
    | inertia k hk => exact inert M x k hk
    | frob => exact sub_eq_zero.mp (congrArg Subtype.val e)
    | mul g h a b => rw [map_mul, Module.End.mul_apply, b, a]
    | closed =>
      simp_rw [fixed_iff, _root_.Set.ofPred_forall]
      exact isClosed_iInter fun t => isClosed_eq (by fun_prop) (by fun_prop)
  exact ⟨⟨_, fun t g => (fixed_iff ..).mp (h g) t⟩, rfl⟩

local notation "T" => Fin (n+1) → Gq q

private lemma solution [Finite M] [DiscreteTopology M] (x : (X).X n) :
    ∃ y : C(T, M), (∀ t, t 0 = 1 → y t = 0) ∧
      (∀ t k, k ∈ Iq q → y (fun i => t i * k) = M.ρ k⁻¹ (y t)) ∧
      ∀ t, y (fun i => t i * F) = M.ρ F⁻¹ (y t + x.1 t) := by
  obtain ⟨y, base, hy, hs⟩ := frob_integrate M (.id _) (localDegreeMap _) ⟨.id _, fun _ _ => rfl⟩
    0 F (localDegreeMap_frob _) x.1 (by rw [ker_localDegreeMap]; exact inert M x)
  rw [ker_localDegreeMap] at hy
  rw [sub_eq_iff_eq_add'] at hs
  refine ⟨y, base, fun t k h => (fixed_iff ..).mp (hy _ h) t, fun t => ?_⟩
  rw [show y t + x.1 t = M.ρ F (y _) from DFunLike.congr_fun hs.symm t,
    ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  rfl

open Topology

private lemma onto [CompactSpace M] (d : Detect M) (x : (X).X n) :
    ∃ y, (act M - 𝟙 _).f n y = x := by
  obtain ⟨N, f, fin, disc, sep⟩ := d
  let x' (l) := (((f l).res j).ambient j).f n x
  choose y base hy hs using fun l => solution (N l) (x' l)
  let i (a : M) := fun l => f l a
  let u (t : T) := fun l => y l t
  have hi : IsClosedEmbedding i :=
    (continuous_pi (fun l => (f l).cont)).isClosedEmbedding (fun _ _ e => sep _ _ (congrFun e))
  have cu : Continuous u := by unfold u; fun_prop
  -- Joint image tests are stable as we move around a tuple orbit.
  have step (g : Gq q) :
      ∀ t, u t ∈ Set.range i → u (fun k => t k * g) ∈ Set.range i := by
    induction g using GalAbs.local_induction with
    | inertia g hg =>
      rintro t ⟨a, e⟩
      exact ⟨M.ρ g⁻¹ a, funext fun l =>
        ((f l).comm _ a).trans ((congrArg _ (congrFun e l)).trans (hy _ t g hg).symm)⟩
    | frob =>
      rintro t ⟨a, e⟩
      refine ⟨M.ρ F⁻¹ (a + x.1 t), funext fun l => ?_⟩
      change f l _ = y l _
      rw [(f l).comm, map_add, show f l a = _ from congrFun e l, hs]
      rfl
    | mul g h p q =>
      intro t ht
      simpa only [mul_assoc] using q _ (p _ ht)
    | closed =>
      simp only [_root_.Set.ofPred_forall]
      exact isClosed_iInter fun t => isClosed_iInter fun _ =>
        hi.isClosed_range.preimage (cu.comp (by fun_prop))
  have hit (t) : u t ∈ Set.range i := by
    let v := fun k => t k * (t 0)⁻¹
    have hv : u v ∈ Set.range i :=
      ⟨0, funext fun l => (map_zero (f l).hom).trans (base l v (by simp [v])).symm⟩
    simpa [v] using step (t 0) v hv
  choose z hz using hit
  have cz : Continuous z := hi.isEmbedding.continuous_iff.mpr (cu.congr fun t => (hz t).symm)
  have hz' (l t) : f l (z t) = y l t := congrFun (hz t) l
  have hz0 (t : T) (k : Iq q) :
      z (fun i => t i * k) = M.ρ (k : Gq q)⁻¹ (z t) := by
    refine sep _ _ fun l => ?_
    rw [(f l).comm, hz', hz', hy _ _ _ k.property]
  refine ⟨⟨⟨z, cz⟩, hz0⟩, ?_⟩
  refine Subtype.ext (ContinuousMap.ext fun t => ?_)
  change M.ρ F (z (fun i => t i * F)) - z t = x.1 t
  refine sep _ _ fun l => ?_
  rw [map_sub, (f l).comm, hz', hz', hs,
    ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Module.End.one_apply, add_sub_cancel_left]
  rfl

private lemma ses [CompactSpace M] [T2Space M] (d : Detect M) :
    IsSES (inc M) (act M - 𝟙 _) := by
  apply IsSES.of_f
  intro i
  rcases lt_or_ge i 0 with h|h
  · have : Subsingleton (M.homogeneous.X i) :=
      ModuleCat.isZero_iff_subsingleton.mp (CRep.ambient_isZero_neg h)
    have : Subsingleton ((X).X i) :=
      ModuleCat.isZero_iff_subsingleton.mp (CRep.ambient_isZero_neg h)
    exact .of_module (fun _ _ _ => Subsingleton.elim ..)
      (fun _ => ⟨fun _ => ⟨0, Subsingleton.elim ..⟩, fun _ => Subsingleton.elim ..⟩)
      (fun _ => ⟨0, Subsingleton.elim ..⟩)
  · lift i to ℕ using h
    refine .of_module (fun _ _ e => Subtype.ext (congrArg (fun x : (X).X i => x.val) e)) ?_ (onto M d)
    intro x
    refine ⟨kernel M x, ?_⟩
    rintro ⟨y, rfl⟩
    ext t
    change M.ρ F (y.1 (fun k => t k * F)) - y.1 t = 0
    have h : y.1 (fun k => t k * F) = M.ρ F⁻¹ (y.1 t) := y.2 t F
    rw [h, ← Module.End.mul_apply, ← map_mul]
    simp

open _root_.HomologicalComplex HomologicalComplex

private lemma quasi : QuasiIso ((res M).ambientRes j) := by
  let slice : C(Gq q, Iq q) := ⟨fun g =>
    ⟨(unramProj q g)⁻¹ * g, by
      simpa using (Iq q).inv_mem (unramProj_mod g⁻¹)⟩, by fun_prop⟩
  refine (res M).ambientRes_quasiIso_of_slice j slice fun g k => Subtype.ext ?_
  change (unramProj q (g * k))⁻¹ * _ = _ * k
  rw [map_mul, unramProj_inertia k.2, mul_one]
  exact (mul_assoc _ g k).symm

private def base (n : ℤ) : M.homogeneous.homology n ≅ M.H n :=
  asIso (homologyMap (M.ambientRes (.id _)) n)

private def over (n : ℤ) : (X).homology n ≅ (res M).H n :=
  have := quasi M
  asIso (homologyMap ((res M).ambientRes j) n)

private lemma incl_sq (n : ℤ) :
    (base M n).hom ≫ M.restH j n = homologyMap (inc M) n ≫ (over M n).hom :=
  homologyMap_square (CRep.ambientMap_ambientRes _ _ _ _ (fun _ => rfl)).symm n

private lemma act_sq (n : ℤ) :
    (over M n).hom ≫ (frob M n - 𝟙 _) =
      homologyMap (act M - 𝟙 _) n ≫ (over M n).hom := by
  let v : C(Gq q, Gq q) := ⟨fun x => F⁻¹ * x * F, by fun_prop⟩
  have hv (x) (k : Iq q) : v (x * j k) = v x * j (rotate q k) := by
    change F⁻¹ * (x * k) * F = F⁻¹ * x * F * (F⁻¹ * k * F)
    simp [mul_assoc]
  have e := (CRep.prismHomotopy (rotate q) (arrow M) v right hv right_mul).homologyMap_eq n
  rw [homologyMap_sub, homologyMap_id, Preadditive.sub_comp, Preadditive.comp_sub,
    Category.id_comp, Category.comp_id, act, e]
  exact congrArg (· - _) (homologyMap_square
    (CRep.ambientMap_ambientRes _ _ _ _ (fun _ => rfl)).symm n)

private def inv0 : (X).homology 0 ≅ ModuleCat.of R (V M) :=
  over M 0 ≪≫ (res M).h0Equiv.toModuleIso

private lemma first_sq :
    (inv0 M).hom ≫ ModuleCat.ofHom (first M) =
      homologyMap (act M - 𝟙 _) 0 ≫ (inv0 M).hom := by
  rw [inv0, Iso.trans_hom, ← Category.assoc (homologyMap ..), ← act_sq, Category.assoc, Category.assoc]
  congr 1
  ext x : 2
  change first M ((res M).h0Equiv x) = (res M).h0Equiv (frob M 0 x - x)
  rw [map_sub, frob, CRep.h0Equiv_map]
  rfl

end Ambient

open Ambient _root_.HomologicalComplex HomologicalComplex

/-- The segment of the long exact sequence used here. -/
theorem sequence [CompactSpace M] [T2Space M]
    (detect : Detect M) (amp : Subsingleton ((res M).H 2)) :
    ∃ (a : V M →ₗ[R] M.H 1) (b : I M →ₗ[R] M.H 2),
      Exact (first M) a ∧
      Exact a (M.restH (incl q) 1) ∧
      Exact (M.restH (incl q) 1) (diff M) ∧
      Exact (diff M) b ∧ Surjective b := by
  let s := ses M detect
  let a := (inv0 M).inv ≫ s.δ 0 ≫ (base M 1).hom
  let b := (over M 1).inv ≫ s.δ 1 ≫ (base M 2).hom
  have ha : (inv0 M).hom ≫ a = s.δ 0 ≫ (base M 1).hom :=
    Iso.hom_inv_id_assoc ..
  have hb : (over M 1).hom ≫ b = s.δ 1 ≫ (base M 2).hom :=
    Iso.hom_inv_id_assoc ..
  refine ⟨a.hom, b.hom,
    ((s.exact₃ 0).of_iso _ _ _ (first_sq M) ha).ex,
    ((s.exact₁ 0).of_iso _ _ _ ha (incl_sq M 1)).ex,
    ((s.exact₂ 1).of_iso _ _ _ (incl_sq M 1) (act_sq M 1)).ex,
    ((s.exact₃ 1).of_iso _ _ _ (act_sq M 1) hb).ex,
    fun x => ?_⟩
  exact (((s.exact₁ 1).of_iso _ _ _ hb (incl_sq M 2)).ex x).mp (amp.elim _ _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Inertia
