module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Inertia.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.SourceImpl.Rows

/-!
# Cohomology of inertia with finite coefficients

Apply the two-term computation with tower generator inverse to the
chosen generator. Thus evaluation in homogeneous coordinates at
(1, inverse generator) measures the crossed cocycle at the generator.
In particular we calibrate Frobenius as well.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Inertia

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Common Modular Function _root_.CategoryTheory CategoryTheory

variable {R : Type} [CommRing R] {q : Nat.Primes} (M : CRep R (Gq q))

open P3.Deck.SourceImpl

local notation "X" => res M
local notation "j" => ContinuousMonoidHom.id (Iq q)

variable [Finite M]
    (hm : ¬ q.val ∣ Nat.card M)
include hm

private lemma tower : ∃ t : Tower (Nat.card M) (Iq q), t.τ = (gen q)⁻¹ := by
  have : NeZero (Nat.card M) := ⟨Nat.card_pos.ne'⟩
  refine tower_at _ ⊤ ?_ (q.property.coprime_iff_not_dvd.mpr hm).symm
    _ ((gen q)⁻¹).property (fun S hS hs hw => ?_)
  · exact (inf_top_eq _).symm
  · apply (tame q).le S hS
    · exact S.inv_mem_iff.mp hs
    · exact fun _ h => hw ⟨Wq_le _ h, h⟩

variable [DiscreteTopology M]

omit hm in
private lemma slice : HasSlice j := ⟨.id _, fun _ _ => rfl⟩

open HomologicalComplex

lemma high (n : ℕ) : Subsingleton ((X).H ↑(n+2)) := by
  obtain ⟨t, -⟩ := tower M hm
  apply ModuleCat.isZero_iff_subsingleton.mp
  refine (P3.Deck.SourceImpl.high (X) j t slice n).of_iso ?_
  exact (homologyFunctor _ _ _).mapIso (X).homogeneousIso

omit hm [Finite M] [DiscreteTopology M] in
private lemma inv (k : Iq q) (a : X) : M.soot.mkQ ((X).ρ k a) = M.soot.mkQ a :=
  (Submodule.Quotient.eq _).mpr (M.mem_soot k.property a)

open CRep

lemma bijective_eval : Bijective (eval M) := by
  obtain ⟨t, ht⟩ := tower M hm
  have h : Tower.Coinvariants (X).ρ M.soot.mkQ := by
    refine ⟨M.soot.mkQ_surjective, inv M, fun Z h => ?_⟩
    rw [Submodule.ker_mkQ]
    exact M.soot_le fun g hg => h ⟨g, hg⟩
  let s : Fin 2 → Iq q := ![1, (gen q)⁻¹]
  obtain ⟨e, he⟩ := low (X) j t slice h s (by simp [ht, s])
  let f := homologyMap (X).homogeneousIso.hom 1
  have : IsIso f := inferInstanceAs (IsIso (((homologyFunctor _ _ (1:ℤ)).mapIso
    (X).homogeneousIso).hom))
  convert e.bijective.comp ((ConcreteCategory.isIso_iff_bijective f).mp inferInstance) using 1
  funext x
  obtain ⟨x, hx, rfl⟩ := (X).cochains.exists_cls _ x
  rw [Function.comp_apply, eval_cls]
  unfold f; rw [CochainComplex.homologyMap_cls, he]
  change _ = M.soot.mkQ ((X).ρ (s 0)⁻¹ (x (steps s)))
  rw [inv, show steps s = fun _ => gen q by funext i; fin_cases i; simp [steps, s]]

omit [Finite M]
open Topology Filter

-- The evaluated cocycle is additive in the argument after passing
-- to coinvariants; hence it vanishes on wild inertia.
private lemma transport (z : (X).Z1) (k : Iq q) :
    q.val • M.soot.mkQ (z (rotate q k)) = M.soot.mkQ (z k) := by
  let u (k) := M.soot.mkQ (z k)
  have add (k b) : u (k * b) = u k + u b := by
    unfold u; rw [z.mul, map_add, inv]
  have pow (k) (n : ℕ) : u (k ^ n) = n • u k := by
    induction n with
    | zero => simp [u]
    | succ n ih => rw [pow_succ, add, ih, succ_nsmul]
  have wild (w : Iq q) (hw : (w : Gq q) ∈ Wq q) : u w = 0 := by
    have t : Tendsto (fun n : ℕ => w ^ (q.val ^ n)) atTop (𝓝 1) :=
      tendsto_subtype_rng.mpr (Wq_tendsto hw)
    obtain ⟨n, hn⟩ := (t.eventually (show ∀ᶠ g in 𝓝 1, z g = 0 from
      ((isOpen_discrete {0}).preimage z.continuous).mem_nhds (by simp))).exists
    have h₁ : (q.val ^ n) • u w = 0 := by rw [← pow]; simp [u, hn]
    have h₂ : Nat.card M • u w = 0 := by unfold u; rw [← map_nsmul]; simp
    rw [← one_nsmul (u w), ← addOrderOf_dvd_iff_nsmul_eq_zero]
    rw [← ((q.property.coprime_iff_not_dvd.mpr hm).pow_left n).gcd_eq_one]
    exact Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h₁)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h₂)
  let v := rotate q k
  have h : (((v ^ q.val)⁻¹ * k : Iq q) : Gq q) ∈ Wq q := by
    have h : Fq q * v * (Fq q)⁻¹ = (k : Gq q) := by
      change Fq q * ((Fq q)⁻¹ * k * Fq q) * _ = _
      simp [mul_assoc]
    have := Fq_conj v.property; rw [h] at this; exact this
  calc
    _ = u (v ^ q.val) := (pow ..).symm
    _ = u (v ^ q.val * ((v ^ q.val)⁻¹ * k)) := by rw [add, wild _ h, add_zero]
    _ = u k := by rw [mul_inv_cancel_left]

lemma eval_diff (x : I M) :
    q.val • eval M (diff M x) = M.ash (Fq q) (eval M x) - q.val • eval M x := by
  change q.val • eval M (frob M 1 x - x) = _
  erw [map_sub, smul_sub]
  congr 1
  obtain ⟨x, hx, rfl⟩ := (X).cochains.exists_cls _ x
  let z := (X).from1 x hx
  unfold frob CRep.mapH
  rw [CochainComplex.homologyMap_cls, eval_cls, eval_cls]
  change q.val • M.soot.mkQ (M.ρ (Fq q) (z (rotate q (gen q)))) = _
  rw [← M.ash_mkQ, ← map_nsmul, transport M hm z]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Inertia
