module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Jacket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Drift.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Afford
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Intersection.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Vigour
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Ballast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.MPS

/-!
Two-variable bound and the generic point of the cyclotomic divisor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology


variable {p : Primes}

open PowerSeries Function
open Intersection

variable {E : EC ℚ} {τ : Branch p} {vertical : Prop}

/-- A screen lifting the given situation, with upstairs length bound. -/
structure Anchorage (E : EC ℚ) (τ : Branch p) (vertical : Prop) where
  S : Finset Primes
  y : E.cofShape → ℤ
  b : ℤ_[p]
  denom : vertical → IsUnit b
  z : Γ → E.cofShape → Λ p
  kato : E.Kato S τ y b z
  D : Screen (PowerSeries (Λ p)) (Γ × E.cofShape)
  model : Model S (E.gear p (wind τ)) (D.map constantCoeff)
  Y : Fin 2 → D.space (PowerSeries (Λ p))
  columns : (fun i => constantCoeff ∘ (Y i).val) = E.columns S τ y z
  /-- Length inequality in two variables, if full rank on columns. -/
  bound : (∃ u, wedge (fun i => (Y i).val) u ≠ 0) →
    ∀ (v : Ideal (Λ p)) [v.IsPrime], ((p.val : Λ p) ∈ v → vertical) →
    ∀ q : Ideal (PowerSeries (Λ p)), ∀ [q.IsPrime], q.height = 1 →
      q ≤ v.comap constantCoeff → D.Afford q.primeCompl (fun i => (Y i).val)

lemma Jacket.anchorage (h : E.Jacket τ vertical) : Nonempty (E.Anchorage τ vertical) := by
  obtain ⟨S,y,b,σ,z,d,hv,one,hσ,hk⟩ := h
  have : Module.Finite (PowerSeries (Λ p)) (PowerSeries (Λ p)) := Module.Finite.self _
  obtain ⟨D,hd⟩ := exists_model d.mem d.ready
  let w := post σ (algebraMap ℤ_[p] (PowerSeries (Λ p)) ∘ fun i => (y i : ℤ_[p]))
  let cols := ![uncurry w, uncurry z]
  have accept i : D.Accepts (cols i) := by
    fin_cases i
    · exact (hd.rel _).mpr d.relative_post
    · exact (hd.rel _).mpr d.relative
  refine ⟨⟨S,y,b,fun v => (hv v).1,_,hk,D,?_,fun i => ⟨cols i,accept i⟩,?_,?_⟩⟩
  · rw [← hσ]
    exact hd.map constantCoeff
  · funext i x; fin_cases i <;>
      simp [cols, w, columns, mast, uncurry, Drift.map_post, comp_def, one, hσ]
  intro ne v _ vp q _ ht le
  have size : D.Size (Fintype.card (Fin 2)) := by
    rw [Fintype.card_fin, ← E.card_shape]; exact hd.size
  have : UniqueFactorizationMonoid (PowerSeries (Λ p)) :=
    (MPS.cut (Equiv.refl (Unit ⊕ Unit))).toMulEquiv.uniqueFactorizationMonoid
      (MPS.factorial PadicInt.prime_p PadicInt.maximalIdeal_eq_span_p (Unit ⊕ Unit))
  have := Length.dvr_slot q ht
  refine (D.afford_iff_pay _ (Length.slot_inj q) size accept ne).mpr ?_
  refine (d.payment hd).mono fun a ha he => ?_
  have e : constantCoeff a ∈ v := le he
  obtain ⟨n,hn,f⟩ := ha
  rw [f] at e
  by_cases hh : (p.val : Λ p) ∈ v
  · rw [hn (hv (vp hh)).2, pow_zero] at e
    exact v.primeCompl.one_mem e
  · exact v.primeCompl.pow_mem hh n e

namespace Anchorage

lemma kernel : RingHom.ker (constantCoeff (R := Λ p)) = Ideal.span {X} := by
  ext
  rw [Ideal.mem_span_singleton, X_dvd_iff]
  rfl

variable (a : E.Anchorage τ vertical)

lemma survives : ∃ u, constantCoeff (wedge (fun i => (a.Y i).val) u) ≠ 0 := by
  simp_rw [← wedge_map, a.columns]
  exact a.kato.wedge_early

lemma generic : ∃ u, wedge (fun i => (a.Y i).val) u ≠ 0 :=
  let ⟨u,hu⟩ := a.survives
  ⟨u,fun e => hu (by rw [e,map_zero])⟩

lemma zero (q : Ideal (PowerSeries (Λ p))) [q.IsPrime] (ht : q.height = 1)
    (ker : q = RingHom.ker constantCoeff) :
    Length.gauge q.primeCompl (a.D.Defect (PowerSeries (Λ p))) = 0 ∧
      a.D.margin q.primeCompl a.Y = 0 := by
  have aff := a.bound a.generic ⊥ (fun h => (Drift.lambda_ne p h).elim) q ht ker.le
  have size : a.D.Size (Fintype.card (Fin 2)) := by
    rw [Fintype.card_fin, ← E.card_shape]; exact a.model.size
  have : UniqueFactorizationMonoid (PowerSeries (Λ p)) :=
    (MPS.cut (Equiv.refl (Unit ⊕ Unit))).toMulEquiv.uniqueFactorizationMonoid
      (MPS.factorial PadicInt.prime_p PadicInt.maximalIdeal_eq_span_p (Unit ⊕ Unit))
  have := Length.dvr_slot q ht
  obtain ⟨u,hu⟩ := a.survives
  exact a.D.afford_zero _ size _ (fun _ => rfl) aff ⟨u,fun h => hu (ker.le h)⟩

/-- Generic fullness of the specialized presentation. -/
lemma volume : (a.D.map constantCoeff).volume ≠ ⊥ := by
  let q := RingHom.ker (constantCoeff (R := Λ p))
  have : q.IsPrime := RingHom.ker_isPrime _
  have ht : q.height = 1 := by
    unfold q; rw [kernel]; exact Length.slot_span X_prime
  exact volume_generic (q := q) rfl (a.zero q ht rfl).1

end Anchorage

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
