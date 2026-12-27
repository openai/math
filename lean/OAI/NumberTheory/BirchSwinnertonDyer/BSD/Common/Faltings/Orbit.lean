module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Projector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Inclusion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoProduct

/-!
# Projectors over number fields; density

We cross number fields using restriction of scalars. Next we apply the projector
to a suitable power; this shows that the Galois span is the commutant of the
endomorphism ring. We deduce the residual Tate theorem.

See also the lift to characteristic zero (`Lift`): there we want exactly the
same density inclusion irrespective of characteristic.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings

open CategoryTheory Function Filter

variable {K : Type} [Field K] [NumberField K]

section
open Weil
open scoped WeilSep
variable (A : GS K) [A.IsAV] (p : Nat.Primes)

local notation "κ" => algebraMap K (AlgebraicClosure K)
local notation "η" => algebraMap ℚ K

private def shuttle (j : AlgebraicClosure ℚ ≃+* AlgebraicClosure K) :
    (A.res ℚ).Short p ≃ₗ[ZMod p] ((A.res ℚ).bc η).Short p :=
  let h : j.toRingHom.comp (algebraMap _ _) = (κ).comp η := Subsingleton.elim _ _
  .ofBijective ((ntors.map p ((A.res ℚ).map _ h)).toZModLinearMap p)
    ((A.res ℚ).bijective_ntors_map _ _ p)

private lemma stable_incl (j : AlgebraicClosure ℚ ≃+* AlgebraicClosure K)
    (H : Submodule (ZMod p) (A.Short p)) (h : ∀ σ x, x ∈ H → A.ρₙ p σ x ∈ H)
    (x : A.Short p) (hx : x ∈ H) (y : (A.res ℚ).Short p)
    (hy : shuttle A p j y = (A.resIncl ℚ).short p x) (σ : GalAbs ℚ) :
    (A.resEval ℚ).short p (shuttle A p j ((A.res ℚ).ρₙ p σ y)) ∈ H := by
  let e := j.symm.trans (σ.toRingEquiv.trans j)
  let k := e.toRingHom
  have hk : (k.comp κ).comp η = (κ).comp η := Subsingleton.elim _ _
  have shift : (shuttle A p j ((A.res ℚ).ρₙ p σ y)).val =
      (A.res ℚ).map (f := (κ).comp η) k hk ((A.resIncl ℚ).short p x).val := by
    rw [← hy]
    let B := A.res ℚ
    let s := σ.toRingEquiv.toRingHom
    have hj : j.toRingHom.comp (algebraMap _ _) = (κ).comp η := Subsingleton.elim _ _
    change B.map _ hj (B.map (g := algebraMap _ _) s (Subsingleton.elim _ _) y.val) =
      B.map (f := (κ).comp η) k hk (B.map _ hj y.val)
    rw [B.map_map]
    exact (B.map_map_eq (RingHom.ext fun a => by
      change j (σ (j.symm (j a))) = j (σ a)
      rw [RingEquiv.symm_apply_apply]) _).symm
  by_cases eq : k.comp κ = κ
  · let τ : GalAbs K := { e with commutes' := DFunLike.congr_fun eq }
    have val := GS.short_ρₙ p (A.resEval ℚ) τ ((A.resIncl ℚ).short p x)
    rw [← LinearMap.comp_apply, ← GS.short_comp, A.resIncl_resEval, GS.short_id,
      LinearMap.id_apply] at val
    rw [show shuttle A p j _ = ((A.res ℚ).bc η).ρₙ p τ ((A.resIncl ℚ).short p x) from
      Subtype.ext shift, val]
    exact h τ x hx
  · have off := (IsIdempotentElem.iff_eq_zero_or_one.mp (isIdempotentElem_offDiag hk)).resolve_left
      ((offDiag_eq_zero_iff hk).not.mpr eq)
    refine Eq.mpr (congrArg (· ∈ H) ?_) H.zero_mem
    apply Subtype.ext
    rw [GS.val_short, shift]
    exact (A.resPt_resIncl k hk x.val).trans (A.diagProj_zero off _)

private lemma transfer (hp : Projects (A.res ℚ) p) : Projects A p := by
  let B := A.res ℚ
  let j : AlgebraicClosure ℚ ≃+* AlgebraicClosure K :=
    (IsAlgClosure.equivOfAlgebraic ℚ K _ _).symm.toRingEquiv
  let e := shuttle A p j
  let s := (A.resEval ℚ).short p
  intro H h
  let J := ⨅ σ, H.comap (s ∘ₗ e.toLinearMap ∘ₗ (B.ρₙ p σ).toLinearMap)
  have mem (y) : y ∈ J ↔ ∀ σ, s (e (B.ρₙ p σ y)) ∈ H := Submodule.mem_iInf _
  obtain ⟨d, hd, hd'⟩ := hp J (fun τ y hy => (mem _).mpr (fun σ => by
    have := (mem _).mp hy (σ*τ)
    rw [map_mul] at this
    exact this))
  let c := A.resIncl ℚ ≫ d.bc η ≫ A.resEval ℚ
  have formula (x y) (hy : e y = (A.resIncl ℚ).short p x) :
      c.short p x = s (e (d.short p y)) := by
    change s ((d.bc η).short p ((A.resIncl ℚ).short p x)) = _
    rw [← hy]
    exact congrArg s (Subtype.ext (d.naturality (g := (κ).comp η) j.toRingHom
      (Subsingleton.elim _ _) y.val))
  refine ⟨c, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy⟩ := e.surjective ((A.resIncl ℚ).short p x)
    rw [formula x y hy]
    simpa using (mem _).mp (hd y) 1
  · obtain ⟨y, hy⟩ := e.surjective ((A.resIncl ℚ).short p x)
    have hz := (mem y).mpr (stable_incl A p j H h x hx y hy)
    rw [formula x y hy, hd' y hz, hy]
    unfold s
    rw [← LinearMap.comp_apply, ← GS.short_comp, A.resIncl_resEval, GS.short_id]
    rfl

lemma projects : ∀ᶠ p : Nat.Primes in cofinite, Projects A p :=
  (projects_rat (A.res ℚ)).mono (transfer A)

end

/-- The density inclusion: the commutant of t lies in the span of r. -/
@[expose] public def Density {k V D G : Type*} [Field k] [AddCommGroup V] [Module k V]
    (t : D → Module.End k V) (r : G → Module.End k V) : Prop :=
  ∀ f : Module.End k V, (∀ d, Commute f (t d)) → f ∈ Submodule.span k (Set.range r)

public lemma Density.switch {k V D G : Type*} [Field k] [AddCommGroup V] [Module k V]
    {t : D → Module.End k V} {r : G → Module.End k V} (h : Density t r)
    (g : Module.End k V) (hg : ∀ σ, Commute g (r σ))
    (f : Module.End k V) (hf : ∀ d, Commute f (t d)) : Commute g f := by
  have := h f hf
  clear hf
  induction this using Submodule.span_induction with
  | mem _ hm => obtain ⟨σ, rfl⟩ := hm; exact hg σ
  | zero => exact Commute.zero_right _
  | add _ _ _ _ h₁ h₂ => exact h₁.add_right h₂
  | smul a _ _ h₁ => exact h₁.smul_right a

variable (A : GS K)

omit [NumberField K] in
private lemma orbit {ι : Type} [Fintype ι] (p : Nat.Primes)
    (b : Module.Basis ι (ZMod p) (A.Short p)) (hp : Projects (GS.pi (fun _ : ι => A)) p) :
    Density (fun d : End A => d.short p) (fun σ => (A.ρₙ p σ).toLinearMap) := by
  let B := GS.pi (fun _ : ι => A)
  let P i : B ⟶ A := GS.piπ _ i
  let I i : A ⟶ B := GS.piι (fun _ : ι => A) i
  let col : Module.End (ZMod p) (A.Short p) →ₗ[ZMod p] B.Short p :=
    ∑ i, (I i).short p ∘ₗ LinearMap.applyₗ (b i)
  let r σ := (A.ρₙ p σ).toLinearMap
  let S := Submodule.span (ZMod p) (Set.range r)
  have form f : col f = ∑ i, (I i).short p (f (b i)) := by simp [col]
  have coord f i : (P i).short p (col f) = f (b i) := by
    rw [form, map_sum, Finset.sum_eq_single i]
    · rw [← LinearMap.comp_apply, ← GS.short_comp, GS.piι_π_same]
      rfl
    · intro j _ h
      rw [← LinearMap.comp_apply, ← GS.short_comp, GS.piι_π_ne _ h]; rfl
    · simp
  let H := Submodule.span (ZMod p) (Set.range (col ∘ r))
  have mem σ : col (r σ) ∈ H := Submodule.subset_span ⟨σ, rfl⟩
  obtain ⟨d, hd, hd'⟩ := hp H (fun σ => by
    show H ≤ H.comap (B.ρₙ p σ).toLinearMap
    apply Submodule.span_le.mpr
    rintro _ ⟨τ, rfl⟩
    change B.ρₙ p σ (col (r τ)) ∈ H
    refine Eq.mpr (congrArg (· ∈ H) ?_) (mem (σ*τ))
    rw [form, map_sum, form]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← GS.short_ρₙ]
      simp [r])
  have le : H ≤ S.map col :=
    Submodule.span_le.mpr (by
      rintro _ ⟨σ, rfl⟩; exact ⟨r σ, Submodule.subset_span ⟨_, rfl⟩, rfl⟩)
  have h1 : col 1 ∈ H := by simpa [r] using! mem 1
  intro f hf
  obtain ⟨g, hg, he⟩ := le (hd (col f))
  suffices f = g from this.symm ▸ hg
  refine b.ext fun i => ?_
  rw [← coord g i, he]
  have e : b i = (P i).short p (d.short p (col 1)) := by rw [hd' _ h1, coord]; rfl
  rw [e, form, map_sum, map_sum, map_sum, form, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    DFunLike.congr_fun (hf (I j ≫ d ≫ P i)).eq (b j)

variable [A.IsAV]

public lemma density :
    ∀ᶠ p : Nat.Primes in cofinite,
      Density (fun d : End A => d.short p) (fun σ => (A.ρₙ p σ).toLinearMap) := by
  filter_upwards [projects (GS.pi (fun _ : Fin (2 * A.dim) => A))] with p hp
  exact orbit A p (Module.finBasisOfFinrankEq _ _ (A.finrank_short p)) hp

public lemma residual :
    ∀ᶠ p : Nat.Primes in cofinite, Projects A p ∧
      (∀ f : Module.End (ZMod p) (A.Short p), (∀ σ x, f (A.ρₙ p σ x) = A.ρₙ p σ (f x)) →
        ∃ e : End A, e.short p = f) := by
  let i : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  filter_upwards [projects A, split_p A i.toRingHom, density A] with p hp sp den
  exact ⟨hp, fun f h => sp.double f (den.switch f fun σ => LinearMap.ext (h σ))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings
