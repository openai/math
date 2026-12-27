module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Comm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Stroke
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Models
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Flash

/-!
Simultaneous detection at a singular Frobenius.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Common Function
open Nat (Primes)
variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

open Brand IsLocalRing
open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

variable {S : Finset Primes} {ρ : RepMat Γ ι ℤ_[p]} {τ : Branch p}
    {P : Primes → Polynomial ℤ_[p]}
    {D : Screen (Λ p) (Γ × ι)} {i j : ι}

/-- Singular crossing parameters. -/
structure Window (S : Finset Primes) (ρ : RepMat Γ ι ℤ_[p]) (τ : Branch p)
    (P : Primes → Polynomial ℤ_[p]) (i j : ι) : Prop where
  frame : Frame S ρ P (sign τ)
  vertical : Vertical ρ (sign τ)
  odd : 3 ≤ p.val
  central : ∃ c, lead ρ τ c = -1
  singular : ∃ g, g ∈ (commutator Γ).topologicalClosure ∧ Stroke (lead ρ τ g) i j

namespace Window
variable (h : Window S ρ τ P i j) (d : Model S (lead ρ τ) D)
include h
variable {k : Type} [Field k]

lemma two : IsUnit (2 : Λ p) := by
  have : IsUnit ((2 : ℕ) : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, p.property.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by decide) h.odd
  have := this.map (algebraMap _ (Λ p))
  rwa [map_natCast, Nat.cast_ofNat] at this

private lemma spread (π : Λ p →+* k) :
    Submodule.span k (Set.range (pushM π (lead ρ τ))) = ⊤ ∧
    pushM π (lead ρ τ) qbarConj ≠ 1 := by
  obtain ⟨s,a⟩ := h.frame.sail_spread (fun _ => h.vertical) (π.comp (trimTo p ∅))
  change pushM π (pushM (trimTo p ∅) (sail ρ τ ∅)) mirror ≠ 1 at a
  change Submodule.span k (Set.range (pushM π (pushM (trimTo p ∅) (sail ρ τ ∅)))) = ⊤ at s
  rw [trimTo_sail] at s a
  rw [pushM_apply, blurM_apply, blur_mirror] at a
  refine ⟨top_unique ?_, a⟩
  rw [← s]
  apply Submodule.span_mono
  rintro _ ⟨g,rfl⟩
  exact ⟨blur g,rfl⟩

include d

private lemma law (π : Λ p →+* k) {x : Γ → ι → k} (hx : (D.map π).Accepts (uncurry x)) :
    Law (pushM π (lead ρ τ)) x ∧ x qbarConj = 0 := by
  let := Module.compHom k π
  have f := d.flat (h.frame.ready.lead τ h.frame.mem) h.frame.mem
  have rel := (f.accepts (x ∘ blur)).mp (((D.accepts_compHom π _).mpr hx).restrict _)
  refine ⟨fun g t => ?_, by simpa [blur_mirror] using rel.arch⟩
  change _ = x g + act (lead ρ τ g) (x t)
  simpa [blurM_apply, blur_still] using rel.law (still g) (still t)

local notation "N" => MonoidHom.ker (lead ρ τ) ⊓ Subgroup.topologicalClosure (commutator Γ)

private lemma detect_aux (π : Λ p →+* k) (T : Submodule k (Γ × ι → k)) [Module.Finite k T]
    (ht : T ≤ (D.map π).space k) (dim : Fintype.card ι ≤ Module.finrank k T) :
    ∃ g ∈ N, ∃ x ∈ T, x (g,j) ≠ 0 := by
  let A (g : Γ) : T →ₗ[k] (ι → k) :=
    { toFun := fun x => curry x.val g, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  obtain ⟨s,a⟩ := h.spread π
  obtain ⟨c,hc⟩ := h.central
  suffices f : Flash (N) (pushM π (lead ρ τ)) qbarConj c (-1) A by
    have := Subgroup.is_normal_topologicalClosure (commutator Γ)
    obtain ⟨g,hg,x,hx⟩ := f.detect dim j
    exact ⟨g,hg,x.val,x.property,hx⟩
  have hx (x : T) := h.law d π (x := curry x.val) (ht x.property)
  refine ⟨?_, s, a, ?_, ?_, ?_, fun x => (hx x).1, ?_, fun x => (hx x).2⟩
  · intro g hg
    change π.mapMatrix _ = _
    rw [MonoidHom.mem_ker.mp hg.1, map_one]
  · intro g
    rw [Subgroup.mem_inf]
    constructor
    · rw [mul_assoc, ← mul_inv_rev]
      have e : lead ρ τ (g*c) = lead ρ τ (c*g) := by simp [hc]
      rw [MonoidHom.mem_ker, map_mul, e, ← map_mul, mul_inv_cancel, map_one]
    · exact Subgroup.le_topologicalClosure _
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  · change π.mapMatrix _ = _
    rw [hc, map_neg, map_one, neg_one_smul]
  · intro e
    apply (h.two.map π).ne_zero
    rw [map_ofNat, ← one_add_one_eq_two]
    exact neg_eq_iff_add_eq_zero.mp e
  · exact fun x e => Subtype.ext (congrArg uncurry (funext e))

variable {L : Type} [Fintype L] {x : L → Γ × ι → Λ p}

private lemma frac (size : Fintype.card L = Fintype.card ι) (hx : ∀ l, D.Accepts (x l))
    (ne : wedge x ≠ 0) : ∃ g ∈ N, ∃ l, x l (g,j) ≠ 0 := by
  let f := algebraMap (Λ p) (FractionRing (Λ p))
  let z l := f ∘ x l
  obtain ⟨u,hu⟩ := Function.ne_iff.mp ne
  have li : LinearIndependent (FractionRing (Λ p)) z := by
    refine (linearIndependent_iff_wedge _).mpr ⟨u, ?_⟩
    rw [wedge_map, Ne, map_eq_zero_iff _ (IsFractionRing.injective ..)]
    exact hu
  have := Module.Finite.span_of_finite (FractionRing (Λ p)) (Set.finite_range z)
  obtain ⟨g,hg,y,hy,ny⟩ := h.detect_aux d f (Submodule.span _ (Set.range z))
    (Submodule.span_le.mpr (by rintro _ ⟨l,rfl⟩; exact (hx l).map_ring f))
    (by rw [finrank_span_eq_card li, size])
  refine ⟨g,hg,?_⟩
  by_contra! he
  apply ny
  have : Submodule.span (FractionRing (Λ p)) (Set.range z) ≤ LinearMap.ker (LinearMap.proj (g,j)) :=
    Submodule.span_le.mpr (by rintro _ ⟨l,rfl⟩; change f _ = _; rw [he,map_zero])
  exact this hy

lemma detect (size : Fintype.card L = Fintype.card ι) (hx : ∀ l, D.Accepts (x l))
    (ne : wedge x ≠ 0) :
    ∃ g, g ∈ (commutator Γ).topologicalClosure ∧ Stroke (lead ρ τ g) i j ∧ (∃ l, x l (g,j) ≠ 0) ∧
    ∃ y : _ → ResidueField (Λ p), (D.map (residue _)).Accepts y ∧ y (g,j) ≠ 0 := by
  obtain ⟨u,hu,l,nu⟩ := h.frac d size hx ne
  let f := residue (Λ p)
  obtain ⟨v,hv,y,hy,nv⟩ := h.detect_aux d f _ le_rfl ((D.map f).le_dim (d.size.map f))
  have xm (t) (ht : t ∈ N) (g) : x l (t*g,j) = x l (t,j) + x l (g,j) := by
    have a := ((d.rel (curry (x l))).mp (hx l)).law t g
    rw [MonoidHom.mem_ker.mp ht.1, one_act] at a
    exact congrFun a j
  have ym (g) : y (v*g,j) = y (v,j) + y (g,j) := by
    have a := (h.law d f (x := curry y) hy).1 v g
    have : pushM f (lead ρ τ) v = 1 := by
      change f.mapMatrix _ = _
      rw [MonoidHom.mem_ker.mp hv.1, map_one]
    rw [this, one_act] at a
    exact congrFun a j
  let B (g) := g ∈ (commutator Γ).topologicalClosure ∧ Stroke (lead ρ τ g) i j
  have stable {t g} (ht : t ∈ N) (b : B g) : B (t*g) := by
    refine ⟨mul_mem ht.2 b.1, ?_⟩
    rw [map_mul, MonoidHom.mem_ker.mp ht.1, one_mul]
    exact b.2
  obtain ⟨g,b,n⟩ : ∃ g, B g ∧ x l (g,j) ≠ 0 := by
    obtain ⟨g,b⟩ := h.singular
    by_cases e : x l (g,j) = 0
    · exact ⟨u*g, stable hu b, by rw [xm _ hu, e, add_zero]; exact nu⟩
    · exact ⟨_, b, e⟩
  suffices ∃ r, B r ∧ x l (r,j) ≠ 0 ∧ y (r,j) ≠ 0 by
    obtain ⟨r,br,xr,yr⟩ := this
    exact ⟨r,br.1,br.2,⟨l,xr⟩,y,hy,yr⟩
  by_cases e : y (g,j) = 0
  · by_cases t : x l (v*g,j) = 0
    · refine ⟨_, stable hv (stable hv b), ?_, ?_⟩
      · rw [xm _ hv, t, add_zero]
        intro z
        rw [xm _ hv, z, zero_add] at t
        exact n t
      · rw [ym,ym,e,add_zero, ← two_mul]
        exact mul_ne_zero (by simpa only [map_ofNat] using (h.two.map f).ne_zero) nv
    · exact ⟨_, stable hv b,t, by rw [ym,e,add_zero]; exact nv⟩
  · exact ⟨g,b,n,e⟩

end Window

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
