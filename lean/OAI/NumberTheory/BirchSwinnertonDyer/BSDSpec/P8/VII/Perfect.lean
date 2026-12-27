module

public import OAI.NumberTheory.BirchSwinnertonDyer.SurfaceCore
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent

@[expose] public section

noncomputable section

/-!
Mumford coordinates over perfect fields.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII

open Polynomial BSD.Common BSD.P8.VII

namespace Mum

variable {K L : Type} [Field K] [Field L]

theorem descend [Algebra K L] [IsGalois K L] (d : Mum L)
    (h : ∀ σ : Gal(L/K), d.map σ.toAlgHom.toRingHom = d) :
    ∃ d' : Mum K, d'.map (algebraMap K L) = d := by
  rcases d with ⟨u, v, hm, hu, hv, hd⟩
  have lift (w : L[X]) (hw : ∀ σ : Gal(L/K), w.map σ.toAlgHom.toRingHom = w) :
      ∃ w', Polynomial.map (algebraMap K L) w' = w :=
    (lifts_iff_coeff_lifts w).mpr fun n =>
      (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => by
        simpa [coeff_map] using congrArg (fun p => p.coeff n) (hw σ)
  obtain ⟨u₀, rfl⟩ := lift u (fun σ => congrArg Mum.u (h σ))
  obtain ⟨v₀, rfl⟩ := lift v (fun σ => congrArg Mum.v (h σ))
  rw [natDegree_map] at hu
  rw [degree_map, degree_map] at hv
  refine ⟨⟨u₀, v₀, monic_map_iff.mp hm, hu, hv, ?_⟩, rfl⟩
  apply (map_dvd_map' (algebraMap K L)).mp
  simpa using hd

end Mum

namespace Abel

variable {R : Type} [CommRing R] {G : GS R} (e : Abel G.spec)
variable {K L : Type} [Field K] [PerfectField K] [Field L]

private theorem exists_rep (f : R →+* K) (u v : K[X]) :
    let i := algebraMap K (AlgebraicClosure K)
    ∃ x : G.pt f, G.map i rfl x = e.mum (i.comp f) (u.map i) (v.map i) := by
  intro i
  apply (G.bc f).gal_descend
  intro σ
  let j := σ.toAlgHom.toRingHom
  have hj : j.comp i = i := RingHom.ext σ.commutes
  have h : j.comp (i.comp f) = i.comp f := by
    rw [← RingHom.comp_assoc, hj]
  change G.spec.map j h _ = _
  rw [← e.mum_map, map_map, map_map, hj]

/-- Point represented by `u,v`, over a perfect field. For use with
`u ∣ quintic K - v ^ 2`. Some lemmas, such as the base extension formula,
don't even require the divisibility (`mum` has a skip-on-invalid convention). -/
@[no_expose]
def rep (f : R →+* K) (u v : K[X]) : G.pt f := (e.exists_rep f u v).choose

theorem map_rep [IsAlgClosed L] {f : R →+* K} {g : R →+* L}
    (i : K →+* L) (h : i.comp f = g) (u v : K[X]) :
    G.map i h (e.rep f u v) = e.mum g (u.map i) (v.map i) := by
  let := i.toAlgebra
  let k := algebraMap K (AlgebraicClosure K)
  let t : AlgebraicClosure K →ₐ[K] L := IsAlgClosed.lift
  let j := t.toRingHom
  have hj : j.comp k = i := RingHom.ext t.commutes
  have hj' : j.comp (k.comp f) = g := by rw [← RingHom.comp_assoc, hj, h]
  have H : G.map k rfl (e.rep f u v) = _ := (e.exists_rep f u v).choose_spec
  have H' := congrArg (G.map j hj') H
  rw [GS.map_map] at H'
  have e' := e.mum_map j hj' (u.map k) (v.map k)
  rw [map_map, map_map, hj] at e'
  refine Eq.trans ?_ (H'.trans e'.symm)
  exact G.map_congr hj.symm _

theorem rep_map [PerfectField L] {f : R →+* K} {g : R →+* L}
    (i : K →+* L) (h : i.comp f = g) (u v : K[X]) :
    e.rep g (u.map i) (v.map i) = G.map i h (e.rep f u v) := by
  apply G.map_injective (algebraMap L (AlgebraicClosure L)) rfl
  rw [GS.map_map, map_rep, map_rep, map_map, map_map]

theorem rep_eq_mum [IsAlgClosed K] (f : R →+* K) (u v : K[X]) :
    e.rep f u v = e.mum f u v := by
  simpa using e.map_rep (f := f) (g := f) (RingHom.id K) rfl u v

-- Using `G.map` rather than `G.spec.map` for rewriting.
theorem map_app {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}
    (i : S →+* T) (h : i.comp f = g) (p : Cpt S) :
    G.map i h (e.app f p) = e.app g (p.map i) :=
  (e.naturality i h p).symm

omit [PerfectField K] in
theorem map_mum [IsAlgClosed K] {f : R →+* K} {g : R →+* L}
    (i : K →+* L) (h : i.comp f = g) (u v : K[X]) :
    G.map i h (e.mum f u v) = e.mum g (u.map i) (v.map i) :=
  (e.mum_map i h u v).symm

variable (f : R →+* K)

@[simp] theorem rep_C (c : K) (v : K[X]) : e.rep f (C c) v = 0 := by
  apply G.map_injective (algebraMap K (AlgebraicClosure K)) rfl
  simp [map_rep]

theorem rep_mul {u₁ u₂ : K[X]} (h : u₁ * u₂ ≠ 0) (v : K[X]) :
    e.rep f (u₁ * u₂) v = e.rep f u₁ v + e.rep f u₂ v := by
  apply G.map_injective (algebraMap K (AlgebraicClosure K)) rfl
  rw [map_add, map_rep, map_rep, map_rep, Polynomial.map_mul, mum_mul]
  rw [← Polynomial.map_mul]
  simpa using h

theorem rep_linear (p : Cpt K) {v : K[X]} (h : v.eval p.x = p.y) :
    e.rep f (X - C p.x) v = e.app f p := by
  apply G.map_injective (algebraMap K (AlgebraicClosure K)) rfl
  rw [map_rep, map_app, Polynomial.map_sub, map_X, map_C]
  exact e.mum_linear _ (p.map _) (by rw [Cpt.map_x, eval_map_apply, h]; rfl)

theorem rep_congr {u v w : K[X]} (h : u ∣ v - w) :
    e.rep f u v = e.rep f u w := by
  apply G.map_injective (algebraMap K (AlgebraicClosure K)) rfl
  rw [map_rep, map_rep]
  exact e.mum_congr _ (by rw [← Polynomial.map_sub]; exact (map_dvd_map' _).mpr h)

namespace IsJac

variable {e}
variable (h : e.IsJac)
include h

theorem rep_neg (u v : K[X]) : e.rep f u (-v) = -e.rep f u v := by
  apply G.map_injective (algebraMap K (AlgebraicClosure K)) rfl
  rw [map_neg, map_rep, map_rep, Polynomial.map_neg, h.mum_neg]

theorem rep_graph (v : K[X]) : e.rep f (quintic K - v ^ 2) v = 0 := by
  apply G.map_injective (algebraMap K (AlgebraicClosure K)) rfl
  rw [map_zero, map_rep, Polynomial.map_sub, quintic_map, Polynomial.map_pow, h.graph]

omit [PerfectField K] in
theorem app_flip (p : Cpt K) : e.app f p.flip = -e.app f p := by
  apply G.map_injective (algebraMap K (AlgebraicClosure K)) rfl
  rw [map_neg, map_app, map_app, Cpt.map_flip, h.vertical]

theorem rep_canonical : Function.Bijective (fun d : Mum K => e.rep f d.u d.v) := by
  let i := algebraMap K (AlgebraicClosure K)
  have c := h.canonical (i.comp f)
  constructor
  · intro d d' hd
    apply Mum.map_injective i
    apply c.injective
    have := congrArg (G.map i (show i.comp f = _ from rfl)) hd
    rw [map_rep, map_rep] at this
    exact this
  · intro x
    obtain ⟨d, hd⟩ := c.surjective (G.map i rfl x)
    change e.mum _ d.u d.v = _ at hd
    have fix (σ : Gal(AlgebraicClosure K/K)) : d.map σ.toAlgHom.toRingHom = d := by
      have e1 : σ.toAlgHom.toRingHom.comp i = i := RingHom.ext σ.commutes
      have e2 := (RingHom.comp_assoc f _ _).symm.trans (congrArg (·.comp f) e1)
      apply c.injective
      refine (e.map_mum _ e2 d.u d.v).symm.trans ?_
      dsimp only
      rw [hd, GS.map_map]
      exact G.map_congr e1 x
    obtain ⟨d, rfl⟩ := d.descend fix
    refine ⟨d, (G.map_injective i rfl) ((e.map_rep i rfl d.u d.v).trans hd)⟩

end IsJac
end Abel
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.VII
