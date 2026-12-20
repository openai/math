module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.DenseCompare
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Defs
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.DvrSep

import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Chart
import Mathlib.Topology.Algebra.Valued.NormedValued

/-!
# Laurent series comparisons

Both the periodic Laurent series field (geometric boundary)
and strict-local fraction fields map to the full Laurent series field
by dense, relatively separably closed embeddings.
-/

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

open Function

universe u

variable {K k : Type} [Field K] [Field k]

open LaurentSeries


open MonoidWithZeroHom in
lemma rankOne : Nonempty (Valued.v (R := LaurentSeries k)).RankOne := by
  have : (Valued.v (R := LaurentSeries k)).IsNontrivial := by
    refine ⟨HahnSeries.single 1 (1 : k), ?_⟩
    rw [valuation_single_zpow]; simp
  exact Valuation.nonempty_rankOne_iff_mulArchimedean.mpr
    (MulArchimedean.comap ValueGroup₀.embedding.toMonoidHom ValueGroup₀.embedding_strictMono)

open scoped Valued in
lemma compare_series [EtLocalBC.{max u 1}] (i : K →+* k⸨X⸩)
    (h : ∀ f : Polynomial k, ∃ x, i x = ((f : PowerSeries k) : k⸨X⸩))
    (s : letI := i.toAlgebra; ∀ y : k⸨X⸩, IsSeparable K y → ∃ x, i x = y)
    {A : CxSh.{_,u} (EtSite (Sp K))} (hA : A.BoundedBelow) :
    (EtSite.map (Sp.map i)).Compare A := by
  let := i.toAlgebra
  obtain ⟨r⟩ := rankOne (k := k)
  refine Dense.compare (L := k⸨X⸩) ?_ s hA
  refine _root_.Dense.mono ?_ coe_range_dense
  rintro _ ⟨x,rfl⟩
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (Polynomial k) x
  obtain ⟨c,hc⟩ := h a
  obtain ⟨d,hd⟩ := h b
  refine ⟨c/d, ?_⟩
  rw [RatFunc.coe_coe] at hc hd
  change i _ = _
  rw [map_div₀, map_div₀, hc, hd]
  rfl

open Polynomial

public lemma compare_frac [EtLocalBC.{max u 1}]
    {R : Type} [CommRing R] [IsDedekindDomain R] [HenselianLocalRing R]
    [Algebra R K] [IsFractionRing R K]
    (i : K →+* k⸨X⸩) (j : R →+* PowerSeries k)
    (ij : ∀ x, i (algebraMap R K x) = (j x : k⸨X⸩))
    (h : ∀ f : k[X], ∃ x, j x = (f : PowerSeries k))
    {A : CxSh.{_,u} (EtSite (Sp K))} (hA : A.BoundedBelow) :
    (EtSite.map (Sp.map i)).Compare A := by
  refine compare_series i ?_ ?_ hA
  · intro f
    obtain ⟨x,e⟩ := h f
    exact ⟨algebraMap R K x, by rw [ij,e]⟩
  let := i.toAlgebra
  let := j.toAlgebra
  let := ((algebraMap (PowerSeries k) k⸨X⸩).comp j).toAlgebra
  have : IsScalarTower R (PowerSeries k) k⸨X⸩ := .of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R K k⸨X⸩ := .of_algebraMap_eq (fun x => (ij x).symm)
  obtain ⟨x,e⟩ := h X
  have hx : algebraMap R (PowerSeries k) x = PowerSeries.X := by simpa using! e
  apply Dense.dvr_sep (A := PowerSeries k) x
  · simp [hx]
  · simp [hx, PowerSeries.isUnit_iff_constantCoeff]
  · intro y
    obtain ⟨z,ez⟩ := h (C (PowerSeries.constantCoeff y))
    refine ⟨z, ?_⟩
    rw [hx]
    change PowerSeries.X ∣ y - j z
    simp [ez, PowerSeries.X_dvd_iff]

/-- Periodic points of an automorphism form a relatively algebraically
closed subfield. -/
lemma periodic_mem (e : K ≃+* K) (x : K)
    (hx : IsAlgebraic (La.returnSubfield e) x) :
    x ∈ La.returnSubfield e := by
  obtain ⟨p,hp,hxp⟩ := hx
  let q := p.map (algebraMap _ K)
  have qne : q ≠ 0 := map_ne_zero hp
  have qx : q.eval x = 0 := (eval_map_algebraMap ..).trans hxp
  have hc (i : ℕ) : La.Returns e (q.coeff i) := by
    unfold q
    rw [coeff_map]
    exact (p.coeff i).property
  choose d hd he using hc
  let m := ∏ i ∈ q.support, d i
  have hm : 0 < m := Finset.prod_pos fun i _ => hd i
  let f := e.toRingHom ^ m
  have fn (n : ℕ) : ((e.toRingHom ^ n : K →+* K) : K → K) = (e : K → K)^[n] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext x
      rw [iterate_succ_apply, ← ih, pow_succ]
      rfl
  have hf : q.map f = q := by
    ext i
    rw [coeff_map]
    by_cases h : q.coeff i = 0
    · simp [h]
    obtain ⟨b,hb⟩ : d i ∣ m := Finset.dvd_prod_of_mem d (mem_support_iff.mpr h)
    rw [show (f : K → K) = _ from fn m, hb, iterate_mul]
    exact iterate_fixed (he i) b
  classical
  let R := q.roots.toFinset
  have mem (y : K) : y ∈ R ↔ q.eval y = 0 := by simp [R, qne, IsRoot]
  have sf : Set.MapsTo f (↑R) (↑R) := by
    intro y hy
    apply (mem _).mpr
    rw [← hf, eval_map_apply, (mem y).mp hy, map_zero]

  have inj : Injective sf.restrict := fun _ _ h =>
    Subtype.ext (f.injective (congrArg Subtype.val h))
  have per : La.Returns sf.restrict ⟨x,(mem x).mpr qx⟩ := inj.mem_periodicPts _
  obtain ⟨n,hn,h⟩ := per.map (g := f) Subtype.val (fun _ => rfl)
  exact ⟨m*n, by positivity, by rw [iterate_mul, ← fn]; exact h⟩


public lemma compare_Lg [EtLocalBC.{max u 1}] {p : ℕ} [Fact p.Prime]
    {A : CxSh.{_,u} (EtSite (Sp (La.Lg p)))} (hA : A.BoundedBelow) :
    (EtSite.map (Sp.map (La.lg p).subtype)).Compare A := by
  refine compare_series _ ?_ ?_ hA
  · intro f
    exact ⟨La.ιg false (Line.toLaur _ false f),
      RingHom.congr_fun (Line.iota_toLaur _ false) f⟩
  · intro y hy
    exact ⟨⟨y, periodic_mem _ _ hy.isIntegral.isAlgebraic⟩, rfl⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
