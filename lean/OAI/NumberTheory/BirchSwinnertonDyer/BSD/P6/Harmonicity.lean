module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart.ChartDomain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Typical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SectionFormula
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Chosen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Formation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GaussAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Stars
public import OAI.NumberTheory.BirchSwinnertonDyer.Presentation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TankAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Plots
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Short
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Face
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Atomic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Decomposition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Sequence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Halyard


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

noncomputable section

open _root_.CategoryTheory CategoryTheory Limits Set Filter
open Chart Common P4 Relative OpenPort Invariant Tank
open P3 P3.Paired Germ Potential
open scoped Topology

variable (B : Basin) (d : Datum B) (S : Finset Nat.Primes) (hs : Guarded S)


namespace DiskTest
open Stars SharedCat Depth

public abbrev realize (i : Precision.Index) (D : Disk) :=
  growth (O (S := B.R.P.up) i D) ⋙ Pro.const

variable {B}

/-- The short star system on the chosen sequence of vertices, in
disk realization followed by embedding in Pro. -/
public abbrev short (X : Entries S) (i : Precision.Index) (D : Disk) :=
  (starsRoute B).stars ⋙ starsY d S hs X ⋙ EntCat.complexify _ ⋙ realize B i D

/-- Completed formal faces in disk realization. -/
public def faces (X : Entries S) (i : Precision.Index) (D : Disk) :
    FaceLimit (short d S hs X i D) := by
  refine FaceLimit.chosen (Stars.Domain.short _ (by norm_num)) ?_
  exact (starsY_subdivision d S hs X (EntCat.complexify _ ⋙ realize B i D)).rename _

/-- Completed formal simplex of short stars, in disk realization. -/
public abbrev simplex (X : Entries S) (i : Precision.Index) (D : Disk) :=
  (cube ℕ).cochain (faces d S hs X i D).diagram

variable (B)

/-- Disk passes the test, i.e. all simplex cohomologies zero. -/
@[expose] public def Pass (X : Entries S) (D : Disk) : Prop :=
  ∀ (d : Datum B) (i : Precision.Index) (n : ℤ), IsZero ((simplex d S hs X i D).homology n)

/-- Disk cohomology is given by the paired complex. In particular
the bound of `typical_acyclic` applies. -/
public theorem metered {B : Basin} (d : Datum B) (S : Finset Nat.Primes)
    (hs : Guarded S) (X : Entries S) (i : Precision.Index) (D : Disk) (n : ℤ) :
    Nonempty ((simplex d S hs X i D).homology n ≅
      Pro.const.obj (meter d S hs X i D n)) := by
  let A := Pair.map (growth (O i D)) ((analyticY d S hs).obj X)
  let K := Pro.const (C := (i.site B.R.P.up).RAb)
  let e : K.obj (A.complex.homology n) ≅ (A.map K).complex.homology n :=
    ((A.complex.sc n).mapHomologyIso K).symm ≪≫
      (HomologicalComplex.homologyFunctor _ _ n).mapIso ((Pair.complexCompare ℤ K).app A)
  obtain ⟨f⟩ := starsY_compare d S hs X (realize B i D) (faces d S hs X i D) n
  exact ⟨f ≪≫ e.symm⟩

/-- Equivalently test in the analytic paired complex (before pro). -/
public theorem pass_iff (X : Entries S) (D : Disk) :
    Pass B S hs X D ↔ ∀ (d : Datum B) i n, IsZero (meter d S hs X i D n) := by
  refine forall_congr' fun d ↦ forall_congr' fun i ↦ forall_congr' fun n ↦ ?_
  obtain ⟨e⟩ := metered d S hs X i D n
  rw [e.isZero_iff]
  constructor
  · intro h
    rw [IsZero.iff_id_eq_zero]
    exact Pro.const.map_injective (h.eq_of_src _ _)
  · exact Pro.const.map_isZero

/-- A point with a neighborhood such that every closed disk of
positive radius inside passes the test. -/
@[expose] public def Regular (X : Entries S) (z : ℂ) : Prop :=
  ∃ U ∈ 𝓝 z, ∀ D : Disk, 0 < D.r → D.set ⊆ U → Pass B S hs X D

/-- Exceptional set (complement of regular locus). -/
@[expose] public def locus (X : Entries S) : Set ℂ := {z | ¬ Regular B S hs X z}

/-- One exception budget for the whole family; see `Horizon`.
The union in the statement is the irregular locus for the family
(finitely many entries, so simultaneous neighborhoods). -/
public theorem horizons {I : Type*} [Finite I] (S : I → Finset Nat.Primes)
    (hs : ∀ j, Guarded (S j)) (X : ∀ j, Entries (S j)) :
    Horizon (⋃ j, locus B (S j) (hs j) (X j))
      (fun D => ∀ j, Pass B (S j) (hs j) (X j) D) := by
  obtain ⟨_, h⟩ := typical_acyclic
  apply horizon
  · exact eventually_all.mpr fun j =>
      (h B (S j) (hs j) (X j)).1.mono fun _ => (pass_iff ..).mpr
  · rintro z hz ⟨U, hu, h⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    exact hj ⟨U, hu, fun D hp hD => h D hp hD j⟩

/-- Sparse exceptional set, across the whole plane. -/
public theorem sparse (X : Entries S) : Sparse (locus B S hs X) := by
  exact (horizons B (fun _ : Unit => S) (fun _ => hs) (fun _ => X)).1.mono
    (fun _ hz => mem_iUnion.mpr ⟨(), hz⟩)

variable {B}

/-- For potentials that admit a projected disk Euler formula: curvature
supported on the exceptional set; absolute residues bounded by lengths at
point disks (hence the measure budget of `typical_acyclic` applies). -/
public theorem of_plots (X : Entries S) (i : Precision.Index)
    {b : (analyticY d S hs).obj X ⟶ (analyticY d S hs).obj X}
    {φ : ℂ → ℝ} (p : Plots i b φ) :
    (Atomic φ ∧ Function.support (residue φ) ⊆ locus B S hs X) ∧
    ∀ z, ENNReal.ofReal |residue φ z| ≤ volumeCost d S hs X i (.point z) := by
  obtain ⟨μ, hm, he⟩ := p.mass
  apply resonance d S hs X i (sparse ..) hm
  · intro z hz
    have : Regular B S hs X z := by_contra hz
    obtain ⟨U, hu, h⟩ := this
    exact ⟨U, hu, fun D hr hd => (pass_iff ..).mp (h D hr hd) d i⟩
  · intro D
    exact ⟨_, (he D).tsum.symm, fun _ => (LengthInf.std _).rk_le_len_target _⟩

/-- Length bound for a marked Bloch entry from the primary entries.
Thus also disk vanishing from them (zero length detects zero). -/
public theorem marked_length (A : AV ℚ) [A.BlochSetup]
    (ha : Entry S A.toGS.primary) (hg : Entry S A.G.primary)
    (hm : Entry S (GS.Gm ℚ).primary)
    (i : Precision.Index) (D : Disk) (n : ℤ) :
    elen (meter d S hs ⟨_, hg⟩ i D n) ≤
      A.rank • elen (meter d S hs ⟨_, hm⟩ i D n) + elen (meter d S hs ⟨_, ha⟩ i D n) := by
  obtain ⟨l⟩ := les_general A ha hg _ (growth (O i D)) (analyticY_halyard d S hs _)
  let L := LengthInf.std ((i.site B.R.P.up).RAb)
  have h :
      L (meter d S hs ⟨_, hg⟩ i D n) ≤
        L (⨁ (fun _ : Fin A.rank => meter d S hs ⟨_, hm⟩ i D n)) +
          L (meter d S hs ⟨_, ha⟩ i D n) :=
    L.len_le_of_exact (l.exact₂ n).exact
  rw [L.len_biproduct, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
  exact h

end DiskTest

/-! ## Potential-theoretic consequences -/

/-- Typical disk acyclicity implies sparse curvature support, by the
projected disk Euler formula. -/
lemma sparse_of_plots (X : Entries S) (i : Precision.Index)
    {b : (analytic B S hs).obj X ⟶ (analytic B S hs).obj X}
    {φ : ℂ → ℝ} (p : Plots i b φ) :
    Atomic φ ∧ Function.support (residue φ) ⊆ DiskTest.locus B S hs X := by
  revert p b
  unfold analytic
  rw [← analyticY_trivial]
  exact fun p => (DiskTest.of_plots (.trivial B) S hs X i p).1

/-- The same result for the ordinary potential, with convergence. -/
lemma sparse_potential (X : Entries S) :
    let Q := (analytic B S hs).obj X
    SeriesResult Q (potential Q) ∧
      Atomic (potential Q) ∧ Function.support (residue (potential Q)) ⊆ DiskTest.locus B S hs X := by
  intro Q
  have h := (analytic_ready B S hs).strict X
  refine ⟨seriesResult h, sparse_of_plots B S hs X default (b := 𝟙 Q) ?_⟩
  simpa only [Pair.mask_id] using plots_potential default (Category.id_comp (𝟙 Q))
    (by rw [Pair.mask_id]; exact h)

@[expose] public section

theorem sectionPotential_series (Y : Primary) (hy : Entry S Y) :
    SeriesResult ((analytic B S hs).obj ⟨Y, hy⟩)
      (sectionPotential B S hs Y hy) := by
  rw [sectionPotential_eq_def]
  exact (sparse_potential B S hs ⟨Y, hy⟩).1

/-- Agreement with the arithmetic primary potential for split
semiabelian varieties, including abelian varieties and the split torus. -/
theorem sectionPotential_eq (Y : GS ℚ) [Y.IsSplitSemiAV] (hy : Entry S Y.primary) :
    sectionPotential B S hs Y.primary hy =
      primary B Y 1 S := by
  rw [sectionPotential_eq_def]
  exact (primary_whole B hs hy).1.formula.symm

/-- Examples entering the headline. -/
abbrev abelian (A : AV ℚ) : Primary := A.toGS.primary

/-- Split torus. -/
abbrev torus : Primary := (GS.Gm ℚ).primary

/-- The coefficient for the norm-one torus of ℚ(i), specified by
its standard description as the Gaussian twist of the Tate
coefficient. (Use one coordinate of the norm-one pair (x, 1/x)
over ℚ(i) as basis character; interchange of the embeddings acts
by inversion.) This specifies the coefficient directly.
See `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rondo.C` for the group scheme and `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rondo.period` for
the proof that one positive winding generates its period lattice. -/
abbrev circle : Primary := Primary.tate.gauss

/-- The curvature is supported on the nonregular locus. -/
theorem sectionPotential_locus (Y : Primary) (hy : Entry S Y) :
    Atomic (sectionPotential B S hs Y hy) ∧
      Function.support (residue (sectionPotential B S hs Y hy)) ⊆
        DiskTest.locus B S hs ⟨Y, hy⟩ := by
  rw [sectionPotential_eq_def]
  exact (sparse_potential B S hs ⟨Y, hy⟩).2

/-- Global sparse exception result for primary coefficients. -/
theorem sectionPotential_sparse (Y : Primary) (hy : Entry S Y) :
    Atomic (sectionPotential B S hs Y hy) ∧
      Sparse (Function.support (residue (sectionPotential B S hs Y hy))) :=
  let h := sectionPotential_locus B S hs Y hy
  ⟨h.1, (DiskTest.sparse ..).mono h.2⟩

variable {I : Type*} [Finite I]

section Chart

open scoped ComplexConjugate
open Metric (closedBall)

/-- The nonregular locus of the family in the chart, its conjugate,
and zero. -/
def delta (Y : I → Primary) (S : I → Finset Nat.Primes)
    (hs : ∀ i, Guarded (S i)) (hy : ∀ i, Entry (S i) (Y i)) : Set ℂ :=
  let t := ⋃ i, region (1/2) ∩ DiskTest.locus B (S i) (hs i) ⟨Y i, hy i⟩
  insert 0 (t ∪ conj '' t)

theorem chart_vanishing (Y : I → Primary) (S : I → Finset Nat.Primes)
    (hs : ∀ i, Guarded (S i)) (hy : ∀ i, Entry (S i) (Y i)) :
    let Δ := delta B Y S hs hy
    let U := region (1/2) \ Δ
    Domain Δ ∧
      (∀ z ∈ U, ∃ ε > 0, closedBall z ε ⊆ U ∧
        ∀ D : Disk, 0 < D.r → D.set ⊆ closedBall z ε →
          ∀ i, DiskTest.Pass B (S i) (hs i) ⟨Y i, hy i⟩ D) ∧
      ∀ i, HasHarmonicRep (sectionPotential B (S i) (hs i) (Y i) (hy i)) U := by
  intro Δ U
  let E (i) := DiskTest.locus B (S i) (hs i) ⟨Y i, hy i⟩
  have he (i) : Sparse (E i) := DiskTest.sparse ..
  have hΔ : Domain Δ := domain_insert (finite_iUnion (fun i ↦ (he i).chart))
    (iUnion_subset fun _ ↦ inter_subset_left)
  have avoid {z} (hz : z ∈ U) (i) : z ∉ E i :=
    fun he ↦ hz.2 (Or.inr (Or.inl (mem_iUnion.mpr ⟨i, hz.1, he⟩)))
  refine ⟨hΔ, fun z hz ↦ ?_, fun i ↦ ?_⟩
  · have this (i) : DiskTest.Regular B (S i) (hs i) ⟨Y i, hy i⟩ z :=
      not_not.mp (avoid hz i)
    choose V hv hpass using this
    obtain ⟨ε,hε,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (inter_mem (hΔ.isOpen.mem_nhds hz) (iInter_mem.mpr hv))
    exact ⟨ε, hε, h.trans inter_subset_left, fun D hr hd i ↦
      hpass i D hr (fun _ hz' ↦ mem_iInter.mp (h (hd hz')).2 i)⟩
  · obtain ⟨ha,hr⟩ := sectionPotential_locus B (S i) (hs i) (Y i) (hy i)
    apply (ha.mono (subset_univ _)).hasHarmonicRep hΔ.isOpen
    exact fun z hz ↦ by_contra fun hn ↦ avoid hz i (hr hn)

end Chart

/-- Harmonicity of section potentials for a finite family
(with possibly different guarded puncture sets). See `Chart.Domain`
(Δ conjugation-stable finite subset of chart containing zero) and
its lemmas `punctured`, `right`, `path_inter` giving, respectively:
remaining domain contains a punctured disk, contains a right
subchart, and meets each right half-plane in a path connected set. -/
theorem harmonicity (Y : I → Primary) (S : I → Finset Nat.Primes)
    (hs : ∀ i, Guarded (S i)) (hy : ∀ i, Entry (S i) (Y i)) :
    ∃ Δ, Domain Δ ∧ ∀ i,
      HasHarmonicRep (sectionPotential B (S i) (hs i) (Y i) (hy i))
        (region (1 / 2) \ Δ) := by
  have h := chart_vanishing B Y S hs hy
  exact ⟨_, h.1, h.2.2⟩

theorem main_domain (Y : I → Primary) :
    ∃ S₀ : Finset Nat.Primes, ∀ T : Finset (Finset Nat.Primes),
      (∀ S ∈ T, S₀ ⊆ S) →
      ∃ Δ, Domain Δ ∧ ∀ S ∈ T, ∃ hs : Guarded S,
        ∀ i, ∃ hy : Entry S (Y i),
          HasHarmonicRep (sectionPotential Basin.chosen S hs (Y i) hy)
            (region (1 / 2) \ Δ) := by
  obtain ⟨S₀, h⟩ := eventually_atTop.mp (eventually_guarded.and
    (eventually_all.mpr fun i ↦ eventually_entry (Y i)))
  refine ⟨S₀, fun T hT ↦ ?_⟩
  have ok (S : T) := h S.val (hT _ S.property)
  obtain ⟨Δ, hΔ, H⟩ := harmonicity Basin.chosen
    (fun j : T × I ↦ Y j.2) (fun j ↦ j.1.val)
    (fun j ↦ (ok j.1).1) (fun j ↦ (ok j.1).2 j.2)
  refine ⟨Δ, hΔ, fun S hS ↦ ⟨(ok ⟨S,hS⟩).1, fun i ↦
    ⟨(ok ⟨S,hS⟩).2 i, H (⟨S,hS⟩, i)⟩⟩⟩

open scoped TensorProduct

include hs in
/-- Arithmetic (projected) primary potentials. -/
theorem primary_sparse {Y : GS ℚ} [Y.IsSplitSemiAV] (he : Entry S Y.primary)
    {b : ℂ ⊗[ℤ] End Y} (hb : IsIdempotentElem b) :
    Atomic (primary B Y b S) ∧
      Sparse (Function.support (residue (primary B Y b S))) := by
  have h := sparse_of_plots B S hs (present Y he) default
    ((primary_result B hs he hb).2 default)
  exact ⟨h.1, (DiskTest.sparse ..).mono h.2⟩

end

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
