module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Penalty

/-!
# Closed matrix degrees

Positive definite tests detect admissibility. Thus closedness on flags,
chord inequalities, and quantitative compactness of upper trace sets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

open Energy

variable {B : Blocks} {v : Dims B} {L : Type*} [RankLat L]
  {d : Deg L (Form v)} {e : Euler v}
  {ι : Type*} [Fintype ι]
  {f : ι → F L} {a b c z : Side v ι} {k : ℝ}
  {X Y : Form v} {x y : F L}

lemma _root_.OAI.NumberTheory.BSD.RADCOM.Energy.Form.exists_sub_pd (X : Form v) :
    ∃ Y Z : Form v, Y.PD ∧ Z.PD ∧ X = Y - Z := by
  obtain ⟨c, hc, hc'⟩ := Form.pd_one.exists_le_smul X
  exact ⟨1 + c • 1, 1 + (c • 1 - X),
    Form.pd_one.add (smul_nonneg hc.le zero_le_one),
    Form.pd_one.add (sub_nonneg.mpr hc'), by abel⟩

lemma adm_of_pd (hx : ∀ X : Form v, X.PD → (d.test X).Adm x) : d.Adm x := by
  refine ⟨(hx _ Form.pd_one).ae, ?_⟩
  have hi (l : Form v →ₗ[ℝ] ℝ) : Integrable (fun t => l (d.slab x t)) := by
    obtain ⟨X, rfl⟩ := Form.dot_surjective l
    obtain ⟨Y, Z, hy, hz, rfl⟩ := X.exists_sub_pd
    simpa [slab_test] using ((hx Y hy).integrable.sub' (hx Z hz).integrable)
  let b := Module.finBasis ℝ (Form v)
  have he : d.slab x = fun t => ∑ j, b.coord j (d.slab x t) • b j :=
    funext fun t => (b.sum_repr _).symm
  rw [he]
  exact integrable_finsetSum _ fun i _ => (hi (b.coord i)).smul_const _

namespace ESystem

variable (h : d.ESystem)
include h

lemma fClosed : d.FClosed := by
  let s (X : Form v) := {p : F L × Form v |
    (d.test X).Adm p.1 ∧ X.dot p.2 ≤ (d.test X).fd p.1}
  have he : {p : F L × Form v | d.Adm p.1 ∧ p.2 ≤ d.fd p.1} =
      ⋂ X : Form v, ⋂ _ : X.PD, s X := by
    ext p
    simp only [s, mem_ofPred, mem_iInter]
    constructor
    · rintro ⟨ha, hb⟩ X hX
      rw [ha.fd_test]
      exact ⟨ha.test _, Form.monotone_dot hX.nonneg hb⟩
    · intro hp
      have ha := adm_of_pd fun X hX => (hp X hX).1
      refine ⟨ha, le_of_pd_tests fun X hX => ?_⟩
      rw [← ha.fd_test]
      exact (hp X hX).2
  rw [FClosed, he]
  exact isClosed_iInter fun X => isClosed_iInter fun hX =>
    (h.testPD hX).fClosed.preimage (continuous_fst.prodMk
      (X.dot.continuous_of_finiteDimensional.comp continuous_snd))

lemma compact_fd (hX : X.PD) (r C : ℝ) :
    ∃ K, IsCompact K ∧ ∀ x, d.Adm x → r ≤ X.dot (d.fd x) → size x ≤ C → d.fd x ∈ K := by
  obtain ⟨c, hc⟩ := h.bound
  refine ⟨_, hX.compact_cap ((c * C) • 1) r, fun x ha hr hs => ⟨?_, hr⟩⟩
  exact (hc.fd_le ha).trans (smul_le_smul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs hc.nonneg) zero_le_one)

lemma fd_limit {J : Type*} {u : Ultrafilter J} (hX : X.PD)
    {g : J → F L} (ht : Tendsto g u (𝓝 x))
    {r : ℝ} (he : ∀ᶠ i in (u : Filter J), d.Adm (g i) ∧ r ≤ X.dot (d.fd (g i))) :
    d.Adm x ∧ ∃ M ≤ d.fd x, Tendsto (fun i => d.fd (g i)) u (𝓝 M) := by
  obtain ⟨C,hC⟩ := exists_gt (size x)
  obtain ⟨K,hK,hK'⟩ := h.compact_fd hX r C
  have hmem : ∀ᶠ i in (u : Filter J), d.fd (g i) ∈ K := by
    filter_upwards [he, ht.size.eventually (ge_mem_nhds hC)] with i hi hs using hK' _ hi.1 hi.2 hs
  obtain ⟨M, -, hM⟩ := hK.ultrafilter_le_nhds (u.map (fun i => d.fd (g i)))
    (le_principal_iff.mpr hmem)
  change Tendsto (fun i => d.fd (g i)) u (𝓝 M) at hM
  obtain ⟨ha, hb⟩ := h.fClosed.limit ht hM (he.mono fun _ hi => ⟨hi.1, le_rfl⟩)
  exact ⟨ha, M, hb, hM⟩

lemma adm_testPD (hX : X.PD) : (d.test X).Adm x ↔ d.Adm x := by
  refine ⟨fun hx => ?_, fun hx => hx.test _⟩
  obtain ⟨g,hg,ht,hfd⟩ := (h.testPD hX).approx hx
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨r,hr⟩ := exists_lt ((d.test X).fd x)
  refine (h.fd_limit hX (ht.mono_left hu) (r := r) ?_).1
  filter_upwards [(hfd.mono_left hu).eventually (le_mem_nhds hr)] with i hi
  have ha : d.Adm (g i) := h.adm (hg i)
  exact ⟨ha, (ha.fd_test X) ▸ hi⟩

lemma adm_sidePD (f : ι → F L) (ha : a.1.PD) : (d.side f a).Adm x ↔ d.Adm x := by
  rw [adm_side, h.adm_testPD ha]

lemma adm_opt_sidePD (f : ι → F L) (ha : a.1.PD) (ha' : 0 ≤ a.2) :
    d.Adm (d.side f a).opt :=
  (h.adm_sidePD f ha).mp (h.sidePD f ha ha').adm_opt

lemma cadd_bound (hx : d.Adm x) (hy : d.Adm y) :
    d.Adm (cadd x y) ∧ d.fd x + d.fd y ≤ d.fd (cadd x y) := by
  have ha := (h.adm_testPD Form.pd_one).mp
    ((h.testPD Form.pd_one).cadd_bound (hx.test _) (hy.test _)).1
  refine ⟨ha, le_of_pd_tests fun X hX => ?_⟩
  rw [map_add, ← hx.fd_test, ← hy.fd_test, ← ha.fd_test]
  exact ((h.testPD hX).cadd_bound (hx.test _) (hy.test _)).2

lemma chord_bound (hx : d.Adm x) (hy : d.Adm y) (t : I) :
    d.Adm (chord x y t) ∧
    (1 - (t : ℝ)) • d.fd x + (t : ℝ) • d.fd y ≤ d.fd (chord x y t) := by
  rw [chord_eq_cadd, ← h.fd_dil (sub_nonneg.mpr t.2.2), ← h.fd_dil t.2.1]
  exact h.cadd_bound (h.adm_dil hx _) (h.adm_dil hy _)

lemma measurableSet_adm [MeasurableSpace (F L)] [OpensMeasurableSpace (F L)] :
    MeasurableSet {x | d.Adm x} := by
  simp_rw [← h.adm_testPD Form.pd_one]
  exact (h.testPD Form.pd_one).measurableSet_adm

lemma stronglyMeasurable_fd [MeasurableSpace (F L)] [OpensMeasurableSpace (F L)]
    {J : Type*} [MeasurableSpace J] {g : J → F L}
    (hg : Measurable g) (ha : ∀ i, d.Adm (g i)) :
    StronglyMeasurable (fun i => d.fd (g i)) := by
  have hm (X : Form v) (hX : X.PD) : Measurable (fun i => X.dot (d.fd (g i))) := by
    refine measurable_of_Ici fun r => ?_
    convert hg ((h.testPD hX).closed_superlevel r).measurableSet using 1
    ext i
    simp [(ha i).test, (ha i).fd_test]
  have hm' (l : Form v →ₗ[ℝ] ℝ) : Measurable (fun i => l (d.fd (g i))) := by
    obtain ⟨X, rfl⟩ := Form.dot_surjective l
    obtain ⟨Y, Z, hy, hz, rfl⟩ := X.exists_sub_pd
    simpa using! (hm Y hy).sub (hm Z hz)
  let b := Module.finBasis ℝ (Form v)
  have he : (fun i => d.fd (g i)) = ∑ j, (fun i => b.coord j (d.fd (g i)) • b j) := by
    ext1 i; rw [Finset.sum_apply]; exact (b.sum_repr _).symm
  rw [he]
  exact Finset.stronglyMeasurable_sum _ fun j _ =>
    (hm' (b.coord j)).stronglyMeasurable.smul_const _

end ESystem

end OAI.NumberTheory.BSD.RADCOM.Deg
