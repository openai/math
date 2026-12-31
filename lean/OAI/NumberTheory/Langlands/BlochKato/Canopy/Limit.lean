module

public import OAI.NumberTheory.Langlands.BlochKato.Canopy.Global
import OAI.NumberTheory.Langlands.BlochKato.Canopy.Slot
import OAI.NumberTheory.Langlands.BlochKato.Canopy.Orthogonal

/-!
# Proof of the half-line energy and majorant estimate

Assembly for SW:B:global.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Canopy
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

variable {P I : Type*} {Ω : P → Type*} [∀ p, MeasurableSpace (Ω p)]
  {μ : ∀ p, Measure (Ω p)} {e : ∀ p, I → ℝ → Ω p → ℝ}
  {h : ∀ p, ℝ → Ω p → ℝ} {B : ℝ} {D : ∀ p, Ω p → ℝ}

/-! ## The obstacle solution -/

variable {y : ∀ p, Velocity (Slot (μ p))} {c : Velocity (K μ)}

-- Height field representation.
private theorem heights (hy : ∀ p, Tracks (capPoly (h p)) (y p))
    (hm : ∀ p s, 0 < s → AEMeasurable (h p s) (μ p))
    (hn : ∀ p s, 0 < s → 0 ≤ᵐ[μ p] h p s)
    (hc : Assembly y c) :
    ∃ v : ℝ → K μ, v 0 = 0 ∧
      ∀ s, 0 < s → ∀ p, v s p =ᵐ[μ p] h p s ∧ ‖v s p‖ ≤ ‖path c s p‖ ∧ v s p ≤ path c s p := by
  have hh (s : ℝ) (hs : 0 < s) :
      ∃ v : K μ, ∀ p, v p =ᵐ[μ p] h p s ∧ ‖v p‖ ≤ ‖path c s p‖ ∧ v p ≤ path c s p := by
    choose x hx using (fun p => (hy p).height hs (hm p s hs) (hn p s hs))
    have hle p : x p ≤ path c s p := (hx p).2.2.trans (hc.eval s p).ge
    have hnorm p : ‖x p‖ ≤ ‖path c s p‖ := norm_le_norm_of_abs_le_abs (by
      rw [abs_of_nonneg (hx p).2.1]; exact (hle p).trans (le_abs_self _))
    refine ⟨⟨x, ?_⟩, fun p => ⟨(hx p).1, hnorm p, hle p⟩⟩
    exact Memℓp.mono' (g := fun p => path c s p) (path c s).property hnorm
  refine ⟨fun s => if hs : 0 < s then (hh s hs).choose else 0, by simp, ?_⟩
  intro s hs
  simp only [dite_eq_left hs]
  exact (hh s hs).choose_spec

private theorem peaks_aux {f : P → ℝ → ℝ} {d : P → ℝ}
    (hn : ∀ p, 0 ≤ f p 1) (hb : ∀ p s, 0 < s → f p s ≤ d p)
    {E : ℝ} (hs : HasSum d E) :
    ∃ u : P → ℝ, (∀ p, IsLUB (f p '' Ioi 0) (u p)) ∧ Summable u ∧ ∑' p, u p ≤ E := by
  let u p := sSup (f p '' Ioi 0)
  have ub p : d p ∈ upperBounds (f p '' Ioi 0) := by
    rintro _ ⟨s, h, rfl⟩
    exact hb p s h
  have lub p : IsLUB (f p '' Ioi 0) (u p) :=
    isLUB_csSup (nonempty_Ioi.image _) ⟨_, ub p⟩
  have lower p : 0 ≤ u p := (hn p).trans ((lub p).1 (mem_image_of_mem _ (mem_Ioi.2 zero_lt_one)))
  have upper p : u p ≤ d p := (lub p).2 (ub p)
  have su : Summable u := .of_nonneg_of_le lower upper hs.summable
  exact ⟨u, lub, su, hasSum_le upper su.hasSum hs⟩

private theorem solve (hy : ∀ p, Tracks (capPoly (h p)) (y p))
    (hm : ∀ p s, 0 < s → AEMeasurable (h p s) (μ p))
    (hn : ∀ p s, 0 < s → 0 ≤ᵐ[μ p] h p s)
    (hc : Assembly y c) :
    ∃ v : ℝ → K μ, v 0 = 0 ∧
      (∀ s, 0 < s → ∀ p, v s p =ᵐ[μ p] h p s) ∧ Solves μ v (path c) := by
  obtain ⟨v, hv0, hv⟩ := heights hy hm hn hc
  have pass {w : ℝ → K μ} (hw : Feasible μ v w) (p) (s) (hs : 0 < s) :
      h p s ≤ᵐ[μ p] w s p :=
    (hv s hs p).1.symm.le.trans ((Lp.coeFn_le ..).mpr (hw.2 s hs p))
  refine ⟨v, hv0, fun s hs p => (hv s hs p).1,
    ⟨⟨path_zero c, fun s hs p => (hv s hs p).2.2⟩,
    (energy_path c).1, path_soft c, ?_, ?_, ?_, ?_⟩⟩
  · intro p
    rw [show (fun s => path c s p) = path (y p) from funext (fun s => hc.eval s p)]
    exact (hy p).profile
  · intro w hw hw' s hs p
    rw [hc.eval]
    have hzero : w 0 p = 0 := by rw [hw.1]; rfl
    exact (hy p).least (hw' p) hzero (pass hw p) hs
  · intro w hw fw
    obtain ⟨z, hpath, hz⟩ := fw.velocity hw.1
    have slot p : ‖y p‖ ^ 2 ≤ ⟪y p, extract p z⟫ := by
      apply (hy p).variational
      intro s hs
      rw [path_extract, ← hpath (mem_Ici.mpr hs.le)]
      exact pass hw p s hs
    rw [(energy_path c).2, hz]
    obtain ⟨hle, heq⟩ := hc.optimal z slot
    exact ⟨hle, fun he => by rw [heq he]; exact hpath.symm⟩
  · rw [(energy_path c).2]
    refine peaks_aux (fun _ => by positivity) ?_ hc.hasSum
    intro p s hs
    rw [div_le_iff₀' hs]
    have hbound : ‖v s p‖ ≤ √s * ‖y p‖ := calc
      _ ≤ ‖path c s p‖ := (hv s hs p).2.1
      _ = ‖path (y p) s‖ := congrArg norm (hc.eval s p)
      _ ≤ _ := path_norm_le _ hs.le
    simpa only [mul_pow, Real.sq_sqrt hs.le] using pow_le_pow_left₀ (norm_nonneg _) hbound 2

/-! ## Velocity budgets -/

variable [Fintype I]

private lemma sum_cost {a : P × I → ℝ} {b : P → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {d : P → ℝ}
    (hd : ∀ S : Finset P, ∑ p ∈ S, d p ≤ B)
    (hp : ∀ p, (∑ i, a (p,i)) + b p ≤ d p) :
    Summable a ∧ Summable b ∧ (∑' k, a k) + ∑' p, b p ≤ B := by
  let A p := ∑ i, a (p,i)
  have hA : 0 ≤ A := fun _ => Finset.sum_nonneg fun _ _ => ha _
  have sA : Summable A := summable_of_sum_le hA fun S =>
    le_trans (Finset.sum_le_sum fun p _ => le_trans (le_add_of_nonneg_right (hb p)) (hp p)) (hd S)
  have sb : Summable b := summable_of_sum_le hb fun S =>
    le_trans (Finset.sum_le_sum fun p _ => le_trans (le_add_of_nonneg_left (hA p)) (hp p)) (hd S)
  have sa : Summable a := (summable_prod_of_nonneg ha).2
    ⟨fun _ => (hasSum_fintype _).summable, by simpa only [tsum_fintype] using sA⟩
  refine ⟨sa, sb, ?_⟩
  have eq : (∑' k, a k) = ∑' p, A p := by rw [sa.tsum_prod]; simp only [tsum_fintype, A]
  rw [eq]
  exact le_of_tendsto' (sA.hasSum.add sb.hasSum)
    (fun S => (Finset.sum_le_sum (fun p _ => hp p)).trans (hd S))

private lemma slot_cost (hB : Budget μ e h B D) (p)
    (x : I → Velocity (Slot (μ p))) (z : Velocity (Slot (μ p)))
    (hx : ∀ i, Tracks (meanPoly (e p i)) (x i)) (hz : Tracks (capPoly (h p)) z) :
    (∑ i, ‖x i‖ ^ 2) + ‖z‖ ^ 2 ≤ ∫ w, D p w ∂μ p := by
  apply le_of_tendsto' ((tendsto_finsetSum _ fun i _ => (hx i).cost.2).add hz.cost.2)
  intro b
  have hi i := (hx i).cost.1 b
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  have hj := integrable_finsetSum Finset.univ (fun i _ => hi i)
  have hk := hz.cost.1 b
  rw [← integral_add hj hk]
  exact integral_mono_ae (hj.add hk) (hB.integrable p) (hB.mesh _ p)

private theorem global_aux (hB : Budget μ e h B D) : Global μ e h B := by
  -- Limits per slot
  have hx (k : P × I) :
      ∃ g : Velocity (Slot (μ k.1)), Tracks (meanPoly (e k.1 k.2)) g := by
    apply tracks_mean (hB.integrable k.1) (hB.meas_e _ _)
    intro M
    filter_upwards [hB.mesh M k.1] with w hw
    refine le_trans ?_ ((le_add_of_nonneg_right (sq_nonneg _)).trans hw)
    exact Finset.single_le_sum (f := fun i => ‖meanPoly (e k.1 i) M w‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have hy p : ∃ g : Velocity (Slot (μ p)), Tracks (capPoly (h p)) g := by
    apply tracks_cap (hB.integrable p) (hB.meas_h _)
    intro M
    filter_upwards [hB.mesh M p] with w hw
    exact le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hw
  choose x hx using hx
  choose y hy using hy
  -- Budget gives summability for assembly
  obtain ⟨sx, sy, hsum⟩ :=
    sum_cost (a := fun k => ‖x k‖ ^ 2) (b := fun p => ‖y p‖ ^ 2)
      (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) hB.total
      (fun p => slot_cost hB p _ _ (fun i => hx (p,i)) (hy p))
  obtain ⟨X, hX⟩ := assemble x sx
  obtain ⟨Y, hY⟩ := assemble y sy
  obtain ⟨v, hv, hv', hs⟩ := solve hy hB.meas_h hB.nonneg hY
  refine ⟨path X, v, path Y, path_zero _, hv, ?_, hv', (energy_path X).1, path_soft X, hs, ?_⟩
  · intro s hs p i
    rw [hX.eval]
    exact (hx (p,i)).mean s hs
  · rw [(energy_path X).2, (energy_path Y).2, ← hX.hasSum.tsum_eq, ← hY.hasSum.tsum_eq]
    exact hsum

public theorem result : Result := by
  intro _ _ _ _ _ _ _ _ _ _ hB
  exact global_aux hB

end OAI.NumberTheory.Langlands.BlochKato.Canopy
