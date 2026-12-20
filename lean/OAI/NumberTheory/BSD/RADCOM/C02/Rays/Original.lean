module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Composite

/-!
# Finding a sketch of any model lattice
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rays
open Witt Fan Filter Topology MeasureTheory Set Dusk CT

namespace Strip

/-- Negligible strip width in each mesh interval. -/
def step (n : ℕ) : ℝ := ((Tape.n n : ℝ)^2)⁻¹

def rim {p : Nat.Primes} {n : ℕ} (m : Mesh p n) : Set ℝ :=
  Icc m.r (m.r + step n) ∪ Icc (m.nextR - step n) m.nextR

def bad (p : Nat.Primes) (n : ℕ) : Set ℝ :=
  dial p ∩ ⋃ m : Mesh p n, rim m

/-- Error budget. -/
def bill (p : Nat.Primes) (C : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  (bad p n).indicator (fun _ => Tape.n n * C) r

lemma step_pos (n : ℕ) : 0 < step n := inv_pos.mpr (sq_pos_of_pos (Tape.n_pos_real _))

lemma bad_meas (p : Nat.Primes) (n : ℕ) : MeasurableSet (bad p n) :=
  measurableSet_Ico.inter (.iUnion (fun _ => measurableSet_Icc.union measurableSet_Icc))

lemma bad_vol (p : Nat.Primes) (n : ℕ) :
    dR.real (bad p n) ≤ (p.val - 1 : ℝ) * 2 / Tape.n n := by
  have mb := bad_meas p n
  have si : bad p n ⊆ dial p := inter_subset_left
  calc
    _ = ∫ _ in bad p n, (1:ℝ) ∂dR := by simp
    _ ≤ ∫ _ in bad p n, (1:ℝ) := by
      rw [setIntegral_dR _ mb]
      refine setIntegral_mono_on
        ((integrableOn_dR _ mb).mp ((integrableOn_const (dial_finite p).ne).mono_set si))
        ((integrableOn_const (by simp : volume (dial p) ≠ ⊤)).mono_set si) mb
        (fun x hx => div_le_self zero_le_one (one_le_pow₀ (si hx).1))
    _ = volume.real (bad p n) := by simp
    _ ≤ ∑ m : Mesh p n, volume.real (rim m) := by
      rw [bad, inter_iUnion]
      refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun m _ =>
        measureReal_mono inter_subset_right (ne_of_lt ?_))
      unfold rim
      exact (measure_union_le ..).trans_lt (by simp)
    _ ≤ ∑ _ : Mesh p n, (step n + step n) := by
      refine Finset.sum_le_sum (fun m _ => (measureReal_union_le _ _).trans ?_)
      simp [Real.volume_real_Icc, (step_pos n).le]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        Nat.cast_mul, Nat.cast_sub p.property.pos, Nat.cast_one, step]
      field_simp [(Tape.n_pos_real n).ne']
      ring

lemma bill_nn (p : Nat.Primes) {C} (hc : 0 ≤ C) (n r) : 0 ≤ bill p C n r :=
  indicator_nonneg (fun _ _ => mul_nonneg (Tape.n_pos_real _).le hc) _

lemma bill_loss (p : Nat.Primes) {C} (hc : 0 ≤ C) : Loss p (bill p C) where
  ok := .of_forall fun n =>
    ⟨(integrableOn_const (dial_finite p).ne).indicator (bad_meas p n),fun r _ => bill_nn p hc n r⟩
  small := by
    have h : Tendsto (fun n => dR.real (bad p n)) Tape.limFilter (𝓝 0) :=
      squeeze_zero (fun _ => measureReal_nonneg) (bad_vol _) (Tape.tendsto_const_div_n _)
    rw [← zero_mul C]
    refine (h.mul_const C).congr (fun n => ?_)
    unfold bill
    rw [setIntegral_indicator (bad_meas _ _),
      inter_eq_self_of_subset_right (show bad p n ⊆ dial p from inter_subset_left),
      setIntegral_const, smul_eq_mul]
    field_simp [(Tape.n_pos_real n).ne']

lemma total_loss (p : Nat.Primes) {C} (hc : 0 ≤ C) :
    Loss p (fun n r => 1 + bill p C n r) :=
  (Loss.const (fun _ => zero_le_one) (Tape.tendsto_const_div_n _)).add (bill_loss p hc)

end Strip

variable {p : Nat.Primes} {n : ℕ}

open Strip

lemma mesh_cell_piece [RowAPI]
    {G : Type} [AddCommGroup G]
    (m : Mesh p n) (rs : List (Row p G)) {x C : ℝ}
    (hx : 0 ≤ x) (hc : 0 ≤ C) (hw : x ≤ Tape.n n * C)
    (hn : C ≤ Tape.n n) (L : Lat p G) (hk : (Witt.Rows.uniform rs x).ker = L) :
    ∃ l : Piece p G,
      (∀ z ∈ l, Pulse ((Tape.n n : ℝ)^4) z.2) ∧
      Piece.Good (Tape.n n * C) l ∧
      ∀ r ∈ dial p, Trace (l.eval r)
        (if Mesh.snap p n r = m then L else ⊤)
        (1 + bill p C n r) := by
  have hp := Tape.n_pos_real n
  have hs := pow_pos hp 4
  have hd : x ≤ (Tape.n n : ℝ)^4 * step n :=
    hw.trans ((mul_le_mul_of_nonneg_left hn hp.le).trans_eq (by
      unfold step; field_simp))
  obtain ⟨f,pulse,below,core⟩ := pulse_envelope (b:=m.nextR) m.r_pos hs (step_pos n)
    one_pos (continuous_const (y:=x))
    (fun _ _ => hx) (fun _ _ => hd)
    (fun _ _ => by rw [sub_self]; exact mul_nonneg hs.le (abs_nonneg _))
  have nn := pulse.radial.nonneg
  have hi (r) : f r ≤ x := by
    apply (below r).trans
    rw [indicator_apply]; split <;> simp [hx]
  have off (r) (h : r ∉ Ioo m.r m.nextR) : f r = 0 :=
    le_antisymm ((below r).trans_eq (indicator_of_notMem h _)) (nn _)
  refine ⟨Folio.uniform rs f, ?_, .uniform _ ?_, ?_⟩
  · intro _ hz; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz; exact pulse
  · refine ⟨pulse.radial.meas,nn,fun r => (hi _).trans hw, fun r h => off _ (fun g => h ?_)⟩
    exact ⟨m.one_le_r.trans g.1.le,g.2.trans_le m.nextR_le⟩
  · intro r hr
    rw [Folio.eval_uniform]
    split
    next he =>
      refine .uniform ?_ hk
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hi r))]
      obtain ⟨lo,hi'⟩ := (Mesh.snap_eq_iff _ hr).mp he
      by_cases rb : r ∈ bad p n
      · rw [bill, indicator_of_mem rb]; linarith [nn r]
      have hn : r ∉ rim m := fun e => rb ⟨hr,mem_iUnion.mpr ⟨_,e⟩⟩
      refine (core r ⟨?_,?_⟩).trans (le_add_of_nonneg_right (bill_nn p hc n r))
      · exact le_of_not_ge (fun h => hn (.inl ⟨lo,h⟩))
      · exact le_of_not_ge (fun h => hn (.inr ⟨h,hi'.le⟩))
    next he =>
      rw [off r (fun h => he ((m.snap_eq_iff hr).mpr ⟨h.1.le,h.2⟩))]
      refine .uniform (b:=0) ?_ ?_
      · rw [sub_self,abs_zero]
        exact add_nonneg zero_le_one (bill_nn p hc n r)
      apply Witt.Rows.ker_of_nonpos
      intro _ hz; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz; exact le_rfl

lemma sketch_exists [RowAPI] [Witt.DigitAPI] [Dusk.DigitAPI] [Density] [RealizeAPI]
    (D : TPM.Deck E) {M : Tape.WeightPlan} (G : Digit p M) (a : G.Pos) : ∃ x, Sketch D a x := by
  obtain ⟨t,ht,V⟩ := a.valid
  let C := (t+1) * (p.val : ℝ)
  have hc : 0 ≤ C := by unfold C; positivity
  refine (make_sketch D a (fun _ _ => True) hc (total_loss p hc) ?_).imp (fun _ h => h.1)
  filter_upwards [V, (tendsto_nominal p ht).eventually_le_const (lt_add_one t),
    Tape.tendsto_n_real.eventually (eventually_ge_atTop C)] with n v b hn
  have cell (m : Mesh p n) := by
    have hw : m.depth t ≤ Tape.n n * C := by
      dsimp [C]
      rw [Mesh.depth_eq, ← mul_assoc, mul_comm m.r]
      exact mul_le_mul ((div_le_iff₀' (Tape.n_pos_real n)).mp b) m.r_lt.le m.r_pos.le (by positivity)
    have rs := RowAPI.equations (G.primary n) _ (v m).2 (DigitAPI.attain_depth m t) (v m).1
    exact mesh_cell_piece m rs.choose (m.depth_nonneg t) hc hw hn _ rs.choose_spec
  choose l pulse good trace using cell
  refine ⟨Piece.bindAll Finset.univ l, ⟨.bindAll (fun _ _ => good _), ?_⟩, ?_, trivial⟩
  · intro r hr
    simpa [iInf_ite] using Piece.trace_bindAll (s:=Finset.univ) (fun m _ => trace m r hr)
  · refine (Make.ticket (c:= (Tape.n n : ℝ)^4) (by positivity) ?_).mono
      (pow_le_pow_right₀ (by exact_mod_cast Tape.n_pos n) (by decide))
    intro z hz
    obtain ⟨m,_,h⟩ := Piece.mem_bindAll.mp hz
    exact pulse _ _ h

end OAI.NumberTheory.BSD.RADCOM.Rays
