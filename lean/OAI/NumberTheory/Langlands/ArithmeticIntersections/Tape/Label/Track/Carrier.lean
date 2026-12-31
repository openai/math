module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Short
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track.Project

/-! Carrier at the root; gluing correct prices. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track

open RowGeometry
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G} {e : P.Eval p}
variable [LengthComplete R.G] [EvalRank] (r : Track l h e)
variable {U V W : Cell G} {N : ℕ} {f g : Profile G} {x C d : ℝ}

/-- Taller carrier. Independent of maximum year. -/
noncomputable def mast (p : Nat.Primes) (x C D : ℝ) :=
  C + D / (logPrime p * Real.exp x)

omit [EvalRank] in
lemma mast_ge {D} (pos : 0 ≤ D) : C ≤ mast p x C D :=
  le_add_of_nonneg_right
    (div_nonneg pos (mul_pos (logPrime_pos p) (Real.exp_pos x)).le)

lemma carrier (low : ∀ z ∈ U, x ≤ z.1.toAdd) (hf : Based p (h e) U N f)
    (bd : ∀ z, f z ≤ C) {D} (pos : 0 ≤ D) (le : d ≤ D) :
    r.panel d f ≤ r.panel d (U.layer (mast p x C D)) := by
  let X := r.panel d (U.layer (mast p x C D))
  let boxes := fun i : ℕ => (U.right (annual p (h e) ^ i)).layer C
  have each (i : ℕ) : r.panel d (boxes i) ≤ X := by
    have pow : hop p (h e) i = annual p (h e) ^ i := zpow_natCast ..
    unfold boxes
    rw [← pow]
    refine r.shift_le _ ((f.nonneg_apply 1).trans (bd _)) (mast_ge pos) fun z hz => ?_
    have h0 := mul_pos (logPrime_pos p) (Real.exp_pos x)
    refine le.trans ?_
    rw [pow,mast,add_sub_cancel_left]
    refine (div_mul_cancel₀ D h0.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left ?_ (div_nonneg pos h0.le))
    refine mul_le_mul_of_nonneg_left (le_min (Real.exp_le_exp.mpr (low z hz))
      (Real.exp_le_exp.mpr ?_)) (logPrime_pos p).le
    rw [annual_time]
    exact (low z hz).trans (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg i) (logPrime_pos p).le))
  have finite (M : ℕ) : ∃ g, r.panel d g ≤ X ∧ ∀ i ≤ M, boxes i ≤ g := by
    induction M with
    | zero =>
      exact ⟨_,each 0,by rintro i hi; interval_cases i; exact le_rfl⟩
    | succ M ih =>
      obtain ⟨g,hg,cover⟩ := ih
      refine ⟨g ⊔ boxes (M+1),?_,?_⟩
      · rw [panel_sup]
        exact sup_le hg (each _)
      · intro i hi
        rcases hi.eq_or_lt with eq|lt
        · subst i; exact le_sup_right
        · exact (cover _ (Nat.le_of_lt_succ lt)).trans le_sup_left
  obtain ⟨g,hg,cover⟩ := finite N
  refine le_trans (r.panel_mono d (hf.le ?_)) hg
  intro z hz i hi
  refine (bd _).trans (le_trans ?_ (cover i hi _))
  unfold boxes
  rw [Cell.layer_mem (by simpa [Cell.mem_right] using hz)]
  exact le_max_left ..

lemma based_home (pit : Pitched p U) (hf : Based p (h e) U N f) (d0 : 0 ≤ d) :
    (r.sheet pit).Home (r.panel d f) := by
  obtain ⟨x,hx⟩ := pit
  obtain ⟨C,hC⟩ := f.bdd
  simp only [norm_apply] at hC
  have bound : 0 ≤ mast p x C d := (f.nonneg_apply 1).trans ((hC _).trans (mast_ge d0))
  exact ((r.sheet ⟨x,hx⟩).home_rect bound d0).of_le
    (r.carrier (fun z hz => (hx hz).1.le) hf hC d0 le_rfl)

lemma glue_correct (pit : Pitched p U) (j : Halves U V W)
    (hf : Based p (h e) V N f) (hg : Based p (h e) W N g) (d0 : 0 ≤ d)
    (cf : r.Correct d f) (cg : r.Correct d g) :
    r.Correct d (f ⊔ g) := by
  obtain ⟨mass,cost⟩ := j.cost pit hf hg
  rw [Correct,mass,cost,panel_sup,(r.sheet_split pit j).rank
    (r.based_home _ hf d0) (r.based_home _ hg d0),cf,cg]
  ring

open Filter Topology

lemma limit_correct (pit : Pitched p U) (hf : Based p (h e) U N f) (d0 : 0 ≤ d)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ g, r.Correct d g ∧ g ≤ f ∧
      ∀ z, f z ≤ g z + 2*ε) :
    r.Correct d f := by
  obtain ⟨u, _, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose g ok le lo using fun n => approx _ (pos n)
  have pt (z) : Tendsto (fun i => g i z) atTop (𝓝 (f z)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (lim.const_mul 2).const_sub (f z))
      tendsto_const_nhds (fun n => sub_le_iff_le_add.mpr (lo n z)) (fun n => le n z)
  have cv : Tendsto g atTop (𝓝 f) := tendsto_of_dominated f (.of_forall pt) (.of_forall le)
  have m := (continuous_mass.tendsto f).comp cv
  have c := Based.contact_limit pit hf le pt
  have rk' := ((r.continuous_gap_panel d0 ⊥).tendsto f).comp cv
  simp only [Function.comp_def, gap_eq, sup_bot_eq, RowGeometry.Flow.rk_bot, sub_zero] at rk'
  exact tendsto_nhds_unique (rk'.congr (fun n => show _ = _ from ok n))
    (((m.const_mul d).sub c).const_mul _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track
