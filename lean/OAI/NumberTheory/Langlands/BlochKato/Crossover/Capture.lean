module

public import OAI.NumberTheory.Langlands.BlochKato.Warp.Weave.Shuttle
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Cornice
import OAI.NumberTheory.Langlands.IndepPair.ScoreTensorMoments
import OAI.NumberTheory.Langlands.Degree.HNMean

/-!
# Capture the entire portrait by varying reading prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Crossover

open Section.Fam Warp

variable {n m p : ℕ} {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

variable {D : Bool → Degree L} {A : FlagChain L n} {B : FlagChain L m}
variable {E : Degree L} {P : IndepPair L L L}

-- Every product step occurs in a price-separated reading.
private lemma lift (w : Weave E P A B)
    (Q : Fin n × Fin m → {a b : L} → (a ≤ b) → Prop)
    (h : ∀ {p} (r : Reading n m p), r.Separated → ∀ k, Q (r.e k) ((r.loom P A B).le k))
    (d x) (step : Ready d x) :
    Q x (window_mono A B (Finset.subset_insert x d)) := by
  obtain ⟨p,r,hr,yes⟩ := step.visit
  have patch i j : P.rect (A.hi i) (B.hi j) = A.hi i ⊓ B.hi j := by
    rw [IndepPair.rect, FlagChain.hi, FlagChain.hi, w.left, w.right]
  have lo : (r.loom P A B).lo (r.e.symm x) = window A B d := by
    apply le_antisymm
    · refine iSup_le fun k => iSup_le fun (q : k < r.e.symm x) => ?_
      rw [Reading.patch, patch]
      exact Finset.le_sup (f := fun y => A.hi y.1 ⊓ B.hi y.2)
        (show r.e k ∈ d from (yes _).mpr (by simpa using q))
    · refine Finset.sup_le fun y hy => ?_
      cases y with
      | mk i j =>
        rw [← patch, ← r.patch_at]
        exact le_iSup₂_of_le _ ((yes _).mp hy) le_rfl
  have hi : (r.loom P A B).hi (r.e.symm x) = window A B (insert x d) := by
    rw [← (r.corner P A B (r.e.symm x)).top, lo, patch]
    simp [Reading.i, Reading.j, window, Finset.sup_insert]
  have t := h r hr (r.e.symm x)
  rw [Equiv.apply_symm_apply] at t
  simpa only [lo, hi] using t

variable [Degree.GridAPI.{0}]

private theorem flake (w : Weave E P A B)
    (r : Reading n m p) (hr : r.Separated) (k) :
    Flake E A B (r.e k) ((r.loom P A B).le k) := by
  obtain ⟨u,mrr⟩ := w.lock hr
  refine ⟨⟨mrr.fin _, mrr.fin _⟩, r.mass P A B k, ?_, fun t => ?_⟩
  · simpa only [slope, Degree.mean_hn, FlagChain.rk_top_cell] using!
      (mrr.cell k).trans ((r.tooth P A B k).mean_tensor (Degree.hn_l1 _) (Degree.hn_l1 _))
  · simpa only [IndepPair.law_tensor] using mrr.call_le k t

theorem crop (w : Weave E P A B) : Cornice E A B := by
  have step := lift w (fun x => Flake E A B x) (flake w)
  let area (x : Fin n × Fin m) := A.mass x.1 * B.mass x.2
  have ar : ∀ d, Down d → rk (window A B d) = d.sum area := by
    apply Down.induction
    · simp [window]
    · intro d x hz ih
      rw [Finset.sum_insert hz.out, ← ih]
      exact sub_eq_iff_eq_add.mp (step d x hz).mass
  refine ⟨?_, ar, ?_, step, window_union A B, ?_, ?_⟩
  · apply Down.induction
    · simp [window]
    · intro d x hz _
      exact (step d x hz).fin.2
  · apply Down.induction
    · simp [window]
    · intro d x hz ih
      have q := step d x hz
      rw [Finset.sum_insert hz.out, ← ih, ← q.total,
        Degree.total_slice' _ _ q.fin.1 q.fin.2, sub_add_cancel]
  · intro d e hd he
    have union : Down (d ∪ e) := by
      intro x y h mem
      exact Finset.mem_union.mpr ((Finset.mem_union.mp mem).imp (hd h) (he h))
    have inter : Down (d ∩ e) := by
      intro x y h mem
      exact Finset.mem_inter.mpr ⟨hd h (Finset.mem_inter.mp mem).1,he h (Finset.mem_inter.mp mem).2⟩
    refine eq_of_le_of_rk_ge (le_inf (window_mono A B Finset.inter_subset_left)
      (window_mono A B Finset.inter_subset_right)) ?_
    have v := rk_sup_add_rk_inf (window A B d) (window A B e)
    rw [← window_union, ar _ union, ar _ hd, ar _ he, ← Finset.sum_union_inter] at v
    rw [ar _ inter]
    exact le_of_eq (add_left_cancel v)
  · refine eq_of_le_of_rk_ge le_top ?_
    rw [ar _ (fun _ _ _ _ => Finset.mem_univ _)]
    simp only [area, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,
      A.sum_mass, B.sum_mass, w.one, one_mul, le_refl]

omit [Degree.GridAPI] in
private lemma mixed
    {L M N : Type}
    [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M]
    [CompleteLattice N] [Ranked N] [CutOK N]
    (P : IndepPair L M N) {F F' : Score L} {G G' : Score M}
    (u : F.L2) (v : G.L2) (u' : F'.L2) (v' : G'.L2) :
    (P.tensor F G).pair (P.tensor F' G') =
      rk (⊤ : M) * F.pair F' + rk (⊤ : L) * G.pair G' +
      F.mean * G'.mean + F'.mean * G.mean := by
  have s : (P.tensor F G).L2 := (u.mapScore _).add (v.mapScore _)
  have t : (P.tensor F' G').L2 := (u'.mapScore _).add (v'.mapScore _)
  have e := Score.add_pair_self s t
  rw [← P.tensor_add, P.pair_tensor_self (u.add u') (v.add v'),
    P.pair_tensor_self u v, P.pair_tensor_self u' v',
    Score.mean_add u.l1 u'.l1, Score.mean_add v.l1 v'.l1,
    Score.add_pair_self u u', Score.add_pair_self v v'] at e
  linarith

variable [Degree.EnergyAPI.{0}]
  (w : ∀ i, Weave (D i) P A B)
  (a : ∀ i, Cash (D i) A) (b : ∀ i, Cash (D i) B)
include w a b

private lemma pixel (r : Reading n m p) (hr : r.Separated) (k) :
    Pixel D A B (r.e k) ((r.loom P A B).le k) := by
  have id i := (w i).identify (a i) (b i) hr
  have c i := (id i).1
  have eqn i := (id i).2 k
  refine ⟨fun i => ⟨(c i).2 _, (c i).2 _⟩, r.mass P A B k,
    fun i => (flake (w i) r hr k).total, ?_, ?_, ?_⟩
  · exact fun i => (congrArg Score.law (eqn i)).trans ((r.tooth P A B k).law_tensor ..)
  · exact fun i j => (congrArg₂ Score.pairLaw (eqn i) (eqn j)).trans
      ((r.tooth P A B k).pairLaw_tensor ..)
  · intro i j
    simpa only [slope, Degree.mean_hn, FlagChain.rk_top_cell] using!
      (congrArg₂ Score.pair (eqn i) (eqn j)).trans
        (mixed (r.tooth P A B k)
          (slope_l2 (a i) _) (slope_l2 (b i) _) (slope_l2 (a j) _) (slope_l2 (b j) _))

/-- The full portrait for regular grids, including exact
joint slope laws. See sw-variance L9–126. -/
theorem capture : Portrait D A B := by
  have step := lift (w false) (fun x => Pixel D A B x) (pixel w a b)
  have h := crop (w false)
  refine ⟨?_, h.area, (fun d hd i => (crop (w i)).cost d hd),
    step, ?_, h.sup_win, h.inf_win, h.full⟩
  · apply Down.induction
    · intro i
      simpa [window] using (a i).2 0
    · intro d x hz _ i
      exact ((step d x hz).regular i).2
  · intro i
    have m : ∑ j, ((D i).slice' (B.le j)).total = 0 := by
      simpa only [slope, Degree.mean_hn] using mean_sum (b i)
    rw [Fintype.sum_prod_type]
    change ∑ x, ∑ y,
      (B.mass y * (slope (D i) A x).pair (slope (D i) A x) +
      A.mass x * (slope (D i) B y).pair (slope (D i) B y) +
      ((D i).slice' (A.le x)).total * ((D i).slice' (B.le y)).total +
      ((D i).slice' (A.le x)).total * ((D i).slice' (B.le y)).total) = _
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, A.sum_mass, B.sum_mass, (w i).one, m, mul_zero, add_zero, one_mul]
    rfl

end OAI.NumberTheory.Langlands.BlochKato.Crossover
