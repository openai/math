module

public import OAI.NumberTheory.BSD.C10.Scan.Mold
public import OAI.NumberTheory.BSD.C10.Scan.Pick
public import OAI.NumberTheory.BSD.Cat.Ultra.Limit

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C10

variable {G : PhaseGroup} {D : Deck G} {ι : Type}
  {X : ι → D.A.N.Obj} {S : Stage} {U : Transport (fun _ : ι => D.A.N) S} [U.Exact]
  {x : S.Obj}

/-- Comparison with clear representatives. -/
structure MoldLift (u : Ultrafilter ι) (l : U.Link X x)
    (M : ∀ i, ℕ → Mold D (X i)) (f : Facet)
    (a : x.Cut) (d : ℝ) where
  clear (i : ι) : (X i).Cut
  rel : l.relCut clear a
  cut (i : ι) (j : ℕ) : (D.A.nG.obj (X i)).Cut
  code (i j) : D.Code (D.A.nb (X i)) (cut i j)
  le (i j) : cut i j ≤ (M i j).cut
  ver : f = .ver → ∀ i j, cut i j = cut i 0
  hor : f = .hor → ∀ i, Tendsto (cut i) free (𝓝 (D.A.nG.cut (clear i)))
  close : Tendsto (fun p : (_ : ι) × ℕ => dist (cut p.1 p.2) (D.A.nG.cut (clear p.1))) (plusJ u) (𝓝 0)
  lower (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in (plusJ u).toFilter, d - ε ≤ (M p.1 p.2).d (cut p.1 p.2)

/-- Liftable from raw code at degree ≥ d (in lower limit). -/
def Liftable (u : Ultrafilter ι) (l : U.Link X x)
    (M : ∀ i, ℕ → Mold D (X i)) (f : Facet)
    (a : x.Cut) (d : ℝ) : Prop :=
  Nonempty (MoldLift u l M f a d)

variable {u : Ultrafilter ι} {l : U.Link X x} {M : ∀ i, ℕ → Mold D (X i)} {f : Facet}

theorem Liftable.mono {a d d'} (h : Liftable u l M f a d) (hd : d' ≤ d) :
    Liftable u l M f a d' := by
  obtain ⟨L⟩ := h
  exact ⟨{ L with lower := fun ε hε => (L.lower ε hε).mono fun _ h => (sub_le_sub hd le_rfl).trans h }⟩

section Limit
variable [S.Full] [UFree u]

theorem Liftable.limit (hu : U.Ultra u) {a : ℕ → x.Cut} {d : ℕ → ℝ} {a₀ d₀}
    (h : ∀ n, Liftable u l M f (a n) (d n))
    (ha : Tendsto a atTop (𝓝 a₀)) (hd : Tendsto d atTop (𝓝 d₀)) :
    Liftable u l M f a₀ d₀ := by
  let L (n) := Classical.choice (h n)
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let P (k n : ℕ) (i : ι) := ∀ᶠ j in free.toFilter,
    dist ((L n).cut i j) (D.A.nG.cut ((L n).clear i)) < ε k ∧
      d₀ - ε k ≤ (M i j).d ((L n).cut i j)
  have hp (k) : ∀ᶠ n in atTop, ∀ᶠ i in u.toFilter, P k n i := by
    have he : 0 < ε k := by unfold ε; positivity
    filter_upwards [hd.eventually (lt_mem_nhds (show d₀ - ε k / 2 < d₀ by linarith))] with n hn
    have h' := ((L n).close.eventually (gt_mem_nhds he)).and ((L n).lower _ (half_pos he))
    refine (eventually_plusJ.mp h').mono fun i hi => hi.mono fun j hj =>
      ⟨hj.1, le_trans ?_ hj.2⟩
    change d₀ - ε k / 2 < d n at hn
    linarith only [hn]
  have ht : Tendsto (fun n => (l.rLim hu).lim (L n).clear) atTop (𝓝 a₀) :=
    ha.congr (fun n => Eq.symm (L n).rel)
  obtain ⟨m, -, hm, hm'⟩ := (l.rLim hu).diag _ ht hp
  refine ⟨{
    clear i := (L (m i)).clear i
    rel := hm
    cut i := (L (m i)).cut i
    code i := (L (m i)).code i
    le i := (L (m i)).le i
    ver hf i := (L (m i)).ver hf i
    hor hf i := (L (m i)).hor hf i
    close := ?_
    lower := ?_
  }⟩
  · refine tendsto_order.2 ⟨fun b hb => .of_forall fun _ => hb.trans_le dist_nonneg, ?_⟩
    intro b hb
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hb
    refine eventually_plusJ.mpr ((hm' k).mono fun i hi => ?_)
    exact hi.mono fun j hj => hj.1.trans hk
  · intro b hb
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hb
    refine eventually_plusJ.mpr ((hm' k).mono fun i hi => ?_)
    exact hi.mono fun j hj => (sub_le_sub le_rfl hk.le).trans hj.2

theorem isClosed_liftable (hu : U.Ultra u) (l : U.Link X x) (M) (f) :
    IsClosed {p : x.Cut × ℝ | Liftable u l M f p.1 p.2} :=
  isSeqClosed_iff_isClosed.mp fun _ _ h ht =>
    Liftable.limit hu h (continuous_fst.continuousAt.tendsto.comp ht) (continuous_snd.continuousAt.tendsto.comp ht)

end Limit

namespace MoldLift

variable {a : x.Cut} {d : ℝ} (L : MoldLift u l M f a d)

theorem tr_le (h : ∀ i j, (M i j).Good) (i j) (z : Z G) :
    D.tr (D.A.nb (X i)) (L.cut i j) z ≤ ((M i j).tr z).cut :=
  (D.tr_le_tr (L.code i j) (h i j).code z).mpr (L.le i j)

theorem tr_dist (i j) (z : Z G) :
    dist (D.tr (D.A.nb (X i)) (L.cut i j) z) (D.A.nG.cut (L.clear i)) =
      dist (L.cut i j) (D.A.nG.cut (L.clear i)) := by
  have hc := D.A.clear_nG_cut (L.clear i)
  simpa only [D.tr_clear hc] using D.dist_tr (L.code i j) (D.code_clear hc) z

theorem tr_lower (z : ZSeq ι G) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : Σ _ : ι, ℕ in (plusJ u).toFilter, (z.lim u).freq * d - ε ≤
      ((M p.1 p.2).tr (z p.1)).d (D.tr (D.A.nb (X p.1)) (L.cut p.1 p.2) (z p.1)) := by
  have ht : Tendsto (fun p => Z.freq (z p.1)) (plusJ u).toFilter (𝓝 (z.lim u).freq) :=
    tendsto_plusJ_of_selections fun _ =>
      Z.continuous_freq.continuousAt.tendsto.comp (z.tendsto_lim u)
  have lt : (z.lim u).freq * d - ε < (z.lim u).freq * d := sub_lt_self _ hε
  obtain ⟨b, hb, hb'⟩ := exists_between lt
  have hp := (z.lim u).freq_pos
  filter_upwards [L.lower _ (sub_pos.mpr ((div_lt_iff₀' hp).mpr hb')),
    (ht.mul_const (b / (z.lim u).freq)).eventually (lt_mem_nhds (by
      rw [mul_div_cancel₀ _ hp.ne']; exact hb))] with p h1 h2
  rw [(M ..).d_tr (L.code ..)]
  rw [sub_sub_cancel] at h1
  exact (le_of_lt h2).trans (mul_le_mul_of_nonneg_left h1 (Z.freq_pos _).le)

/-- Translate a lift, preserving its clear representatives. -/
def tr (h : ∀ i j, (M i j).Good) (z : ZSeq ι G) :
    MoldLift u l (fun i j => (M i j).tr (z i)) f a ((z.lim u).freq * d) where
  clear := L.clear
  rel := L.rel
  cut i j := D.tr (D.A.nb (X i)) (L.cut i j) (z i)
  code i j := (L.code i j).tr _
  le i j := L.tr_le h i j _
  ver hf i j := by rw [L.ver hf i j]
  hor hf i := tendsto_iff_dist_tendsto_zero.mpr
    ((tendsto_iff_dist_tendsto_zero.mp (L.hor hf i)).congr fun j => (L.tr_dist i j _).symm)
  close := L.close.congr fun p => (L.tr_dist p.1 p.2 _).symm
  lower := L.tr_lower z

end MoldLift
end OAI.NumberTheory.BSD.C10
