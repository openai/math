module

public import OAI.Analysis.Langlands.Age.Low
import OAI.Analysis.Langlands.Age.Recovery
import OAI.NumberTheory.Langlands.LieInstance

/-!
# One-sided distant estimate forces affinity

A profile with finitely many surviving frequencies becomes, modulo lower
complexity, the negative of a positive distant translate. Periodicity under
such profiles is thus proved inductively for functions sequentially
continuous and invariant under nulls, with a distant lower bound.
-/

public section
noncomputable section

open MeasureTheory Filter Multiplicative Set
open scoped Topology

namespace OAI.Analysis.Langlands.Age

open NumberTheory.Langlands
open TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

private theorem fades_left (f : Age G) (R : ℝ) {x : ℕ → ℝ} (tx : Tendsto x atTop atTop) :
    Fades (fun n => (f.slide (x n)).cut (Iic R)) := by
  obtain ⟨C,nc,b⟩ := f.regular.bound
  let w n := C * Real.exp (2*|R| - x n)
  have nw (n) : 0 ≤ w n := by unfold w; positivity
  have tw : Tendsto w atTop (𝓝 0) := by
    have t : Tendsto (fun n => 2*|R| - x n) atTop atBot := by
      refine tendsto_atBot.2 fun b => ?_
      filter_upwards [tx.eventually (eventually_ge_atTop (2*|R| - b))] with n hn
      linarith
    simpa using (Real.tendsto_exp_atBot.comp t).const_mul C
  have bd n : |(f.slide (x n)).cut (Iic R)| ≤ w n • barrier G := by
    refine abs_le_barrier_iff.mpr fun z => ?_
    rw [sig_cut _ ordConnected_Iic]

    split
    · next hz =>
        rw [slide,sig_left]
        apply (b _).trans
        unfold w tailwt
        rw [sig_barrier,mul_assoc,← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ nc
        rw [Real.exp_le_exp]
        change -|-x n + z.1.toAdd| ≤ _
        change z.1.toAdd ≤ R at hz
        grind
    · rw [abs_zero]; exact mul_nonneg (nw n) (tail_pos z).le
  obtain ⟨D,hD⟩ := tw.bddAbove_range
  refine ⟨⟨⟨_,fun n => (bd n).trans (smul_le_smul_of_nonneg_right
    (hD (mem_range_self n)) barrier_nonneg)⟩,fun P => ?_⟩,ae_of_all _ fun z => ?_⟩
  · obtain ⟨B,-,m⟩ := f.regular.modulus P
    obtain ⟨L,-,pk⟩ := f.regular.bounded
    refine ⟨B + L * _, fun n => modulus_cut _ _ ?_ (fun z => ?_)⟩
    · rw [slide, funext (sig_left _ _)]
      exact m.left f.regular.integrable _
    · rw [slide,sig_left]; exact pk _
  · exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => bd n z) (by simpa using! tw.mul_const (barrier G z)))

private def SeqCont (D : Age G → ℝ) :=
  ∀ (u : ℕ → Age G) f, Fades (fun n => u n - f) → Tendsto (fun n => D (u n)) atTop (𝓝 (D f))

private theorem SeqCont.post {D : Age G → ℝ} (d : SeqCont D) (g) :
    SeqCont (fun f => D (f + g)) :=
  fun u f h => d _ _ (by simpa)


private theorem extend_right {D : Age G → ℝ} (d : SeqCont D) {δ : ℝ} (dp : 0 < δ)
    {R C : ℝ} (h : ∀ b, R ≤ b → ∀ g : Age G, 0 ≤ g → g.InPitch (Ioc b (b+δ)) →
      ∀ q, D q - C * H g ≤ D (q+g)) :
    ∀ g : Age G, 0 ≤ g → g.InPitch (Ioi R) → ∀ q, D q - C * H g ≤ D (q+g) := by
  let P g := ∀ q, D q - C * H g ≤ D (q+g)
  have add g f (hg : P g) (hf : P f) : P (g+f) := by
    intro q
    rw [← add_assoc,map_add]
    linarith [hg q,hf (q+g)]
  have comp g (gc : g.Compact) (hg : 0 ≤ g) (s : g.InPitch (Ioi R)) : P g := by
    obtain ⟨n,e⟩ := gc.pieces_from s dp
    rw [e]
    exact Finset.sum_induction _ _ add (by simp [P])
      (fun k _ => h _ (le_add_of_nonneg_right (by positivity)) _
        (cut_nonneg _ hg) (cut_inPitch _ _))
  intro g hg s q
  have t : Tendsto (fun n : ℕ => H (g.trunc n)) atTop (𝓝 (H g)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => ?_) (fades_trunc g).tendsto_H)
    rw [Real.norm_eq_abs,← map_sub]; exact abs_H_le _
  rw [add_comm q]
  refine le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub (t.const_mul C))
    (d.post q _ _ (fades_trunc g)) (fun n => ?_)
  dsimp only
  rw [add_comm _ q]
  exact comp _ (compact_trunc ..) (cut_nonneg _ hg) (s.of_abs_le (abs_cut_le _ _)) q


variable {M : Score G} {Z : UDual G → Measure ℝ}

private theorem rigid (a : M.Atoms Z) (sp : Sparse Z)
    {D : Age G → ℝ} (d : SeqCont D)
    (hn : ∀ g, M.Null g → ∀ q, D (q+g) = D q)
    {R C : ℝ}
    (h : ∀ g : Age G, 0 ≤ g → g.InPitch (Ioi R) →
      ∀ q, D q - C * H g ≤ D (q+g)) :
    ∀ f q, D (q + f) = D q := by
  refine sp.low_induction ?_ ?_
  · intro f s low
    induction s using Finset.induction generalizing f with
    | empty => exact hn _ (low.null a)
    | @insert t s _ ih =>
      suffices le : ∀ f : Age G, Low Z (insert t s) f → ∀ q, D (q+f) ≤ D q by
        exact fun q => le_antisymm (le _ low q) (by simpa using le _ low.neg (q+f))
      intro u hu q
      obtain ⟨g,hg,-,x,tx,k⟩ := hu.erase a sp
      let l n := (g.slide (x n)).cut (Iic R)
      let r n := (g.slide (x n)).cut (Ioi R)
      have e n : l n + r n = g.slide (x n) := by
        ext z
        simp [l,r,cut_apply _ ordConnected_Iic,cut_apply _ ordConnected_Ioi]
        grind
      have td : Tendsto (fun n => D (q+u+l n)) atTop (𝓝 (D (q+u))) :=
        d _ _ (by simpa using fades_left g R tx)
      have nr n : 0 ≤ r n := cut_nonneg _ (slide_nonneg hg _)
      have th : Tendsto (fun n => H (r n)) atTop (𝓝 0) :=
        squeeze_zero (fun n => H_nonneg (nr n)) (fun n => H_mono (cut_le _ (slide_nonneg hg _)))
          ((tendsto_H_slide g).comp tx)
      suffices D (q+u) - C * 0 ≤ D q by simpa
      refine le_of_tendsto' (td.sub (th.const_mul C)) (fun n => ?_)
      calc
        _ ≤ D (q+u+l n+r n) := h _ (nr n) (cut_inPitch _ _) _
        _ = D q := by rw [add_assoc,e,add_assoc]; exact ih _ (k n) q
  · intro u p f l q
    refine tendsto_nhds_unique (d (fun n => q + u n) (q+f) (by simpa)) ?_
    exact (tendsto_const_nhds (x := D q)).congr fun n => (p n q).symm


theorem Score.Atoms.affine (a : M.Atoms Z) (sp : Sparse Z)
    (lim : ∀ u g, Fades (fun n => (u : ℕ → Age G) n - g) → M.Converges u g) : M.AffineLaw := by
  intro R n l δ dp h
  have d : SeqCont R := fun _ _ ht => l _ _ (lim _ _ ht)
  have add g : ∀ q, R (q+g) = R q + R g - R 0 := by
    let P f := ∀ q, R (q+f) = R q + R f - R 0
    have compact f (fc : f.Compact) : P f := by
      refine fc.short_induction dp ?_ ?_ ?_
      · intro b f hf s
        obtain ⟨C,hC⟩ := h b f hf s
        let D q := R (q+f) - R q
        have dc : SeqCont D :=
          fun _ _ ht => (d.post f _ _ ht).sub (d _ _ ht)
        have eq : ∀ u q, D (q+u) = D q := by
          refine rigid a sp dc ?_ (extend_right dc dp (R := b+δ+2) (C := C)
            (fun x hx => hC x (by linarith)))
          intro u hu q
          unfold D
          rw [add_right_comm,n _ u hu,n _ u hu]
        intro q
        have k := eq q 0
        simp only [D,zero_add] at k
        linarith
      · intro f g pf pg q
        rw [← add_assoc,pg,pf,pg]; ring
      · intro f pf q
        have p := pf (q + -f)
        have p' := pf (-f)
        simp at p p'; linarith
    intro q
    have t := fades_trunc g
    rw [add_comm q g]
    refine tendsto_nhds_unique (d.post q _ _ t)
      ((((d _ _ t).const_add (R q)).sub_const (R 0)).congr ?_)
    intro i
    dsimp only
    rw [add_comm _ q]
    exact (compact _ (compact_trunc _ _) q).symm
  let r : Age G →+ ℝ :=
    { toFun := fun f => R f - R 0
      map_zero' := sub_self _
      map_add' := fun x y => by linarith [add y x] }
  refine ⟨⟨r,?_⟩,fun q => (add_sub_cancel (R 0) (R q)).symm⟩
  · intro c x
    let s : ℝ →+ ℝ :=
      { toFun := fun t => r (t • x)
        map_zero' := by simp
        map_add' := by simp [add_smul] }
    have cs : Continuous s := continuous_iff_seqContinuous.mpr
      (fun _ _ ht => (l _ _ (M.converges_line ht x)).sub_const _)
    simpa [s] using map_real_smul s cs c (1 : ℝ)

end OAI.Analysis.Langlands.Age
