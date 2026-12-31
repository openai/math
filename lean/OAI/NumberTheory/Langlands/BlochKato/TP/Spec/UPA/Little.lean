module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Trial

/-!
# Trials: little bands

For positive u small, put roots on disjoint tiny bands through ε=u².
Summing them gives denominator on the band (a,ε].
Use (a,1/2] for low bit variables.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA

variable {ι : Type}

theorem pad_mono : Monotone (pad (ι := ι)) :=
  fun _ _ h _ => ⟨h,h⟩

/-- Scale, slack, and lower cutoff. -/
structure Window where
  u : ℝ
  pos : 0 < u
  tiny : u^2 ≤ 1/2
  a : ℝ
  apos : 0 < a
  le : a ≤ u^2

def Window.low (w : Window) : Band :=
  ⟨w.a,1/2,w.apos.le,w.le.trans w.tiny,one_half_pos⟩

def Window.den (w : Window) : Band :=
  ⟨w.a,w.u^2,w.apos.le,w.le,w.apos.trans_le w.le⟩

def Window.slack (w : Window) : Plain ι := pad (w.u^2)

theorem Window.slack_nonneg (w : Window) : 0 ≤ (w.slack : Plain ι) :=
  pad_mono (sq_nonneg _)

theorem Window.slack_le (w : Window) : (w.slack : Plain ι) ≤ pad (1/2) :=
  pad_mono w.tiny

structure Root (P : Rect ι) where
  I : Band
  pos : I.Pos
  p : Plain ι
  n : ℕ
  hn : 0 < n
  band : I.scale n (Nat.cast_pos.mpr hn) = P.band
  box : n • p = P.box

variable {σ : Type}

structure Roots (P : σ → Rect ι) extends Window where
  root : ∀ i, Root (P i)
  band : ∀ i, (root i).I ≤ toWindow.den
  cheap : ∀ i, (root i).p ≤ toWindow.slack
  separated : Pairwise fun i j =>
    (root i).I.hi ≤ (root j).I.lo ∨ (root j).I.hi ≤ (root i).I.lo

variable [Finite ι]

private theorem one (P : Rect ι) {ε : ℝ} (he : 0 < ε) :
    ∃ r : Root P, r.I.hi ≤ ε ∧ r.p ≤ pad ε := by
  obtain ⟨b,hb⟩ := (Set.finite_range fun i => max (P.box i).1 (P.box i).2).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt (max P.hi b / ε)
  have hp : (0 : ℝ) < n := (div_pos (P.band.hi_pos.trans_le (le_max_left ..)) he).trans hn
  obtain ⟨hx,hy⟩ := max_le_iff.mp ((div_le_iff₀ he).mp hn.le)
  let c := (n : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr hp
  have pp : P.band.Pos := P.pos
  refine ⟨⟨P.band.scale c hc,pp.scale ..,c • P.box,n,Nat.cast_pos.mp hp,?_,?_⟩,
    (inv_mul_le_iff₀ hp).mpr hx,?_⟩
  · exact Band.ext (mul_inv_cancel_left₀ hp.ne' _) (mul_inv_cancel_left₀ hp.ne' _)
  · rw [← Nat.cast_smul_eq_nsmul ℝ]; exact smul_inv_smul₀ hp.ne' _
  · intro i
    obtain ⟨hl,hr⟩ := max_le_iff.mp ((hb (Set.mem_range_self i)).trans hy)
    exact ⟨(inv_mul_le_iff₀ hp).mpr hl,(inv_mul_le_iff₀ hp).mpr hr⟩

private theorem pack (P : σ → Rect ι) {ε : ℝ} (he : 0 < ε) (s : Finset σ) :
    ∃ a, 0 < a ∧ a ≤ ε ∧ ∃ r : ∀ i, Root (P i),
      (∀ i ∈ s, a ≤ (r i).I.lo ∧ (r i).I.hi ≤ ε ∧ (r i).p ≤ pad ε) ∧
      (s : Set σ).Pairwise fun i j =>
        (r i).I.hi ≤ (r j).I.lo ∨ (r j).I.hi ≤ (r i).I.lo := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨ε,he,le_rfl,fun i => (one (P i) he).choose,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,ha,le,r,fit,sep⟩ := ih
    obtain ⟨x,hx,cheap⟩ := one (P i) ha
    have low := x.I.lo_le_hi.trans hx
    let f := Function.update r i x
    have e : f i = x := Function.update_self ..
    have keep {j} (hj : j ∈ s) : f j = r j := Function.update_of_ne (by rintro rfl; contradiction) _ _
    refine ⟨x.I.lo,x.pos,low.trans le,f,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · rw [e]; exact ⟨le_rfl,hx.trans le,cheap.trans (pad_mono le)⟩
      · rw [keep h]; exact ⟨low.trans (fit _ h).1,(fit _ h).2⟩
    · rw [Finset.coe_insert,Set.pairwise_insert]
      constructor
      · intro j hj k hk h; rw [keep hj,keep hk]; exact sep hj hk h
      · intro j hj _; rw [keep hj,e]
        exact ⟨.inl (hx.trans (fit _ hj).1),.inr (hx.trans (fit _ hj).1)⟩

theorem roots [Fintype σ] (P : σ → Rect ι) {u : ℝ} (hu : 0 < u) (ht : u^2 ≤ 1/2) :
    ∃ c : Roots P, c.u = u := by
  obtain ⟨a,ha,le,r,fit,sep⟩ := pack P (pow_pos hu 2) Finset.univ
  simp only [Finset.mem_univ, forall_true_left] at fit
  rw [Finset.coe_univ,Set.pairwise_univ] at sep
  exact ⟨⟨⟨u,hu,ht,a,ha,le⟩,r,fun i => ⟨(fit i).1,(fit i).2.1⟩,fun i => (fit i).2.2,sep⟩,rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA
