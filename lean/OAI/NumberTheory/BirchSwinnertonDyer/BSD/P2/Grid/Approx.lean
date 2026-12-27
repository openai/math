module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Term
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeComplete

/-!
# Uniform approximation by finite expressions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

open Filter Topology SharedCat

section

variable {X : Type*} [CompleteLattice X] {f g f' g' : Score X} {ε : ℝ}

/-- g approximates f from above up to ε shift. -/
def Caps (f g : Score X) (ε : ℝ) := f ≤ g ∧ g ≤ f.shift ε

namespace Caps

lemma refl (f : Score X) (h : 0 < ε) : Caps f f ε :=
  ⟨le_rfl, by simpa using Score.shift_mono (le_refl f) h.le⟩

lemma shift (h : Caps f g ε) (c) : Caps (f.shift c) (g.shift c) ε := by
  refine ⟨Score.shift_mono h.1 le_rfl, (Score.shift_mono h.2 le_rfl).trans ?_⟩
  intro t; simp only [Score.level_shift,sub_right_comm,le_refl]

lemma scale {c : ℝ} (hc : 0 < c) (h : Caps f g (ε/c)) :
    Caps (f.scale c) (g.scale c) ε := by
  refine ⟨Score.scale_mono _ h.1, (Score.scale_mono _ h.2).trans ?_⟩
  intro t; rw [Score.level_scale _ hc, Score.level_shift, Score.level_shift, Score.level_scale _ hc, sub_div]

variable [Score.HasGap X]

lemma inf (h : Caps f g ε) (h' : Caps f' g' ε) :
    Caps (f ⊓ f') (g ⊓ g') ε :=
  ⟨inf_le_inf h.1 h'.1, by rw [Score.shift_inf]; exact inf_le_inf h.2 h'.2⟩

lemma add (h : Caps f g (ε/2)) (h' : Caps f' g' (ε/2)) :
    Caps (f+f') (g+g') ε :=
  ⟨Score.add_mono h.1 h'.1, by simpa [Score.add_shift_shift] using Score.add_mono h.2 h'.2⟩

end Caps
end

section

variable {X Y A : Type*} [CompleteLattice X] [CompleteLattice Y] [MetricSpace X]
  [LengthLattice X] [CompleteSpace X] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
  {v : A → Score X} {w : A → Score Y} {f : Score X} {g : Score Y}

def Approx (v : A → Score X) (w : A → Score Y) (f : Score X) (g : Score Y) :=
  ∀ ε : ℝ, 0 < ε → ∃ d : Term A, Caps f (d.eval v) ε ∧ Caps g (d.eval w) ε

namespace Approx

lemma exact (d : Term A) (hf : f = d.eval v) (hg : g = d.eval w) :
    Approx v w f g := by
  subst f; subst g
  exact fun _ h ↦ ⟨d,.refl _ h,.refl _ h⟩

lemma expr {B : Type*} {f : B → Score X} {g : B → Score Y}
    (e : Term B) (h : ∀ b∈e.vars, Approx v w (f b) (g b)) :
    Approx v w (e.eval f) (e.eval g) := by
  induction e with
  | atom => exact h _ (by simp)
  | const => exact exact (.const _) rfl rfl
  | shift _ c ih =>
    intro ε he
    obtain ⟨d,x,y⟩ := ih h _ he
    exact ⟨d.shift c,x.shift _,y.shift _⟩
  | scale _ c ih =>
    obtain hc | hc := le_or_gt c 0
    · simp only [Term.eval,Score.scale_of_nonpos _ hc]
      exact exact (.const _) rfl rfl
    intro ε he
    obtain ⟨d,x,y⟩ := ih h _ (div_pos he hc)
    exact ⟨d.scale c,x.scale hc,y.scale hc⟩
  | inf _ _ ih jh =>
    intro ε he
    obtain ⟨d,x,y⟩ := ih (fun _ hb ↦ h _ (by simp [hb])) _ he
    obtain ⟨d',x',y'⟩ := jh (fun _ hb ↦ h _ (by simp [hb])) _ he
    exact ⟨d.inf d',x.inf x',y.inf y'⟩
  | add _ _ ih jh =>
    intro ε he
    have he := half_pos he
    obtain ⟨d,x,y⟩ := ih (fun _ hb ↦ h _ (by simp [hb])) _ he
    obtain ⟨d',x',y'⟩ := jh (fun _ hb ↦ h _ (by simp [hb])) _ he
    exact ⟨d.add d',x.add x',y.add y'⟩

private lemma squeeze {t : ℝ} {F : ℝ → Score X} (h : ∀ s < t, Caps f (F s) (t-s)) :
    Tendsto (fun s ↦ (F s).level t) (𝓝[<] t) (𝓝 (f.level t)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
    (tendsto_iff_dist_tendsto_zero.mp (f.tendsto_level_left t))
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [dist_eq_size_sub ((h s hs).1 t)]
  exact le_trans (sub_le_sub (size_mono (by simpa using (h s hs).2 t)) le_rfl)
    (size_sub_le_dist _ _)

lemma closed (h : Approx v w f g) {R : X → Y → Prop} (t)
    (closed : IsClosed {p : X × Y | R p.1 p.2})
    (rel : ∀ (d : Term A), R ((d.eval v).level t) ((d.eval w).level t)) :
    R (f.level t) (g.level t) := by
  have : Nonempty (Term A) := ⟨.const 0⟩
  choose! d hd he using fun s (hs : s < t) ↦ h (t-s) (sub_pos.mpr hs)
  exact closed.mem_of_tendsto ((squeeze hd).prodMk_nhds (squeeze he))
    (Eventually.of_forall fun _ ↦ rel _)

end Approx
end

section

variable {ι X : Type*} [CompleteLattice X]

/-- Existence of a flag with weak levels given by a meet. -/
lemma inf_score_exists {f : ι → Score X} [Nonempty ι]
    (h : ∀ i, Score.const 0 ≤ f i) :
    ∃ g : Score X, ∀ t, g.level t = ⨅ i, (f i).level t := by
  refine ⟨⟨fun t ↦ ⨅ i, (f i).level t, ?_, ?_, ?_⟩, fun _ ↦ rfl⟩
  · intro t
    conv_lhs => arg 1; ext; rw [Score.left]
    simp_rw [iInf_comm (ι := ι)]
  · exact top_unique (le_iSup_of_le 0 (le_iInf fun i ↦ ((Score.const_le_iff _).mp (h i)).ge))
  · let i : ι := Classical.ofNonempty
    exact bot_unique ((iInf_mono (fun t ↦ iInf_le _ i)).trans (f i).separates.le)

variable {A : Type*} [Score.HasGap X] [Finite ι] [Nonempty ι]

def bunch (e : ι → Term A) :=
  letI := Fintype.ofFinite ι
  Finset.univ.toList.foldr (fun i ↦ Term.inf (e i)) (e Classical.ofNonempty)

lemma level_bunch (e : ι → Term A) (v : A → Score X) (t) :
    ((bunch e).eval v).level t = ⨅ i, ((e i).eval v).level t := by
  have h (l : List ι) (j) :
      ((l.foldr (fun i ↦ Term.inf (e i)) (e j)).eval v).level t =
        (⨅ i∈l, ((e i).eval v).level t) ⊓ ((e j).eval v).level t := by
    induction l with
    | nil => simp
    | cons _ _ ih => simp [ih,inf_assoc,iInf_or,iInf_inf_eq]
  simp [bunch,h]
  exact iInf_le _ _

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid
