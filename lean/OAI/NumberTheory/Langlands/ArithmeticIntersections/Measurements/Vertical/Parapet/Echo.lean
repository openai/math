module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Map

/-!
Positive apartment support survives diagonalization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {t b : ℝ}

variable [Engine] [Nontrivial N] {C : Cell Plane} {c : ℝ}
variable {f : ℕ → World D} {X Y Z : ℕ → Raw p Ls} {n : ℕ}

lemma diag_low (h : ∀ᶠ i in atTop, Low (f i) t b c (X i)) :
    ∀ᶠ g in D.diagonal, Low (World.diag g f) t b c (splice g X) :=
  (World.diag_right (h.mono fun _ h => h.1) (h.mono fun _ h => h.2)).and
    (World.diag_sight (h.mono fun _ h => h.2))

lemma diag_high (h : ∀ᶠ i in atTop, High (f i) t b c (X i)) :
    ∀ᶠ g in D.diagonal, High (World.diag g f) t b c (splice g X) :=
  (World.diag_left (h.mono fun _ h => h.1) (h.mono fun _ h => h.2)).and
    (World.diag_sight (h.mono fun _ h => h.2))

omit [Nontrivial N] in
lemma diag_walls (h : ∀ᶠ i in atTop, Walls (f i) a C t b (X i)) :
    ∀ᶠ g in D.diagonal, Walls (World.diag g f) a C t b (splice g X) := by
  unfold Walls
  refine (eventually_all_finset _).mpr fun x hx =>
    eventually_countable_forall.mpr fun q => eventually_countable_forall.mpr fun hq =>
    ?_
  exact World.diag_read (h.mono fun _ h => h x hx q hq)

lemma diag_panel (h : ∀ᶠ i in atTop, Panel (f i) a C t b (X i) n) :
    ∀ᶠ g in D.diagonal, Panel (World.diag g f) a C t b (splice g X) n := by
  have k : ∀ i, Panel (f i) a C t b (X i) n → Panel (f i) a C t b (X i) n := fun _ => id
  unfold Panel at k
  choose! Y Z t' r using k
  filter_upwards [diag_low (h.mono fun i h => (t' i h).low), diag_high (h.mono fun i h => (t' i h).rest),
    diag_low (h.mono fun i h => (t' i h).center), diag_high (h.mono fun i h => (t' i h).tail),
    diag_walls (h.mono r)] with _ l h k t r
  exact ⟨_,_,⟨l,h,k,t⟩,r⟩

lemma diag_display (h : ∀ᶠ i in atTop, Display (f i) a C t b (X i)) :
    ∀ᶠ g in D.diagonal, Display (World.diag g f) a C t b (splice g X) := by
  filter_upwards [World.diag_val (h.mono fun _ h => h.val),
    eventually_countable_forall.mpr fun n => diag_panel (h.mono fun _ h => h.panels n)]
    with _ k r
  exact ⟨k,r⟩


omit [Nontrivial N] in
lemma diag_null (h : ∀ b, ∀ᶠ i in atTop, (f i).Val t (X i) b) :
    ∀ᶠ g in D.diagonal, (World.diag g f).Null t (splice g X) := by
  filter_upwards [eventually_countable_forall.mpr fun n : ℕ => World.diag_val (h n)]
    with _ k b
  exact ⟨(k ⌈b⌉₊).1,(k _).2.mono (Nat.le_ceil b)⟩

lemma diag_graph {S} (h : ∀ᶠ i in atTop, Graph (f i) a S C t b (X i) (Y i)) :
    ∀ᶠ g in D.diagonal, Graph (World.diag g f) a S C t b (splice g X) (splice g Y) := by
  let P i := Graph (f i) a S C t b (X i) (Y i)
  have k : ∀ i, P i → P i := fun _ => id
  unfold P Graph at k
  choose! z d u v using k
  filter_upwards [(eventually_all_finset S).mpr fun c hc =>
      diag_display (h.mono fun i h => d i h c hc),
    diag_null (fun b => h.mono fun i h => u i h b),
    diag_null (fun b => h.mono fun i h => v i h b)] with g d' u' v'
  refine ⟨_,d',?_,v'⟩
  convert u' using 1
  funext n
  simp [Finset.sum_apply,splice]

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
