module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Balcony
import OAI.NumberTheory.Langlands.BlochKato.SR.Principal
import OAI.Probability.Langlands.CovarianceReindexing
import OAI.NumberTheory.Langlands.Concave.MoreauEnvelope
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Precision geometry interface

We isolate the needed accuracy of activation, before proving it.
A glass is a chart with envelopes monotone in precision. We upgrade
to monotonicity in a principal precision block when, on scalar activations,
there is independence of the complement.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Probability.Langlands

open _root_.Filter
open scoped Topology

open Cal
open scoped ComplexOrder

variable {κ : Type} {E : κ → Type} {G : Grove E}
variable {a b c u v r : Rack E}

abbrev Windowpane (G : Grove E) (c : Rack E) :=
  G.X (.nil E) → Cov.Point c.ι → G.X c

structure Glass (G : Grove E) {c : Rack E} (f : Windowpane G c) : Prop where
  base : G.Ready
  metric (x y P Q) : dist (f x P) (f y Q) ^ 2 = dist x y ^ 2 + dist P Q ^ 2 / G.n
  mono (i) (x) {t} : 0 < t → ∀ P Q : Cov.Point c.ι, (P.val - Q.val).PosSemidef →
    (side (G.d c) i).M t (f x P) ≤ (side (G.d c) i).M t (f x Q)
  limit (i) (x) {t} : 0 < t → ∀ P,
    (side (G.d c) i).M t (f x P) ≤ (side (G.d _) i).M t x

namespace Glass

variable {f : Windowpane G c}

lemma iso (h : Glass G f) (P) : Isometry (f · P) := by
  apply Isometry.of_dist_eq; intro x y
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [h.metric]; simp

lemma continuous (h : Glass G f) (x) : Continuous (f x) := by
  rw [continuous_iff_continuousAt]
  intro P
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have e : Continuous fun Q => Real.sqrt (dist Q P ^ 2 / G.n) := by
    rw [show (fun Q => Real.sqrt (dist Q P ^ 2 / G.n)) =
      fun Q => Real.sqrt (‖Cov.log (P.frame⁻¹ • Q)‖ ^ 2 / G.n) by
        funext Q; rw [Cov.Point.dist_comm,Cov.dist_eq]]
    apply Continuous.sqrt
    apply Continuous.div_const
    apply Continuous.pow
    apply Continuous.norm
    apply Cov.continuous_log.comp
    apply Cov.Point.isEmbedding_val.continuous_iff.mpr
    exact (continuous_const.mul Cov.Point.continuous_val).mul continuous_const
  have ee := e.tendsto P
  simp at ee
  refine ee.congr (fun Q => ?_)
  rw [Real.sqrt_eq_iff_mul_self_eq (div_nonneg (sq_nonneg _) h.base.n_pos.le) dist_nonneg]
  rw [←sq, h.metric]; simp

lemma mid (h : Glass G f) (x P Q) :
    f x (Cov.mid P Q) = interp (f x P) (f x Q) (1/2) := by
  apply eq_interp (by norm_num) (by norm_num) <;>
    apply le_of_sq_le_sq _ (by positivity) <;> rw [mul_pow,h.metric,h.metric]
  · have := Cov.dist_line P Q (1/2) 0
    rw [Cov.line_zero, sub_zero, abs_of_pos (by norm_num)] at this
    rw [Cov.mid,this,dist_self]
    exact le_of_eq (by ring)
  · have := Cov.dist_line P Q (1/2) 1
    rw [Cov.line_one,abs_of_neg (by norm_num)] at this
    rw [Cov.mid,this,dist_self]
    exact le_of_eq (by ring)

/-- Scalar independence suffices for compressed monotonicity. -/
lemma compress (h : Glass G f) (j : Join a b c) (i x) {t} (ht : 0 < t)
    (lo : ∀ s, ∃ w, ∀ u, w ≤ (side (G.d c) i).M t (f x (j.block (ballQ s) (ballQ u))))
    {P Q : Cov.Point c.ι}
    (le : ((P.val-Q.val).submatrix j.left j.left).PosSemidef) :
    (side (G.d c) i).M t (f x P) ≤ (side (G.d c) i).M t (f x Q) := by
  let m := side (G.d c) i
  rw [← P.reindex_symm' j.equiv, ←Q.reindex_symm' j.equiv]
  refine principal (f := fun R => m.M t (f x (R.reindex j.equiv))) ?_ ?_ ?_ lo _ _ le
  · exact (m.continuous_M ht).comp ((h.continuous x).comp (Cov.Point.continuous_reindex _))
  · intro R S
    rw [Cov.reindex_mid,h.mid]
    linarith [(m.geoConcaveOn_M ht).2
      (Set.mem_univ (f x (R.reindex j.equiv))) (Set.mem_univ (f x (S.reindex j.equiv)))
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)]
  · intro R S e
    exact h.mono i x ht _ _ (e.submatrix j.equiv.symm)

lemma growth (h : Glass G f) (i) :
    ∃ C, ∀ x P, (side (G.d c) i).M 1 (f x P) ≤ C * (1 + dist x (G.o _)) := by
  obtain ⟨C,_,e⟩ := ((side (G.d _) i).envelope one_pos).growth (G.o (.nil E))
  refine ⟨C, fun x P => (h.limit i x one_pos P).trans ?_⟩
  rw [dist_comm]
  exact e x (Set.mem_univ _)

end Glass

abbrev Grove.deck (G : Grove E) (a : Rack E) (e : (G.d a).HasReserve 0) : Deck where
  X := G.X a
  d := G.d a
  reserve := e

lemma block_group (H : G.Law)
    (j : Join a b u) (k : Join u c v) (P Q R) :
    (j.group k).block P ((Join.plain b c).block Q R) = k.block (j.block P Q) R := by
  let x := G.o (.nil E)
  have inj : Function.Injective (G.ins (.start v) x) := by
    intro P Q e
    have d := H.chart (.start v) x x P Q
    rw [e] at d
    have : dist P Q ^ 2 = 0 := by
      have : dist P Q ^ 2 / G.n = 0 := by simpa using d.symm
      exact (div_eq_zero_iff.mp this).resolve_right H.n_pos.ne'
    exact (Cov.Point.dist_eq_zero ..).mp (sq_eq_zero_iff.mp this)
  apply inj
  rw [H.start_ins,← H.assoc (j.assoc_group k),H.start_ins,H.start_ins]

/-! ### Wiring to Ports -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A seating of ι on both blocks. Only linear reindexing of block labels. -/
structure Seats (ι : Type) {a b c : Rack E} (j : Join a b c) where
  h : ι ≃ a.ι
  v : ι ≃ b.ι

variable {j : Join a b c}

def Seats.pair (e : Seats ι j) : PairIx ι ≃ c.ι :=
  (Equiv.sumCongr e.h e.v).trans j.equiv

def Seats.full (e : Seats ι j) : FullIx ι ≃ (c.sum c).ι :=
  Equiv.sumCongr e.pair e.pair

lemma reindex_prod {i l m n : Type}
    [Fintype i] [Fintype l] [Fintype m] [Fintype n]
    (P : Cov.Point i) (Q : Cov.Point l) (e : i ≃ m) (f : l ≃ n) :
    (P.prod Q).reindex (Equiv.sumCongr e f) = (P.reindex e).prod (Q.reindex f) := by
  ext x y
  cases x <;> cases y <;> rfl

lemma Seats.ax (e : Seats ι j) (s t) :
    (axisPt s t).reindex e.full = (j.block (ballQ (s/2)) (ballQ (t/2))).prod 1 := by
  have eq : axisPt s t = ((ballQ (s/2)).prod (ballQ (t/2))).prod (1 : Cov.Point (PairIx ι)) := by
    ext x y
    rcases x with ((x|x)|x) <;> rcases y with ((y|y)|y) <;>
      simp [axisPt,ballQ,Matrix.diagonal_apply,Matrix.one_apply]
  rw [eq,full,reindex_prod,Cov.Point.reindex_one,pair,
    ←Cov.Point.reindex_reindex,reindex_prod]
  simp [ballQ,Cov.reindex_diag,Function.comp_def,Join.block]

/-- A precision pane for a duo and passive extension thereof. -/
structure WindowPair (T : Torch G a) (U : Torch G b) (j : Join a b c) where
  small : Windowpane G c
  large : Windowpane G (c.sum c)
  glass : Glass G large
  small_axis (x s t) : small x (j.block (ballQ s) (ballQ t)) = duet T U j x (-s) (-t)
  prod (x P Q) : large x (P.prod Q) = G.ins (.plain c c) (small x P) Q⁻¹

variable {T : Torch G a} {U : Torch G b}

namespace WindowPair

def seat (W : WindowPair T U j) (e : Seats ι j)
    (x) (P : Cov.Point (FullIx ι)) := W.large x (P.reindex e.full)

omit [DecidableEq ι] in
lemma surplus (W : WindowPair T U j) (e : Seats ι j) (x) {P} {M}
    (m : HasDummy M P) {s t} (hs : 0 < s) (ht : 0 < t) :
    (G.d _).surplus s t (W.seat e x P) =
      (G.d _).surplus s t (W.small x (M.reindex e.pair)) := by
  obtain ⟨R,hR⟩ := m
  rw [seat,show P = M.prod R from Cov.Point.ext hR,
    Seats.full,reindex_prod,W.prod,W.glass.base.surplus_ins _ _ _ hs ht]

omit [Fintype ι] [DecidableEq ι] in
private lemma rowtest (e : Seats ι j) (f : ι → FullIx ι)
    {P Q} (h : BlockLE f P Q) {d : Type} [Fintype d] (g : d → (c.sum c).ι)
    (k : d → ι) (eq : ∀ i, e.full (f (k i)) = g i) :
    (((Q.reindex e.full).val-(P.reindex e.full).val).submatrix g g).PosSemidef := by
  rw [← show (Q.val.submatrix f f - P.val.submatrix f f).submatrix k k =
    ((Q.reindex e.full).val-(P.reindex e.full).val).submatrix g g by
    ext x y; simp [←eq]]
  exact Matrix.PosSemidef.submatrix h k

/-- Ports for a seating. -/
def ports (W : WindowPair T U j) (e : Seats ι j) (o : Couple T U)
    (r : (G.d (c.sum c)).HasReserve 0) :
    Ports ι G.ground where
  D := G.deck _ r
  ins := W.seat e
  chart x y P Q := by
    have hh := o.left.unit
    rw [Grove.mass, ←Fintype.card_congr e.h,
      div_eq_one_iff_eq W.glass.base.n_pos.ne'] at hh
    exact (W.glass.metric ..).trans (by rw [Cov.dist_reindex,hh])
  dummy x _ _ _ _ _ m n hs ht :=
    congrArg (· / _) ((W.surplus e x m hs ht).trans (W.surplus e x n hs ht).symm)
  growth := by
    obtain ⟨A,hA⟩ := W.glass.growth false
    obtain ⟨B,hB⟩ := W.glass.growth true
    refine ⟨max A B,fun x P => ⟨(hA x _).trans ?_,(hB x _).trans ?_⟩⟩
    · exact mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
    · exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  horiz x P Q t h ht := by
    refine W.glass.compress (j.group (.plain c c)) false x ht ?_
      (rowtest e _ h _ e.h.symm ?_)
    · intro s
      refine ⟨(G.d a).h.M t (T.act (.start _) x (-s)), fun u => ?_⟩
      rw [←block_ballQ (.plain b c) u,block_group W.glass.base.toLaw, Join.plain_block,
        W.prod,W.small_axis,W.glass.base.env_ins _ _ _ _ ht]
      exact (o.h_duet j _ _ _ ht).ge
    · intro i
      change Sum.inl (j.left (e.h (e.h.symm i))) = Sum.inl (j.left i)
      simp
  vert x P Q t h ht := by
    refine W.glass.compress (j.swap.group (.plain c c)) true x ht ?_
      (rowtest e _ h _ e.v.symm ?_)
    · intro s
      refine ⟨(G.d b).v.M t (U.act (.start _) x (-s)), fun u => ?_⟩
      rw [←block_ballQ (.plain a c) u,block_group W.glass.base.toLaw, Join.plain_block,
        W.prod,j.swapped_block,W.small_axis,W.glass.base.env_ins _ _ _ _ ht]
      exact (o.v_duet j _ _ _ ht).ge
    · intro i
      change Sum.inl (j.right (e.v (e.v.symm i))) = Sum.inl (j.right i)
      simp

def balcony (W : WindowPair T U j) (e : Seats ι j) (o : Couple T U)
    (r : (G.d (c.sum c)).HasReserve 0) :
    Balcony T U j (W.ports e o r) where
  ok := o
  showAt x := G.ins (.plain c c) x (1 : Cov.Point c.ι)⁻¹
  iso := W.glass.base.ins_iso _ _
  env i x := W.glass.base.env_ins _ _ _ _
  surplus x := W.glass.base.surplus_ins _ _ _
  ax x s t := by
    change W.large x ((axisPt _ _).reindex _) = _
    rw [e.ax,W.prod,W.small_axis,neg_div,neg_div]

end WindowPair

/-! ### One-sided precision comparison, for the strip -/

structure StripPane (T : Torch G a) (j : Join a b c) where
  window : Windowpane G c
  glass : Glass G window
  axis (x s t) : window x (j.block (ballQ s) (ballQ t)) =
    G.split j (T.act (.start _) x (-s)) (-t)

namespace StripPane

lemma env (W : StripPane T j) (i x) {t} (ht : 0 < t) {P : Cov.Point c.ι} {s}
    (hs : P.sub j.left = ballQ s) :
    (side (G.d c) i).M t (W.window x P) =
      (side (G.d a) i).M t (T.act (.start _) x (-s)) := by
  have m {P Q} := W.glass.compress j i x ht (fun r =>
    ⟨(side (G.d a) i).M t (T.act (.start _) x (-r)), fun u => by
      rw [W.axis, Grove.split, W.glass.base.env_ins _ _ _ _ ht]⟩) (P := P) (Q := Q)
  let Q := j.block (ballQ s) (ballQ 0)
  have e : P.sub j.left = Q.sub j.left := by
    rw [hs]
    ext p q
    change _ = (j.block (ballQ s) (ballQ 0)).val (j.equiv (.inl p)) (j.equiv (.inl q))
    simp [Join.block]
  have he : (side (G.d c) i).M t (W.window x P) = (side (G.d c) i).M t (W.window x Q) := by
    apply le_antisymm (m ?_) (m ?_)
    · change ((P.sub j.left).val - (Q.sub j.left).val).PosSemidef
      rw [e,sub_self]; exact .zero
    · change ((Q.sub j.left).val - (P.sub j.left).val).PosSemidef
      rw [e,sub_self]; exact .zero
  rw [he]
  unfold Q; rw [W.axis, Grove.split, W.glass.base.env_ins _ _ _ _ ht]

lemma prox (W : StripPane T j) (H : T.Lit) (x) {t} (ht : 0 < t)
    {P : Cov.Point c.ι} {s} (hs : P.sub j.left = ballQ s) :
    (side (G.d c) T.opp).prox t (W.window x P) =
      W.window ((side (G.d _) T.opp).prox t x) P :=
  prox_commute (W.glass.iso P)
    (fun _ hr _ => (W.env _ _ hr hs).trans (H.env _ _ _ hr)) x ht

end StripPane

end OAI.NumberTheory.Langlands.BlochKato.SR
