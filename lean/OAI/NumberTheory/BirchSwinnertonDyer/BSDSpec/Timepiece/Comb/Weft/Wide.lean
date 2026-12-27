module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Reversal
public import OAI.NumberTheory.BirchSwinnertonDyer.Edge

/-!
# The weft operations on a frame
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open BSD.P3.Radial

variable {A : Type*} [Ring A] {G : Grid A} {I J : Type}
variable (W : Weft G) (F : G.Frame I)
variable {e f g : Edge I} {r s t a b c : ℝ}

namespace Weft

/-- Rewrite on an edge of a possibly larger configuration.
Direction: first vertex is the leaf. -/
def w (e : Edge I) (r a : ℝ) : LM I A :=
  onAxes e.emb ((W.slot (F.along e.emb) r).write false a)

lemma w_rev (e : Edge I) (r a) :
    W.w F e.rev r a = onAxes e.emb ((W.slot (F.along e.emb) r).write true a) := by
  rw [w, emb_rev, LM.onAxes_trans, write_true]
  rfl

lemma w_edge (e r a) :
    W.w F (edge e) r a = onAxes e ((W.slot (F.along e) r).write false a) := by
  rw [w, emb_edge]

lemma w_map (k : J ↪ I) (e : Edge J) (r a) :
    W.w F (e.map k) r a = onAxes k (W.w (F.along k) e r a) := by
  rw [w, Edge.emb_map, LM.onAxes_trans]
  rfl

lemma w_range (e r a) : F.strip e.i a (a + r) * W.w F e r a = W.w F e r a := by
  simpa only [map_mul, w, F.onAxes_strip_eq, Edge.emb_false] using
    congrArg (onAxes e.emb) ((W.slot (F.along e.emb) r).range false a)

lemma w_fix (e r a) :
    W.w F e r a * F.strip e.i a (a + r) = F.strip e.i a (a + r) := by
  simpa only [map_mul, w, F.onAxes_strip_eq, Edge.emb_false] using
    congrArg (onAxes e.emb) ((W.slot (F.along e.emb) r).fix false a)

lemma w_shrink (le : r ≤ s) (e a b) :
    W.w F e r a * W.w F e s b = W.w F e r a :=
  map_absorb (onAxes e.emb) ((W.shrink _ le).write ..)

lemma w_common (e r a b) : W.w F e r a * W.w F e r b = W.w F e r a :=
  W.w_shrink F le_rfl ..

lemma w_mul_rev (e r a b) : W.w F e r a * W.w F e.rev r b = W.w F e r a := by
  rw [w_rev]
  exact map_absorb _ ((W.slot _ r).common false a true b)

lemma w_leaf_of_commute (k : Commute (W.w F e r a) (W.w F f s b)) :
    W.w F f s b * W.w F e r a * W.w F f s b = W.w F f s b * W.w F e r a := by
  rw [← k.eq]
  exact absorb_left _ (W.w_common ..)

lemma span_leaf (h : Spans e f g) (r s) :
    Leaf (W.slot (F.along e.emb) r) (W.slot (F.along f.emb) s) := by
  rw [← h.xy_emb, ← h.yz_emb]
  exact W.leaf (F.along h.emb) r s

lemma w_commute (h : Spans e f g) (r s a b) :
    Commute (W.w F e r a) (W.w F f.rev s b) := by
  have H := (W.span_leaf F h r s a b).map (onAxes h.emb)
  rw [← LM.onAxes_trans, ← LM.onAxes_trans, h.xy_emb, h.yz_emb] at H
  rw [W.w_rev]
  exact H

lemma w_leaf_span (h : Spans e f g) (r s a b) :
    W.w F f s b * W.w F e r a * W.w F f s b = W.w F f s b * W.w F e r a :=
  absorb_middle (W.w_commute F h _ _ _ 0) (W.w_mul_rev ..) (W.w_mul_rev ..)

lemma w_leaf (away : f.Away e.i) (apart : e.Apart f → Commute (W.w F e r a) (W.w F f s b)) :
    W.w F f s b * W.w F e r a * W.w F f s b = W.w F f s b * W.w F e r a := by
  rcases f.trichotomy e.j with hj|hj|hj
  · have h : Spans e f ⟨_, _, away.2⟩ := ⟨rfl, hj, rfl⟩
    exact W.w_leaf_span F h ..
  · have h : Spans e f.rev ⟨_, _, away.1⟩ := ⟨rfl, hj, rfl⟩
    exact W.w_leaf_of_commute F (W.w_commute F h ..)
  · exact W.w_leaf_of_commute F (apart (Edge.Apart.symm ⟨away, hj⟩))

lemma path_image (h : Spans e f g) (r s) :
    onAxes h.emb (path (W.slot (F.along e.emb) r) (W.slot (F.along f.emb) s)) =
      W.w F e r 0 * W.w F f.rev s 0 := by
  rw [path, map_mul, ← LM.onAxes_trans, ← LM.onAxes_trans, h.xy_emb, h.yz_emb, w_rev]
  rfl

lemma path_factor {x} (he : x * W.w F e r a = x) (hf : x * W.w F f s b = x) :
    x * (W.w F e r 0 * W.w F f.rev s 0) = x :=
  absorb_mul (absorb he (W.w_common ..)) (absorb hf (W.w_mul_rev ..))

lemma triangle_iff (h : Spans e f g) (a b c) :
    Triangle (W.slot (F.along e.emb) r) (W.slot (F.along f.emb) s)
        (W.slot (F.along g.emb) t) ↔
      W.w F f s b * W.w F e r a * W.w F g t c = W.w F f s b * W.w F e r a := by
  constructor
  · intro k
    have H := congrArg (onAxes h.emb) (k.factor (W.span_leaf F h r s) a false b false c)
    simp only [map_mul, ← LM.onAxes_trans, h.xy_emb, h.yz_emb, h.xz_emb] at H
    exact H
  · intro k
    have hf := absorb_left (W.w F e r 0) (W.w_mul_rev F f.rev s 0 b)
    have he : W.w F e r 0 * W.w F f.rev s 0 * W.w F e r a =
        W.w F e r 0 * W.w F f.rev s 0 := by
      rw [(W.w_commute F h ..).eq, mul_assoc, W.w_common]
    unfold Triangle
    apply LM.onAxes_injective h.emb
    rw [map_mul, W.path_image, ← LM.onAxes_trans, h.xz_emb]
    change _ * W.w F g t 0 = _
    exact absorb (absorb (absorb_mul hf he) k) (W.w_common ..)

lemma triangle_span (h : Spans e f g) (le : r + s ≤ t) :
    Triangle (W.slot (F.along e.emb) r) (W.slot (F.along f.emb) s)
        (W.slot (F.along g.emb) t) := by
  rw [← h.xy_emb, ← h.yz_emb, ← h.xz_emb]
  exact (W.triangle (F.along h.emb) r s).up (W.shrink _ le)

lemma w_triangle (h : Spans e f g) (le : r + s ≤ t) (a b c) :
    W.w F f s b * W.w F e r a * W.w F g t c = W.w F f s b * W.w F e r a :=
  (W.triangle_iff F h ..).mp (W.triangle_span F h le)

lemma turns_along_iff (h : Spans e f g) (a b c) :
    W.Turns (F.along h.emb) r ↔
      W.w F f r b * W.w F e r a * W.w F g r c = W.w F f r b * W.w F e r a := by
  rw [← W.triangle_iff F h a b c, ← h.xy_emb, ← h.yz_emb, ← h.xz_emb]
  rfl

end Weft

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
