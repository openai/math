module
public import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Envelope
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Product approximation on crossing states

For width `s`, `tail` denotes the transition image. The approximant
to `L(X)L(Y)` is `s L(Z)`, with `Z` a finite direct sum:
split `X` into layers (iterated tails, each reduced mod `s`); then
pair each layer with all positive tails of `Y`.

This approximant lies between `L(X)L(tail (tail Y))` and
`L(X)L(Y)` by the two cross inequalities. These bounds differ by
`O(s)`. Also the approximant vanishes if `L(X*Y)` does.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place.Evaluation
open Sheet Arr Ob

variable {W : Coh} [W.Strict] {v : W.Place}
  {s t : ℝ} {X Y : W.C.Ob} {L : W.C.Ob → ℝ}

theorem killed_tail (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hx : v.Killed (t+s) X) :
    v.Killed t (tail v s X) := by
  rw [tail, v.killed_sub_iff ht (v.power_le ..), ← v.power_add ht hs, hx.power]

namespace IsState

variable (h : IsState v L)
include h

theorem slice (hx : v.Local X) (s) :
    L (tail v s X) + L (v.red s X) = L X :=
  h.add (SES.reduction v s X) hx

theorem red_tail_le (hs : 0 ≤ s) (Y : W.C.Ob) :
    L (v.red s (tail v s Y)) ≤ L (v.red s Y) := by
  obtain ⟨d,hd,ed,_⟩ := tail_cover v s Y
  refine (h.le_of_epi (v.redArr_on s hd) (v.epi_redArr s ed)
    (local_red v hs _)).trans ?_
  rw [Place.red, ← mul_shift]
  exact (h.shift (local_red v hs Y) _).le

theorem mul_tail_le (hl : v.Local (X*Y)) (s) :
    L (X * tail v s Y) ≤ L (X * Y) := by
  obtain ⟨d,hd,ed,_⟩ := tail_cover v s Y
  rw [← h.shift hl (-s), mul_shift]
  exact h.le_of_epi (by wt) ((epi_id X).mul ed) (by rw [← mul_shift]; wt)

theorem tail_mul_le (hl : v.Local (X*Y)) (s) :
    L (tail v s X * Y) ≤ L (X * Y) := by
  obtain ⟨d,hd,ed,_⟩ := tail_cover v s X
  rw [← h.shift hl (-s), shift_mul]
  exact h.le_of_epi (by wt) (ed.mul (epi_id Y)) (by rw [← shift_mul]; wt)

theorem red_mul_le (hl : v.Local (X*Y)) (s) :
    L (v.red s X * Y) ≤ L (X * Y) :=
  h.le_of_epi (by wt) ((v.epi_reduce s X).mul (epi_id Y)) hl

theorem plus (hx : v.Local X) (hy : v.Local Y) : L (X ⊞ Y) = L X + L Y := by
  rw [← h.obj (hx.plus hy), ← h.obj hx, ← h.obj hy]
  exact h.loc.obj_plus (h.loc_local hx) (h.loc_local hy)

end IsState

private theorem by_tail (hs : 0 < s) {P : W.C.Ob → Prop}
    (zero : P 0)
    (step : ∀ X, v.Local X → P (tail v s X) → P X)
    (hx : v.Local X) : P X := by
  suffices ∀ (n : ℕ) (A), v.Killed (n*s) A → P A by
    obtain ⟨t,k⟩ := hx
    obtain ⟨n,h⟩ := exists_nat_gt (t/s)
    exact this n X (k.of_le ((div_lt_iff₀ hs).mp h).le)
  intro n
  induction n with
  | zero => simpa using zero
  | succ n ih =>
    intro A ha
    rw [Nat.cast_succ, add_mul, one_mul] at ha
    exact step _ ha.isLocal (ih _ (killed_tail hs.le (by positivity) ha))

private def Pairing (v : W.Place) (s : ℝ) (X Y : W.C.Ob) : Prop :=
  ∃ Z, v.Local Z ∧ ∀ ⦃L⦄, IsState v L → v.Crosses L →
    L X * L (tail v s (tail v s Y)) ≤ s * L Z ∧
    s * L Z ≤ L X * L Y ∧
    (L (X*Y) = 0 → L Z = 0)

private theorem pair_layer (hs : 0 < s) (hx : v.Killed s X) (hy : v.Local Y) :
    Pairing v s X Y := by
  refine by_tail (P := Pairing v s X) hs ?_ ?_ hy
  · have tz : tail v s 0 = 0 :=
      v.killed_zero_iff.mp ((v.killed_zero le_rfl).sub _)
    exact ⟨0, v.local_zero, fun _ h _ => by simp [tz, h.zero]⟩

  intro A ha ih
  obtain ⟨Z,hz,p⟩ := ih
  have ht := local_tail ha s
  have hm := ht.mul_left X
  refine ⟨Z ⊞ X*tail v s A, hz.plus hm, fun L h c => ?_⟩
  obtain ⟨lo,up,eq⟩ := p h c
  rw [h.plus hz hm, mul_add]
  refine ⟨?_,?_,?_⟩
  · rw [← h.slice (local_tail ht s) s, mul_add]
    exact add_le_add lo (c hs hx ht).2
  · rw [← h.slice ha s, mul_add]
    exact add_le_add up (c hs hx ha).1
  · intro z
    have e : L (X*tail v s A) = 0 :=
      le_antisymm ((h.mul_tail_le (ha.mul_left X) s).trans z.le) (h.nonneg _)
    rw [eq e, e, zero_add]

private theorem pairing (hs : 0 < s) (hx : v.Local X) (hy : v.Local Y) :
    Pairing v s X Y := by
  refine by_tail (P := fun A => Pairing v s A Y) hs ?_ ?_ hx
  · exact ⟨0, v.local_zero, fun _ h _ => by simp [h.zero]⟩
  intro A ha ih
  obtain ⟨Z,hz,p⟩ := ih
  obtain ⟨T,ht,q⟩ := pair_layer hs (v.killed_red hs.le A) hy
  refine ⟨Z ⊞ T, hz.plus ht, fun L h c => ?_⟩
  obtain ⟨lo,up,eq⟩ := p h c
  obtain ⟨lo',up',eq'⟩ := q h c
  rw [h.plus hz ht, mul_add, ← h.slice ha s, add_mul, add_mul]
  refine ⟨add_le_add lo lo', add_le_add up up', fun z => ?_⟩
  have l := ha.mul_right Y
  rw [eq (le_antisymm ((h.tail_mul_le l s).trans z.le) (h.nonneg _)),
    eq' (le_antisymm ((h.red_mul_le l s).trans z.le) (h.nonneg _)), zero_add]

theorem approx_pair (hx : v.Local X) (hy : v.Local Y) {ε : ℝ} (he : 0 < ε) :
    ∃ (s : ℝ) (Z : W.C.Ob), v.Local Z ∧ ∀ ⦃L⦄, IsState v L → v.Crosses L →
      |L X * L Y - s * L Z| ≤ ε ∧
      (L (X * Y) = 0 → L Z = 0) := by
  obtain ⟨M,m⟩ := states_bounded v X
  have mn := ((ordinary_state v).nonneg _).trans (m (ordinary_state v))
  obtain ⟨p,t,b,e⟩ := W.exists_cover Y
  let r := W.r p.src
  have rn : 0 ≤ r := W.r_nonneg _
  have pos : 0 < M * (2 * r) + 1 := by positivity
  let s := ε / (M * (2 * r) + 1)
  have hs : 0 < s := div_pos he pos
  obtain ⟨Z,hz,pair⟩ := pairing hs hx hy
  refine ⟨s,Z,hz,fun L h c => ?_⟩
  obtain ⟨lo,up,eq⟩ := pair h c
  refine ⟨?_,eq⟩
  rw [abs_of_nonneg (sub_nonneg.mpr up)]

  have ry : L (v.red s Y) ≤ r * s := h.red_bound hs.le b ⟨rfl,t⟩ e
  calc
    _ ≤ L X * (L Y - L (tail v s (tail v s Y))) := by rw [mul_sub]; gcongr
    _ ≤ L X * (2*r*s) := by
      refine mul_le_mul_of_nonneg_left ?_ (h.nonneg _)
      linarith [h.slice hy s, h.slice (local_tail hy s) s, h.red_tail_le hs.le Y]
    _ ≤ M * (2*r*s) := mul_le_mul_of_nonneg_right (m h) (by positivity)
    _ ≤ ε := by
      have eqs : s * (M * (2 * r) + 1) = ε := div_mul_cancel₀ ε pos.ne'
      linarith

theorem IsState.mul_pos (h : IsState v L) (c : v.Crosses L)
    (hx : v.Local X) (hy : v.Local Y) (px : 0 < L X) (py : 0 < L Y) :
    0 < L (X * Y) := by
  by_contra! le
  have pos : 0 < L X * L Y := by positivity
  obtain ⟨_,_,_,q⟩ := approx_pair hx hy (half_pos pos)
  obtain ⟨a,eq⟩ := q h c
  rw [eq (le.antisymm (h.nonneg _)), mul_zero, sub_zero, abs_of_pos pos] at a
  linarith

/-- Crossing-state space, with the Borel measurable structure (not
necessarily that induced by product measurable structure). -/
@[ext] structure Space (v : W.Place) where
  val : W.C.Ob → ℝ
  state : IsState v val
  cross : v.Crosses val

namespace Space
open Topology

instance : TopologicalSpace (Space v) := .induced val inferInstance
instance : MeasurableSpace (Space v) := borel _
instance : BorelSpace (Space v) := ⟨rfl⟩

omit [W.Strict] in
theorem embedding : IsEmbedding (val (v := v)) :=
  ⟨⟨rfl⟩, fun _ _ => Space.ext⟩

omit [W.Strict] in
theorem range_val (v : W.Place) : Set.range (val (v := v)) = crossing v := by
  ext L
  exact ⟨by rintro ⟨ω,rfl⟩; exact ⟨ω.state,ω.cross⟩,
    fun h => ⟨⟨L,h.1,h.2⟩,rfl⟩⟩

instance : T2Space (Space v) := embedding.t2Space

instance : CompactSpace (Space v) := by
  constructor
  rw [embedding.isCompact_iff, Set.image_univ, range_val]
  exact compact_crossing v

omit [W.Strict] in
theorem continuous_coord (v : W.Place) (X) : Continuous fun ω : Space v => ω.val X :=
  (continuous_apply X).comp embedding.continuous

def coord (v : W.Place) (X : W.C.Ob) : C(Space v,ℝ) :=
  ⟨_,continuous_coord v X⟩

omit [W.Strict] in
@[simp] theorem coord_apply (ω : Space v) (X) : coord v X ω = ω.val X := rfl

omit [W.Strict] in
theorem ext_local {ω₁ ω₂ : Space v}
    (h : ∀ X, v.Local X → ω₁.val X = ω₂.val X) : ω₁ = ω₂ := by
  ext X
  by_cases hx : v.Local X
  · exact h X hx
  · rw [ω₁.state.off hx, ω₂.state.off hx]

def span (v : W.Place) : Submodule ℝ C(Space v,ℝ) :=
  (Submodule.span ℝ (coord v '' {X | v.Local X})).topologicalClosure

theorem span_closed : IsClosed (span v : Set C(Space v,ℝ)) :=
  Submodule.isClosed_topologicalClosure _

theorem coord_mem (hx : v.Local X) : coord v X ∈ span v :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_,hx,rfl⟩)

variable {f g : C(Space v,ℝ)}

theorem span_induct (P : C(Space v,ℝ) → Prop)
    (coord : ∀ X, v.Local X → P (coord v X))
    (zero : P 0) (add : ∀ f g, P f → P g → P (f+g))
    (smul : ∀ (c : ℝ) f, P f → P (c • f))
    (closed : IsClosed {f | P f}) (hf : f ∈ span v) : P f := by
  refine closure_minimal (t := {f | P f}) ?_ closed hf
  intro g hg
  exact Submodule.span_induction (p := fun x _ => P x)
    (by rintro _ ⟨X,hX,rfl⟩; exact coord X hX)
    zero (fun _ _ _ _ => add _ _) (fun _ _ _ => smul _ _) hg

theorem coord_mul_mem (hx : v.Local X) (hy : v.Local Y) :
    coord v X * coord v Y ∈ span v := by
  change _ ∈ (span v : Set C(Space v,ℝ))
  rw [← span_closed.closure_eq, Metric.mem_closure_iff]
  intro ε he
  obtain ⟨s,Z,hz,p⟩ := approx_pair hx hy (half_pos he)
  refine ⟨s • coord v Z, (span v).smul_mem _ (coord_mem hz),
    lt_of_le_of_lt ?_ (half_lt_self he)⟩
  rw [ContinuousMap.dist_le (half_pos he).le]
  intro ω
  rw [Real.dist_eq]
  exact (p ω.state ω.cross).1

theorem mul_mem_left (h : ∀ X, v.Local X → f * coord v X ∈ span v)
    (hg : g ∈ span v) : f*g ∈ span v := by
  refine span_induct (fun g => f*g ∈ span v) h ?_ ?_ ?_ ?_ hg
  · simp
  · intro a b ha hb
    rw [mul_add]
    exact (span v).add_mem ha hb
  · intro c a ha
    rw [mul_smul_comm]
    exact (span v).smul_mem _ ha
  · exact span_closed.preimage (continuous_const.mul continuous_id)

theorem mul_mem (hf : f ∈ span v) (hg : g ∈ span v) : f*g ∈ span v := by
  refine mul_mem_left (fun X hx => ?_) hg
  rw [mul_comm]
  exact mul_mem_left (fun _ hy => coord_mul_mem hx hy) hf

theorem one_mem : 1 ∈ span v := by
  have e : coord v (v.tape 1) = 1 := by
    ext ω
    exact ω.state.norm
  rw [← e]
  exact coord_mem (local_tape v zero_le_one)

theorem mem_span (f : C(Space v,ℝ)) : f ∈ span v := by
  let A := (span v).toSubalgebra one_mem (fun _ _ => mul_mem)
  have sep : A.SeparatesPoints := by
    intro ω₁ ω₂ ne
    have : ∃ X, v.Local X ∧ ω₁.val X ≠ ω₂.val X := by
      by_contra! h
      exact ne (ext_local h)
    obtain ⟨X,hx,d⟩ := this
    exact ⟨_, ⟨coord v X,coord_mem hx,rfl⟩, d⟩
  have : f ∈ A.topologicalClosure := by
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A sep]
    exact trivial
  change f ∈ closure (span v : Set C(Space v,ℝ)) at this
  rwa [span_closed.closure_eq] at this

theorem continuousMap_induct (P : C(Space v,ℝ) → Prop)
    (coord : ∀ X, v.Local X → P (coord v X))
    (zero : P 0) (add : ∀ f g, P f → P g → P (f+g))
    (smul : ∀ (c : ℝ) f, P f → P (c • f))
    (closed : IsClosed {f | P f}) (f) : P f :=
  span_induct P coord zero add smul closed (mem_span f)

end Space
end OAI.NumberTheory.BSD.RADCOM.Coh.Place.Evaluation
