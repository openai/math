module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Crown
public import OAI.NumberTheory.Langlands.UltraRealization.RecoveryTheory

/-!
# Crown lemmas

Basic passage results and reflection. Uses unscaled units.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open Cal
namespace Crown

variable {κ : Type} {E : κ → Type} {I : Type}
variable {U : UFrame I} {G : I → Grove E}
variable {Z : Crown U G} {a b c : Rack E}

lemma sees_rep (Z : Crown U G) (x : Z.g.X a) : Z.Sees (Z.rep a x) x :=
  (Z.view a).realizes_rep x

lemma Sees.dist_tends {x y : Z.g.X a} {u v} (hx : Z.Sees u x) (hy : Z.Sees v y) :
    Tendsto (fun i => dist (u i) (v i)) U.f (𝓝 (dist x y)) :=
  (hx.tendsto_dist hy).congr (fun _ => one_mul _)

lemma Sees.eq {x y : Z.g.X a} {u v} (hx : Z.Sees u x) (hy : Z.Sees v y)
    (e : ∀ᶠ i in U.f, u i = v i) : x = y :=
  dist_eq_zero.mp (tendsto_nhds_unique (hx.dist_tends hy)
    (tendsto_const_nhds.congr' (e.mono fun _ he => (dist_eq_zero.mpr he).symm)))

lemma Sees.of_close {x : Z.g.X a} {u v} (hx : Z.Sees u x)
    (e : Tendsto (fun i => dist (v i) (u i)) U.f (𝓝 0)) :
    Z.Sees v x :=
  hx.iff.mpr (e.congr (fun _ => (one_mul _).symm))

namespace Seed

variable {x : Z.g.X a}

lemma side_rec (h : Z.Seed) (a) (s) :
    (Z.view a).Recovers (side (Z.g.d a) s) (fun i => side ((G i).d a) s) 0 := by
  cases s
  · exact (h.recover _).h
  · exact (h.recover _).v

lemma tendsto_M (h : Z.Seed) {u} (hu : Z.Sees u x) (s) {t} (ht : 0 < t) :
    Tendsto (fun i => (side ((G i).d a) s).M t (u i)) U.f (𝓝 ((side (Z.g.d a) s).M t x)) := by
  simpa [view] using (h.side_rec a s).tendsto_M hu ht

lemma prox (h : Z.Seed) {u} (hu : Z.Sees u x) (s) {t} (ht : 0 < t) :
    Z.Sees (fun i => (side ((G i).d a) s).prox t (u i)) ((side (Z.g.d a) s).prox t x) :=
  (h.side_rec a s).realizes_prox hu ht

lemma tendsto_surplus (h : Z.Seed) {u} (hu : Z.Sees u x) {s t} (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun i => ((G i).d a).surplus s t (u i)) U.f (𝓝 ((Z.g.d a).surplus s t x)) := by
  simpa [view] using (h.recover a).tendsto_surplus hs ht hu

lemma tendsto_mix_M (h : Z.Seed) {u} (hu : Z.Sees u x) {s t v} (hs : 0 < s) (ht : 0 < t)
    (hv : 0 < v) :
    Tendsto (fun i => (((G i).d a).mix s t).M v (u i)) U.f
      (𝓝 (((Z.g.d a).mix s t).M v x)) := by
  simpa [view] using ((h.recover a).mix hs ht).tendsto_M hu hv

lemma upper (h : Z.Seed) {u} (hu : Z.Sees u x) (s) {p : I → ℝ} {r}
    (t : Tendsto p U.f (𝓝 r))
    (low : ∀ᶠ i in U.f, u i ∈ (side ((G i).d a) s).dom ∧ p i ≤ side ((G i).d a) s (u i)) :
    x ∈ (side (Z.g.d a) s).dom ∧ r ≤ side (Z.g.d a) s x :=
  (h.side_rec a s).upper hu t
    (by simpa only [UltraRealization.value,view,one_pow,one_mul,Pi.zero_apply,sub_zero] using low)

variable [U.CI]

lemma lift (h : Z.Seed) (s) (hx : x ∈ (side (Z.g.d a) s).dom) :
    ∃ u, Z.Sees u x ∧ (∀ᶠ i in U.f, u i ∈ (side ((G i).d a) s).dom) ∧
      Tendsto (fun i => side ((G i).d a) s (u i)) U.f (𝓝 (side (Z.g.d a) s x)) := by
  obtain ⟨u,l⟩ := (h.side_rec a s).exists_lift hx
  exact ⟨u,l.realizes,l.mem,
    by simpa only [UltraRealization.value,view,one_pow,one_mul,Pi.zero_apply,sub_zero] using l.tendsto⟩

lemma liftDom (h : Z.Seed) (hx : x ∈ (Z.g.d a).dom) :
    ∃ u, Z.Sees u x ∧ (∀ᶠ i in U.f, u i ∈ ((G i).d a).dom) ∧
      ∀ s, Tendsto (fun i => side ((G i).d a) s (u i)) U.f (𝓝 (side (Z.g.d a) s x)) := by
  obtain ⟨u,l⟩ := (h.recover a).exists_lift hx
  refine ⟨u,l.h.realizes,l.h.mem.and l.v.mem,?_⟩
  intro s
  cases s
  · simpa [UltraRealization.value,view,side] using l.h.tendsto
  · simpa [UltraRealization.value,view,side] using l.v.tendsto

end Seed

/-! ### Reflection -/

private lemma rec_swap {X : Type} {Y : I → Type} [MetricSpace X] [∀ i, MetricSpace (Y i)]
    [CAT0 X] [∀ i, CAT0 (Y i)] [CompleteSpace X] [∀ i, CompleteSpace (Y i)]
    {R : UltraRealization U X Y} {D : DegreePair X} {d : ∀ i, DegreePair (Y i)}
    (h : R.RecoversPair D d 0 0) :
    R.RecoversPair D.swap (fun i => (d i).swap) 0 0 := by
  refine ⟨h.v,h.h,?_⟩
  intro a b ha hb
  simpa only [Pi.zero_apply,mul_zero,add_zero] using
    ((h.mix hb ha).same (D.mix_swap a b).symm).same_stage
      (.of_forall fun i => ((d i).mix_swap a b).symm)

lemma Valid.orient {C} (h : Z.Valid C) (o : Bool) :
    (Z.orient o).Valid C := by
  cases o
  · exact h
  refine {
    dense := h.ready.flip.dense
    n_eq := h.n_eq
    recover := fun a => rec_swap (h.recover a)
    origin := h.origin
    full := ?_
    ready := h.ready.flip
    capped := h.capped.flip
    ins := h.ins
    drop := h.drop
  }
  intro a u K hu
  refine h.full a u K ?_
  filter_upwards [hu] with i hi
  refine ⟨⟨hi.1.2,hi.1.1⟩,hi.2.1,?_⟩
  rintro (_ | _)
  · exact hi.2.2 true
  · exact hi.2.2 false

/-! ### Approximation -/

/-- Closedness of a realizing image. Directed by positive tolerances at zero,
take approximants in the crown. Two-sided metric test yields a Cauchy filter. -/
lemma of_close {v}
    (h : ∀ ε : ℝ, 0 < ε → ∃ x : Z.g.X a,
      ∀ᶠ i in U.f, dist (Z.rep a x i) (v i) ≤ ε) :
    ∃ x : Z.g.X a, Z.Sees v x := by
  let : Nonempty (Z.g.X a) := ⟨Z.g.o a⟩
  choose! x hx using h
  have d {ε δ} (e : 0 < ε) (f : 0 < δ) : dist (x ε) (x δ) ≤ ε+δ := by
    apply le_of_tendsto (Z.tends a _ _)
    filter_upwards [hx ε e,hx δ f] with i hi hj
    rw [dist_comm] at hj
    exact (dist_triangle _ (v i) _).trans (add_le_add hi hj)
  have cx : Cauchy (map x (𝓝[>] (0:ℝ))) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε e => ⟨x '' Set.Ioo 0 (ε/2),
      image_mem_map (Ioo_mem_nhdsGT (half_pos e)),?_⟩⟩
    rintro _ ⟨a,⟨ha,hb⟩,rfl⟩ _ ⟨b,⟨hc,hd⟩,rfl⟩
    exact (d ha hc).trans_lt (by linarith)
  obtain ⟨y,hy⟩ := CompleteSpace.complete cx
  use y
  have : Tendsto (fun i => dist (v i) (Z.rep a y i)) U.f (𝓝 0) := by
    refine tendsto_order.2 ⟨fun _ h => .of_forall fun _ => h.trans_le dist_nonneg, ?_⟩
    intro ε e
    obtain ⟨δ,hδ,hd,dd⟩ : ∃ δ, 0 < δ ∧ δ < ε/2 ∧ dist (x δ) y < ε/2 := by
      apply Eventually.exists (f := 𝓝[>] (0:ℝ))
      filter_upwards [Ioo_mem_nhdsGT (half_pos e), Metric.tendsto_nhds.mp hy _ (half_pos e)]
        with _ h hd using ⟨h.1,h.2,hd⟩
    filter_upwards [hx δ hδ,(Z.tends a (x δ) y).eventually_le_const dd] with i hi hj
    rw [dist_comm] at hi
    exact (dist_triangle _ _ _).trans_lt ((add_le_add hi hj).trans_lt (by linarith))
  exact this.congr (fun _ => (one_mul _).symm)

end Crown
end OAI.NumberTheory.Langlands.BlochKato.SR
