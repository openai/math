module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.NoFork
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.LimitGeometry

-- Reuse substantial hull construction (private 'terms'),
-- not the public version with heavier prerequisites (TensorPrice.Laws).
import all OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic

/-!
# Complete hull and limits

Uses Cube.Geodesic (last step modified to not require Laws)
and CAT.UL. Use pointed limit to get both complete and
extension from any starting price; no iteration needed.
-/

public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing

open OAI.NumberTheory.Transcendence

open Tensor WireGeometry
open Schanuel TensorPrice CAT
open Filter Topology
open scoped Classical

variable {K S T I J : Type} [Field K]

lemma tendsto_move {A : I → Type} (p : ∀ i, Price K (A i))
    (x : Obj K S) {l : Filter I} (f g : ∀ i, S → A i) {b : ℝ}
    (h : Tendsto (fun i => (p i).pull (f i) x) l (𝓝 b))
    (hg : ∀ s, Tendsto (fun i => (p i).d (f i s) (g i s)) l (𝓝 0)) :
    Tendsto (fun i => (p i).pull (g i) x) l (𝓝 b) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  let t := r.lay.finite_supp.toFinset
  have u : Tendsto (fun i => (∑ s ∈ t, (p i).d (f i s) (g i s)) * bits r.X) l (𝓝 0) := by
    simpa using (tendsto_finsetSum t (fun s _ => hg s)).mul_const (bits r.X)
  refine h.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (.of_forall fun i => ?_) u)
  rw [Real.dist_eq,abs_sub_le_iff]
  have k := (p i).move r t (by simp [t])
  refine ⟨sub_le_iff_le_add'.mpr (k _ _), sub_le_iff_le_add'.mpr ((k _ (f i)).trans_eq ?_)⟩
  simp only [Price.pull_apply,(p i).d_symm]

lemma tendsto_place (p : Price K T) (x : Obj K S) {l : Filter I}
    (f : I → S → T) (g : S → T)
    (hg : ∀ s, Tendsto (fun i => p.d (f i s) (g s)) l (𝓝 0)) :
    Tendsto (fun i => p.pull (f i) x) l (𝓝 (p.pull g x)) :=
  tendsto_move (fun _ => p) x (fun _ => g) f tendsto_const_nhds
    (fun s => (hg s).congr (fun _ => p.d_symm ..))

/-- Price limit with a chosen representing family. -/
lemma systemLimit (u : Ultrafilter I) {A : I → Type}
    (p : ∀ i, Price K (A i)) (f : ∀ i, S → A i)
    (d : S → S → ℝ)
    (h : ∀ a b, Tendsto (fun i => (p i).d (f i a) (f i b)) u (𝓝 (d a b))) :
    ∃ q : Price K S, q.d = d ∧
      ∀ {J : Type} (x : Obj K J) (g : J → S) (k : ∀ i, J → A i),
        (∀ j, Tendsto (fun i => (p i).d (f i (g j)) (k i j)) u (𝓝 0)) →
        Tendsto (fun i => (p i).pull (k i) x) u (𝓝 (q.pull g x)) := by
  simp_rw [← Price.d_pull] at h
  obtain ⟨q,tq⟩ := Price.ultralimit (fun a b => d a b + 1)
    (fun i => (p i).pull (f i)) u (fun a b => h a b (ge_mem_nhds (lt_add_one _)))
  refine ⟨q,funext fun a => funext fun b => ?_,?_⟩
  · exact tendsto_nhds_unique (((Price.continuous_d a b).tendsto q).comp tq) (h a b)
  · intro J x g k hk
    refine tendsto_move p x (fun i => f i ∘ g) _ ?_ hk
    simp_rw [Price.pull_comp]
    exact ((Price.continuous_eval (Obj.map g x)).tendsto q).comp tq

lemma extendDense [MetricSpace T] (p : Price K S) (e : S → T)
    (he : DenseRange e) (hd : ∀ a b, dist (e a) (e b) = p.d a b) :
    ∃ q : Price K T, q.d = dist ∧ q.pull e = p := by
  have (a : T) : ∃ f : ℕ → S, Tendsto (fun n => e (f n)) (hyperfilter ℕ) (𝓝 a) := by
    obtain ⟨g,hg,t⟩ := mem_closure_iff_seq_limit.mp (he a)
    choose f eq using hg
    rw [← funext eq] at t
    exact ⟨f,t.mono_left Nat.hyperfilter_le_atTop⟩
  choose f h using this
  obtain ⟨q,d,tq⟩ := systemLimit (hyperfilter ℕ) (fun _ => p)
    (fun n a => f a n) dist (fun a b => by simp_rw [← hd]; exact (h a).dist (h b))
  refine ⟨q,d,Price.ext fun x => ?_⟩
  refine tendsto_nhds_unique (tq x e (fun _ => id) (fun j => ?_)) ?_
  · simp_rw [← hd]
    exact tendsto_iff_dist_tendsto_zero.mp (h (e j))
  · simpa only [Price.pull_apply,Obj.map_id] using tendsto_const_nhds

lemma ul (u : Ultrafilter I) {A : I → Type} [∀ i, MetricSpace (A i)]
    (o : ∀ i, A i) (p : ∀ i, Price K (A i))
    (hd : ∀ i, (p i).d = dist) :
    ∃ q : Price K (UL u o), q.d = dist ∧
      ∀ {J : Type} (x : Obj K J) (k : ∀ i, J → A i) (g : J → UL u o),
        (∀ j, UL.Lim (fun i => k i j) (g j)) →
        Tendsto (fun i => (p i).pull (k i) x) u (𝓝 (q.pull g x)) := by
  obtain ⟨q,d,tq⟩ := systemLimit u p (fun i (a : UL u o) => a.rep i) dist
    (fun a b => by simp_rw [hd]; exact a.lim_rep.dist b.lim_rep)
  exact ⟨q,d, fun x k g h => tq x g k
    (fun j => by simp_rw [hd]; simpa using (g j).lim_rep.dist (h j))⟩

attribute [local instance] geometry

private lemma finiteHull [Finite S] [Nonempty S] (p : Price K S) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CAT.Space X)
      (p' : Price K X) (f : S → X), p'.d = dist ∧ p'.pull f = p := by
  obtain ⟨q,he,h⟩ := Cube.Geodesic.terms p
  obtain ⟨X,_,f,r,d,surj,rfl⟩ := PlacementMetric.separate q
  have b : CAT.Space X := Cube.Geodesic.space_of_segments r d (by
    intro x y t
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨y,rfl⟩ := surj y
    refine ⟨f (.join x y t),?_⟩
    have k : Between (r.pull f).d x y (.join x y t) t := h (.join x y t)
    simpa only [Between,Price.d_pull,d] using k)
  exact ⟨X,_,b,r,f ∘ Cube.Geodesic.Term.leaf,d, by rw [Price.pull_comp,he]⟩

private lemma approximate [Nonempty S] (p : Price K S) (s : Finset S) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CAT.Space X)
      (p' : Price K X) (f : S → X), p'.d = dist ∧
      ∀ x : Obj K S, x.supp ⊆ s → p'.pull f x = p x := by
  let i : Option s → S := fun a => a.elim Classical.ofNonempty Subtype.val
  let g : S → Option s := fun a => if h : a ∈ s then some ⟨a,h⟩ else none
  have h : Set.EqOn (i ∘ g) id s := fun _ ha => by simp [i,g,Finset.mem_coe.mp ha]
  obtain ⟨X,_,_,r,f,d,e⟩ := finiteHull (p.pull i)
  refine ⟨X,_,inferInstance,r,f ∘ g,d, fun x hx => ?_⟩
  rw [Price.pull_comp,e,← Price.pull_comp,Price.pull_apply,
    Obj.map_congr (h.mono hx),Obj.map_id]

theorem hull (p : Price K S) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (_ : CAT.Space X)
      (r : Price K X) (f : S → X), r.d = dist ∧ r.pull f = p := by
  cases isEmpty_or_nonempty S
  · refine ⟨Empty,inferInstance,inferInstance,⟨by simp⟩,0,isEmptyElim,funext fun a => isEmptyElim a,?_⟩
    exact Price.ext fun x => (p.empty_sites x).symm
  let l : Filter (Finset S × ℕ) := atTop ×ˢ atTop
  let u := Ultrafilter.of l
  have hu : (u : Filter _) ≤ l := Ultrafilter.of_le l
  have : UL.Free u := ⟨Prod.snd,tendsto_snd.mono_left hu⟩
  choose X met cat r f d e using fun i : Finset S × ℕ => approximate p i.1
  have ev (x) : Tendsto (fun i => (r i).pull (f i) x) u (𝓝 (p x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_fst.mono_left hu).eventually
      (eventually_ge_atTop x.finite_supp.toFinset)] with i hi
    exact (e i x ((by simp : x.supp ⊆ (↑x.finite_supp.toFinset : Set S)).trans hi)).symm
  have near (a b) : UL.Near u (fun i => f i a) (fun i => f i b) := by
    apply UL.Near.of_tendsto (a := p.d a b)
    simp_rw [← d,← Price.d_pull]
    exact ev _
  let o : S := Classical.ofNonempty
  obtain ⟨q,hq,tq⟩ := ul u (fun i => f i o) r d
  refine ⟨_,inferInstance,inferInstance,inferInstance,q,fun a => (near a o).pt,hq,Price.ext fun x => ?_⟩
  exact tendsto_nhds_unique (tq x f _ (fun a => (near a o).lim_pt)) (ev x)

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Crossing
