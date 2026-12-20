module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.GraphAux
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Generated
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Twist

/-!
# Full graph relation

The full graph projection applies Frobenius on the positive slot and
multiplies all slots. This is the graph in the last relation of `Recovery`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

open Module
open scoped TensorProduct

variable {k C ι : Type} [Field k] [CommRing C] [Algebra k C] {q : ℕ}

namespace Stage

variable (s : Stage k C q)

def fullProj : U k C q ι →ₗ[k] ((Pos q → ι) → C) :=
  LinearMap.pi (fun a => via fun i => (s.act i).toLinearMap.comp (LinearMap.proj (a i)))

lemma fullProj_word (v : Pos q → ι → C) : s.fullProj (word k v) = s.graph v := by
  funext
  rw [fullProj, LinearMap.pi_apply, via_word]
  rfl

lemma fullProj_box (P : Pos q → Submodule k (ι → C)) :
    (box P).map s.fullProj = s.graphSpan P := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine box_send _ hx ?_
    intro v hv
    rw [fullProj_word]
    exact Submodule.subset_span ⟨v, hv, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, box_mem hv, s.fullProj_word v⟩

include s in
lemma exists_neg : ∃ i : Pos q, i ≠ 0 := by
  exact ⟨⟨1, Nat.succ_lt_succ s.pos⟩, by simp⟩

lemma fullProj_surj [Fintype ι] : Function.Surjective (s.fullProj (ι := ι)) := by
  classical
  obtain ⟨i, hi⟩ := s.exists_neg
  apply surj_of_single
  intro a x
  let v : Pos q → ι → C := fun j => Pi.single (a j) (if j = i then x else 1)
  refine ⟨word k v, ?_⟩
  rw [fullProj_word]
  funext b
  by_cases e : b = a
  · subst b
    rw [Pi.single_eq_same, graph, Finset.prod_eq_single i]
    · simp [v, act, hi]
    · intro j _ hj; simp [v, hj]
    · simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp e
    rw [Pi.single_eq_of_ne e, graph]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [v, hj]

def fullR (S : Slots k C q ι) : Submodule k (U k C q ι) :=
  (s.graphRel S).comap s.fullProj

lemma ratio_fullR [FiniteDimensional k C] [Fintype ι] [Nonempty ι]
    (S : Slots k C q ι) :
    ratio ι (q+1) (finrank k (s.fullR S)) + s.graphDefect S =
      (finrank k C : ℝ)^(q+1) := by
  rw [← ratio_U (ι := ι), ← finrank_comap s.fullProj s.fullProj_surj (s.graphRel S),
    map_add]
  rfl

lemma fullProj_pick (a : Pos q → ι) (x : U k C q ι) (b) :
    s.fullProj (pick a x) b = s.fullProj x a := by
  induction x using word_induction with
  | word_case v =>
    rw [pick_word, fullProj_word, fullProj_word]
    rfl
  | add _ _ hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy, map_add, Pi.add_apply]

lemma fullProj_plug (v : Pos q → ι → C) (x : U k C q Unit) (a) :
    s.fullProj (plug v x) a = s.fullProj x (fun _ => ()) * s.graph v a := by
  induction x using word_induction with
  | word_case w =>
    rw [plug_word, fullProj_word, fullProj_word]
    simp [graph, Finset.prod_mul_distrib]
  | add _ _ hx hy => simp [hx, hy, add_mul]

lemma fullR_generated :
    Generated (fun t : Scene k C q => s.fullR t.S) := by
  have kp : Generated (fun _ : Scene k C q => LinearMap.ker s.fullProj) := by
    apply Generated.of_scalar (LinearMap.ker s.fullProj)
    · intro t x hx a
      rw [LinearMap.mem_ker]
      funext b
      rw [fullProj_pick, LinearMap.mem_ker.mp hx]; rfl
    · intro x hx t v
      rw [LinearMap.mem_ker]
      funext a
      rw [fullProj_plug, LinearMap.mem_ker.mp hx, Pi.zero_apply, zero_mul, Pi.zero_apply]
  apply (((Generated.tags (fun _ => .Hplus)).sup (Generated.tags (fun _ => .V))).sup kp).congr
  intro t
  rw [fullR, graphRel, ← fullProj_box, ← fullProj_box, ← Submodule.map_sup,
    Submodule.comap_map_eq]
  rfl

lemma fullProj_scale (c : Pos q → C) (x : U k C q ι) :
    s.fullProj (scale c x) = (∏ i, s.act i (c i)) • s.fullProj x := by
  induction x using word_induction with
  | word_case w =>
    rw [scale_word, fullProj_word, fullProj_word]
    funext
    simp [graph, Finset.prod_mul_distrib]
  | add _ _ hx hy => simp [hx, hy, smul_add]

lemma fullProj_twist (w : s.W ι) (a) :
    s.fullProj (s.twist Finset.univ w a) = s.fullProj (w a) := by
  have hf (i) (z) (x : U k C q ι) :
      s.fullProj (scale (s.factor i z) x) = s.act i (s.zeta z) • s.fullProj x := by
    rw [fullProj_scale, Finset.prod_eq_single i]
    · simp [factor]
    · intro j _ h; simp [factor, h]
    · simp
  obtain ⟨j, hj⟩ := s.exists_neg
  apply s.twist_cancel _ (· ≠ 0) j
  · intro i hi z x; simp [hf, act, hi, hj]
  · intro i hi z x
    have hz : s.zeta z ∈ s.J := by simpa using s.J_anti (s.wt_pos z) (s.zeta_mem z)
    simp [not_ne_iff.mp hi, hf, act, s.kill _ hz]
  · rw [← Finset.sum_filter, Finset.sum_congr rfl (g := fun _ => 1)]
    · simp [← Fintype.card_subtype]
    · intro i hi; simp [twPol, (Finset.mem_filter.mp hi).2]

lemma act_mem (i) {n : ℕ} {x : C} (hx : x ∈ s.J^n) : s.act i x ∈ s.J^n := by
  rw [act]; split
  · cases n with
    | zero => simp
    | succ n =>
      have h : x ∈ s.J := by simpa using s.J_anti (Nat.succ_pos n) hx
      rw [s.kill x h]; exact zero_mem _
  · exact hx

lemma fullProj_tail : s.tail (ι := ι) q ≤ LinearMap.ker s.fullProj := by
  apply s.tail_le
  intro m hm v hv
  rw [LinearMap.mem_ker, fullProj_word]
  funext a
  have h : s.graph v a ∈ s.J^q := by
    apply s.J_anti hm
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod (fun i _ => s.act_mem i (s.mem_fil.mp (hv i) (a i)))
  simpa [s.J_pow] using h

def fullScale (t : Pos q → s.Twist) (i : Pos q) : C := s.mu (t i)

lemma full_good {S : Slots k C q ι} (ok : ∀ i, TwistsOK s (S i)) (t) {x}
    (hx : x ∈ (box (fun i => (S i).H) ⊔ box (fun i => (S i).V)) ⊔ s.tail q) :
    scale (s.fullScale t) x ∈ s.fullR S := by
  suffices (box (fun i => (S i).H) ⊔ box (fun i => (S i).V)) ⊔ s.tail q ≤
      (s.fullR S).comap (scale (s.fullScale t)) from this hx
  refine sup_le (sup_le ?_ ?_) ?_
  · intro y hy
    rw [fullR, Submodule.mem_comap, Submodule.mem_comap]
    apply Submodule.mem_sup_left
    rw [← fullProj_box]
    exact ⟨_, scale_mem_box _ hy (fun i => (ok i).hor (t i)), rfl⟩
  · intro y hy
    rw [fullR, Submodule.mem_comap, Submodule.mem_comap]
    apply Submodule.mem_sup_right
    rw [← fullProj_box]
    exact ⟨_, scale_mem_box _ hy (fun i => (ok i).ver (t i)), rfl⟩
  · intro y hy
    rw [fullR, Submodule.mem_comap, Submodule.mem_comap, LinearMap.mem_ker.mp
      (s.fullProj_tail (s.scale_tail _ hy))]
    exact zero_mem _

lemma full_twist (S : Slots k C q ι) (t) (w : s.W ι) :
    scale (s.fullScale t) (s.twist Finset.univ w 0) ∈ s.fullR S ↔
      scale (s.fullScale t) (w 0) ∈ s.fullR S := by
  simp only [fullR, Submodule.mem_comap, fullProj_scale, fullProj_twist]

end Stage
end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection
