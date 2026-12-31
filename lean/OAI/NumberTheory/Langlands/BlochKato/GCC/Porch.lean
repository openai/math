module

public import Mathlib.Analysis.Normed.Field.Basic
public import OAI.NumberTheory.Langlands.OpenNumberField
import OAI.NumberTheory.Langlands.BlochKato.GCC.Absolute
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
Roots near one and passing to open subgroups.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

open Filter Topology

namespace Porch

variable {k : Type} [NontriviallyNormedField k] [IsAlgClosed k] {d : ℕ}

open Polynomial

omit [IsAlgClosed k] in
private lemma bound (x : k) (s : Multiset k) (h : ∀ y ∈ s, ‖1 - x‖ ≤ ‖1 - y‖) :
    ‖1 - x‖ ^ s.card ≤ ‖(s.map (1 - ·)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact mul_le_mul (h y (by simp)) (ih (fun z hz => h z (by simp [hz])))
      (by positivity) (norm_nonneg _)

private lemma best (hd : 0 < d) (a : k) :
    ∃ x, x ^ d = a ∧ ‖1 - x‖ ^ d ≤ ‖1 - a‖ := by
  classical
  let P := X ^ d - C a
  have m : P.Monic := monic_X_pow_sub_C _ hd.ne'
  have e : P.roots.card = d :=
    (IsAlgClosed.splits P).natDegree_eq_card_roots.symm.trans natDegree_X_pow_sub_C
  have hs : P.roots.toFinset.Nonempty := by simpa [← Multiset.card_pos, e]
  obtain ⟨x, hx, h⟩ := Finset.exists_min_image _ (‖1 - ·‖) hs
  refine ⟨x, ?_, ?_⟩
  · have he : P.eval x = 0 := (mem_roots m.ne_zero).mp (Multiset.mem_toFinset.mp hx)
    simpa [P, sub_eq_zero] using he
  · rw [show 1 - a = P.eval 1 from by simp [P],
        (IsAlgClosed.splits P).eval_eq_prod_roots_of_monic m, ← e]
    exact bound _ _ (fun y hy => h y (Multiset.mem_toFinset.mpr hy))

lemma sprout (hd : 0 < d) :
    ∃ f : k → k, (∀ x, f x ^ d = x) ∧ Tendsto f (𝓝 1) (𝓝 1) ∧ f 1 = 1 := by
  choose f hf h using best (k := k) hd
  have ht : Tendsto f (𝓝 1) (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [Metric.ball_mem_nhds (1 : k) (pow_pos he d)] with x hx
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hx
    rw [dist_comm, dist_eq_norm]
    exact lt_of_not_ge fun hx' => ((h x).trans_lt hx).not_ge (pow_le_pow_left₀ he.le hx' _)
  exact ⟨f, hf, ht,
    tendsto_nhds_unique tendsto_const_nhds (ht.comp (tendsto_const_nhds (f := 𝓝 (1 : k))))⟩

/- Near one the power map separates. -/
omit [IsAlgClosed k] in
lemma separate {S : Type} {l : Filter S} {f g : S → k} (hd : 0 < d)
    (hf : Tendsto f l (𝓝 1)) (hg : Tendsto g l (𝓝 1)) :
    ∀ᶠ s in l, f s ^ d = g s ^ d → f s = g s := by
  classical
  let P : k[X] := X ^ d - C 1
  let r : Set k := ↑P.roots.toFinset
  have hnr : IsClosed (r \ {1}) := (P.roots.toFinset.finite_toSet.sdiff).isClosed
  have ht : Tendsto (fun s => f s / g s) l (𝓝 1) := by simpa using! hf.div hg one_ne_zero
  filter_upwards [ht (hnr.isOpen_compl.mem_nhds (by simp)), hg.eventually_ne one_ne_zero]
    with s hs n e
  have hr : f s / g s ∈ r :=
    Multiset.mem_toFinset.mpr ((mem_roots (monic_X_pow_sub_C 1 hd.ne').ne_zero).mpr (by
    simp [IsRoot.def, div_pow, e, n]))
  exact (div_eq_one_iff_eq n).mp (by by_contra h; exact hs ⟨hr, h⟩)

variable {F : Type} [Field F] [NumberField F]

lemma pass {P : AbsGal F → AbsGal F → Prop} (h : ∀ᶠ t in 𝓝 (1, 1), P t.1 t.2) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (f : ClosureHom F E),
      ∀ x y, P (f.galMap x) (f.galMap y) := by
  obtain ⟨u, hu, v, hv, sub⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨w, le, o, m⟩ := mem_nhds_iff.mp (inter_mem hu hv)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  obtain ⟨E, _, _, f, e⟩ := exists_range U.toOpenSubgroup.toSubgroup U.toOpenSubgroup.isOpen
  have atU x : f.galMap x ∈ u ∩ v := by
    apply le
    apply hU
    change _ ∈ U.toOpenSubgroup.toSubgroup
    rw [← e]; exact ⟨_, rfl⟩
  exact ⟨E, _, inferInstance, f, fun x y => sub (a := (_, _)) ⟨(atU x).1, (atU y).2⟩⟩

lemma root_char (hd : 0 < d) (χ : AbsGal F →* k) (hc : Continuous χ) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (f : ClosureHom F E)
      (ψ : AbsGal E →* k), Continuous ψ ∧ ψ ^ d = χ.comp f.galMap.toMonoidHom ∧
      ∀ g, χ (f.galMap g) = 1 → ψ g = 1 := by
  obtain ⟨r, hr, ht, h1⟩ := sprout (k := k) hd
  let c g := r (χ g)
  have h : Tendsto c (𝓝 1) (𝓝 1) := ht.comp (by simpa using hc.tendsto 1)
  have hm : ∀ᶠ t in 𝓝 (1, 1), c (t.1 * t.2) = c t.1 * c t.2 := by
    have ht' : Tendsto (fun t => c (t.1 * t.2)) (𝓝 (1, 1)) (𝓝 1) :=
      h.comp (by simpa using! (continuous_fst.mul continuous_snd).tendsto ((1 : AbsGal F), 1))
    have hs : Tendsto (fun t => c t.1 * c t.2) (𝓝 (1, 1)) (𝓝 1) := by
      simpa using! (h.comp (continuous_fst.tendsto (1, 1))).mul (h.comp (continuous_snd.tendsto _))
    filter_upwards [separate hd ht' hs] with _ hh
    exact hh (by rw [mul_pow]; simp [c, hr])
  obtain ⟨E, _, _, f, m⟩ := pass (P := fun x y => c (x * y) = c x * c y) hm
  let ψ : AbsGal E →* k := {
    toFun := fun x => c (f.galMap x)
    map_one' := by simp [c, h1]
    map_mul' := by intros; rw [map_mul, m]}
  refine ⟨E, _, inferInstance, f, ψ, continuous_of_continuousAt_one ψ ?_,
    MonoidHom.ext (fun _ => hr _), fun g hg => ?_⟩
  · rw [ContinuousAt, map_one]
    exact h.comp (by simpa using f.galMap.continuous.tendsto 1)
  · exact (congrArg r hg).trans h1

end Porch
end OAI.NumberTheory.Langlands.BlochKato.GCC
