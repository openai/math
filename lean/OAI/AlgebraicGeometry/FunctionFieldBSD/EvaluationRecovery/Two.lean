module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EvaluationRecovery.Bridge
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EvaluationRecovery.Links

/-! The pair test yields links in both directions. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open _root_.AlgebraicGeometry Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d q n n' : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Board

variable {B : Board k d q} {A T : ℕ} {E : (B.D (q*A)).TB ι}

open Detection Function

variable {σ : Type} [DecidableEq σ] [Fintype σ]

namespace Readers

variable (D : B.Readers A T E σ)
variable (m : ι → ℤ) (w : ℕ)

omit [Fintype σ] in
lemma pair_terms (t a) {x y}
    (hx : x ∈ inside m) (hy : y ∈ inside m) :
    let X := Warp.pairReindex (pair (tip m w x) (tip m w y))
    D.Bridge (Warp.pair B.Q.pos) false t (fun _ => a) m w X
      ((D.probe t a ⬝ᵥ y) • x) ∧
    D.Bridge (Warp.pair B.Q.pos) true t (fun _ => a) m w X
      ((D.probe t a ⬝ᵥ x) • y) := by
  let z (b : Bool) := cond b y x
  have hz (b) : z b ∈ inside m := by cases b <;> assumption
  dsimp only
  have h (b) := D.bridge_graph (Warp.pair B.Q.pos) b t (fun _ => a) m w
    (fun _ _ => rfl) z hz
  constructor
  · specialize h false
    rw [← Warp.pairReindex_pair B.Q.pos, Fintype.prod_eq_single ⟨true, by decide⟩] at h
    · exact h
    · rintro ⟨(_ | _),_⟩ _ <;> contradiction
  · specialize h true
    rw [← Warp.pairReindex_pair B.Q.pos, Fintype.prod_eq_single ⟨false, by decide⟩] at h
    · exact h
    · rintro ⟨(_ | _),_⟩ _ <;> contradiction

variable [Panel.ExpansionLaw]

lemma pair_links
    (low : ∀ i, 0 ≤ m i) (fit : Fits ((Warp.pair B.Q.pos).merge m) (q*A) w)
    (x : B.OffJets ι A σ) (inbd : ∀ i a, x i a ∈ inside m)
    (test : ∀ i, i ≠ 0 → ∀ u t,
      (Jet.paint w (B.pMu A T t) * Jet.paint w (B.pMu A T t)) •
      ((∑ a, pair (tip m w (x 0 (omitAt 0 (update u i a)))) (D.label m w a)) -
        ∑ a, pair (D.label m w a) (tip m w (x i (omitAt i (update u 0 a))))) ∈
      pairRel (B.slot T m w E) (B.slot T m w E)) :
    D.Linked x := by
  intro i ne
  unfold Link
  rw [← forall_and]
  intro u
  rw [← forall_and]
  intro t
  let y a := x 0 (omitAt 0 (update u i a))
  let z a := x i (omitAt i (update u 0 a))
  let X :=
    (∑ a, Warp.pairReindex (pair (tip m w (y a)) (D.label m w a))) -
    ∑ a, Warp.pairReindex (pair (D.label m w a) (tip m w (z a)))
  have rel (head b V) (bridge : D.Bridge (Warp.pair B.Q.pos) head t (fun _ => b) m w X V) :
      V ∈ B.vrel (B.more (3*T) E) := by
    rw [← one_mul (3*T)]
    refine Bridge.rel bridge E 1 (by cases head <;> simp [Warp.Rest])
      (fun _ _ => rfl) low fit ?_ ?_
    · rw [one_mul]; exact fun _ => id
    · dsimp only [X]
      rw [pow_one, sq, Jet.paint_mul w (Jet.hor_mu ..) (Jet.hor_mu ..),
        ← map_sum, ← map_sum, ← map_sub, ← Warp.pairReindex_smul, ← Warp.map_pairRel]
      exact ⟨_,test i ne u t,rfl⟩
  have left b a := D.pair_terms m w t b (x := y a) (inbd _ _) (D.v_inside low a)
  have right b a := D.pair_terms m w t b (D.v_inside low a) (y := z a) (inbd _ _)
  constructor
  · have hx := rel false (u i) _ (Bridge.sub
      (Bridge.sum fun a => (left (u i) a).1)
      (Bridge.sum fun a => (right (u i) a).1))
    simpa [val, y, z, combine, ne, probe_v, ite_smul, pMu] using hx
  · have hx := rel true (u 0) _ (Bridge.sub
      (Bridge.sum fun a => (left (u 0) a).2)
      (Bridge.sum fun a => (right (u 0) a).2))
    simpa [val, y, z, combine, ne.symm, probe_v, ite_smul, pMu] using neg_mem hx

end Readers
end Board
end OAI.AlgebraicGeometry.FunctionFieldBSD
