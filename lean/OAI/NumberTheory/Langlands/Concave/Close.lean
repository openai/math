module

public import OAI.NumberTheory.Langlands.Concave.Pick
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Hypograph relaxation

Take a set of scores earned on points. Close it downwards and topologically.
The resulting closed hypograph gives a `Concave` function via `closeAt`,
assuming growth bounds, approximate interpolation and a point of finiteness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Concave

variable {X : Type*} [PseudoMetricSpace X]

/-- Hypograph relaxation. -/
def relax (S : Set (X × ℝ)) : Set (X × ℝ) :=
  closure {p | ∃ c, (p.1, c) ∈ S ∧ p.2 ≤ c}

/-- Sufficient conditions for relaxation yielding a Concave function
finite at the specified point. -/
structure CanClose (o : X) (S : Set (X × ℝ)) : Prop where
  hit : ∃ c, (o, c) ∈ relax S
  bdd : ∃ A B : ℝ, ∀ ⦃x r⦄, (x, r) ∈ S → r ≤ A * dist x o + B
  convex : ∀ ⦃x r y s⦄, (x, r) ∈ S → (y, s) ∈ S → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
    (interp x y t, (1 - t) * r + t * s) ∈ relax S

/-- Hypograph relaxation, finite at o. -/
def closeAt (o : X) (S : Set (X × ℝ)) : Concave X :=
  pickAt o fun f => ∀ x r, (x, r) ∈ relax S ↔ x ∈ f.dom ∧ r ≤ f x

lemma closeAt_mem (o : X) (S : Set (X × ℝ)) : o ∈ (closeAt o S).dom := pickAt_mem _ _

lemma isClosed_relax {S : Set (X × ℝ)} : IsClosed (relax S) := isClosed_closure

variable {S : Set (X × ℝ)} {x y o : X} {r s t : ℝ}

lemma subset_relax : S ⊆ relax S := fun _ hp => subset_closure ⟨_, hp, le_rfl⟩

lemma mem_relax :
    (x, r) ∈ relax S ↔ ∀ ε > 0, ∃ y c, (y, c) ∈ S ∧ dist x y < ε ∧ r - ε < c := by
  simp only [relax, Metric.mem_closure_iff, Set.mem_ofPred_eq, Prod.dist_eq,
    max_lt_iff, Real.dist_eq, abs_lt]
  refine forall₂_congr fun ε hε => ⟨?_, ?_⟩
  · rintro ⟨⟨y, d⟩, ⟨c, hc, dc⟩, dy, -, dr⟩
    exact ⟨y, c, hc, dy, (sub_lt_comm.mp dr).trans_le dc⟩
  · rintro ⟨y, c, hc, dy, rc⟩
    refine ⟨(y, min r c), ⟨c, hc, min_le_right ..⟩, dy, ?_, ?_⟩
    · exact (neg_neg_of_pos hε).trans_le (sub_nonneg.mpr (min_le_left ..))
    · exact sub_lt_comm.mp (lt_min (sub_lt_self _ hε) rc)

lemma relax_down (h : (x, r) ∈ relax S) (le : s ≤ r) : (x, s) ∈ relax S :=
  mem_relax.mpr fun ε hε =>
    let ⟨y, c, hc, dy, rc⟩ := mem_relax.mp h ε hε
    ⟨y, c, hc, dy, (sub_le_sub_right le _).trans_lt rc⟩

lemma relax_minimal {T : Set (X × ℝ)} (h : S ⊆ T) (hc : IsClosed T)
    (hd : ∀ ⦃x r s⦄, (x, r) ∈ T → s ≤ r → (x, s) ∈ T) : relax S ⊆ T :=
  closure_minimal (fun _ ⟨_, hp, le⟩ => hd (h hp) le) hc

lemma le_of_relax {f : X → ℝ} (hf : Continuous f)
    (h : ∀ ⦃x r⦄, (x, r) ∈ S → r ≤ f x) (hp : (x, r) ∈ relax S) : r ≤ f x :=
  relax_minimal (T := {p | p.2 ≤ f p.1}) (fun _ a => h a)
    (isClosed_le continuous_snd (hf.comp continuous_fst))
    (fun _ _ _ a b => b.trans a) hp

variable [CAT0 X]

lemma CanClose.interp_mem (h : CanClose o S) (hx : (x, r) ∈ relax S) (hy : (y, s) ∈ relax S)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : (interp x y t, (1 - t) * r + t * s) ∈ relax S := by
  let F (p : (X × ℝ) × (X × ℝ)) :=
    (interp p.1.1 p.2.1 t, (1 - t) * p.1.2 + t * p.2.2)
  have hp : ((x, r), (y, s)) ∈ relax S ×ˢ relax S := ⟨hx, hy⟩
  rw [relax, ← closure_prod_eq] at hp
  have Fc : Continuous F := by unfold F; fun_prop
  change ((x, r), (y, s)) ∈ F ⁻¹' relax S
  refine closure_minimal ?_ (isClosed_relax.preimage Fc) hp
  rintro p ⟨⟨_, ha, hpa⟩, _, hb, hpb⟩
  exact relax_down (h.convex ha hb ht ht') (by gcongr)

lemma CanClose.spec (h : CanClose o S) :
    (x, r) ∈ relax S ↔ x ∈ (closeAt o S).dom ∧ r ≤ closeAt o S x := by
  refine pickAt_spec o (P := fun f => ∀ x r, (x, r) ∈ relax S ↔ x ∈ f.dom ∧ r ≤ f x) ?_ x r
  let s (x : X) := {a | (x, a) ∈ relax S}
  have b (x) : BddAbove (s x) := by
    obtain ⟨_, _, hb⟩ := h.bdd
    exact ⟨_, fun _ ha => le_of_relax (by fun_prop) hb ha⟩
  have m (x) (hx : (s x).Nonempty) : sSup (s x) ∈ s x :=
    (isClosed_relax.preimage (continuous_const.prodMk continuous_id)).csSup_mem hx (b x)
  have ok (x r) : (x, r) ∈ relax S ↔ (s x).Nonempty ∧ r ≤ sSup (s x) :=
    ⟨fun hr => ⟨⟨r, hr⟩, le_csSup (b x) hr⟩, fun ⟨hx, hr⟩ => relax_down (m x hx) hr⟩
  refine ⟨⟨{x | (s x).Nonempty}, fun x => sSup (s x), ⟨_, h.hit⟩, ⟨?_, ?_⟩, ?_⟩, h.hit, ok⟩
  · exact fun x hx y hy _ ht hu => ⟨_, h.interp_mem (m x hx) (m y hy) ht hu⟩
  · exact fun x hx y hy _ ht hu => le_csSup (b _) (h.interp_mem (m x hx) (m y hy) ht hu)
  · intro a
    convert isClosed_relax (S := S) |>.preimage (continuous_id.prodMk (continuous_const (y := a)))
    exact Set.ext fun x => (ok x a).symm

lemma CanClose.earn (h : CanClose o S) (hx : (x, r) ∈ S) :
    x ∈ (closeAt o S).dom ∧ r ≤ closeAt o S x := h.spec.mp (subset_relax hx)

lemma CanClose.approx (h : CanClose o S) (hx : x ∈ (closeAt o S).dom) {ε : ℝ} (hε : 0 < ε) :
    ∃ y c, (y, c) ∈ S ∧ dist x y < ε ∧ closeAt o S x - ε < c :=
  mem_relax.mp (h.spec.mpr ⟨hx, le_rfl⟩) ε hε

end OAI.NumberTheory.Langlands.Concave
