module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EvaluationRecovery.Readers
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EvaluationRecovery.Contraction
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.SlotRel

/-!
# Bridging graph relations

A convenient bookkeeping device: record pairs of
* corner graph tensor
* contracted jet vector in the head slot (after scaling).

This lets us transfer a relation on the graph tensor (scaled by the
graph multiplier) to the single obstruction space.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open _root_.AlgebraicGeometry Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d q n n' : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Board

variable {B : Board k d q} {A T : ℕ} {E : (B.D (q*A)).TB ι}

open Detection Function

variable {σ : Type} [DecidableEq σ]


namespace Readers

open Warp (Rest)
variable {J : Type} [Fintype J] [DecidableEq J]

variable (D : B.Readers A T E σ)
variable (G : Warp J q) (i : J) (t : Fin 3) (u : J → σ)
variable (m : ι → ℤ) (w : ℕ)

/-- Corner graph tensor and contracted vector. -/
def Bridge (X : (J → ι) → Band k (Mark d) (q*A) w) (y : ι → B.RJet A) : Prop :=
  ∃ z ∈ inside (G.merge m),
    tip (G.merge m) w z = X ∧
    ((B.pMu A T t)^2)^(Fintype.card (Rest i)) •
      Warp.contract i (fun j => D.read t (u j)) z = y

lemma bridge_graph (plain : G.Plain i)
    (z : J → ι → B.RJet A) (hz : ∀ j, z j ∈ inside m) :
    D.Bridge G i t u m w
      (G.bandGraph (fun j => tip m w (z j)))
      ((∏ j : Rest i, D.probe t (u j) ⬝ᵥ z j) • (G.act i ∘ z i)) := by
  refine ⟨G.graph z, G.graph_inside hz, G.tip_graph w hz, ?_⟩
  rw [G.contract_graph i _ plain, smul_smul]
  simp [probe, smul_dotProduct, Finset.prod_mul_distrib]

namespace Bridge

variable {D G i t u m w}

lemma sub {X Y x y}
    (hx : D.Bridge G i t u m w X x) (hy : D.Bridge G i t u m w Y y) :
    D.Bridge G i t u m w (X - Y) (x - y) := by
  obtain ⟨_,a,rfl,rfl⟩ := hx
  obtain ⟨_,b,rfl,rfl⟩ := hy
  exact ⟨_,sub_mem a b,map_sub _ _ _, by rw [map_sub, smul_sub]⟩

lemma sum {α : Type} [Fintype α] {X : α → _} {y : α → _}
    (h : ∀ a, D.Bridge G i t u m w (X a) (y a)) :
    D.Bridge G i t u m w (∑ a, X a) (∑ a, y a) := by
  choose z hz hx hy using h
  exact ⟨∑ a, z a,Submodule.sum_mem _ (fun a _ => hz a), by simp [hx],
    by simp only [map_sum, Finset.smul_sum, hy]⟩

variable [Panel.ExpansionLaw]

private lemma smer_prod {α : Type} (f : α → B.RJet A)
    (hf : ∀ i, f i ∈ B.smer (q*A) T) (p : Finset α) :
    ∏ i ∈ p, f i ∈ B.smer (q*A) (p.card * T) := by
  classical
  induction p using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, zero_mul, Panel.smer, pow_zero]
    exact B.one_mem_merLine
  | @insert a p ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_mul, one_mul, mul_comm (f a)]
    exact B.smer_mul ih (hf a)

/-- Transfer a corner relation to a jet obstruction. -/
lemma rel {X y} (b : D.Bridge G i t u m w X y)
    (F : (B.D (q*A)).TB ι) (r : ℕ) (hr : Fintype.card (Rest i) = r)
    (plain : G.Plain i) (low : ∀ j, 0 ≤ m j) (fit : Fits (G.merge m) (q*A) w)
    (mer : ∀ x ∈ B.mer (B.more T E), G.act i ∘ x ∈ B.mer (B.more (r*T) F))
    (test :
      Jet.paint w (((B.pMu A T t)^2)^r) • X ∈ G.rel (fun _ => B.slot T m w E)) :
    y ∈ B.vrel (B.more (r*(3*T)) F) := by
  obtain ⟨z,hz,rfl,rfl⟩ := b
  rw [hr, ← map_smul]
  have hor : Jet.Hor 0 (((B.pMu A T t)^2)^r) :=
    Jet.Bound.pow_zero (Jet.Bound.pow_zero (Jet.hor_mu ..) _) _
  rw [← tip_smul w hor hz] at test
  have member := B.mem_of_tip_mem_rel G (fun _ => E) T low fit (smul_inside hor hz) test
  suffices G.span (fun _ => B.mer (B.more T E)) ⊔ vertical ≤
      (B.vrel (B.more (r*(3*T)) F)).comap
        ((Warp.contract i (fun j => D.read t (u j))).restrictScalars k) from this member
  refine sup_le (G.span_le ?_) (fun _ hv =>
    Submodule.mem_comap.mpr (Submodule.mem_sup_right
      (Warp.contract_vertical i _ hv (fun _ => (D.sec_read ..).vert))))
  intro x hx
  apply Submodule.mem_comap.mpr
  apply Submodule.mem_sup_left
  rw [LinearMap.restrictScalars_apply, G.contract_graph i _ plain,
    show r*(3*T) = r*T + r*(T+T) by ring, ← B.rec_more_more]
  have scalar := smer_prod (fun j : Rest i => D.read t (u j) ⬝ᵥ x j)
    (fun j => B.mer_dot_more (D.sec_read t (u j)).mer (hx j)) Finset.univ
  rw [Finset.card_univ, hr] at scalar
  exact B.mer_smul scalar (mer _ (hx i))

end Bridge
end Readers
end Board
end OAI.AlgebraicGeometry.FunctionFieldBSD
