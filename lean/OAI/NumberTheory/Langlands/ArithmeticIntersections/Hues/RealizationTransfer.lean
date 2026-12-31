module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Emit

/-!
# Upper length transfer under specialization.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Combinatorics.Langlands

open Filter Submodule
open scoped ENNReal

variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N]
variable {p : ℕ}

variable [Module S N] {σ : R →+* S}
variable {T P : Type} [CommRing T] [AddCommGroup P] [Module T P]
variable {I : Type} {τ : I → R →+* T}
variable {v : S → ℝ≥0∞} {w : T → ℝ≥0∞}
variable {α : M →ₛₗ[σ] N} {β : ∀ i, M →ₛₗ[τ i] P}

structure Transfer (p : ℕ) (v : S → ℝ≥0∞) (w : T → ℝ≥0∞)
    (l : Filter I) (α : M →ₛₗ[σ] N) (β : ∀ i, M →ₛₗ[τ i] P) : Prop where
  gv : Grav p v
  gw : Grav p w
  onto : Function.Surjective σ
  spread (x) : α x = 0 → ∀ᶠ i in l, β i x = 0
  fare (a) : ∀ᶠ i in l, w (τ i a) ≤ v (σ a)

def Upper (v : S → ℝ≥0∞) (w : T → ℝ≥0∞) (l : Filter I)
    (α : M →ₛₗ[σ] N) (β : ∀ i, M →ₛₗ[τ i] P) (X Y : Submodule R M) : Prop :=
  Ceiling l (fun i ↦ valGap w (emit (β i) Y) (emit (β i) X))
    (valGap v (emit α Y) (emit α X))

namespace Transfer

variable {l : Filter I} (h : Transfer p v w l α β)
variable {X Y Z : Submodule R M} {x : M}
include h

lemma zero (hle : Y ≤ X) : Upper v w l α β X Y := by
  unfold Upper
  simp_rw [h.gv.zero (emit_mono hle), h.gw.zero (emit_mono hle)]
  exact Ceiling.const _ _

lemma socle (hx : p • x ∈ X) : Upper v w l α β X (R ∙ x) := by
  intro c hc
  rw [emit_single, h.gv.socle (emit_p α hx)] at hc
  obtain ⟨b, hb⟩ := iInf_lt_iff.mp hc
  obtain ⟨hb, hbc⟩ := iInf_lt_iff.mp hb
  obtain ⟨a, rfl⟩ := h.onto b
  let : RingHomSurjective σ := ⟨h.onto⟩
  rw [emit_eq_map] at hb
  obtain ⟨y, hy, he⟩ := hb
  have rel : α (y - a • x) = 0 := by rw [map_sub, he, α.map_smulₛₗ, sub_self]
  filter_upwards [h.spread _ rel, h.fare a] with i hi hfare
  rw [map_sub, (β i).map_smulₛₗ, sub_eq_zero] at hi
  rw [emit_single, h.gw.socle (emit_p (β i) hx)]
  exact iInf_lt_iff.mpr ⟨τ i a, iInf_lt_iff.mpr ⟨hi ▸ mem_emit _ hy, hfare.trans_lt hbc⟩⟩

lemma split (le : Y ≤ Z) (hy : Upper v w l α β X Y) (hz : Upper v w l α β (Y ⊔ X) Z) :
    Upper v w l α β X Z := by
  unfold Upper
  simp_rw [h.gv.split (emit_mono le) (emit α X), h.gw.split (emit_mono le) (emit _ X), ← emit_sup]
  exact Ceiling.add hz hy

lemma infl (hz : Z ≤ X) (hy : Upper v w l α β X Y) : Upper v w l α β X (Y ⊔ Z) := by
  unfold Upper
  simp_rw [← h.gv.sup (emit α (Y ⊔ Z)) _, ← h.gw.sup (emit _ (Y ⊔ Z)) _, emit_sup,
    sup_assoc, sup_of_le_right (emit_mono hz), h.gv.sup, h.gw.sup]
  exact hy

lemma cyclic (n : ℕ) (hn : p^n • x ∈ X) : Upper v w l α β X (R ∙ x) := by
  induction n generalizing x with
  | zero =>
    apply h.zero
    apply (span_singleton_le_iff_mem ..).mpr
    simpa using hn
  | succ n ih =>
    rw [pow_succ, mul_smul] at hn
    apply h.split _ (ih hn)
    · exact h.socle (mem_sup_left (mem_span_singleton_self _))
    exact (span_singleton_le_iff_mem ..).mpr (nsmul_mem (mem_span_singleton_self x) _)

lemma upper (hk : ∀ x : M, ∃ n : ℕ, p^n • x = 0) (X : Submodule R M) (hy : Y.FG) :
    Upper v w l α β X Y := by
  induction Y, hy using fg_induction generalizing X with
  | singleton x =>
    obtain ⟨n, hn⟩ := hk x
    exact h.cyclic n (by rw [hn]; exact X.zero_mem)
  | sup _ _ _ _ ih₁ ih₂ =>
    exact h.split le_sup_right (ih₂ X) (h.infl le_sup_left (ih₁ _))

open scoped Topology

lemma tendsto
    (hk : ∀ x : M, ∃ n : ℕ, p^n • x = 0)
    (hm : (⊤ : Submodule R M).FG)
    (hfin : valGap v (emit α ⊤) ⊥ < ∞)
    (htot : ∀ i, valGap v (emit α ⊤) ⊥ ≤ valGap w (emit (β i) ⊤) ⊥)
    (hy : Y.FG) :
    Tendsto (fun i ↦ valGap w (emit (β i) Y) ⊥) l (𝓝 (valGap v (emit α Y) ⊥)) := by
  have h₁ := h.upper hk ⊥ hy
  unfold Upper at h₁
  simp_rw [emit_bot] at h₁
  refine h₁.tendsto (h.upper hk Y hm) ?_ (fun i ↦ ?_)
  · exact ((valGap_mono le_rfl bot_le).trans_lt hfin).ne
  rw [add_comm, h.gv.add bot_le (emit_mono le_top), add_comm,
      h.gw.add bot_le (emit_mono le_top)]
  exact htot i

end Transfer

lemma emit_le_gap {u : R → ℝ≥0∞} (gu : Grav p u) (gv : Grav p v)
    (hle : ∀ a, v (σ a) ≤ u a) (α : M →ₛₗ[σ] N)
    (hk : ∀ x : M, ∃ n : ℕ, p^n • x = 0)
    (X : Submodule R M) {Y : Submodule R M} (hy : Y.FG) :
    valGap v (emit α Y) (emit α X) ≤ valGap u Y X := by
  have t : Transfer p u v ⊤ (LinearMap.id : M →ₗ[R] M) (fun _ : Unit => α) :=
    ⟨gu, gv, fun _ ↦ ⟨_, rfl⟩,
      fun _ h ↦ .of_forall (fun _ ↦ (congrArg α h).trans (map_zero _)),
      fun _ ↦ .of_forall (fun _ ↦ hle _)⟩
  have h := t.upper hk X hy
  unfold Upper at h
  rw [emit_id, emit_id] at h
  exact Ceiling.le h
