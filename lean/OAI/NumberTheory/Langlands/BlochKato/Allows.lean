module

public import OAI.NumberTheory.Langlands.BlochKato.Shape
public import OAI.NumberTheory.Langlands.BlochKato.Gesture
import OAI.NumberTheory.Langlands.BlochKato.Tilt.Slot
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-!
# Tilting as gesture

A `CanTilt` witness interpreted in any score model satisfying a flat rule
through each system of part coordinates. This is the bridge between SW E4
and rectangular transverse tilting X6.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato

open Lab Tilt
open scoped Classical RealInnerProductSpace

variable {M : Mesh} {A : Lab finiteKit} {m : Factors M}
    {p : Plan A M} {rate : Lab finiteKit → ℝ} {X J : Type} [Dist X] [Zero X]

private lemma dead (z : Tone A → X)
    (h : Gesture.Flat (rate ∘ p.L) (z ∘ Tone.ofParts p.p))
    (i : p.I) (hi : ¬ Nontrivial (p.L i)) :
    rate (p.L i) = 0 := by
  let e : p.I → ℝ := fun j => if j = i then 1 else 0
  have eq : (z ∘ Tone.ofParts p.p) e = (z ∘ Tone.ofParts p.p) 0 := by
    apply congrArg z
    apply Tone.ofParts_congr
    intro j hj
    change (if j = i then 1 else (0 : ℝ)) = 0
    exact ite_eq_right (by rintro rfl; exact hi hj)
  have d := h.sq e 0
  rw [eq, h.sq] at d
  simpa [e, apply_ite] using d.symm

variable [Fintype J] {x : J → Tone A} {final : M.Index → Tone A} {twice : ℝ}

private def Match (q : Parts A p.L) (x : p.I → ℝ) : Prop :=
  Tone.ofParts p.p x = Tone.ofParts q x ∧
  Tone.ofParts p.p (-x) = Tone.ofParts q (-x)

private lemma assemble (s : Slot p m J) (z : Tone A → X)
    (flat : ∀ q : Parts A p.L, Gesture.Flat (rate ∘ p.L) (z ∘ Tone.ofParts q))
    (hx : ∀ j, p.base (s.b j) = s.c j • x j)
    (q : Parts A p.L) (h : Curve M) (e : p.I → ℝ)
    (nonneg : ∀ k : M.Index, 0 ≤ h.eval k.val)
    (aim : ∀ k : M.Index, h.eval k.val ≠ 0 ∨ h.curv k ≠ 0 → Match q (p.post m k))
    (start : ∀ j, ⟪s.w j, h⟫ ≠ 0 → Match q (s.start j))
    (eq : ∀ k : M.Index, final k =
      if h.eval k.val = 0 then p.tone m k else
      Tone.ofParts q (p.post m k + h.eval k.val • e))
    (orth : ∀ i, ⟪p.diag i, e i • h⟫ = 0)
    (budget : p.normSq rate + (∑ i, rate (p.L i) * ‖e i • h‖ ^ 2) ≤ twice) :
    Gesture.Allows s.w (z ∘ x) (z ∘ final) twice := by
  let g : Gesture M X J :=
    { I := p.I
      weight := rate ∘ p.L
      front := z ∘ Tone.ofParts p.p
      back := z ∘ Tone.ofParts q
      start := s.start
      goal := p.goal m
      h := h
      echo := e }
  have hag {x} (hx : Match q x) : g.Agree x := ⟨congrArg z hx.1, congrArg z hx.2⟩
  have am (k) : g.aim k = p.post m k := funext fun i => p.eval_goal m i k
  refine ⟨g, ⟨flat _, flat _, nonneg, ?_, fun j hj => hag (start j hj)⟩, ?_, ?_, ?_⟩
  · intro k hk
    rw [am]
    exact hag (aim k hk)
  · exact funext fun j => congrArg z (s.ofParts_start j _ (hx j))
  · funext k
    rw [Gesture.final, am, Function.comp_apply, eq, apply_ite z]
    rfl
  apply le_of_eq_of_le _ budget
  rw [Plan.normSq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change rate (p.L i) *
    ‖p.goal m i + e i • h - ∑ j, s.start j i • s.w j‖ ^ 2 = _
  by_cases hi : Nontrivial (p.L i)
  · rw [add_sub_right_comm, s.net i, norm_add_sq_real, orth,
      Curve.pair_eq_inner, real_inner_self_eq_norm_sq]
    ring
  simp [dead z (flat _) i hi]

private lemma withRelay (s : Slot p m J) (z : Tone A → X)
    (flat : ∀ q : Parts A p.L, Gesture.Flat (rate ∘ p.L) (z ∘ Tone.ofParts q))
    (hx : ∀ j, p.base (s.b j) = s.c j • x j)
    (t : Relay p) (v : t.Valid m)
    (budget : p.normSq rate + t.normSq rate ≤ twice) :
    Gesture.Allows s.w (z ∘ x) (z ∘ t.tone m) twice := by
  obtain ⟨a, haa, ha⟩ : ∃ a : ℝ, a * a = 1 ∧ ∀ k : M.Index, 0 ≤ a * t.h.eval k.val := by
    rcases v.sign with h|h
    · exact ⟨1, by norm_num, by simpa using h⟩
    exact ⟨-1, by norm_num, by simpa using h⟩
  let h := a • t.h
  let e := fun i => if i = t.i₁ then a else 0
  have hit (i) : e i • h = if i = t.i₁ then t.h else 0 := by
    by_cases hi : i = t.i₁ <;> simp [h, e, hi, smul_smul, haa]
  have mat {x} (hx : x t.i₁ = x t.i₂) : Match t.after x :=
    ⟨v.swap _ hx, v.swap _ (by simpa using hx)⟩
  have off (k) (hk : ¬ t.r.thru k) : h.eval k.val = 0 := by simp [h, v.off k hk]
  refine assemble s z flat hx t.after h e (by simpa [h] using ha) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    apply mat (v.match_pair k ?_)
    by_contra hbad
    have curv := t.r.curv_eq_zero _ v.off v.stop hbad
    have curr : h.curv k = 0 := by simp [h, curv]
    simp [off k hbad, curr] at hk
  · intro j hj
    apply mat (s.start_zero j v ?_)
    intro bad
    exact hj (by simp [h, real_inner_smul_right, bad])
  · intro k
    rw [Relay.tone]
    split
    · rename_i hk
      have aux : (fun i => p.post m k i + if i = t.i₁ then t.h.eval k.val else 0) =
          p.post m k + h.eval k.val • e := by
        funext i
        have calc' := congrArg (·.eval k.val) (hit i)
        by_cases hi : i = t.i₁ <;> simpa [hi, mul_comm] using calc'.symm
      rw [aux]
      split
      · rename_i hz
        rw [hz, zero_smul, add_zero]
        exact (v.swap _ (v.match_pair k hk)).symm
      · rfl
    · rename_i hk
      rw [ite_eq_left (off k hk)]
  · intro i
    rw [hit]
    by_cases hi : i = t.i₁ <;> simp [hi, v.diag_orth]
  · simpa [hit, apply_ite, Relay.normSq, Curve.pair_eq_inner,
      real_inner_self_eq_norm_sq] using budget

lemma CanTilt.allows {base : Beam → Tone A}
    (h : CanTilt rate base m final twice) (z : Tone A → X)
    (flat : ∀ {I : Type} [Fintype I] {L : I → Lab finiteKit} (p : Parts A L),
      Gesture.Flat (rate ∘ L) (z ∘ Tone.ofParts p))
    {w : J → Curve M} {x : J → Tone A}
    (b : J → Beam) (hinj : Function.Injective b) (c : J → ℝ) (hc : ∀ j, 0 < c j)
    (hw : ∀ j (k : M.Index), (w j).eval k.val = c j * m (b j) k)
    (hx : ∀ j, base (b j) = c j • x j)
    (off : ∀ a, a ∉ Set.range b → base a = 0) :
    Gesture.Allows w (z ∘ x) (z ∘ final) twice := by
  obtain ⟨p, rfl, h⟩ := h
  let s : Slot p m J := ⟨b, hinj, c, hc, off, w, hw⟩
  rcases h with ⟨rfl, budget⟩|⟨t, v, rfl, budget⟩
  · refine assemble s z flat hx p.p 0 0 ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [Match, budget]
  · exact withRelay s z flat hx t v budget

end OAI.NumberTheory.Langlands.BlochKato
