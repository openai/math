module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Probe
import OAI.Probability.Langlands.CovarianceReindexing

/-!
# Chords on arbitrary ports
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN Probability.Langlands.Cov _root_.Filter Grant
open scoped Topology _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

open port
open scoped _root_.Matrix

variable {m n C z : Type} {s : m ↪ C} {t : n ↪ C} (h : Apart s t)

private lemma organize [Finite C] (a : Apart s t) :
    ∃ (z : Type) (_ : Fintype z) (e : (m ⊕ (n ⊕ z)) ≃ C),
      (∀ i, e (.inl i) = s i) ∧ ∀ j, e (.inr (.inl j)) = t j := by
  classical
  let f := Sum.elim (⇑s) (⇑t)
  have hf : Function.Injective f := by
    rintro (i|i) (j|j) e
    · exact congrArg _ (s.injective e)
    · exact (a i j e).elim
    · exact (a j i e.symm).elim
    · exact congrArg _ (t.injective e)
  let z := {i // i ∉ Set.range f}
  let e := (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl z)).trans
    (Equiv.Set.sumCompl (Set.range f))
  exact ⟨z,Fintype.ofFinite _, (Equiv.sumAssoc ..).symm.trans e,
    fun _ => rfl, fun _ => rfl⟩

variable (e : m ⊕ (n ⊕ z) ≃ C)
    (a : ∀ i, e (.inl i) = s i) (b : ∀ j, e (.inr (.inl j)) = t j)

variable [Fintype m] [Fintype n] [Fintype z] [Fintype C]

omit [Fintype C] in
include a b in private lemma string {X : Type} [AddCommGroup X] [Finite X]
    (f : Ribbon X m → Ribbon X n) (x : Ribbon X C) :
    Noise.lowerGate (fun y => Sum.elim (f y) (0 : Ribbon X z)) (unrub e.symm x) =
      unrub e.symm (stitch h f x) := by
  rw [Noise.lowerGate_apply]
  have u : ((unrub e.symm x) ∘ Sum.inl) = see s x :=
    funext fun i => congrArg x (a i)
  rw [u]
  funext k
  change Sum.elim (see s x) ((fun i => x (e (.inr i))) + _) k = stitch h f x (e k)
  rw [stitch_apply,Pi.add_apply]
  rcases k with i | (i | i)
  · rw [a,ins_off _ _ _ (fun j => (h i j).symm),add_zero]; rfl
  · simp only [Sum.elim_inl,Sum.elim_inr,Pi.add_apply,b,ins_at]
  · have g (j) : t j ≠ e (.inr (.inr i)) := by simp [← b]
    rw [ins_off _ _ _ g]
    rfl

private abbrev tail (z : Type) (A : Matrix n m ℂ) : Matrix (n ⊕ z) m ℂ :=
  Matrix.of (Sum.elim A 0)

variable [DecidableEq C]

set_option backward.isDefEq.respectTransparency.types false in
include a b in private lemma valve
    [DecidableEq m] [DecidableEq n] [DecidableEq z] (A : Matrix n m ℂ) :
    Frame.reindex e.symm (port.shear h A) = lower (tail z A) := by
  apply Units.ext
  ext (i|(i|i)) (j|(j|j)) <;>
    simp [port.val_shear, port.send_eq, Matrix.one_apply,
      Matrix.mul_apply, ← a, ← b, tail]

variable {g : Ground} {D : Hub} {r : ℝ} {I : Type} {p : Run I}

private lemma reHue [DecidableEq m] (f : C ≃ m)
    {Q : I → Point C} (q : Timbre p Q) :
    Timbre p (fun i => (Q i).reindex f) := by
  have u (P : Point C) : (P.reindex f).unit = Frame.reindex f P.unit := Units.ext rfl
  unfold Timbre Tame
  simp only [u, Safe, ← map_inv]
  exact ⟨budget_matrix.mpr (fun _ _ => q.1.entry _ _),budget_matrix.mpr (fun _ _ => q.2.entry _ _)⟩

lemma Budget.safe_port {U : UFrame I} {u : U.H ℝ}
    {A : I → Matrix n m ℂ} (c : Budget u A) :
    Safe u (fun i => port.shear h (A i)) := by
  have aux {B : I → Matrix n m ℂ} (d : Budget u B) :
      Budget u (fun i => (port.shear h (B i)).val) :=
    (Budget.const 1).add (((Budget.const (put ℂ t)).mmul d).mmul (.const _))
  exact ⟨aux c,aux c.neg⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma Tune.reed (T : Tune g D r) (l : C → ℕ)
    {A : I → Matrix n m ℂ} {f} (c : Chord D p (l ∘ s) (l ∘ t) A f)
    {Q} (q : Timbre p Q) :
    (sharp p).Pays fun i =>
      dist (sendBy (stitch h (f i)) (jazz g D l (p.k i) (Q i)))
        (jazz g D l (p.k i) (port.shear h (A i) • Q i)) := by
  classical
  obtain ⟨z,_,e,a,b⟩ := organize h
  have n : Chord D p ((l ∘ e) ∘ Sum.inl) ((l ∘ e) ∘ Sum.inr)
      (fun i => tail z (A i)) (fun i y => Sum.elim (f i y) 0) := by
    filter_upwards [c] with i hi
    obtain ⟨w,hw,hf⟩ := hi
    refine ⟨Sum.elim w 0, ?_, ?_⟩
    · rintro (j|j) u
      · simpa only [Function.comp_apply, a, b] using! hw j u
      · simpa [tail] using!
          show (sax D (p.k i)).Arrow _ _ 0 (fun x => 0 * x) from T.zero
    · rintro x (j|j)
      · exact hf ..
      · simp
  refine (T.chord (d := l ∘ e) (reHue e.symm q) n).congr (.of_forall fun i => ?_)
  dsimp only
  have back := fun x => T.reindex l (p.k i) x e.symm
  simp only [Equiv.symm_symm] at back
  rw [← valve h e a b, ← Point.reindex_smul, ← back, ← back]
  exact (clearFog _).trip_sq (stitch h (f i)) (Noise.lowerGate _).toEquiv
    (unrub e.symm) (unrub e.symm) _ _ (string h e a b _)


end OAI.NumberTheory.Langlands.BlochKato.Cal
