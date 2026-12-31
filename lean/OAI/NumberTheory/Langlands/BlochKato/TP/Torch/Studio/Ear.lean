module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Chorus

/-!
When the source has finite carriers, a tune comes from a pointwise map with tiny defect.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis Filter Topology

variable {g : ℕ} {i j : Pool} {X Y : ℕ → Type}
variable [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]

def Sounds (f : ∀ n, X n → Y n) (t : Tune (chorus g X) (chorus g Y)) : Prop :=
  ∀ {i} (x : Run i X), t.atI (sing g x) = sing g (alter f x)

variable {f f' : ∀ n, X n → Y n} {s t : Tune (chorus g X) (chorus g Y)}

lemma Sounds.ok (h : Sounds f t) : VoiceOK g f := by
  intro i x y
  rw [← h, ← h, ← h, map_add, map_add]

lemma VoiceOK.sounds (h : VoiceOK g f) : Sounds f h.tune := h.sing

lemma Sounds.add (h : Sounds f s) (h' : Sounds f' t) :
    Sounds (f + f') (s + t) := by
  intro i x
  change s.atI _ + t.atI _ = _
  rw [h,h', ← map_add]
  rfl

lemma Sounds.comp (h : Sounds f t) {Z : ℕ → Type} [∀ n, AddCommGroup (Z n)]
    {k : ∀ n, Z n → X n} {u : Tune (chorus g Z) (chorus g X)} (h' : Sounds k u) :
    Sounds (fun n => f n ∘ k n) (t.comp u) := by
  intro i x
  change t.atI (u.atI _) = _
  rw [h', h]
  rfl

variable [∀ n, Finite (X n)]

abbrev runPool (X : ℕ → Type) [∀ n, Nonempty (X n)] [∀ n, Finite (X n)] : Pool := ⟨X⟩

abbrev taut (X : ℕ → Type) [∀ n, Nonempty (X n)] [∀ n, Finite (X n)] :
    Run (runPool X) X := fun _ => id
lemma Tune.sounded (t : Tune (chorus g X) (chorus g Y)) : ∃ f, Sounds f t := by
  obtain ⟨f,h⟩ := sing_onto (t.atI (sing g (taut X)))
  refine ⟨f, fun {i} x => ?_⟩
  change t.atI ((chorus g X).play x (sing g (taut X))) = _
  rw [t.play, ← h]
  rfl

lemma Sounds.low (h : Sounds f t) (h' : Sounds f' t) :
    Low g (i := runPool X) (f - f') :=
  sing_eq.mp ((h (taut X)).symm.trans (h' _))

abbrev defect (f : ∀ n, X n → Y n) : Run (runPool (fun n => X n × X n)) Y :=
  fun n p => f n (p.1 + p.2) - f n p.1 - f n p.2

lemma VoiceOK.tiny (h : VoiceOK g f) : (dialScale g).TinyDefect f := by
  change Low g (defect f)
  apply sing_null.mp
  let i := runPool (fun n => X n × X n)
  let x : Run i X := fun _ => Prod.fst
  let y : Run i X := fun _ => Prod.snd
  change Studio.sing g (alter f (x+y) - alter f x - alter f y) = 0
  rw [map_sub, map_sub, h, add_sub_cancel_left, sub_self]


lemma ok_of_tiny (h : (dialScale g).TinyDefect f) : VoiceOK g f := by
  intro i x y
  rw [← sub_eq_zero, ← sub_sub, ← map_sub, ← map_sub, sing_null]
  change Low g (defect f) at h
  exact h.pre (fun n a => (x n a, y n a))

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
