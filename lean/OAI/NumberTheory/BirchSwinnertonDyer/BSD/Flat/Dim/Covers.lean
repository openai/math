module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Width
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.BitSeen
import Mathlib.Data.Fintype.EquivFin

/-!
# Packing thin data

At width b we can encode by b bits (or a natural < 2^b), with wiring.
The bits `Covers`-dominate all signals, even on all possible readings.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

variable {Ω Θ α β γ : Type} [View α] [View β] [View γ] {b : ℕ}

/-- Reading on some fake. -/
@[expose] def PossibleRead (x : Ω → α) (a : α) : Prop := ∃ f : Fake Ω, f.Sees x a

lemma PossibleRead.actual (x : Ω → α) (ω : Ω) : PossibleRead x (x ω) :=
  ⟨.trueAt ω, by simp⟩

lemma PossibleRead.up (x : Ω → α) (f : Θ → Ω) {a : α}
    (h : PossibleRead (fun t => x (f t)) a) : PossibleRead x a :=
  let ⟨g,hg⟩ := h
  ⟨g.push f,hg⟩

/-- Target observables and constants on the encoding cover all source
observables (restricted to P). No assertion *that* the encoding is wired;
usually both hold. -/
@[expose] def Covers (e : α → β) (P : α → Prop) : Prop :=
  ∀ s, Obs s → ∃ t, Wired t ∧ ∀ a, P a → s a = t (e a)

namespace Covers

variable {e : α → β} {P : α → Prop} (h : Covers e P)
include h

lemma eq_iff {a c : α} (ha : P a) (hc : P c) : e a = e c ↔ a = c := by
  refine ⟨fun eq => View.separate ?_, congrArg e⟩
  intro s hs
  obtain ⟨t,_,he⟩ := h s hs
  rw [he _ ha, he _ hc, eq]

lemma weaken {Q : α → Prop} (k : ∀ a, Q a → P a) : Covers e Q :=
  fun s hs =>
    let ⟨t,ht,he⟩ := h s hs
    ⟨t,ht,fun a ha => he a (k a ha)⟩

lemma pi (I : Type) : Covers (fun x : I → α => fun i => e (x i)) (fun x => ∀ i, P (x i)) := by
  rintro _ ⟨i,s,hs,rfl⟩
  obtain ⟨t,ht,he⟩ := h s hs
  exact ⟨_,ht.comp (Wired.id.app i), fun a ha => he _ (ha i)⟩

lemma sees (f : Fake Ω) {x : Ω → α} {a : α} (ha : P a) (hx : ∀ ω, P (x ω))
    (k : f.Sees (fun ω => e (x ω)) (e a)) : f.Sees x a := by
  intro s hs
  obtain ⟨t,ht,he⟩ := h s hs
  rw [show (fun ω => s (x ω)) = _ from funext (fun ω => he _ (hx ω)), he _ ha]
  exact k.map ht id rfl

lemma same (f g : Fake Ω) {x : Ω → α} (hx : ∀ ω, P (x ω))
    (k : f.Same g (fun ω => e (x ω))) : f.Same g x := by
  intro s hs
  obtain ⟨t,ht,he⟩ := h s hs
  rw [show (fun ω => s (x ω)) = _ from funext (fun ω => he _ (hx ω))]
  exact k.map ht id rfl

lemma stable {x : Ω → α} (hx : ∀ ω, P (x ω)) : Stable 0 (fun ω => e (x ω)) x :=
  Checks.free fun f g => h.same f g hx

/-- It suffices to certify after encoding. -/
lemma honors {x : Ω → γ} {u : γ → α} (scope : ∀ a, PossibleRead x a → P (u a)) {c : ℕ}
    (k : Honors c x (fun a => e (u a))) : Honors c x u :=
  have hx ω := scope _ (.actual _ ω)
  Checks.weaken k fun f g r =>
    ⟨⟨fun a t => h.sees f (scope _ ⟨f,t⟩) hx (r.1 a t), fun t => h.same f g hx (r.2 t)⟩, id⟩

lemma possible {x : Ω → α} (hx : ∀ ω, P (x ω)) (hw : Wired e) :
    Covers e (PossibleRead x) := by
  intro s hs
  obtain ⟨t,ht,he⟩ := h s hs
  refine ⟨t,ht,?_⟩
  rintro a ⟨f,hf⟩
  rw [← hf s hs, show (fun ω => s (x ω)) = _ from funext (fun ω => he _ (hx ω))]
  exact hf.map (ht.comp hw) id rfl

end Covers

theorem Fits.encode {x : Ω → α} (h : Fits b x) :
    ∃ e : α → Fin b → Bool, Wired e ∧ Covers e (PossibleRead x) := by
  obtain ⟨I,_,l,v,h⟩ := h
  obtain ⟨d⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin b) by simpa)
  let z := Function.extend d v (fun _ _ => false)
  have aux (j) :
      ∃ t : α → Bool, Wired t ∧
        ((∃ s, Obs s ∧ ∀ ω, s (x ω) = z j ω) → ∀ ω, t (x ω) = z j ω) := by
    by_cases k : ∃ s, Obs s ∧ ∀ ω, s (x ω) = z j ω
    · obtain ⟨s,hs,v⟩ := k
      exact ⟨s,by rintro _ rfl; exact .inl hs,fun _ => v⟩
    · exact ⟨_,.const false, fun p => False.elim (k p)⟩
  choose t ht k using aux
  let e a j := t j a
  have ew : Wired e := Wired.pi ht
  refine ⟨e,ew,Covers.possible (P := (· ∈ Set.range x)) ?_ (fun ω => ⟨ω,rfl⟩) ew⟩
  intro s hs
  rcases h s hs with ⟨i,hi⟩ | ⟨c,hc⟩
  · have hz ω : s (x ω) = z (d i) ω := by rw [hi, show z _ = _ from d.injective.extend_apply ..]
    exact ⟨_,Wired.id.app (d i), by
      rintro _ ⟨ω,rfl⟩; exact (hz ω).trans (k _ ⟨s,hs,hz⟩ ω).symm⟩
  · exact ⟨_,.const c, by rintro _ ⟨ω,rfl⟩; exact hc ω⟩

theorem Fits.encode_nat {x : Ω → α} (h : Fits b x) :
    ∃ e : α → ℕ, Wired e ∧ (∀ a, e a < 2^b) ∧ Covers e (PossibleRead x) := by
  obtain ⟨e,w,c⟩ := h.encode
  choose r hr v using fun a =>
    fill_testBit b (fun j => if h : j < b then e a ⟨j,h⟩ else false)
  have eq a (j : Fin b) : (r a).testBit j = e a j := by rw [v _ _ j.2, _root_.dite_eq_left j.2]
  refine ⟨r,?_,hr,?_⟩
  · rintro _ ⟨j,rfl⟩
    rcases Nat.lt_or_ge j b with hj|hj
    · change Obs (fun a => (r a).testBit j) ∨ ∃ b, ∀ a, (r a).testBit j = b
      simp_rw [show ∀ a, (r a).testBit j = _ from fun a => eq a ⟨j,hj⟩]
      exact w _ ⟨⟨j,hj⟩,_,rfl,rfl⟩
    · exact .inr ⟨false, fun a => Nat.testBit_lt_two_pow
        ((hr a).trans_le (Nat.pow_le_pow_right (by decide) hj))⟩
  · intro s hs
    obtain ⟨t,wt,k⟩ := c s hs
    refine ⟨_,wt.comp (Wired.pi (fun j => Wired.bit j)), fun a ha => (k _ ha).trans ?_⟩
    exact congrArg t (funext (eq a)).symm

theorem Thin.encode_inj (h : Thin b α) :
    ∃ e : α → Fin b → Bool, Wired e ∧ Function.Injective e :=
  let ⟨e,w,c⟩ := Fits.encode h
  ⟨e,w, fun a a' => (c.eq_iff (.actual id a) (.actual id a')).mp⟩

theorem Thin.encode_nat_inj (h : Thin b α) :
    ∃ e : α → ℕ, Wired e ∧ (∀ a, e a < 2^b) ∧ Function.Injective e :=
  let ⟨e,w,l,c⟩ := Fits.encode_nat h
  ⟨e,w,l, fun a a' => (c.eq_iff (.actual id a) (.actual id a')).mp⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
