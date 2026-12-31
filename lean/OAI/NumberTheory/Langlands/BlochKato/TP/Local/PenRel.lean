module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Pens

/-! # Ring equations for polynomial marker operators

`PenRel` is the basic equational theory of polynomial markers, suitable also
for operators shifting between objects. Equivalent to `PenLaws` on a module.

Works well for operators in an endomorphism ring of a possibly large system;
transfer to subobjects/quotients/etc via ring homomorphisms.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

universe u v

variable {A : Type} {S : Type u} {T : Type v}
variable [Ring S] [Ring T] [Zero A] [One A]

/-- Basic marker equations in a ring. -/
structure PenRel (p : ℕ → Nib A → S) : Prop where
  bot (x a) {t} : t ≤ 0 → p x (.read a t) = 0
  top (x a) {t} : aperture x ≤ t → p x (.read a t) = 1
  nest (x a s t) : p x (.read a s) * p x (.read a t) = p x (.read a (min s t))
  cross (x a b t) : p x (.read a t) * p x (.read b t) = p x (.read b t)
  commute {x y} (h : x ≠ y) (m n) : Commute (p x m) (p y n)
  bad {x l t} (h : ¬ FitsMark x l t) : p x (.put l t) = 0
  clip_put {x l t} (h : FitsMark x l t) :
    (p x (.read 0 (l+t)) - p x (.read 0 l)) * p x (.put l t) = p x (.put l t)
  read_put {x l t} (h : FitsMark x l t) :
    p x (.read 1 t) * p x (.put l t) = p x (.read 1 t)
  put_read_clip {x l t} (h : FitsMark x l t) :
    p x (.put l t) * (p x (.read 1 t) * (p x (.read 0 (l+t)) - p x (.read 0 l))) =
      p x (.read 0 (l+t)) - p x (.read 0 l)

section
variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V]

theorem Pens.laws_iff (p : Pens A R V) : PenLaws p ↔ PenRel p.run := by
  constructor
  · intro h
    exact ⟨fun x a => (h.sweep x a).bot, fun x a => (h.sweep x a).top,
      fun x a => (h.sweep x a).nest, h.read_cross, h.commute, h.bad,
      h.clip_put, h.read_put, h.put_read_clip⟩
  · intro h
    exact ⟨fun x a => ⟨h.bot x a,h.top x a,h.nest x a⟩, h.cross,
      h.commute,h.bad,h.clip_put,h.read_put,h.put_read_clip⟩
end

namespace PenRel
variable {p : ℕ → Nib A → S}

/-- Transport marker relations. -/
theorem map (hp : PenRel p) (f : S →+* T) : PenRel fun x n => f (p x n) where
  bot x a _ h := by rw [hp.bot x a h, map_zero]
  top x a _ h := by rw [hp.top x a h, map_one]
  nest x a s t := by rw [← map_mul, hp.nest]
  cross x a b t := by rw [← map_mul, hp.cross]
  commute h m n := (hp.commute h m n).map f
  bad h := by rw [hp.bad h, map_zero]
  clip_put h := by rw [← map_sub, ← map_mul, hp.clip_put h]
  read_put h := by rw [← map_mul, hp.read_put h]
  put_read_clip h := by rw [← map_sub, ← map_mul, ← map_mul, hp.put_read_clip h]

/-- Pull back along jointly injective family. -/
theorem of_maps {ι : Type*} {R : ι → Type v} [∀ i, Ring (R i)]
    (f : ∀ i, S →+* R i) (hf : ∀ {a b}, (∀ i, f i a = f i b) → a = b)
    (h : ∀ i, PenRel fun x n => f i (p x n)) : PenRel p where
  bot x a _ t := hf fun i => by rw [map_zero]; exact (h i).bot x a t
  top x a _ t := hf fun i => by rw [map_one]; exact (h i).top x a t
  nest x a s t := hf fun i => by rw [map_mul]; exact (h i).nest x a s t
  cross x a b t := hf fun i => by rw [map_mul]; exact (h i).cross x a b t
  commute hxy m n := hf fun i => by rw [map_mul, map_mul]; exact (h i).commute hxy m n
  bad ht := hf fun i => by rw [map_zero]; exact (h i).bad ht
  clip_put ht := hf fun i => by rw [map_mul, map_sub]; exact (h i).clip_put ht
  read_put ht := hf fun i => by rw [map_mul]; exact (h i).read_put ht
  put_read_clip ht := hf fun i => by rw [map_mul,map_mul,map_sub]; exact (h i).put_read_clip ht

theorem of_map (f : S →+* T) (hf : Function.Injective f)
    (h : PenRel fun x n => f (p x n)) : PenRel p :=
  of_maps (fun _ : Unit => f) (fun he => hf (he ())) (fun _ => h)

end PenRel

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
