module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Chorus
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Stitch

/-!
# Single-slot moves

Latch a message to one slot, the rest passive. In root stacks the
messages may come from another slot (echo inner-inner move).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN

variable {G : Geo finiteKit} {d : Fog G} {Ω : Type*} {I : Type}

/-- Two products either side of a single active entry. -/
lemma Fog.latch (s : Finset I) (c c' : Canvas G Ω) (x y : I → Canvas G Ω)
    (a : I) (ha : a ∈ s) {t : ℝ}
    (passive : ∀ b ∈ s, a ≠ b → x b = y b)
    (active : d.Near t (c * x a) (c' * y a)) :
    d.Near t (c * ∏ b ∈ s, x b) (c' * ∏ b ∈ s, y b) := by
  classical
  rw [← Finset.mul_prod_erase s x ha, ← Finset.mul_prod_erase s y ha]
  have : ∏ b ∈ s.erase a, x b = ∏ b ∈ s.erase a, y b :=
    Finset.prod_congr rfl (fun b h => by
      obtain ⟨ne,h⟩ := Finset.mem_erase.mp h
      exact passive _ h ne.symm)
  rw [this,← mul_assoc,← mul_assoc]
  exact active.right _

lemma Fog.latch2 (s : Finset I) (x y : I → Canvas G Ω)
    (a b : I) (ha : a ∈ s) (hb : b ∈ s) (ne : a ≠ b) {t : ℝ}
    (passive : ∀ i ∈ s, a ≠ i → b ≠ i → x i = y i)
    (active : d.Near t (x a * x b) (y a * y b)) :
    d.Near t (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  rw [← Finset.mul_prod_erase s x ha, ← Finset.mul_prod_erase s y ha]
  exact Fog.latch _ _ _ _ _ b (Finset.mem_erase.mpr ⟨ne.symm,hb⟩) (fun i hi => by
    obtain ⟨ne,h⟩ := Finset.mem_erase.mp hi
    exact passive _ h ne.symm) active

variable {κ : Type} {E : κ → Type} [∀ k, Nonempty (E k)] [∀ k, Finite (E k)]
  {W : Type} [Finite I] [Finite W] [AddCommGroup W]
  (p : ∀ k, Node G (Pairline W (E k))) {S : Stack E I}

omit [Finite I] [∀ k, Nonempty (E k)] [∀ k, Finite (E k)] in
lemma Stack.Slot.apart {a b : S.Slot} (h : a ≠ b) : port.Apart a.emb b.emb :=
  fun _ _ e => h (Stack.slot_uniq e)

variable (d) {A : Type} [Finite A] [AddCommGroup A]

lemma Fog.emit_slot (a : S.Slot) (y : Node G A)
    (f : Pairline W (E a.kind) → A) :
    d.feed (chorus p S) y (fun z => f (tap a.emb z)) ≤ d.feed (p a.kind) y f := by
  apply d.feed_le
  rw [(choir_chorus p S).note_eq,mul_comm _ (note y _),mul_comm _ (note y _)]
  apply Fog.latch _ _ _ _ _ a (Finset.mem_univ _) (fun _ _ _ => rfl)
  rw [mul_comm (note y _),mul_comm (note y _)]
  exact d.near_feed (p a.kind) y f _ _

def jot {J : Type} (l : J ↪ I) (v : Pairline W J) : Pairline W I :=
  (ins l v.1,ins l v.2)

omit [Finite I] [Finite W] in
lemma tap_add_jot {J : Type} (l : J ↪ I) (z : Pairline W I) (v : Pairline W J) :
    tap l (z + jot l v) = tap l z + v :=
  Prod.ext
    (show see l (z.1 + ins l v.1) = see l z.1 + v.1 by rw [map_add,see_ins])
    (show see l (z.2 + ins l v.2) = see l z.2 + v.2 by rw [map_add,see_ins])

omit [Finite I] [Finite W] in
lemma tap_off {J K : Type} {l : J ↪ I} {r : K ↪ I} (h : port.Apart l r)
    (z : Pairline W I) (v : Pairline W J) :
    tap r (z + jot l v) = tap r z :=
  Prod.ext
    (show see r (z.1 + ins l v.1) = see r z.1 by rw [map_add,apart_see_ins h.symm,add_zero])
    (show see r (z.2 + ins l v.2) = see r z.2 by rw [map_add,apart_see_ins h.symm,add_zero])

lemma Fog.receive_slot (a : S.Slot) (y : Node G A)
    (f : A → Pairline W (E a.kind)) :
    d.feed y (chorus p S) (fun z => jot a.emb (f z)) ≤ d.feed y (p a.kind) f := by
  apply d.feed_le
  rw [(choir_chorus p S).note_eq, (choir_chorus p S).note_eq]
  refine Fog.latch _ _ _ _ _ a (Finset.mem_univ _) (fun b _ ne => by
    simp only [tap_off (Stack.Slot.apart ne)]) ?_
  simp only [tap_add_jot]
  exact d.near_feed y _ f _ _

lemma Fog.post_slot (a b : S.Slot) (ne : a ≠ b)
    (f : Pairline W (E a.kind) → Pairline W (E b.kind))
    (c : Equiv.Perm (Pairline W I))
    (h : ∀ z, c z = z + jot b.emb (f (tap a.emb z))) :
    d.shakes (chorus p S) c ≤ d.feed (p a.kind) (p b.kind) f := by
  apply d.trip_le
  rw [(choir_chorus p S).note_eq,(choir_chorus p S).note_eq]
  refine Fog.latch2 _ _ _ a b (Finset.mem_univ _) (Finset.mem_univ _) ne (fun i _ _ ne' => by
    simp only [h,tap_off (Stack.Slot.apart ne'),id_eq]) ?_
  simp only [h,tap_off (Stack.Slot.apart ne.symm),tap_add_jot]
  exact d.near_feed _ _ f (tap a.emb) (tap b.emb)

end OAI.NumberTheory.Langlands.BlochKato.Cal
