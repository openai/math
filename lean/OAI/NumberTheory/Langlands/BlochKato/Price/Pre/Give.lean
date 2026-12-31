module

public import OAI.NumberTheory.Langlands.BlochKato.Price.BaseOps
public import OAI.NumberTheory.Langlands.BlochKato.Price.Room

/-!
# Simultaneous supplies
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical
namespace Pre
variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
variable {α β : Type} {C : Pre O K s} {p q : Set I} {x y z : α → C.V}

lemma Gives.full (h : C.Gives p x y) : C.Gives s x y := by
  obtain ⟨t,_,a,h⟩ := h
  exact ⟨t, fun i _ => i.property, a, h⟩

lemma Gives.mono (h : C.Gives p x y) (le : p ⊆ q) : C.Gives q x y := by
  obtain ⟨t,sub,a,h⟩ := h
  exact ⟨t, fun _ hi => le (sub hi), a, h⟩

@[refl] lemma Gives.refl (x : α → C.V) : C.Gives p x x :=
  ⟨∅, by simp, 0, by simp⟩

lemma Gives.trans (h : C.Gives p x y) (g : C.Gives p y z) : C.Gives p x z := by
  obtain ⟨t,i,a,h⟩ := h
  obtain ⟨u,j,b,g⟩ := g
  obtain ⟨c,e⟩ := C.mul_op u t b a
  exact ⟨u ∪ t, by simpa using Set.union_subset j i, c, fun v => by
    rw [← e, Module.End.mul_apply, h, g]⟩

lemma Gives.pre (h : C.Gives p x y) (f : β → α) : C.Gives p (x ∘ f) (y ∘ f) := by
  obtain ⟨t,j,a,h⟩ := h
  exact ⟨t, j, a, fun _ => h _⟩

lemma Gives.t [Finite α] {w : α → C.V}
    (h : C.Gives p x y) (g : C.Gives p z w) :
    C.Gives p (fun i => C.t (x i) (z i)) (fun i => C.t (y i) (w i)) := by
  obtain ⟨t,i,a,h⟩ := h
  obtain ⟨u,j,b,g⟩ := g
  obtain ⟨a',ha⟩ := C.op_enlarge C.valid.support x (Finset.subset_union_left (s₂ := u)) a
  obtain ⟨b',hb⟩ := C.op_enlarge C.valid.support z (Finset.subset_union_right (s₁ := t)) b
  exact ⟨t ∪ u, by simpa using Set.union_subset i j, (fun i => (C.S i).t (a' i) (b' i)),
    fun v => by rw [C.op_nat C.valid.nat, ha, hb, h, g]⟩

lemma gives_op (t : Finset s) (tp : ∀ i ∈ t, i.val ∈ p) (a) (x : α → C.V) :
    C.Gives p x (fun i => C.op t a (x i)) :=
  ⟨t, tp, a, fun _ => rfl⟩

lemma gives_act {i : s} (ip : i.val ∈ p) (a) (x : α → C.V) :
    C.Gives p x (fun j => C.act i a (x j)) := by
  simpa using gives_op {i} (p := p) (by simpa using ip) (Function.update 0 i a) x

lemma Gives.apply (h : C.Gives p x y) (j) : C.Supply p (x j) (y j) :=
  h.pre (fun _ : Unit => j)

section
variable {u v w : C.V}

@[refl] lemma Supply.refl (u : C.V) : C.Supply p u u := Gives.refl _

lemma Supply.full (h : C.Supply p u v) : C.Supply s u v := Gives.full h

lemma Supply.mono (h : C.Supply p u v) (le : p ⊆ q) : C.Supply q u v := Gives.mono h le

lemma Supply.trans (h : C.Supply p u v) (g : C.Supply p v w) : C.Supply p u w :=
  Gives.trans h g

lemma Supply.t {r} (h : C.Supply p u v) (g : C.Supply p w r) :
    C.Supply p (C.t u w) (C.t v r) := Gives.t h g

lemma supply_iff :
    C.Supply p u v ↔ ∃ (t : Finset s) (_ : ∀ i ∈ t, i.val ∈ p) (a : C.Maps), C.op t a u = v :=
  ⟨fun ⟨t, j, a, h⟩ => ⟨t, fun _ hi => j hi, a, h ()⟩,
   fun ⟨t, j, a, h⟩ => ⟨t, fun _ hi => j _ hi, a, fun _ => h⟩⟩
end

lemma Gives.full_op [Fintype s] [Finite α] (h : C.Gives p x y) :
    ∃ a, ∀ i, C.op Finset.univ a (x i) = y i := by
  obtain ⟨t,_,a,h⟩ := h
  obtain ⟨b,hb⟩ := C.op_enlarge C.valid.support x (Finset.subset_univ t) a
  exact ⟨b, fun i => (hb i).trans (h i)⟩

lemma gives_full_iff [Fintype s] [Finite α] :
    C.Gives s x y ↔ ∃ a, ∀ i, C.op Finset.univ a (x i) = y i :=
  ⟨Gives.full_op, fun ⟨a,h⟩ => ⟨_, fun i _ => i.property, a, h⟩⟩

section
variable {u v : C.V}

def living (C : Pre O K s) (p : Set I) : Submodule K C.V :=
  C.fixed (Subtype.val ⁻¹' p)

lemma mem_living : u ∈ C.living p ↔ C.Lives p u := Iff.rfl

lemma Lives.mono (h : C.Lives p u) (le : p ⊆ q) : C.Lives q u :=
  Base.On.mono h (Set.preimage_mono le)

lemma Lives.t (h : C.Lives p u) (g : C.Lives p v) : C.Lives p (C.t u v) :=
  Base.On.prod h g C.valid

lemma Lives.act (h : C.Lives p u) {i : s} (hi : i.val ∈ p) (a) :
    C.Lives p (C.act i a u) :=
  Base.On.act h hi a

lemma Lives.add (h : C.Lives p u) (g : C.Lives p v) : C.Lives p (u + v) :=
  (C.living p).add_mem h g

lemma Lives.smul (h : C.Lives p u) (a : K) : C.Lives p (a • u) :=
  (C.living p).smul_mem a h

lemma Lives.sum {t : Finset α} (h : ∀ i ∈ t, C.Lives p (x i)) :
    C.Lives p (∑ i ∈ t, x i) :=
  (C.living p).sum_mem h

lemma Lives.supply (h : C.Lives p u) (g : C.Supply p u v) : C.Lives p v := by
  obtain ⟨_, tp, a, rfl⟩ := supply_iff.mp g
  exact Base.On.op h (fun i hi => tp i hi) a
end

variable (C)

@[simp] lemma lives_zero (p) : C.Lives p 0 :=
  (C.living p).zero_mem

@[simp] lemma lives_u (p) : C.Lives p C.u :=
  C.valid.on_u _

@[simp] lemma lives_full (u) : C.Lives s u :=
  fun i hi => (hi i.property).elim

lemma lives_all [Finite α] (x : α → C.V) :
    ∃ p : Finset I, (↑p : Set I) ⊆ s ∧ ∀ i, C.Lives p (x i) := by
  obtain ⟨t,h⟩ := C.valid.localize_all x
  refine ⟨t.image Subtype.val, ?_, fun i => Base.On.mono (h i) ?_⟩
  · intro j hj
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
    exact a.property
  · exact fun i hi => Finset.mem_image_of_mem _ hi

lemma lives (x : C.V) :
    ∃ p : Finset I, (↑p : Set I) ⊆ s ∧ C.Lives p x := by
  obtain ⟨p, hp, h⟩ := C.lives_all (fun _ : Unit => x)
  exact ⟨p, hp, h ()⟩

variable [Finite α]

lemma gives_braid (x y : α → C.V) :
    C.Gives s (fun i => C.t (x i) (y i)) (fun i => C.t (y i) (x i)) := by
  obtain ⟨p, h⟩ := C.valid.localize_all (Sum.elim x y)
  obtain ⟨a, ha⟩ := C.op_seat C.valid.support x
  obtain ⟨b, hb⟩ := C.op_seat C.valid.support y
  refine ⟨p, fun i _ => i.property, fun i => (C.S i).B (a i) (b i), fun j => ?_⟩
  rw [C.valid.braid, ha,hb]
  · exact h (.inl j)
  · exact h (.inr j)

lemma gives_assoc (x y z : α → C.V) :
    C.Gives s (fun i => C.t (C.t (x i) (y i)) (z i))
      (fun i => C.t (x i) (C.t (y i) (z i))) := by
  obtain ⟨p, h⟩ := C.valid.localize_all (Sum.elim x (Sum.elim y z))
  obtain ⟨a, ha⟩ := C.op_seat C.valid.support x
  obtain ⟨b, hb⟩ := C.op_seat C.valid.support y
  obtain ⟨c, hc⟩ := C.op_seat C.valid.support z
  refine ⟨p, fun i _ => i.property, fun i => (C.S i).A (a i) (b i) (c i), fun j => ?_⟩
  rw [C.valid.assoc, ha,hb,hc]
  · exact h (.inl j)
  · exact h (.inr (.inl j))
  · exact h (.inr (.inr j))

lemma gives_left (x : α → C.V) :
    C.Gives s (fun i => C.t C.u (x i)) x ∧
    C.Gives s x (fun i => C.t C.u (x i)) := by
  obtain ⟨p,h⟩ := C.valid.localize_all x
  obtain ⟨a, ha⟩ := C.op_seat C.valid.support x
  constructor
  · exact ⟨p, fun i _ => i.property, _, fun i =>
      (C.valid.left p a (h i)).trans (ha p i)⟩
  · refine ⟨p, fun i _ => i.property, (fun i => (C.S i).Linv (a i)), fun i => ?_⟩
    conv => lhs; arg 2; rw [← ha p i, ← C.valid.left p a (h i)]
    rw [C.op_op, C.op_congr (fun i _ => (C.S i).left.gf (a i) (a i)),
      C.op_nat C.valid.nat, ← C.op_op, ha, ha, C.op_fix (fun i _ => C.valid.eu i)]

end Pre

end OAI.NumberTheory.Langlands.BlochKato.Price
