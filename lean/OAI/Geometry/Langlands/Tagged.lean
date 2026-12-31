module

public import OAI.Geometry.Langlands.EF.Assembly.Slot.API
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import OAI.Geometry.Langlands.EF.DSLOps

/-!
# Tagged contraction rules
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Assembly.Slot

namespace Bulk

variable {A B C : Type} [Bits A] [Bits B] [Bits C] {h m n : ℕ}

namespace Tags

variable {T S : A → ℤ}

lemma mono (t : Tags h m T) (mle : m ≤ n) : Tags h n T :=
  let ⟨i,F,v,a,p⟩ := t
  ⟨i,F,v.trans mle,a.mono mle,p⟩

lemma congr (t : Tags h m T) (e : ∀ x, T x = S x) : Tags h m S :=
  funext e ▸ t

lemma pre {f : B → A} (t : Tags h m T) (q : TC n f) :
    Tags h (m+n) (fun x => T (f x)) := by
  obtain ⟨i,F,v,a,p⟩ := t
  refine ⟨i, fun x => F (f x.1, x.2), v.trans (Nat.le_add_right ..), ?_, fun _ => p _⟩
  apply a.comp
  exact (q.comp (.rewire .fst)).pair (.rewire .snd)

lemma wire {f : B → A} (t : Tags h m T) (q : Rewire f) :
    Tags h m (fun x => T (f x)) :=
  t.pre (.rewire q)

lemma ofTV (h) (t : TV n T) : Tags h n T := by
  refine ⟨0,_,by simp,t.rewire .fst, fun x => ?_⟩
  simp [finprod_eq_prod_of_fintype,finsum_unique]

lemma mul (t : Tags h m T) (w : Tags h n S) : Tags h (m+n) (fun x => T x * S x) := by
  classical
  obtain ⟨i,F,v,a,p⟩ := t
  obtain ⟨j,H,b,c,q⟩ := w
  refine ⟨i+j, fun x =>
    F (x.1, fun k => x.2 (k.castAdd j)) * H (x.1, fun k => x.2 (k.natAdd i)),
    by rw [add_mul,add_mul]; exact Nat.add_le_add v b,
    ?_, fun x => ?_⟩
  · refine (a.rewire (f := fun x : A × (Fin (i+j) → TagPins h h) =>
        (x.1, fun k => x.2 (k.castAdd j))) ?_).mul
        (c.rewire (f := fun x : A × (Fin (i+j) → TagPins h h) => (x.1, fun k => x.2 (k.natAdd i))) ?_)
    · rintro (u|⟨k,u⟩)
      · exact .inl ⟨.inl u, rfl⟩
      · exact .inl ⟨.inr ⟨k.castAdd j,u⟩,rfl⟩
    · rintro (u|⟨k,u⟩)
      · exact .inl ⟨.inl u, rfl⟩
      · exact .inl ⟨.inr ⟨k.natAdd i,u⟩,rfl⟩
  dsimp only
  let := Fintype.ofFinite (TagPins h h)
  rw [p,q]
  simp only [finsum_eq_sum_of_fintype,finprod_eq_prod_of_fintype]
  rw [← (Fin.appendEquiv i j).sum_comp, Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fin.prod_univ_add]
  simp [Fin.appendEquiv]
  exact mul_mul_mul_comm ..

lemma trace {t : A × B → ℤ} (p : Tags h n t) :
    Tags h (n + width B) (fun x => ∑ᶠ y, t (x,y)) := by
  classical
  obtain ⟨i,F,v,a,r⟩ := p
  refine ⟨i, fun x => ∑ᶠ y, F ((x.1,y),x.2), v.trans (Nat.le_add_right ..),
    (a.rewire (.pair (.pair (.comp .fst .fst) .snd) (.comp .snd .fst))).trace, fun x => ?_⟩
  let := Fintype.ofFinite B
  let := Fintype.ofFinite (TagPins h h)
  simp only [r,finsum_eq_sum_of_fintype, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma single (h) : Tags h (2^h * (3*h)) (@tag h h) := by
  classical
  let w := width (TagPins h h)
  have e : w = 2^h * (3*h) := by
    unfold w TagPins
    rw [width_fun, Bits.card]
    simp [width_bitVec,show h+(h+h) = 3*h by omega]
  refine ⟨1, fun x => iv ((fun _ : Fin 1 => x.1) = x.2), ?_, ?_, fun x => ?_⟩
  · rw [one_mul, mul_comm h]; exact Nat.mul_le_mul_left _ (by omega)
  · let f (y : TagPins h h × (Fin 1 → TagPins h h)) :=
      (fun _ : Fin 1 => y.1, y.2)
    have a : Rewire f := .pair (.pi fun _ => .fst) .snd
    exact (TV.eq.rewire a).mono (by rw [width_fun,Nat.card_fin,one_mul]; exact e.le)
  · let := Fintype.ofFinite (TagPins h h)
    simp [iv, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]

end Tags

namespace Switch
variable {f f' : A → B}

lemma mono (t : Switch h n f) (le : n ≤ m) : Switch h m f :=
  fun _ _ _ i _ _ a => (t _ i a).mono (by omega)

lemma congr (t : Switch h n f) (e : ∀ x, f x = f' x) : Switch h n f' :=
  funext e ▸ t

lemma ofTC (h) (t : TC n f) : Switch h n f := by
  intro X _ i r m T a
  exact a.pre (((TC.rewire .id).pair (t.comp (.rewire r))).mono (by omega))

lemma wire (h) (r : Rewire f) : Switch h 0 f :=
  ofTC h (.rewire r)

lemma enter (t : Switch h n f) {T : B → ℤ} (a : Tags h m T) :
    Tags h (m+n) (fun x => T (f x)) :=
  t _ .id (a.wire .snd)

lemma comp {g : B → C} (s : Switch h m g) (t : Switch h n f) :
    Switch h (m+n) (fun x => g (f x)) := by
  intro X _ i r k T a
  have u : Tags h (k+m) (fun x : X × B => T (x.1, g x.2)) :=
    s _ .snd (a.wire (.pair (.comp .fst .fst) .snd))
  exact (t _ r u).mono (by omega)

lemma pair {g : A → C} (s : Switch h m f) (t : Switch h n g) :
    Switch h (m+n) (fun x => (f x,g x)) := by
  intro X _ i r k T a
  have u : Tags h (k+m) (fun x : X × C => T (x.1,f (i x.1),x.2)) :=
    s _ (r.comp .fst) (a.wire (.pair (.comp .fst .fst) (.pair .snd (.comp .snd .fst))))
  exact (t _ r u).mono (by omega)

lemma ofGraph (t : Tags h n (fun x : A × B => iv (f x.1 = x.2))) :
    Switch h (n+width B) f := by
  intro X _ i r k T a
  refine (((a.mul (t.wire (.pair (r.comp .fst) .snd))).trace).mono (by omega)).congr ?_
  classical
  let := Fintype.ofFinite B
  simp [iv,finsum_eq_sum_of_fintype]

lemma after {g : C → A} (t : Switch h m f) (r : Rewire g) :
    Switch h m (fun x => f (g x)) := (t.comp (wire _ r)).mono (by omega)

lemma thenWire {g : B → C} (t : Switch h m f) (r : Rewire g) :
    Switch h m (fun x => g (f x)) := ((wire _ r).comp t).mono (by omega)

lemma pi {ι : Type} [Finite ι] {g : A → ι → B}
    (t : ∀ i, Switch h n (fun x => g x i)) :
    Switch h (Nat.card ι * n) g := by
  classical
  let := Fintype.ofFinite ι
  let d : B := bits.symm fun _ => false
  suffices z : ∀ l : Finset ι, Switch h (l.card*n) (fun x i => if i ∈ l then g x i else d) by
    rw [Nat.card_eq_fintype_card]; simpa using z Finset.univ
  intro l
  induction l using Finset.induction_on with
  | empty => simpa using wire h (Rewire.const (α := A) (fun _ : ι => d))
  | @insert i l hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
    let r (x : (ι → B) × B) (k) := if k = i then x.2 else x.1 k
    have w : Rewire r := by
      rintro ⟨k,u⟩
      by_cases e : k = i
      · exact .inl ⟨.inr u, funext fun x =>
          congrArg (fun y : B => bits y u) (show r x k = x.2 from ite_eq_left e)⟩
      · exact .inl ⟨.inl ⟨k,u⟩, funext fun x =>
          congrArg (fun y : B => bits y u) (show r x k = x.1 k from ite_eq_right e)⟩
    refine ((ih.pair (t i)).thenWire w).congr ?_
    intro x
    funext k
    by_cases e : k = i <;> simp [e,r]

end Switch
end Bulk
end OAI.Geometry.Langlands.EF.Assembly.Slot

/-!
## Packing bit interfaces
-/

namespace OAI.Geometry.Langlands.EF.Assembly.Slot

namespace Bulk

variable {A B : Type} [Bits A] [Bits B]

structure Pad (A B : Type) [Bits A] [Bits B] where
  send : A → B
  read : B → A
  wire : Rewire send
  get : Rewire read
  ok : Function.LeftInverse read send

def reset (A : Type) [Bits A] : A := bits.symm (fun _ => false)

lemma embed {ι κ : Type} [Finite ι] [Finite κ] (le : Nat.card ι ≤ Nat.card κ) :
    Nonempty (ι ↪ κ) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at le
  exact ⟨((Fintype.equivFin ι).toEmbedding.trans ⟨Fin.castLE le, Fin.castLE_injective le⟩).trans
    (Fintype.equivFin κ).symm.toEmbedding⟩

variable {ι κ : Type} [Finite ι] [Finite κ]

def extend (e : ι ↪ κ) (x : ι → A) : κ → A := Function.extend e x (fun _ => reset A)

omit [Finite ι] [Finite κ] in
@[simp] lemma at_extend (e : ι ↪ κ) (x : ι → A) (i : ι) :
    extend e x (e i) = x i := e.injective.extend_apply ..

lemma wire_extend (e : ι ↪ κ) : Rewire (extend (A := A) e) := by
  apply Rewire.pi
  intro j
  by_cases h : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := h
    simp only [at_extend]
    exact .eval i
  · simp only [extend, Function.extend, h, ↓reduceDIte]; exact .const _

lemma pad (le : width A ≤ width B) : Nonempty (Pad A B) := by
  obtain ⟨e⟩ : Nonempty (pos A ↪ pos B) := embed le
  let p (x : pos B → Bool) (i : pos A) := x (e i)
  have w : Rewire p := .pi fun _ => .eval _
  refine ⟨⟨fun x => bits.symm (extend e (bits x)), fun y => bits.symm (p (bits y)),
    .comp .ofBits (.comp (wire_extend e) .bitFunc),
    .comp .ofBits (w.comp .bitFunc), fun x => ?_⟩⟩
  dsimp only
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_eq]
  exact funext fun i => at_extend ..

end Bulk
end OAI.Geometry.Langlands.EF.Assembly.Slot

/-!
## Batching and widening tagged lookup
-/

namespace OAI.Geometry.Langlands.EF.Assembly.Slot

namespace Bulk

variable {A B I : Type} [Bits A] [Bits B] [Finite I] {h k l : ℕ}

abbrev Key (h : ℕ) := BitVec h
abbrev Pack (h l : ℕ) := Fin l → Key h
abbrev SlotId (h k : ℕ) := Fin k × Fin (half h)
abbrev BatchInput (h : ℕ) := (Key h → Key h) × (Fin (half h) → Key h)

/-- Lookup with at most k batches in queries, l payload words. -/
lemma gather (c : Claim) (hh : 1 ≤ h)
    (key : width A ≤ h) (payload : width B ≤ l * h)
    (slots : Nat.card I ≤ k * half h) :
    Switch h ((k*l)*price h) (fun x : (A → B) × (I → A) => x.1 ∘ x.2) := by
  obtain ⟨a⟩ : Nonempty (Pad A (Key h)) :=
    pad (by simpa [Key,width_bitVec])
  obtain ⟨b⟩ : Nonempty (Pad B (Pack h l)) :=
    pad (by rwa [width_fun,Nat.card_fin,width_bitVec])
  obtain ⟨e⟩ : Nonempty (I ↪ SlotId h k) :=
    embed (by rwa [Nat.card_prod,Nat.card_fin,Nat.card_fin])
  let shape (j : Fin k × Fin l) (x : (A → B) × (I → A)) : BatchInput h :=
    (fun z => b.send (x.1 (a.read z)) j.2, fun p => a.send (extend e x.2 (j.1,p)))
  have r (j) : Rewire (shape j) :=
    .pair (.pi fun _ => .comp (.eval _) (b.wire.comp (.comp (.eval _) .fst)))
      (.pi fun p => a.wire.comp
        (.comp (f := fun x : (A → B) × (I → A) => extend e x.2)
          (.eval (j.1,p)) ((wire_extend e).comp .snd)))

  let g (x) (j) := (shape j x).1 ∘ (shape j x).2
  have t := Switch.pi (g := g) (fun j => (c h hh).after (r j))
  rw [Nat.card_prod,Nat.card_fin,Nat.card_fin] at t
  let take (y : Fin k × Fin l → Fin (half h) → Key h) (i : I) :=
    b.read (fun p => y ((e i).1,p) (e i).2)
  have w : Rewire take :=
    .pi fun _ => b.get.comp (.pi fun _ => .comp (.eval _) (.eval _))
  refine (t.thenWire w).congr ?_
  intro x
  funext i
  change b.read (b.send (x.1 (a.read (a.send (extend e x.2 (e i)))))) = _
  rw [b.ok _,a.ok _,at_extend]; rfl

end Bulk
end OAI.Geometry.Langlands.EF.Assembly.Slot
