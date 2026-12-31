module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Band
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitGood
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Robust

/-!
Narrow stock augmentation at component scale.
The main lemma is `Buy.reflect`, reflecting an upper bound across
a purchase with two-sided bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N L M : Type}


variable {c : LocalScene p N} {K J H : Kit c.s p N L}
variable {B : Set Var} {P : Policy c L} {e : Equiv.Perm Var} {S : Set (Offer c.s p N L)}
variable {d : Desk c L} {a b a' b' r : ℝ}

lemma Desk.Open.add : d.Open K (K.add S) := fun _ _ h => h

lemma after_add_price (hd : d.Tests P B K) (S) :
    d.base.price ≤ (d.after (K.add S)).base.price := by
  refine Probe.price_mono ?_
  change total c d.bg d.H d.T ≤ total c d.bg (d.H.union _) d.T
  unfold Desk.image
  rw [Kit.rename_add,Kit.pull_add,Kit.union_add]
  show _ ≤ total _ _ ((d.H.union (d.image K)).add _) _
  rw [hd.sub.union_right]
  exact total_add

lemma Buy.bound (h : Buy P B K S b) (hd : d.Tests P B K) :
    (d.after (K.add S)).base.price ≤ d.base.price + (b : EReal) :=
  (Band.bounds h hd .add).2

lemma Buy.of_bound (hk : K.Good) (hj : (K.add S).Good)
    (hp : Append c K (K.add S))
    (h : ∀ d : Desk c L, d.Tests P B K →
      (d.after (K.add S)).base.price ≤ d.base.price + (b : EReal)) :
    Buy P B K S b :=
  ⟨hk,hj,Kit.sub_add,hp,fun hd _ => ⟨by simpa using after_add_price hd S,h _ hd⟩⟩

lemma Buy.mono (h : Buy P B K S a) (hab : a ≤ b) : Buy P B K S b :=
  Band.mono h le_rfl hab

lemma Buy.legal (h : Buy P B K S a) : K.Legal S :=
  (Band.target h).legal_of_add

lemma Buy.stock (hk : K.Good) (hs : S ⊆ K.stock) : Buy P B K S 0 := by
  rw [Buy,Kit.add_eq_of_subset hs]
  exact Band.refl hk

lemma Buy.extend (h : Buy P B K S a) (s : K.Sub J) (hj : J.Good) :
    Buy P B J S a := by
  have k := Band.union h s hj (fun _ _ h => h)
  rw [Kit.union_add,s.union_right] at k
  exact k

lemma Buy.rename (h : Buy P B K S a) (he : Pins B e) :
    Buy P B (K.rename e) ((fun x => x.rename e) '' S) a := by
  rw [Buy,← Kit.rename_add]
  exact Band.rename h he

lemma Buy.trans (h : Buy P B K S a) {R} (k : Buy P B (K.add S) R b) :
    Buy P B K (S ∪ R) (a+b) := by
  have g := Band.trans h k
  rw [Kit.add_add,add_zero] at g
  exact g

lemma Buy.union (h : Buy P B K S a) {R} (k : Buy P B K R b) :
    Buy P B K (S ∪ R) (a+b) :=
  h.trans (k.extend Kit.sub_add (Band.target h))

lemma Buy.subset (h : Buy P B K S a) {R}
    (hp : Program c K R) (hs : R ⊆ S) : Buy P B K R a := by
  have hk := Band.source h
  refine Buy.of_bound hk (hk.add (h.legal.mono hs)) (.add hp) fun d hd =>
    le_trans ?_ (h.bound hd)
  refine Probe.price_mono ?_
  show total _ _ (d.H.union (d.image (K.add R))) _ ≤ total _ _ (d.H.union (d.image (K.add S))) _
  simp only [Desk.image,Kit.rename_add,Kit.pull_add,Kit.union_add]
  exact total_add_mono (Set.image_mono (Set.image_mono hs))

lemma cancel_price {x y z : EReal} (h : x + (a : EReal) ≤ z)
    (k : z ≤ y + ((b + r : ℝ) : EReal)) :
    x ≤ y + ((b - a + r : ℝ) : EReal) := by
  apply (EReal.addLECancellable_coe a).add_le_add_iff_right.mp
  rw [add_assoc,← EReal.coe_add,show b-a+r+a = b+r by abel]
  exact h.trans k

lemma Buy.reflect (h : Band P B K J a b) (hB : B ⊆ K.osc.dom)
    (hp : Program c K S) (hl : K.Legal S)
    (k : Buy P B J S r) :
    Buy P B K S (b - a + r) := by
  have g := h.source.add hl
  have f := h.union Kit.sub_add g (fun _ h _ => h)
  rw [Kit.add_union,h.sub.union_left] at f
  have bound (d : Desk c L) (hd : d.Tests P B K) (q : d.Open K J) :
      (d.after (K.add S)).base.price ≤ d.base.price + ((b - a + r : ℝ) : EReal) := by
    have hi := ((h.trans k).bounds hd q).2
    have q' : d.Open (K.add S) (J.add S) := q
    have lo := (f.bounds (hd.after Kit.sub_add g (.add hp) .add) q'.after).1
    rw [Desk.after_after,f.sub.union_left] at lo
    exact cancel_price lo hi
  refine Buy.of_bound h.source g (.add hp) (fun d hd => ?_)
  obtain ⟨e,he,hd,q⟩ := hd.fresh h.source hB J
  have hi := bound _ hd q
  rw [Desk.before_after,show (K.add S).rename e = K.add S from Kit.Fixes.rename_eq he g] at hi
  exact hi

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
