module

public import OAI.Geometry.Langlands.EF.DSLCore
import OAI.Geometry.Langlands.EF.DSLOps
import OAI.Geometry.Langlands.EF.FS.FastSum

/-!
Some trivalent volume lemmas for the Currency construction.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Currency

variable {α β γ ι : Type} [Bits α] [Bits β] [Bits γ] [Finite ι] {a b : ℕ}

lemma tc_pre {f : β → γ} (h : TC a f) {r : α → β} (hr : Rewire r) :
    TC a (fun x => f (r x)) := h.comp (.rewire hr)

lemma tc_post {r : β → γ} (hr : Rewire r) {f : α → β} (h : TC a f) :
    TC a (fun x => r (f x)) := by
  simpa only [zero_add] using (TC.rewire hr).comp h

lemma tc_family {Y : ι → Type} [∀ i, Bits (Y i)] {f : α → ∀ i, Y i}
    (h : ∀ i, TC a (fun x => f x i)) : TC (Nat.card ι * a) f := by
  simpa only [FS.sum_const, smul_eq_mul] using TC.pi h

lemma tv_prod {f : ι → α → ℤ} (h : ∀ i, TV a (f i)) :
    TV (Nat.card ι * a) (fun x => ∏ᶠ i, f i x) := by
  simpa only [FS.sum_const, smul_eq_mul] using TV.finprod h

lemma tv_all {p : α → ι → Prop} (h : ∀ i, TV a (fun x => iv (p x i))) :
    TV (Nat.card ι * a) (fun x => iv (∀ i, p x i)) :=
  (tv_prod h).congr fun _ => (iv_forall _).symm

lemma tv_and {p q : α → Prop} (h : TV a (fun x => iv (p x))) (g : TV b (fun x => iv (q x))) :
    TV (a+b) (fun x => iv (p x ∧ q x)) :=
  (h.mul g).congr fun _ => (iv_and ..).symm

lemma tv_eq {f g : α → β} (hf : TC a f) (hg : Rewire g) :
    TV (a + width β) (fun x => iv (f x = g x)) :=
  hf.graph.rewire (.pair .id hg)

lemma tv_same {f g : α → β} (hf : Rewire f) (hg : Rewire g) :
    TV (width β) (fun x => iv (f x = g x)) :=
  TV.eq.rewire (.pair hf hg)

/-- Volume of fixed table as a function of input width. -/
def lookup (w : ℕ) : ℕ := 2^w * (4*w + 1)

lemma tv_lookup {f : α → ℤ} (h : ∀ x, |f x| ≤ 1) :
    TV (lookup (width α)) f :=
  TV.table _ (fun x => by have := abs_le.mp (h x); omega)

/-- Volume of lookup with one output. -/
def lookBit (w : ℕ) : ℕ := lookup (w+1) + 1

private lemma tc_lookBit (f : α → Bool) : TC (lookBit (width α)) f := by
  simpa only [lookBit, width_prod, width_bool] using TC.ofGraph (f := f)
    (show TV (lookup _) _ from TV.table _ (fun _ => iv_small _))

lemma tc_lookup (f : α → β) : TC (width β * lookBit (width α)) f :=
  (tc_post .ofBits (tc_family (f := fun x => bits (f x)) fun _ => tc_lookBit _)).congr
    fun _ => bits.symm_apply_apply _


lemma tc_pairId {f : α → β} (h : TC a f) : TC a (fun x => (x, f x)) := TC'.pairId h

lemma _root_.OAI.Geometry.Langlands.EF.Rewire.cfst {r : α → β × γ} (h : Rewire r) :
    Rewire (fun x => (r x).1) :=
  .comp .fst h

lemma _root_.OAI.Geometry.Langlands.EF.Rewire.csnd {r : α → β × γ} (h : Rewire r) :
    Rewire (fun x => (r x).2) :=
  .comp .snd h

lemma _root_.OAI.Geometry.Langlands.EF.Rewire.cget {Y : ι → Type} [∀ i, Bits (Y i)]
    {r : α → ∀ i, Y i} (h : Rewire r) (i : ι) :
    Rewire (fun x => r x i) :=
  .comp (.eval i) h

lemma wires (A : Type) [Bits A] : Rewire (fun x : A => x) := .id

end OAI.Geometry.Langlands.EF.Currency
