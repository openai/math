module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.MarketPrices
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack

/-!
# Pads: PF packs of states

Fixed venue: samples/market/book/apartment. This is the environment
for one packet comparison problem N. We only run entropy desks
on states, not general probes; when applying general comparisons,
labelling pads by their packs of probes.

Rate (cold price), heat (local price), average are real for
Nice pads.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Desk

open Filter
open scoped Topology

set_option autoImplicit false


open PF

structure Venue [VerticalSystem] where
  N : Type
  [nt : Nontrivial N]
  tripod : Nonempty (Fin 3 ↪ N)
  ap : Apt N
  B : Samples N
  M : PF.Market B
  [law : M.Law]
  fields : Set GField

attribute [instance] Venue.nt Venue.law

variable [VerticalSystem]

/-- Pair of samples for the robustness assertions:
first determines W, second determines the embedding.
We allow a 'ghost' coordinate (final ℕ); diagonal takes ghost 0.
Real files and their readings don't use it, except internally at
intermediate mixed pads to let some worlds test assignments varying
with the ghost (for using the literal K splitting theorem).
All prices are still at diagonal samples only. -/
abbrev Venue.cross (V : Venue) : Samples V.N where
  sample p := V.B.sample p × V.B.sample p × ℕ
  loc p i := V.B.loc p i.1
  emb p i := V.B.emb p i.2.1
  mean p := (V.B.mean p).map fun i => (i,i,0)

def Pad (V : Venue) (L : Type) [Finite L] :=
  ∀ p : Nat.Primes, ∀ i : V.cross.sample p, State (V.cross.loc p i).D.data L

variable {V : Venue} {L X Y : Type} [Finite L] [Finite X] [Finite Y]

namespace Pad

instance : CompleteLattice (Pad V L) := by unfold Pad; infer_instance

def pack (a : Pad V L) : V.B.Pack L :=
  fun p i => (a p (i,i,0)).val

def pull (a : Pad V L) (f : X → L) : Pad V X :=
  fun p i => (a p i).pull f


def vert (a : Pad V L) (t : ℝ) : Pad V L :=
  fun p i => (V.cross.loc p i).D.vertState t (a p i)

/-- Independent pads sharing samples. -/
def both (a : Pad V L) (b : Pad V X) : Pad V (L × X) :=
  a.pull Prod.fst ⊔ b.pull Prod.snd

def OK (a : Pad V L) : Prop :=
  V.M.Regular a.pack

def rate (a : Pad V L) : ℝ := (V.B.price a.pack).toReal

def heat (a : Pad V L) (p : Nat.Primes) (i : V.B.sample p) : ℝ := (a.pack p i).price.toReal

def avg (a : Pad V L) (p : Nat.Primes) : ℝ := V.B.mean p (a.heat p)

def loss (a : Pad V L) (p : Nat.Primes) : ℝ := a.rate - a.avg p

@[simp] lemma pack_bot : (⊥ : Pad V L).pack = 1 := rfl
@[simp] lemma pack_sup (a b : Pad V L) : (a ⊔ b).pack = a.pack * b.pack := rfl
@[simp] lemma pack_pull (a : Pad V L) (f : X → L) :
    (a.pull f).pack = V.B.pull f a.pack := rfl
@[simp] lemma pack_vert (a : Pad V L) (t) :
    (a.vert t).pack = V.B.vert t a.pack := rfl

lemma pack_mono : Monotone (pack : Pad V L → _) := fun _ _ h p i => h p (i,i,0)

def showPack (a : Pad V L) : V.cross.Pack L := fun p i => (a p i).val

@[simp] lemma showPack_bot : (⊥ : Pad V L).showPack = 1 := rfl
@[simp] lemma showPack_sup (a b : Pad V L) :
    (a ⊔ b).showPack = a.showPack * b.showPack := rfl
@[simp] lemma showPack_pull (a : Pad V L) (f : X → L) :
    (a.pull f).showPack = V.cross.pull f a.showPack := rfl
@[simp] lemma showPack_vert (a : Pad V L) (t) :
    (a.vert t).showPack = V.cross.vert t a.showPack := rfl

lemma showPack_injective : Function.Injective (showPack : Pad V L → _) := by
  intro a b e
  exact le_antisymm (show a.showPack ≤ b.showPack from e.le) (show b.showPack ≤ a.showPack from e.ge)

@[simp] lemma pull_bot (f : X → L) : (⊥ : Pad V L).pull f = ⊥ :=
  showPack_injective (by simp)

@[simp] lemma pull_sup (a b : Pad V L) (f : X → L) :
    (a ⊔ b).pull f = a.pull f ⊔ b.pull f :=
  showPack_injective (by simp)

@[simp] lemma vert_bot (t) : (⊥ : Pad V L).vert t = ⊥ :=
  showPack_injective (by simp)

@[simp] lemma vert_sup (a b : Pad V L) (t) :
    (a ⊔ b).vert t = a.vert t ⊔ b.vert t :=
  showPack_injective (by simp)

lemma vert_pull (a : Pad V L) (f : X → L) (t) :
    (a.pull f).vert t = (a.vert t).pull f :=
  showPack_injective (by simp [Samples.vert_pull])

@[simp] lemma vert_zero (a : Pad V L) : a.vert 0 = a :=
  showPack_injective (by simp)

lemma vert_vert (a : Pad V L) (t u) : (a.vert t).vert u = a.vert (t+u) :=
  showPack_injective (by simp [Samples.vert_vert])

lemma vert_mono {a b : Pad V L} (h : a ≤ b) (t) : a.vert t ≤ b.vert t :=
  V.cross.vert_mono t (show a.showPack ≤ _ from h)

lemma pull_mono {a b : Pad V L} (h : a ≤ b) (f : X → L) : a.pull f ≤ b.pull f :=
  V.cross.pull_mono f (show a.showPack ≤ _ from h)

@[simp] lemma heat_vert (a : Pad V L) (p i t) : (a.vert t).heat p i = a.heat p i := by
  simp [heat, Samples.vert]

@[simp] lemma rate_vert (a : Pad V L) (t) : (a.vert t).rate = a.rate := by simp [rate]

@[simp] lemma avg_vert (a : Pad V L) (p t) : (a.vert t).avg p = a.avg p := by
  unfold avg
  congr 1; ext; apply heat_vert

@[simp] lemma loss_vert (a : Pad V L) (p t) : (a.vert t).loss p = a.loss p := by simp [loss]

lemma ok_bot : (⊥ : Pad V L).OK := V.M.regular_one

namespace OK

variable {a b : Pad V L} {c : Pad V X}

lemma regular (h : a.OK) : V.M.Regular a.pack := h
lemma sup (h : a.OK) (k : b.OK) : (a ⊔ b).OK := h.regular.mul k
lemma pull (h : a.OK) (f : X → L) : (a.pull f).OK := h.regular.pull f
lemma vert (h : a.OK) (t) : (a.vert t).OK := h.regular.vert t
lemma both (h : a.OK) (k : c.OK) : (a.both c).OK := (h.pull _).sup (k.pull _)

end OK

/-- Also require nonnegative heat at all samples. Not guaranteed even
on nonempty alphabets (possible cancellation). -/
structure Nice (a : Pad V L) : Prop where
  ok : a.OK
  nonneg : ∀ p i, 0 ≤ (a.pack p i).price

lemma nice_unit : (⊥ : Pad V Unit).Nice :=
  ⟨ok_bot, fun _ _ => Probe.price_unit_one.ge⟩

namespace Nice

variable {a b : Pad V L} {c : Pad V X}

lemma sup (ha : a.Nice) (hb : b.OK) : (a ⊔ b).Nice :=
  ⟨ha.ok.sup hb, fun p i =>
    (ha.nonneg p i).trans (Probe.price_mono (pack_mono le_sup_left p i))⟩

lemma vert (ha : a.Nice) (t) : (a.vert t).Nice :=
  ⟨ha.ok.vert t, fun p i => by simpa [Samples.vert] using ha.nonneg p i⟩

lemma both (ha : a.Nice) (hc : c.Nice) : (a.both c).Nice := by
  refine ⟨ha.ok.both hc.ok, fun p i =>
    (add_nonneg (ha.nonneg p i) (hc.nonneg p i)).trans (Probe.price_prod _ _).ge⟩

lemma price_eq (ha : a.Nice) : V.B.price a.pack = a.rate := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  obtain ⟨i⟩ := (V.B.mean p).nonempty
  have hn := (ha.nonneg p i).trans (V.B.le_price ..)
  exact (EReal.coe_toReal ha.ok.regular.lt_top.ne (ne_bot_of_le_ne_bot (by simp) hn)).symm

lemma sample_eq (ha : a.Nice) (p i) : (a.pack p i).price = a.heat p i :=
  (EReal.coe_toReal
    ((V.B.le_price ..).trans_lt ha.ok.regular.lt_top).ne
    (ne_bot_of_le_ne_bot (by simp) (ha.nonneg p i))).symm

lemma heat_le (ha : a.Nice) (p i) : a.heat p i ≤ a.rate := by
  rw [← EReal.coe_le_coe_iff, ← ha.sample_eq, ← ha.price_eq]
  exact V.B.le_price ..

lemma heat_nonneg (ha : a.Nice) (p i) : 0 ≤ a.heat p i :=
  EReal.toReal_nonneg (ha.nonneg p i)

lemma bounded (ha : a.Nice) (p) : HasBound (a.heat p) :=
  .of_le (ha.heat_nonneg p) (ha.heat_le p)

lemma av_eq (ha : a.Nice) (p) : V.B.av p a.pack = a.avg p := by
  simp_rw [Samples.av_eq, ha.sample_eq]
  exact (V.B.mean p).upper_coe (ha.bounded p)

lemma avg_le (ha : a.Nice) (p) : a.avg p ≤ a.rate :=
  (V.B.mean p).le_const (ha.bounded p) (ha.heat_le p)

lemma loss_nonneg (ha : a.Nice) (p) : 0 ≤ a.loss p :=
  sub_nonneg.mpr (ha.avg_le p)

lemma rate_both (ha : a.Nice) (hc : c.Nice) : (a.both c).rate = a.rate + c.rate := by
  rw [← EReal.coe_eq_coe_iff, ← (ha.both hc).price_eq, EReal.coe_add,
    ← ha.price_eq, ← hc.price_eq]
  exact ha.ok.regular.price_prod hc.ok.regular

lemma heat_both (ha : a.Nice) (hc : c.Nice) (p i) :
    (a.both c).heat p i = a.heat p i + c.heat p i := by
  rw [← EReal.coe_eq_coe_iff, ← (ha.both hc).sample_eq, EReal.coe_add,
    ← ha.sample_eq, ← hc.sample_eq]
  exact Probe.price_prod ..

lemma avg_both (ha : a.Nice) (hc : c.Nice) (p) :
    (a.both c).avg p = a.avg p + c.avg p := by
  simp [avg, funext (ha.heat_both hc p), Mean.add]

lemma loss_both (ha : a.Nice) (hc : c.Nice) (p) :
    (a.both c).loss p = a.loss p + c.loss p := by
  rw [loss, loss, loss, ha.rate_both hc, ha.avg_both hc]
  ring

lemma rate_le_add (ha : a.Nice) (hb : b.Nice) {d : ℝ}
    (h : a.pack ≤ V.B.shift b.pack d) :
    a.rate ≤ b.rate + d := by
  rw [← EReal.coe_le_coe_iff, ← ha.price_eq, EReal.coe_add,
    ← hb.price_eq, ← Samples.price_shift]
  exact V.B.price_mono h

lemma rate_mono (ha : a.Nice) (hb : b.Nice) (h : a ≤ b) : a.rate ≤ b.rate := by
  rw [← EReal.coe_le_coe_iff, ← ha.price_eq, ← hb.price_eq]
  exact V.B.price_mono (pack_mono h)

end Nice

@[simp] lemma heat_unit (p i) : (⊥ : Pad V Unit).heat p i = 0 := by
  simp [heat, Probe.price_unit_one]

@[simp] lemma avg_unit (p) : (⊥ : Pad V Unit).avg p = 0 := by
  simp [avg, funext (heat_unit p)]

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma rate_unit : (⊥ : Pad V Unit).rate = 0 := by
  refine le_antisymm ?_ (by simpa using nice_unit.avg_le (V := V) ⟨2,Nat.prime_two⟩)
  rw [← EReal.coe_le_coe_iff, ← nice_unit.price_eq]
  exact V.B.price_le fun _ _ => Probe.price_unit_one.le

@[simp] lemma loss_unit (p) : (⊥ : Pad V Unit).loss p = 0 := by simp [loss]

/-- Convex blend: m in the middle, a b on outsides. -/
def Arc (t : ℝ) (m a b : Pad V L) : Prop :=
  ∀ ht : t ∈ Set.Icc 0 1, V.cross.Blend (Weight.pair t ht) m.showPack
    (fun i => if i then b.showPack else a.showPack)

lemma arc_const (t) (a : Pad V L) : Arc t a a a := by
  intro ht
  simpa using V.cross.blend_const (Weight.pair t ht) a.showPack

namespace Arc

variable {m a b m' a' b' : Pad V L} {t : ℝ}

lemma sup (h : Arc t m a b) (k : Arc t m' a' b') :
    Arc t (m ⊔ m') (a ⊔ a') (b ⊔ b') := by
  intro ht
  convert! (h ht).mul (k ht) using 1
  funext i
  cases i <;> rfl

lemma pull (h : Arc t m a b) (f : X → L) :
    Arc t (m.pull f) (a.pull f) (b.pull f) := by
  intro ht
  convert! (h ht).pull f using 1
  funext i
  cases i <;> rfl

lemma vert (h : Arc t m a b) {u v w : ℝ} (e : w = (1-t)*u + t*v) :
    Arc t (m.vert w) (a.vert u) (b.vert v) := by
  intro ht
  have he : w = (Weight.pair t ht).bary (fun i => if i then v else u) := by
    simp [Weight.pair_bary, e]
  convert! (h ht).vert he using 1
  funext i
  cases i <;> rfl

lemma diagonal (h : Arc t m a b) (ht : t ∈ Set.Icc 0 1) :
    V.B.Blend (Weight.pair t ht) m.pack (fun i => if i then b.pack else a.pack) := by
  intro p i
  convert! (h ht p (i,i,0)) using 1
  funext j; cases j <;> rfl

lemma rate_bound (h : Arc t m a b) (ht : t ∈ Set.Icc 0 1)
    (hm : m.Nice) (ha : a.Nice) (hb : b.Nice) :
    m.rate ≤ (1-t)*a.rate + t*b.rate := by
  simpa only [Weight.pair_ebary, reduceCtorEq, ↓reduceIte, hm.price_eq, ha.price_eq, hb.price_eq,
    ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] using (h.diagonal ht).price

lemma heat_bound (h : Arc t m a b) (ht : t ∈ Set.Icc 0 1)
    (hm : m.Nice) (ha : a.Nice) (hb : b.Nice) (p i) :
    m.heat p i ≤ (1-t)*a.heat p i + t*b.heat p i := by
  simpa only [Weight.pair_ebary, reduceCtorEq, ↓reduceIte, hm.sample_eq, ha.sample_eq,
    hb.sample_eq, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] using
    (h.diagonal ht p i).price (V.B.loc p i).bookLaw

lemma avg_bound (h : Arc t m a b) (ht : t ∈ Set.Icc 0 1)
    (hm : m.Nice) (ha : a.Nice) (hb : b.Nice) (p) :
    m.avg p ≤ (1-t)*a.avg p + t*b.avg p := by
  rw [avg, avg, avg, ← Mean.const_mul, ← Mean.const_mul, ← Mean.add]
  apply (V.B.mean p).mono (hm.bounded p) _ (h.heat_bound ht hm ha hb p)
  exact ((HasBound.const _).mul (ha.bounded p)).add ((HasBound.const _).mul (hb.bounded p))

end Arc

end Pad

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
