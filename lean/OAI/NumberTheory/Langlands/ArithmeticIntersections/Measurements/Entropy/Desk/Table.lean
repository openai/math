module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Signal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.MarketBasic

/-!
# Pad tables

Finite join rules; straight (comparable) families of pads.
Also arcs for arbitrary probe packs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter
open scoped Topology

set_option autoImplicit false

open PF
variable [VerticalSystem] {L X : Type} [Finite L] [Finite X]
variable {I : Type*}

/-- Arc for probe packs in a venue. -/
def Bow (V : Venue) (t : ℝ) (m a b : V.B.Pack L) :=
  ∀ ht : t ∈ Set.Icc 0 1, V.B.Blend (Weight.pair t ht) m (fun i => if i then b else a)

variable {V : Venue}

namespace Bow

variable {t} {m a b : V.B.Pack L} (h : Bow V t m a b)
include h

lemma mul {m' a' b'} (k : Bow V t m' a' b') :
    Bow V t (m*m') (a*a') (b*b') := by
  intro ht
  convert! (h ht).mul (k ht) using 1
  funext i; cases i <;> rfl

lemma pull (f : X → L) : Bow V t (V.B.pull f m) (V.B.pull f a) (V.B.pull f b) := by
  intro ht
  convert! (h ht).pull f using 1
  funext i; cases i <;> rfl

lemma vert {u v w} (e : w = (1-t)*u+t*v) :
    Bow V t (V.B.vert w m) (V.B.vert u a) (V.B.vert v b) := by
  intro ht
  convert! (h ht).vert (b := w) (t := fun i => if i then v else u)
    (by simp [e,Weight.pair_bary]) using 1
  funext i; cases i <;> rfl


lemma price (ht : t ∈ Set.Icc 0 1) :
    V.B.price m ≤ ((1-t : ℝ) : EReal)*V.B.price a + t*V.B.price b := by
  simpa [Weight.pair_ebary] using (h ht).price

lemma sample (ht : t ∈ Set.Icc 0 1) (p i) :
    (m p i).price ≤ ((1-t : ℝ) : EReal)*(a p i).price + t*(b p i).price := by
  simpa [Weight.pair_ebary] using (h ht p i).price (V.B.loc p i).bookLaw

omit h

lemma const (x : V.B.Pack L) : Bow V t x x x :=
  fun _ => by simpa using V.B.blend_const _ x

lemma prod (s : Finset I) {m a b : I → V.B.Pack L}
    (h : ∀ i ∈ s, Bow V t (m i) (a i) (b i)) :
    Bow V t (∏ i ∈ s, m i) (∏ i ∈ s, a i) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (t := t) (1 : V.B.Pack L)
  | insert i s hi ih =>
    simp only [Finset.mem_insert,forall_eq_or_imp] at h
    simpa [hi] using h.1.mul (ih h.2)

lemma dil {x : ℝ → V.B.Pack L} (h : V.M.Dil x) {m a b} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : m = (1-t)*a+t*b) : Bow V t (x m) (x a) (x b) := by
  intro ht
  simpa [Weight.pair_bary,hm,apply_ite] using
    h.blend (Weight.pair t ht) (fun i => if i then b else a) (fun _ => 0)
      (by rintro (_|_) <;> assumption)

end Bow


lemma pack_mul_mono {x y a b : V.B.Pack L} (h : x ≤ a) (k : y ≤ b) : x*y ≤ a*b :=
  fun p i => mul_le_mul' (h p i) (k p i)

namespace Pad

lemma Arc.bow {t} {m a b : Pad V L} (h : Arc t m a b) :
    Bow V t m.pack a.pack b.pack := h.diagonal

lemma one_le_pack (a : Pad V L) : 1 ≤ a.pack := pack_mono bot_le

lemma mul_pack (x : V.B.Pack L) (a : Pad V L) : x ≤ x * a.pack :=
  (mul_one _).symm.trans_le (pack_mul_mono le_rfl (one_le_pack a))

lemma pack_join (s : Finset I) (a : I → Pad V L) : (s.sup a).pack = ∏ i ∈ s, (a i).pack := by
  classical
  induction s using Finset.induction_on <;> simp_all

lemma pull_join (s : Finset I) (a : I → Pad V L) (f : X → L) :
    (s.sup a).pull f = s.sup (fun i => (a i).pull f) := by
  classical
  induction s using Finset.induction_on <;> simp_all

lemma vert_join (s : Finset I) (a : I → Pad V L) (d) :
    (s.sup a).vert d = s.sup (fun i => (a i).vert d) := by
  classical
  induction s using Finset.induction_on <;> simp_all

variable [Fintype I]

lemma pack_iSup (a : I → Pad V L) : (⨆ i, a i).pack = ∏ i, (a i).pack := by
  simpa [Finset.sup_eq_iSup] using pack_join Finset.univ a

lemma pull_iSup (a : I → Pad V L) (f : X → L) :
    (⨆ i, a i).pull f = ⨆ i, (a i).pull f := by
  simpa [Finset.sup_eq_iSup] using pull_join Finset.univ a f


lemma vert_iSup (a : I → Pad V L) (d) :
    (⨆ i, a i).vert d = ⨆ i, (a i).vert d := by
  simpa [Finset.sup_eq_iSup] using vert_join Finset.univ a d

lemma OK.iSup {a : I → Pad V L} (h : ∀ i, (a i).OK) : (⨆ i, a i).OK := by
  rw [Pad.OK,pack_iSup]
  exact .prod _ fun i _ => h i

lemma Arc.iSup {t} {m a b : I → Pad V L} (h : ∀ i, Arc t (m i) (a i) (b i)) :
    Arc t (⨆ i, m i) (⨆ i, a i) (⨆ i, b i) := by
  classical
  have k (s : Finset I) : Arc t (s.sup m) (s.sup a) (s.sup b) := by
    induction s using Finset.induction_on with
    | empty => simpa using arc_const t (⊥ : Pad V L)
    | insert i s hi ih => simpa using (h i).sup ih
  simpa [Finset.sup_eq_iSup] using k Finset.univ

end Pad

namespace Pays

lemma pull {a b : Pad V L} {c} (h : Pays a b c) (f : X → L) : Pays (a.pull f) (b.pull f) c := by
  simpa [Pays] using V.B.pull_mono f h

lemma iSup [Fintype I] {a : Pad V L} {b : I → Pad V L} {c : I → ℝ}
    (h : ∀ i, Pays a (b i) (c i)) : Pays a (⨆ i, b i) (∑ i, c i) := by
  classical

  have k (s : Finset I) : Pays a (s.sup b) (∑ i ∈ s, c i) := by
    induction s using Finset.induction_on with
    | empty => simpa using free (bot_le (a := a))
    | insert i s hi ih => simpa [hi] using (h i).sup ih
  simpa [Finset.sup_eq_iSup] using k (Finset.univ)

lemma with_pack {a b : Pad V L} {c} (h : Pays a b c) (x : V.B.Pack L) :
    x * b.pack ≤ V.B.shift (x * a.pack) c := by
  rw [← Samples.mul_shift]; exact pack_mul_mono le_rfl h

end Pays

lemma Shape.iSup [Fintype I] {G : Type} [AddCommGroup G] [Module ℝ G]
    {a : I → G → Pad V L} (h : ∀ i, Shape (a i)) : Shape (fun x => ⨆ i, a i x) where
  arc t x y := .iSup fun i => (h i).arc _ _ _
  dil x := by
    simp only [Pad.pack_iSup]
    exact .prod _ fun i _ => (h i).dil _

/-- Families of pads compatible for comparisons. -/
def Straight (a : ℝ → Pad V L) :=
  ∀ R, V.M.Compatible R (fun t => (a t).pack) (fun t => (a t).pack)

namespace Straight

lemma dot (z : Apt V.N) (v : Plane) (x : Code L) :
    Straight (V := V) (fun t => record (z.site (t • v)) x) := by
  intro R
  have h := V.M.compatible_score R z v x.read (fun _ => 0)
  simp only [mul_zero] at h
  exact h


variable {a b : ℝ → Pad V L}

lemma bot : Straight (fun _ => (⊥ : Pad V L)) :=
  fun _ => V.M.compatible_one _

lemma sup (h : Straight a) (k : Straight b) : Straight (fun t => a t ⊔ b t) :=
  fun _ => (h _).mul (k _)

lemma join (s : Finset I) {f : I → ℝ → Pad V L} (h : ∀ i ∈ s, Straight (f i)) :
    Straight (fun t => s.sup (fun i => f i t)) := by
  intro R
  simp only [Pad.pack_join]
  exact .prod _ fun i hi => h i hi _

lemma iSup [Finite I] {f : I → ℝ → Pad V L} (h : ∀ i, Straight (f i)) :
    Straight (fun t => ⨆ i, f i t) := by
  intro R
  let := Fintype.ofFinite I
  simp only [Pad.pack_iSup]
  exact .prod _ fun i _ => h i _

lemma pull (h : Straight a) (f : X → L) : Straight (fun t => (a t).pull f) :=
  fun _ => (h _).pull _

lemma dil (h : Straight a) : V.M.Dil (fun t => (a t).pack) := (h 0).left

lemma ok (h : Straight a) {t} (ht : 0 ≤ t) : (a t).OK := h.dil.regular ht


lemma arc (h : Straight a) {t x y z} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z = (1-t)*x+t*y) :
    Bow V t (a z).pack (a x).pack (a y).pack :=
  Bow.dil h.dil hx hy hz

end Straight

omit [VerticalSystem] in
lemma join_iSup {G : Type*} [CompleteLattice G] (f g : I → G) :
    (⨆ i, f i) ⊔ (⨆ i, g i) = ⨆ i, f i ⊔ g i :=
  le_antisymm (sup_le (iSup_mono fun _ => le_sup_left) (iSup_mono fun _ => le_sup_right))
    (iSup_le fun _ => sup_le_sup (le_iSup _ _) (le_iSup _ _))


end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
