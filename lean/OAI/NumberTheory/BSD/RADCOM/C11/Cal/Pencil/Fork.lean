module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Mask

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL.Pencil
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} {V : C.Ob}

/-- Exhibit V as the sum of two copies of the range of m. -/
structure Double (m : Mask V) where
  /-- injections (from m) -/
  i : Bool → V.End
  /-- projections (to m) -/
  r : Bool → V.End
  ri (a b) : r a * i b = if a = b then m.p else 0
  total : i false * r false + i true * r true = 1

structure Fork (V : C.Ob) where
  m : Mask V
  lo : Double m
  hi : Double mᶜ

namespace Double
variable {m : Mask V}
variable (d : Double m) {X Y : Lat V} {p q : V.End}

lemma pr (a) : m.p * d.r a = d.r a := by
  conv_rhs => rw [← mul_one (d.r a), ← d.total]
  cases a <;> simp [mul_add, ← mul_assoc, d.ri]

lemma ip (a) : d.i a * m.p = d.i a := by
  conv_rhs => rw [← one_mul (d.i a), ← d.total]
  cases a <;> simp [add_mul, mul_assoc, d.ri]

def copy (X : Lat V) : Lat V :=
  act (d.i false) X ⊔ act (d.i true) X

lemma copy_mono : Monotone d.copy :=
  fun _ _ h => sup_le_sup (act_mono _ h) (act_mono _ h)

lemma copy_act (X : Lat V) : d.copy (act m.p X) = d.copy X := by
  simp [copy, ← act_mul, ip]

lemma act_copy (a : Bool) (X : Lat V) : act (d.r a) (d.copy X) = act m.p X := by
  cases a <;> simp [copy, act_sup, ← act_mul, d.ri]

lemma act_le_space (a) (X : Lat V) : act (d.r a) X ≤ m.space :=
  m.act_le_space (d.pr a) X

lemma le_copy (h : ∀ a, act (d.r a) Y ≤ X) : Y ≤ d.copy X := by
  calc
    Y ≤ act (d.i false * d.r false) Y ⊔ act (d.i true * d.r true) Y := by
      simpa only [d.total, act_one] using
        act_add (d.i false * d.r false) (d.i true * d.r true) Y
    _ ≤ d.copy X := by
      rw [act_mul, act_mul]
      exact sup_le_sup (act_mono _ (h _)) (act_mono _ (h _))

lemma le_copy_inf_space :
    Y ≤ d.copy (X ⊓ m.space) ↔ ∀ a, act (d.r a) Y ≤ X := by
  constructor
  · intro h a
    refine (act_mono _ h).trans ?_
    rw [act_copy, m.act_fixed inf_le_right]
    exact inf_le_left
  · intro h
    exact d.le_copy fun a => le_inf (h a) (d.act_le_space a Y)

lemma copy_inf (hx : Stable m.p X) (hy : Stable m.p Y) :
    d.copy (X ⊓ Y) = d.copy X ⊓ d.copy Y := by
  refine (le_inf (d.copy_mono inf_le_left) (d.copy_mono inf_le_right)).antisymm ?_
  refine d.le_copy fun a => (act_below_inf ..).trans ?_
  rw [act_copy, act_copy]
  exact inf_le_inf hx hy

@[simp] lemma copy_space : d.copy m.space = ⊤ :=
  top_le_iff.mp (d.le_copy fun _ => d.act_le_space ..)

@[simp] lemma copy_top : d.copy ⊤ = ⊤ :=
  top_le_iff.mp (d.le_copy fun _ => le_top)

@[simp] lemma copy_bot : d.copy ⊥ = ⊥ := by
  simp [copy]

lemma act_copy_eq (h : ∀ a, p * d.i a = d.i a * q) (X : Lat V) :
    act p (d.copy X) = d.copy (act q X) := by
  simp_rw [copy, act_sup, ← act_mul, h]

lemma copy_mask_fixed (m' : Mask V) (h : ∀ a, Commute m'.p (d.i a)) :
    d.copy m'.space = m'.space := by
  unfold Mask.space
  rw [← act_copy_eq (p := m'.p) d h, copy_top]

lemma disjoint (X Y : Lat V) :
    act (d.i false) X ⊓ act (d.i true) Y = ⊥ := by
  apply le_bot_iff.mp
  rw [← d.copy_bot]
  apply d.le_copy
  rintro (_|_)
  · refine (act_mono _ inf_le_right).trans ?_
    simp [← act_mul, d.ri]
  · refine (act_mono _ inf_le_left).trans ?_
    simp [← act_mul, d.ri]

lemma len_copy [C.Length] [C.Complete] (hx : X ≤ m.space) :
    len (d.copy X) = 2 * len X := by
  have h a : len (act (d.i a) X) = len X := by
    apply len_act_eq (b := d.r a)
    rw [← act_mul, d.ri, ite_eq_left rfl, m.act_fixed hx]
  rw [copy, len_pair (d.disjoint ..), h, h, two_mul]

end Double

namespace Fork
variable (f : Fork V) {X Y : Lat V}

/-- Kernel branch first, quotient branch second. -/
def out : Bool → Lat V → Lat V
  | false => fun X => f.lo.copy (X ⊓ f.m.space)
  | true => f.hi.copy

lemma out_mono (b) : Monotone (f.out b) := by
  cases b
  · exact fun _ _ h => f.lo.copy_mono (inf_le_inf_right _ h)
  · exact f.hi.copy_mono

@[simp] lemma out_top (b) : f.out b ⊤ = ⊤ := by
  cases b <;> simp [out]

@[simp] lemma out_bot (b) : f.out b ⊥ = ⊥ := by
  cases b <;> simp [out]

lemma le_out_false :
    Y ≤ f.out false X ↔ ∀ a, act (f.lo.r a) Y ≤ X := f.lo.le_copy_inf_space

lemma out_false_of_stable (hx : Stable f.m.p X) :
    f.out false X = f.lo.copy X := by
  simp only [out]
  rw [← f.m.act_of_stable hx, f.lo.copy_act]

lemma out_inf (b) (hx : Stable f.m.p X) (hy : Stable f.m.p Y) :
    f.out b (X ⊓ Y) = f.out b X ⊓ f.out b Y := by
  cases b
  · rw [f.out_false_of_stable hx, f.out_false_of_stable hy,
      f.out_false_of_stable (hx.inf hy)]
    exact f.lo.copy_inf hx hy
  · exact f.hi.copy_inf (f.m.stable_compl hx) (f.m.stable_compl hy)

lemma stable_out_false {p q : V.End} (hx : Stable p X)
    (h : ∀ a, p * f.lo.r a = f.lo.r a * q) : Stable q (f.out false X) := by
  apply f.le_out_false.mpr
  intro a
  rw [← act_mul, ← h, act_mul]
  exact (act_mono _ (f.le_out_false.mp le_rfl a)).trans hx

lemma stable_out_true {p q : V.End} (hx : Stable p X)
    (h : ∀ a, q * f.hi.i a = f.hi.i a * p) : Stable q (f.out true X) :=
  (f.hi.act_copy_eq h _).le.trans (f.hi.copy_mono hx)

/-- Endomorphisms commuting with the fork coordinates. -/
structure Keeps (p : V.End) : Prop where
  mask : Commute f.m.p p
  lo (a) : Commute p (f.lo.i a)
  hi (a) : Commute p (f.hi.i a)

lemma keeps_compl {m : Mask V} (h : f.Keeps m.p) : f.Keeps mᶜ.p :=
  ⟨m.commute_compl h.mask, fun a => m.commute_compl_left (h.lo a),
    fun a => m.commute_compl_left (h.hi a)⟩

lemma fixed {m : Mask V} (h : f.Keeps m.p) (b) : f.out b m.space = m.space := by
  cases b
  · rw [f.out_false_of_stable (m.stable_space h.mask)]
    exact f.lo.copy_mask_fixed m h.lo
  · exact f.hi.copy_mask_fixed m h.hi

lemma act_out_le {p : V.End} (h : f.Keeps p) (X : Lat V) (b) :
    act p (f.out b X) ≤ f.out b (act p X) := by
  cases b
  · simp only [out]
    rw [f.lo.act_copy_eq (q := p) h.lo]
    apply f.lo.copy_mono
    exact (act_below_inf ..).trans (inf_le_inf_left _ (f.m.stable_space h.mask.symm))
  · exact (f.hi.act_copy_eq h.hi X).le

lemma stable_out {p : V.End} (h : f.Keeps p) (hx : Stable p X) (b) :
    Stable p (f.out b X) :=
  (f.act_out_le h _ _).trans (f.out_mono b hx)

variable [C.Length] [C.Complete]

lemma len_out_false (X : Lat V) :
    len (f.out false X) = 2 * len (X ⊓ f.m.space) :=
  f.lo.len_copy inf_le_right

lemma lengths (X : Lat V) :
    len (f.out false X) + len (f.out true X) = 2 * len X := by
  rw [len_out_false, out, ← f.hi.copy_act X, f.hi.len_copy (f.mᶜ.le_space _),
    ← mul_add, f.m.lengths]

lemma act_out {p : V.End} (h : f.Keeps p) (hp : IsUnit p) (X : Lat V) (b) :
    act p (f.out b X) = f.out b (act p X) := by
  have e := f.lengths (act p X)
  rw [len_act_unit hp, ← f.lengths X] at e
  have a := len_mono (f.act_out_le h X false)
  have c := len_mono (f.act_out_le h X true)
  apply eq_of_len_eq (f.act_out_le h _ _)
  rw [len_act_unit hp] at a c ⊢
  cases b <;> linarith

end Fork
end OAI.NumberTheory.BSD.RADCOM.C11.CAL.Pencil
