module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Slope

/-!
# Lenses

Polarization syntax test. A chord is a graded additive subgroup
of functions on a single tube. Closed under graded multiplication
and arbitrary cell cuts indexed internally by the shard.

A lens acts on slots from a finite set s and an extra input z.
We test lens expressions by requiring preservation of every chord,
with output grade the sum of all input grades. Can do this
operation-by-operation, only needing to reason about grade supports
as we substitute and combine calls. This readily implies among
other things that each variable enters separately linearly in the
strong `Reg` sense. It also implies a syntactic condition (later).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Kaleid

open Zoom Film Filter
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

open Air Mesh
open Function (update)

structure Chord (D : Tube) (T : Type 1) (slot : T → Shard)
    (A : Type) [AddCommMonoid A] where
  ok : A → AddSubgroup (T → Air D)
  one : 1 ∈ ok 0
  mul {a b x y} : x ∈ ok a → y ∈ ok b → x*y ∈ ok (a+b)
  cut {a x} (hx : x ∈ ok a) (i : Chart) (c : ∀ n, Partn n → Cell Plane) :
    (fun t => cut D i (fun n => c n (slot t n)) (x t)) ∈ ok a

/-- A lens (code on spot, slot-vector, extra argument). -/
abbrev Lamp (D : Tube) := Shard → (ℕ → Air D) → Air D → Air D

variable {D : Tube}

structure Clean (s : Finset ℕ) (k : Lamp D) : Prop where
  preserve : ∀ {T slot A} [AddCommMonoid A] (C : Chord D T slot A)
     {x : T → ℕ → Air D} {a : ℕ → A} {z : T → Air D} {b : A},
     (∀ i ∈ s, (fun t => x t i) ∈ C.ok (a i)) →
     z ∈ C.ok b →
     (fun t => k (slot t) (x t) (z t)) ∈ C.ok ((∑ i ∈ s, a i) + b)

namespace Chord

variable {T : Type 1} {slot : T → Shard} {A : Type} [AddCommMonoid A]
    (C : Chord D T slot A) {a : A} {x : T → Air D}

lemma cellwise (h : x ∈ C.ok a) (i c) :
    (fun t => Air.cut D i c (x t)) ∈ C.ok a :=
  C.cut h i (fun n _ => c n)

lemma gate (h : x ∈ C.ok a) (r) :
    (fun t => gate D (slot t) r (x t)) ∈ C.ok a :=
  C.cut h .ab (fun n j => high D.v (post D r n j))

lemma cap (h : x ∈ C.ok a) (i u s) : (fun t => cap D i u s (x t)) ∈ C.ok a :=
  C.cellwise h i _

lemma fin (h : x ∈ C.ok a) (i u s) : (fun t => fin D i u s (x t)) ∈ C.ok a := by
  simp only [fin_eq]
  have hb : (fun t => back D (x t)) ∈ C.ok a := C.cellwise h _ _
  refine add_mem (C.cap h i u s) ?_
  cases s <;> exact C.cellwise hb i _

lemma band (h : x ∈ C.ok a) (i u v) : (fun t => Air.slot D i u v (x t)) ∈ C.ok a :=
  sub_mem (C.cap h _ _ _) (C.cap h _ _ _)

end Chord


namespace Clean

variable {s : Finset ℕ} {k l : Lamp D}

lemma zero : Clean s (0 : Lamp D) := by
  constructor; intros; exact zero_mem _

lemma add (hk : Clean s k) (hl : Clean s l) : Clean s (k+l) := by
  constructor; intro _ _ _ _ C x a _ _ hx hz
  exact add_mem (hk.preserve C (x := x) hx hz) (hl.preserve C hx hz)

lemma sub (hk : Clean s k) (hl : Clean s l) : Clean s (k-l) := by
  constructor; intro _ _ _ _ C x a _ _ hx hz
  exact sub_mem (hk.preserve C (x := x) hx hz) (hl.preserve C hx hz)

lemma sum {ι : Type*} (t : Finset ι) (f : ι → Lamp D) (hf : ∀ i, Clean s (f i)) :
    Clean s (fun w x z => ∑ i ∈ t, f i w x z) := by
  classical
  induction t using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i _ h ih => simp_rw [Finset.sum_insert h]; exact (hf i).add ih

end Clean

namespace Air.Reg


variable {f g : Air D → Air D}

lemma map_add (h : Reg D f) (x y) : f (x+y) = f x + f y := by
  obtain ⟨m,hm⟩ := h
  induction x using hence with | _ a =>
  induction y using hence with | _ b =>
  change f (feed (a+b)) = _
  rw [hm,hm,hm]
  exact same (.of_forall fun n => _root_.map_add (m n) _ _)

lemma van (h : Reg D f) : f 0 = 0 := by
  simpa using (h.map_add 0 0).symm

lemma post (h : Reg D f) (i c) : Reg D (fun x => cut D i c (f x)) := by
  obtain ⟨m,hm⟩ := h
  refine ⟨fun n => ((D.cuts i).proj (c n)).comp (m n),fun a => ?_⟩
  dsimp; rw [hm]; rfl

lemma mul (h : Reg D f) (x) : Reg D (fun t => x*f t) := by
  obtain ⟨m,hm⟩ := h
  induction x using hence with | _ a =>
  refine ⟨fun n => (AddMonoidHom.mulLeft (a n)).comp (m n), fun b => ?_⟩
  dsimp; rw [hm]; rfl

lemma add (h : Reg D f) (k : Reg D g) : Reg D (f+g) :=
  let ⟨m,a⟩ := h
  let ⟨l,b⟩ := k
  ⟨m+l,fun x => by rw [Pi.add_apply,a,b]; rfl⟩

lemma neg (h : Reg D f) : Reg D (-f) :=
  let ⟨m,a⟩ := h
  ⟨-m,fun x => by rw [Pi.neg_apply,a]; rfl⟩


/-- At degree zero force constant; at degree one Reg. -/
private def linear (w) : Chord D (Air D) (fun _ => w) ℕ where
  ok n := {
    carrier := {f | (n = 0 → ∀ x, f x = f 0) ∧ (n = 1 → Reg D f)}
    zero_mem' := ⟨fun _ _ => rfl,fun _ => ⟨0,fun _ => rfl⟩⟩
    add_mem' h k := ⟨fun e x => congrArg₂ (·+·) (h.1 e x) (k.1 e x),
      fun e => add (h.2 e) (k.2 e)⟩
    neg_mem' h := ⟨fun e x => congrArg (-·) (h.1 e x), fun e => neg (h.2 e)⟩
  }
  one := ⟨fun _ _ => rfl, by simp⟩
  mul {a b f g} h k := by
    constructor
    · exact fun e x => congrArg₂ (·*·) (h.1 (by omega) x) (k.1 (by omega) x)
    intro e
    rcases show (a = 0 ∧ b = 1) ∨ (b = 0 ∧ a = 1) by omega with ⟨ea,eb⟩ | ⟨eb,ea⟩
    · rw [show f = fun _ => f 0 from funext (h.1 ea)]
      exact mul (k.2 eb) _
    · rw [mul_comm, show g = fun _ => g 0 from funext (k.1 eb)]
      exact mul (h.2 ea) _
  cut h i c := ⟨fun e x => congrArg _ (h.1 e x),fun e => post (h.2 e) i _⟩

end Air.Reg


namespace Clean

variable {s : Finset ℕ} {k : Lamp D}

lemma z_reg (hk : Clean s k) (w x) : Reg D (k w x) := by
  have m := hk.preserve (Reg.linear w) (a := fun _ => 0) (x := fun _ => x)
    (fun _ _ => ⟨fun _ _ => rfl,by simp⟩) (z := id) (b := 1)
    ⟨by simp,fun _ => ⟨fun _ => .id _,fun _ => rfl⟩⟩
  exact m.2 (by simp)

lemma x_reg (hk : Clean s k) (w x z) {i} (hi : i ∈ s) :
    Reg D (fun t => k w (update x i t) z) := by
  let C := Reg.linear (D := D) w
  have hx : ∀ j ∈ s, (fun t => update x i t j) ∈ C.ok (if j = i then 1 else 0) := by
    intro j _
    by_cases h : j=i
    · subst j; simp only [↓reduceIte,Function.update_self]
      exact ⟨by simp,fun _ => ⟨fun _ => .id _,fun _ => rfl⟩⟩
    · rw [ite_eq_right h]; simp_rw [Function.update_of_ne h]
      exact ⟨fun _ _ => rfl,by simp⟩
  have m := hk.preserve C (x := fun t => update x i t) hx (z := fun _ => z) (b := 0)
    ⟨fun _ _ => rfl,by simp⟩
  exact m.2 (by simp [hi])


private def bound (v : Plane) (hv : v = D.v ∨ v = -D.v) (w) :
    Chord D PUnit (fun _ => w) ℝ where
  ok a := {
    carrier := {x | Bound .ab v a (x .unit)}
    zero_mem' := Under.zero.bound
    add_mem' x y := Bound.add x y
    neg_mem' x := Bound.neg x
  }
  one := Under.one.bound
  mul h k := Bound.mul h k
  cut h _ _ := Bound.axial_cut h hv _ _

lemma bound_add (hk : Clean s k) {v} (hv : v = D.v ∨ v = -D.v)
    {x z b} {f : ℕ → ℝ} (w) (hx : ∀ i ∈ s, Bound .ab v (f i) (x i))
    (hz : Bound .ab v b z) :
    Bound .ab v ((∑ i ∈ s, f i)+b) (k w x z) :=
  hk.preserve (bound v hv w) (x := fun _ => x) (z := fun _ => z) hx hz

lemma pure (hk : Clean s k) {x z b} {f : ℕ → ℝ} (w)
    (hx : ∀ i ∈ s, Pure (f i) (x i)) (hz : Pure b z) :
    Pure ((∑ i ∈ s, f i)+b) (k w x z) := by
  refine ⟨hk.bound_add (.inl rfl) w (fun i hi => (hx i hi).up) hz.up, ?_⟩
  rw [neg_add, ← Finset.sum_neg_distrib]
  exact hk.bound_add (.inr rfl) w (fun i hi => (hx i hi).lo) hz.lo


private lemma sharpen (hk : Clean s k) {x z w} (ne : pick D w (k w x z) ≠ 0)
    (t : Finset ℕ) (h : t ⊆ s) :
    ∃ y, (∀ i ∈ t, ∃ r, y i = pick D r (x i)) ∧
      (∀ i ∉ t, y i = x i) ∧ pick D w (k w y z) ≠ 0 := by
  induction t using Finset.induction with
  | empty => exact ⟨x, by simp, by simp, ne⟩
  | insert i t hi ih =>
    obtain ⟨hs,ht⟩ := Finset.insert_subset_iff.mp h
    obtain ⟨y,hy,ey,n⟩ := ih ht
    rw [← Function.update_eq_self i y,ey i hi] at n
    have : ∃ r, pick D w (k w (update y i (pick D r (x i))) z) ≠ 0 := by
      by_contra! he
      exact n (detect D ((hk.x_reg w y z hs).post .ab (strip D w)) _ he)
    obtain ⟨r,hr⟩ := this
    refine ⟨_, ?_, ?_,hr⟩
    · intro j hj
      by_cases e : j=i
      · subst j; exact ⟨_,Function.update_self ..⟩
      rw [Function.update_of_ne e]
      exact hy _ ((Finset.mem_insert.mp hj).resolve_left e)
    · intro j hj
      simp only [Finset.mem_insert,not_or] at hj
      rw [Function.update_of_ne hj.1,ey _ hj.2]


lemma finite {v : ℝ} (hv : 0 < v) {x y : Air D} {r} (h : Rises D x)
    (e : y = pick D r x) (nf : ¬ Bound .ab (-D.v) (-(v+1)) y) :
    ∃ f : ℝ, 0 ≤ f ∧ Pure (f*v) y := by
  subst y
  have ne : pick D r x ≠ 0 := fun g => nf (by rw [g]; exact Under.zero.bound)
  have lo : ((0:ℝ) : EReal) ≤ stamp D r :=
    stamp_ge (by rw [neg_zero]; exact Under.bound h) ne
  have hi : stamp D r < (↑(v+1 : ℝ) : EReal) :=
    lt_of_not_ge fun g => nf (pick_ge D r g _)
  generalize e : stamp D r = t at lo hi
  induction t with
  | bot => simp at lo
  | top => simp at hi
  | coe a =>
    refine ⟨a/v,div_nonneg (EReal.coe_le_coe_iff.mp lo) hv.le, ?_⟩
    rw [div_mul_cancel₀ _ hv.ne']
    exact pick_pure D _ e _

end Clean

/-- A pure tuple with fractions. -/
structure Row (v : ℝ) (s : Finset ℕ) (f : ℕ → ℝ) (b : ℝ)
    (x : ℕ → Air D) (z : Air D) : Prop where
  nn : ∀ i ∈ s, 0 ≤ f i
  tail : 0 ≤ b
  left : ∀ i ∈ s, Pure (f i*v) (x i)
  right : Pure (b*v) z
  total : (∑ i ∈ s, f i) + b = 1


variable {s : Finset ℕ} {k : Lamp D}

/-- Detect any error on a positive spot using only pure tuples totaling
exactly its mark. -/
lemma Clean.see (hk : Clean s k) {v : ℝ} (hv : 0 < v) {w x z}
    (hw : stamp D w = v) (hx : ∀ i ∈ s, Rises D (x i)) (hz : Rises D z)
    (test : ∀ y r f b, (∀ i ∈ s, ∃ u, y i = pick D u (x i)) →
      Row v s f b y (pick D r z) → k w y (pick D r z) = 0) :
    pick D w (k w x z) = 0 := by
  by_contra ne
  obtain ⟨y,hy,-,ny⟩ := hk.sharpen ne s le_rfl
  obtain ⟨r,n⟩ : ∃ r, pick D w (k w y (pick D r z)) ≠ 0 := by
    by_contra! h
    exact ny (detect D ((hk.z_reg w y).post .ab (strip D w)) _ h)
  have lx (i) (hi : i ∈ s) : Bound .ab (-D.v) 0 (y i) :=
    let ⟨_,e⟩ := hy _ hi
    e.symm ▸ Under.bound ((hx _ hi).cut _ _)
  have lz : Bound .ab (-D.v) 0 (pick D r z) := Under.bound (hz.cut _ _)
  have out : ¬ Bound .ab (-D.v) (-(v+1)) (k w y (pick D r z)) :=
    fun h => (not_le_of_gt (EReal.coe_lt_coe_iff.mpr (lt_add_one v)))
      ((stamp_ge h n).trans hw.le)

  obtain ⟨b,nb,pb⟩ := Clean.finite hv (r := r) hz rfl (fun h => out (by
    simpa using hk.bound_add (.inr rfl) w lx h))
  have yf (i) (hi : i ∈ s) : ∃ a : ℝ, 0 ≤ a ∧ Pure (a*v) (y i) := by
    obtain ⟨u,e⟩ := hy _ hi
    refine Clean.finite hv (hx _ hi) e (fun h => out ?_)
    have hxs : ∀ j ∈ s, Bound .ab (-D.v) (if j=i then -(v+1) else 0) (y j) := by
      intro j hj
      split
      · next eq => exact eq.symm ▸ h
      · exact lx _ hj
    simpa [hi] using hk.bound_add (.inr rfl) w hxs lz
  choose! f hf pf using yf
  have total := (hk.pure w pf pb).stamp_eq n
  rw [← Finset.sum_mul, ← add_mul, hw, EReal.coe_eq_coe_iff] at total
  have e := test _ r f b hy ⟨hf,nb,pf,pb,mul_right_cancel₀ hv.ne'
    (total.symm.trans (one_mul _).symm)⟩
  exact n (by rw [e,map_zero])

end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
