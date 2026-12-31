module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Rel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Series.BJetUnit

/-!
# Algebra of junction recipes

For nonlinear interactions we work over a ring of spectra. Although
coefficients are representations of fields, formal derivatives are
entered as separate inputs: rephasing can charge different formal
grades. Here we work on the metric recipe after those inputs are in
place. Entries are over a generic series ring.

`Sheet` carries formal inverse-determinant and volume references
extra, not to be confused with the full inverse or volume.
Expression comparisons and estimates mostly reduce to a generic
relation on two rings. Through matrix inversion and square root, the
relation need only control bounded legs and (when fees matter)
save a fixed fee on products in positive grades.

See ADS, §jbelt (raw density series).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod

set_option autoImplicit false

@[expose] public section

noncomputable section

variable {σ τ R S : Type}

/-- A formal metric jet. -/
structure MJ (R : Type) where
  g : Matrix (Fin 4) (Fin 4) R
  dg : Fin 4 → Matrix (Fin 4) (Fin 4) R
  ddg : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) R

def MJ.map (φ : R → S) (u : MJ R) : MJ S :=
  ⟨u.g.map φ, fun i => (u.dg i).map φ, fun i j => (u.ddg i j).map φ⟩

structure Sheet (R : Type) extends MJ R where
  di : R
  base : R
  lam : R

def Sheet.map (φ : R → S) (a : Sheet R) : Sheet S :=
  ⟨a.toMJ.map φ, φ a.di, φ a.base, φ a.lam⟩

variable [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] [Finite σ] [Finite τ]

namespace Sheet

variable (a : Sheet (Series σ R))

/-- The only hypothesis needed for inversion to work. -/
def Good : Prop :=
  a.di 0 * a.g.det 0 = 1

abbrev up := Series.invM a.di a.g
abbrev vol := Series.volM EE.half a.di a.base a.g

abbrev den :=
  EE.density a.lam a.vol a.g a.up a.dg a.ddg

abbrev theta (v : MJ (Series σ R)) :=
  EE.boundary a.vol a.up a.dg v.g v.dg

end Sheet

/-! ## Bounded comparison -/

/-- Save when multiplying in positive grades. -/
def Rebate (P : EE.Rel (Series σ R) (Series τ S)) (q : ℕ) : Prop :=
  ∀ {x y : Series σ R} {x' y' : Series τ S}, P.r q x x' → P.r q y y' →
    x 0 = 0 → x' 0 = 0 → y 0 = 0 → y' 0 = 0 → P.r q (x * y) (x' * y')

theorem rebate_zero (P : EE.Rel (Series σ R) (Series τ S)) : Rebate P 0 :=
  fun hx hy _ _ _ _ => P.mul hx hy

/-- Complete relation in the formal topology. -/
def Trench (P : EE.Rel (Series σ R) (Series τ S)) : Prop :=
  ∀ {q} {x : Series σ R} {x' : Series τ S},
   (∀ k : ℕ, ∃ y y', P.r q y y' ∧
       Series.Agree {m | m.size ≤ k} y x ∧
       Series.Agree {m | m.size ≤ k} y' x') →
   P.r q x x'

namespace Trench

open Series

variable {P : EE.Rel (Series σ R) (Series τ S)} {p q : ℕ} (h : Trench P)
variable {δ : Series σ R} {δ' : Series τ S}

omit [Algebra ℚ R] in
private theorem aux (hδ : δ 0 = 0) (k : ℕ) : (inv1It k δ - 1) 0 = 0 := by
  rw [Series.sub_apply, inv1It_agree hδ k (MI.down_size k).zero,
    inv1_apply_zero, one_apply_zero, sub_self]

include h

theorem ainv (save : Rebate P q) (pair : P.r q δ δ') (z : δ 0 = 0) (z' : δ' 0 = 0) :
    P.r q (inv1 δ) (inv1 δ') := by
  refine h fun k => ⟨_, _, ?_, inv1It_agree z k, inv1It_agree z' k⟩
  have o := P.mono P.one (Nat.zero_le q)
  induction k with
  | zero => simpa only [inv1It_zero]
  | succ k ih =>
    rw [inv1It_succ, inv1It_succ]
    have s := save pair (P.sub ih o) z z' (aux z k) (aux z' k)
    simp only [mul_sub, mul_one] at s
    have s' := P.add s pair
    simp only [sub_add_cancel] at s'
    exact P.sub o s'

theorem asqrt (save : Rebate P q) (pair : P.r q δ δ') (z : δ 0 = 0) (z' : δ' 0 = 0) :
    P.r q (sqrt1 EE.half δ) (sqrt1 EE.half δ') := by
  refine h fun k => ⟨_, _, ?_, sqrt1It_agree _ z k, sqrt1It_agree _ z' k⟩
  refine P.add (P.mono P.one (Nat.zero_le q)) ?_
  induction k with
  | zero =>
    rw [sqrt1Tail_zero, sqrt1Tail_zero]
    exact P.mono P.zero (Nat.zero_le q)
  | succ k ih =>
    rw [sqrt1Tail_succ, sqrt1Tail_succ]
    have m := sqrt1Tail_apply_zero EE.half z k
    have m' := sqrt1Tail_apply_zero EE.half z' k
    exact P.mul_left P.half (P.sub pair (save ih ih m m' m m'))

theorem invvol (save : Rebate P (5 * p))
    {a : Sheet (Series σ R)} {b : Sheet (Series τ S)}
    (ga : a.Good) (gb : b.Good)
    (g : P.mat p a.g b.g) (di : P.r p a.di b.di) (base : P.r p a.base b.base) :
    P.mat (10 * p) a.up b.up ∧ P.r (10 * p) a.vol b.vol := by
  have za : (a.di * a.g.det - 1) 0 = 0 := by simp [show _ = _ from ga]
  have zb : (b.di * b.g.det - 1) 0 = 0 := by simp [show _ = _ from gb]
  have d := P.det g
  have adj := P.adjugate g
  rw [Fintype.card_fin] at d adj
  have pair := P.sub (P.mono (P.mul di d) (show _ ≤ 5 * p by omega))
    (P.mono P.one (Nat.zero_le _))
  constructor
  · exact P.mono_mat (P.smul_mat (P.mul di (h.ainv save pair za zb)) adj) (by omega)
  · exact P.mono (P.mul base (h.asqrt save pair za zb)) (by omega)

structure Booklet (P : EE.Rel (Series σ R) (Series τ S)) (p : ℕ)
    (a : Sheet (Series σ R)) (b : Sheet (Series τ S)) : Prop where
  ga : a.Good
  gb : b.Good
  di : P.r p a.di b.di
  base : P.r p a.base b.base
  lam : P.r p a.lam b.lam
  g : P.mat p a.g b.g
  dg (i) : P.mat p (a.dg i) (b.dg i)
  ddg (i j) : P.mat p (a.ddg i j) (b.ddg i j)

variable {a : Sheet (Series σ R)} {b : Sheet (Series τ S)}
  (save : Rebate P (5 * p)) (m : Booklet P p a b)

include save m

theorem den : P.mat (90 * p) a.den b.den := by
  obtain ⟨i, v⟩ := h.invvol save m.ga m.gb m.g m.di m.base
  have t : p ≤ 10 * p := by omega
  rw [show 90 = 9 * 10 from rfl, Nat.mul_assoc]
  exact P.density (P.mono m.lam t) v (P.mono_mat m.g t) i
    (fun _ => P.mono_mat (m.dg _) t) (fun _ _ => P.mono_mat (m.ddg _ _) t)

theorem theta {v : MJ (Series σ R)} {w : MJ (Series τ S)}
    (g : P.mat p v.g w.g) (dg : ∀ i, P.mat p (v.dg i) (w.dg i)) :
    P.vec (60 * p) (a.theta v) (b.theta w) := by
  obtain ⟨i, e⟩ := h.invvol save m.ga m.gb m.g m.di m.base
  have t : p ≤ 10 * p := by omega
  rw [show 60 = 6 * 10 from rfl, Nat.mul_assoc]
  exact P.boundary e i (fun _ => P.mono_mat (m.dg _) t)
    (P.mono_mat g t) (fun _ => P.mono_mat (dg _) t)

end Trench

/-! ## Per-coefficient relations -/

/-- An additive embedding of multi-indices onto a face. Allows switching
the positive-grade stamps off (a station restriction), and permuting stamps
(spectral conjugation). -/
structure Face (σ τ : Type) [Finite σ] [Finite τ] where
  idx : MI σ → MI τ
  zero : idx 0 = 0
  add (d e) : idx (d + e) = idx d + idx e
  inj : Function.Injective idx
  size (d) : (idx d).size = d.size
  down {d e} : e ≤ idx d → ∃ f, idx f = e

namespace Face

def refl (σ : Type) [Finite σ] : Face σ σ :=
  ⟨id, rfl, fun _ _ => rfl, Function.injective_id, fun _ => rfl, fun _ => ⟨_, rfl⟩⟩

def left (σ τ : Type) [Finite σ] [Finite τ] : Face σ (σ ⊕ τ) where
  idx d := Sum.elim d 0
  zero := funext (by rintro (_ | _) <;> rfl)
  add d e := funext (by rintro (_ | _) <;> rfl)
  inj := fun _ _ h => funext fun i => congrFun h (Sum.inl i)
  size d := by
    let := Fintype.ofFinite σ
    let := Fintype.ofFinite τ
    have e : MI.letters (σ ⊕ τ) = Finset.univ := by ext; simp
    rw [MI.size, e, Fintype.sum_sum_type]
    simp [MI.size, MI.letters]
  down := by
    intro d e h
    refine ⟨fun i => e (.inl i), ?_⟩
    apply funext; rintro (i | j)
    · rfl
    · exact (Nat.eq_zero_of_le_zero (h (.inr j))).symm

theorem left_basis_inl (i : σ) :
    (left σ τ).idx (MI.basis i) = MI.basis (Sum.inl i) := by
  classical
  apply funext
  rintro (a | b) <;> simp [left, MI.basis_apply]

variable (F : Face σ τ)

theorem ne {d} (h : d ≠ 0) : F.idx d ≠ 0 :=
  F.zero ▸ F.inj.ne h

theorem split {B : Type} [AddCommMonoid B] (d : MI σ) (f : MI τ × MI τ → B) :
    ∑ k ∈ (F.idx d).split, f k =
      ∑ k ∈ d.split, f (F.idx k.1, F.idx k.2) := by
  refine (Finset.sum_nbij (fun k => (F.idx k.1, F.idx k.2)) ?_ ?_ ?_ ?_).symm
  · intro k hk
    simpa only [MI.mem_split, ← F.add, F.inj.eq_iff] using hk
  · intro k _ e _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (F.inj h.1) (F.inj h.2)
  · rintro ⟨x, y⟩ h
    obtain ⟨a, rfl⟩ := F.down (MI.fst_le h)
    obtain ⟨b, rfl⟩ := F.down (MI.snd_le h)
    refine ⟨⟨a, b⟩, ?_, rfl⟩
    simpa only [Finset.mem_coe, MI.mem_split, ← F.add, F.inj.eq_iff] using h
  · exact fun _ _ => rfl

end Face

variable {Q : ℕ → MI σ → R → S → Prop}

/-- A coefficient relation; one can impose conditions only for a downward
closed set of grades. -/
structure Circuit (Q : ℕ → MI σ → R → S → Prop) : Prop where
  zero {p d} : Q p d 0 0
  add {p d x x' y y'} : Q p d x x' → Q p d y y' → Q p d (x + y) (x' + y')
  neg {p d x x'} : Q p d x x' → Q p d (-x) (-x')
  mono {p q d x x'} : Q p d x x' → p ≤ q → Q q d x x'
  one : Q 0 0 1 1
  half : Q 0 0 EE.half EE.half
  mul {p q d e x x' y y'} : Q p d x x' → Q q e y y' →
    Q (p + q) (d + e) (x * y) (x' * y')

def Bonus (Q : ℕ → MI σ → R → S → Prop) (p : ℕ) :=
  ∀ ⦃d e : MI σ⦄, d ≠ 0 → e ≠ 0 → ∀ {x x' y y'}, Q p d x x' → Q p e y y' →
    Q p (d + e) (x * y) (x' * y')

namespace Circuit

variable (h : Circuit Q)

include h

omit [Finite σ] in
theorem sum {p d} {ι : Type} {s : Finset ι} {x : ι → R} {y : ι → S}
    (g : ∀ i ∈ s, Q p d (x i) (y i)) :
    Q p d (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact h.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact h.add (g a (Finset.mem_insert_self ..)) (ih fun i hi => g i (Finset.mem_insert_of_mem hi))

variable (F : Face σ τ)

theorem constant {p x y} (m : Q p 0 x y) (d : MI σ) :
    Q p d (Series.C x d) (Series.C y (F.idx d)) := by
  by_cases e : d = 0
  · rwa [e, F.zero, Series.C_zero, Series.C_zero]
  · rw [Series.C_ne _ e, Series.C_ne _ (F.ne e)]
    exact h.zero

/-- Compare coefficients on a face. -/
def rel : EE.Rel (Series σ R) (Series τ S) where
  r p x x' := ∀ d, Q p d (x d) (x' (F.idx d))
  zero _ := h.zero
  one d := h.constant F h.one d
  half d := h.constant F h.half d
  add hx hy d := h.add (hx d) (hy d)
  neg hx d := h.neg (hx d)
  mono hx pq d := h.mono (hx d) pq
  mul hx hy d := by
    rw [Series.mul_apply, Series.mul_apply, F.split]
    refine h.sum fun k hk => ?_
    rw [← MI.mem_split.mp hk]
    exact h.mul (hx k.1) (hy k.2)

theorem trench : Trench (h.rel F) := by
  intro p x y m d
  obtain ⟨a, b, v, s, t⟩ := m d.size
  simpa only [s (le_refl d.size), t (F.size d).le] using v d

theorem rebate {p} (bonus : Bonus Q p) : Rebate (h.rel F) p := by
  intro x y x' y' hx hy zx zx' zy zy' d
  rw [Series.mul_apply, Series.mul_apply, F.split]
  apply h.sum
  rintro ⟨i, j⟩ hk
  rw [← MI.mem_split.mp hk]
  change Q p (i + j) (x i * y j) (x' (F.idx i) * y' (F.idx j))
  by_cases hi : i = 0
  · rw [hi, F.zero, zx, zx', zero_mul, zero_mul]
    exact h.zero
  by_cases hj : j = 0
  · rw [hj, F.zero, zy, zy', mul_zero, mul_zero]
    exact h.zero
  exact bonus hi hj (hx i) (hy j)

end Circuit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod
