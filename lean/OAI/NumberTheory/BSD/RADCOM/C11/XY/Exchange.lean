module

public import OAI.NumberTheory.BSD.RADCOM.C11.XY.Root
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Exchange and two-coordinate interpolation
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace OAI.NumberTheory.BSD.RADCOM.C11.XY

variable {T k R : Type*} [Zero T] [Field k] [Ring R] [Algebra k R]

/-- Intertwining the interpolation arrows. -/
def Transfers (b : ℕ) (U V : ℕ → Set (T → R)) (p : T → R) : Prop :=
  ∀ (D : Finset T) (_ : b ≤ D.card) (s) (_ : s ∈ D) (t),
    p t * coeff (U D.card) D s t = coeff (V D.card) D s t * p s

variable {B : Base T k} {b : ℕ} {U V : ℕ → Set (T → R)}

omit [Zero T] in
lemma Transfers.at_deg {p} (h : Transfers b U V p)
    {d} (hd : b ≤ d) {D : Finset T} (hc : D.card = d)
    {s} (hs : s ∈ D) (t) :
    p t * coeff (U d) D s t = coeff (V d) D s t * p s := by
  subst d; exact h _ hd _ hs t

/-- Reconstruction of a path. The high codes, after removing the `tau` gauges,
are normalized with the displayed root coordinates. -/
structure Trace (B : Base T k) (b : ℕ) (U : ℕ → Set (T → R)) where
  tau : T → Rˣ
  based : tau 0 = 1
  C : ℕ → Set (T → R)
  z : Root B C
  eqn {d} : b ≤ d → strip tau (U d) = C d

variable [Infinite T]

lemma High.trace (P : High B b U) : Nonempty (Trace B b U) := by
  obtain ⟨z⟩ := P.lower.normal.root
  refine ⟨P.lower.tau, P.lower.tau_zero, _, z, ?_⟩
  intro d hd
  rw [P.low_eq hd]

omit [Infinite T] in
lemma Normal.coeff_one (N : Normal B U) (s t : T) :
    coeff (U 1) {s} s t = 1 := by
  exact congrFun (N.c1.ext_one (N.c1.coeff_mem (card_singleton s) s) N.one s
    (N.c1.coeff_self (card_singleton s) (mem_singleton_self _))) t

omit [Infinite T] in
lemma transfer_lower (P : High B 1 U) (Q : High B 1 V)
    {p} (h : Transfers b U V p) : Transfers 1 U V p := by
  intro D hd s hs t
  obtain ⟨F, hc, hs', a, m⟩ := coeff_lift B R rfl hd (le_max_right b _) hs t
  rw [m U P, m V Q, mul_smul_comm, smul_mul_assoc,
    h.at_deg (le_max_left b _) hc hs']

omit [Infinite T] in
lemma Trace.read (A : Trace B b U) (A' : Trace B b V)
    (P : High B b U) (Q : High B b V)
    {p : T → R} (h : Transfers b U V p) :
    (∀ t, p t * ↑(A.tau t) = ↑(A'.tau t) * p 0) ∧
    p 0 * A.z.X = A'.z.X * p 0 ∧
    p 0 * A.z.Y = A'.z.Y * p 0 := by
  let q (t) := ↑((A'.tau t)⁻¹) * p t * ↑(A.tau t)
  have hq : Transfers b A.C A'.C q := by
    intro D hd s hs t
    rw [← A.eqn hd, ← A'.eqn hd, (P.code hd).coeff_strip _ rfl hs,
      (Q.code hd).coeff_strip _ rfl hs]
    simp only [q, mul_assoc, Units.mul_inv_cancel_left]
    rw [← mul_assoc (p t), h D hd s hs t, mul_assoc]
  have qlow := transfer_lower A.z.normal.toHigh A'.z.normal.toHigh hq
  have qc (t) : q t = p 0 := by
    have u := qlow.at_deg le_rfl (card_singleton 0) (mem_singleton_self _) t
    rw [A.z.normal.coeff_one, A'.z.normal.coeff_one, mul_one, one_mul] at u
    rw [u]
    simp [q, A.based, A'.based]
  constructor
  · intro t
    rw [← qc t]; dsimp [q]
    rw [mul_assoc, Units.mul_inv_cancel_left]
  · apply A.z.intertwine
    intro D hc s hs t
    simpa only [qc] using qlow.at_deg (by decide) hc hs t

/-- Horizontal and vertical interpolation commute around rectangles.
`hor y d` is the degree d horizontal code at height y.
`vert x d` is the vertical code at x.
-/
structure Grid (B : Base T k) (b : ℕ) (hor vert : T → ℕ → Set (T → R)) : Prop where
  row (y) : High B b (hor y)
  col (x) : High B b (vert x)
  exchange (D : Finset T) (hd : b ≤ D.card) (s) (hs : s ∈ D) (t) :
    Transfers b (vert s) (vert t) (fun y => coeff (hor y D.card) D s t)

variable {hor vert : T → ℕ → Set (T → R)}

namespace Grid
omit [Infinite T]

lemma swap (G : Grid B b hor vert) : Grid B b vert hor where
  row := G.col
  col := G.row
  exchange E he u hu v D hd s hs t :=
    (G.exchange D hd s hs t E he u hu v).symm

/-- Vertical transport intertwines horizontal interpolation. -/
lemma along (G : Grid B b hor vert) (C : ∀ x, Trace B b (vert x)) (y : T) :
    Transfers b (hor 0) (hor y) (fun x => ↑((C x).tau y)) := by
  intro D hd s hs t
  exact (((C s).read (C t) (G.col s) (G.col t) (G.exchange D hd s hs t)).1 y).symm

lemma commute_tau (G : Grid B b hor vert)
    (A : ∀ y, Trace B b (hor y)) (C : ∀ x, Trace B b (vert x)) (x y : T) :
    (C x).tau y * (A 0).tau x = (A y).tau x * (C 0).tau y :=
  Units.ext (((A 0).read (A y) (G.row 0) (G.row y) (G.along C y)).1 x)

lemma commute_coords (G : Grid B b hor vert)
    (A : Trace B b (hor 0)) (C : ∀ x, Trace B b (vert x)) :
    Commute A.z.X (C 0).z.X ∧ Commute A.z.X (C 0).z.Y ∧
    Commute A.z.Y (C 0).z.X ∧ Commute A.z.Y (C 0).z.Y := by
  have hX : Transfers b (hor 0) (hor 0) (fun x => (C x).z.X) := by
    intro D hd s hs t
    exact ((C s).read (C t) (G.col s) (G.col t) (G.exchange D hd s hs t)).2.1.symm
  have hY : Transfers b (hor 0) (hor 0) (fun x => (C x).z.Y) := by
    intro D hd s hs t
    exact ((C s).read (C t) (G.col s) (G.col t) (G.exchange D hd s hs t)).2.2.symm
  have hx := (A.read A (G.row 0) (G.row 0) hX).2
  have hy := (A.read A (G.row 0) (G.row 0) hY).2
  exact ⟨hx.1.symm, hy.1.symm, hx.2.symm, hy.2.symm⟩

end Grid

lemma Grid.strip_row (G : Grid B b hor vert) (A : Trace B b (hor 0))
    (C : ∀ x, Trace B b (vert x)) (y : T) {d} (hd : b ≤ d) :
    strip (fun x => (C x).tau y * A.tau x) (hor y d) = A.C d := by
  let p (x) := (C x).tau y
  have e : strip p (hor y d) = hor 0 d := by
    have c := (G.row 0).code hd
    have c' := (G.row y).code hd
    obtain ⟨_, hc⟩ := exists_card_eq (α := T) d
    exact c.eq_strip c' p (c.map_of_intertwine c' hc _
      fun _ hs => (G.along C y).at_deg hd hc hs)
  change strip (p * A.tau) _ = _
  rw [strip_comp, e, A.eqn hd]

/-- A simultaneous reconstruction. Coordinates commute and all outputs
commute with any element that intertwines all the given codes. -/
structure Recovery (B : Base T k) (b : ℕ) (hor vert : T → ℕ → Set (T → R)) where
  tau : T → T → Rˣ
  based : tau 0 0 = 1
  H : ℕ → Set (T → R)
  V : ℕ → Set (T → R)
  zh : Root B H
  zv : Root B V
  row {d} (hd : b ≤ d) (y) : strip (fun x => tau x y) (hor y d) = H d
  col {d} (hd : b ≤ d) (x) : strip (tau x) (vert x d) = V d
  commute : Commute zh.X zv.X ∧ Commute zh.X zv.Y ∧ Commute zh.Y zv.X ∧ Commute zh.Y zv.Y
  central (p : R)
    (hr : ∀ y, Transfers b (hor y) (hor y) (fun _ => p))
    (hc : ∀ x, Transfers b (vert x) (vert x) (fun _ => p)) :
    (∀ x y, Commute p (tau x y : R)) ∧
    (Commute p zh.X ∧ Commute p zh.Y) ∧ (Commute p zv.X ∧ Commute p zv.Y)

lemma Grid.recover (G : Grid B b hor vert) : Nonempty (Recovery B b hor vert) := by
  let A := fun y => Classical.choice (G.row y).trace
  let C := fun x => Classical.choice (G.col x).trace
  refine ⟨(fun x y => (C x).tau y * (A 0).tau x), ?_, _, _, (A 0).z, (C 0).z,
    (fun hd y => G.strip_row _ C y hd), ?_, G.commute_coords _ C, ?_⟩
  · rw [(A 0).based, (C 0).based, mul_one]
  · intro d hd x
    simp_rw [G.commute_tau A C x]
    exact G.swap.strip_row _ A x hd
  · intro p hr hc
    have h := (A 0).read (A 0) (G.row 0) (G.row 0) (hr 0)
    have v (x) := (C x).read (C x) (G.col x) (G.col x) (hc x)
    exact ⟨fun x y => Commute.mul_right ((v x).1 y) (h.1 x), h.2, (v 0).2⟩


omit [Infinite T] in
/-- If the gauged interpolation arrows at just one degree are available
in a subalgebra, then so are gauge transport and coordinates. -/
lemma Root.read_subalgebra {R' : Type*} [Ring R'] [Algebra k R']
    (z : Root B U) (φ : R →ₐ[k] R') (p : T → R'ˣ) (S : Subalgebra k R')
    {d} (hd : 4 ≤ d)
    (h : ∀ (D : Finset T), D.card = d → ∀ s ∈ D, ∀ t,
      ↑(p t) * φ (coeff (U d) D s t) * ↑((p s)⁻¹) ∈ S) :
    (∀ s t, (p t : R') * ↑((p s)⁻¹) ∈ S) ∧
    ↑(p 0) * φ z.X * ↑((p 0)⁻¹) ∈ S ∧
    ↑(p 0) * φ z.Y * ↑((p 0)⁻¹) ∈ S := by
  have low (n) (hn : 1 ≤ n) (hn' : n ≤ 2)
      {D : Finset T} (hc : D.card = n) {s} (hs : s ∈ D) (t) :
      ↑(p t) * φ (coeff (U n) D s t) * ↑((p s)⁻¹) ∈ S := by
    obtain ⟨F, hc', hs', a, m⟩ := coeff_lift B R hc hn (e := d) (by omega) hs t
    rw [m U z.normal.toHigh, map_smul, mul_smul_comm, smul_mul_assoc]
    exact S.smul_mem (h F hc' s hs' t) a

  have tau (s t) : (p t : R') * ↑((p s)⁻¹) ∈ S := by
    simpa only [z.normal.coeff_one, map_one, mul_one] using
      low 1 le_rfl (by decide) (card_singleton s) (mem_singleton_self _) t
  refine ⟨tau, z.read_pair z (fun x _ => ↑(p 0) * φ x * ↑((p 0)⁻¹) ∈ S) ?_ ?_ ?_ ?_⟩
  · intro a
    rw [φ.commutes, ← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]
    exact S.algebraMap_mem _
  · intro x _ y _ hx hy
    rw [map_sub, mul_sub, sub_mul]
    exact S.sub_mem hx hy
  · intro x _ y _ hx hy
    simpa only [map_mul, mul_assoc, Units.inv_mul_cancel_left] using S.mul_mem hx hy
  · intro D hc s hs t
    have hm := low 2 (by decide) le_rfl hc hs t
    simpa only [mul_assoc, Units.inv_mul_cancel_left] using
      S.mul_mem (S.mul_mem (tau t 0) hm) (tau 0 s)

end OAI.NumberTheory.BSD.RADCOM.C11.XY
