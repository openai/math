module

public import OAI.NumberTheory.BSD.C06.Poly.TestAPI
import OAI.NumberTheory.BSD.C06.Poly.Contraction
import OAI.NumberTheory.BSD.C12.Test.Read
import OAI.NumberTheory.BSD.AG.Widths.Density

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.EP.Circuits
open scoped Quaternion
open Finset

/-- A labelled wire. -/
structure Wire (τ : Family) (T : Finset Test) (g : Op) (c d : Color) (v w : MarkRow)
    (q : ℍ) : Prop where
  src : RealRowIn (axes T) c v
  dst : RealRowIn (axes T) d w
  body : g.On (axes T)
  closes : ∀ r : Test, Disjoint (axes T) r.scope →
    r.a.color = d → r.b.color = c →
    ((r.op w v * g) • τ (insert r T)) 0 = -2 * ((r.q : ℍ) * q).re

variable {τ P : Family} {K : Set Color} {b s : Scope}
  {W : Width} {c d : Color} {x y : MarkRow}
  {T : Finset Test} {g : Op} {v w : MarkRow} {q : ℍ}
  {t r : Test}

lemma fwd (h : QT τ) (t : Test) :
    Wire τ {t} 1 t.a.color t.b.color t.a.row t.b.row t.q where
  src := by rw [axes_singleton]; exact t.good_a.toRealRowIn
  dst := by rw [axes_singleton]; exact t.good_b.toRealRowIn
  body := .one
  closes r d a b := by
    rw [axes_singleton] at d
    rw [mul_one, pair_comm]
    exact (h.cycle₂ t r d).tr a.symm b

lemma rev (h : QT τ) (t : Test) :
    Wire τ {t} 1 t.b.color t.a.color t.b.row t.a.row (star (t.q : ℍ)) where
  src := by rw [axes_singleton]; exact t.good_b.toRealRowIn
  dst := by rw [axes_singleton]; exact t.good_a.toRealRowIn
  body := .one
  closes r d a b := by
    rw [axes_singleton] at d
    rw [mul_one, (h.cycle₂ r t d.symm).aligned a b, qre_mul_comm]

lemma path (h : QT τ) (d : Disjoint t.scope r.scope) (col : t.b.color = r.a.color) :
    Wire τ {t, r} (e t.b.row r.a.row) t.a.color r.b.color t.a.row r.b.row
      ((r.q : ℍ) * (t.q : ℍ)) where
  src := t.good_a.toRealRowIn.mono (scope_subset_axes (by simp))
  dst := r.good_b.toRealRowIn.mono (scope_subset_axes (by simp))
  body := .e (t.good_b.2.trans (scope_subset_axes (by simp)))
    (r.good_a.2.trans (scope_subset_axes (by simp)))
  closes p dp a b := by
    simp only [axes_insert, axes_singleton, disjoint_union_left] at dp
    rw [insert_comm, pair_comm p, mul_comm, Test.op, ← mul_assoc,
      h.cycle₃ t r p d dp.1 dp.2 col a.symm b, mul_assoc]

variable {z : ℂ}

def BasicScalar (c : Color) (z : ℂ) : Prop := z = 1 ∨ (z = Complex.I ∧ c = .M)

lemma BasicScalar.real (hz : BasicScalar c z) : c = .E → z.im = 0 := by
  rintro rfl
  rcases hz with rfl | ⟨-, e⟩
  · simp
  · contradiction

lemma BasicScalar.scalar (hz : BasicScalar c z) (h : QT τ)
    (a : r.a.color = c) (b : r.b.color = c) :
    (e r.a.row (z • r.b.row) • τ {r}) 0 =
      -2 * ((r.q : ℍ) * Quaternion.ofComplex z).re := by
  rcases hz with rfl | ⟨rfl, rfl⟩
  · rw [one_smul, map_one, mul_one, (h.single r).tr (a.trans b.symm)]
  · have n : star (Quaternion.ofComplex Complex.I) = -Quaternion.ofComplex Complex.I := by
      rw [← show qb 1 = Quaternion.ofComplex Complex.I from qb_one_complex,
        star_qb, ite_eq_right (by decide)]
    rw [e_comm, e_slide, Complex.star_def, Complex.conj_I, neg_smul, e_comm, e_neg_left,
      neg_smul, Poly.neg_apply, (h.single r).cm a b, ← Quaternion.re_star,
      star_mul, star_star, n, neg_mul (Quaternion.ofComplex _), Quaternion.re_neg, mul_neg, neg_neg,
      qre_mul_comm]

lemma scalar (h : QT τ) (t : Test) (hz : BasicScalar t.a.color z) :
    Wire τ {t} 1 t.a.color t.a.color (star z • t.a.row) t.a.row
      (Quaternion.ofComplex z) where
  src := by
    rw [axes_singleton]
    exact t.good_a.toRealRowIn.csmul fun e => by simp [hz.real e]
  dst := by rw [axes_singleton]; exact t.good_a.toRealRowIn
  body := .one
  closes r d a b := by
    rw [axes_singleton] at d
    have X : RealRowIn r.scope t.a.color r.a.row := by
      rw [← a]; exact r.good_a.toRealRowIn
    have Y : RealRowIn r.scope t.a.color r.b.row := by
      rw [← b]; exact r.good_b.toRealRowIn
    have Y' := Y.csmul hz.real
    have d' : Disjoint (axes {t}) (axes {r}) := by simpa
    have s := h.split ((Bunch.singleton t).union (.singleton r) d') (disjoint_of_axes d')
    rw [singleton_union, axes_singleton, axes_singleton] at s
    rw [mul_one, pair_comm, Test.op, ← e_slide, e_comm (z • _), e_fork t.real_a X.1 Y'.1,
      (s.ops (.u t.good_a.2) (.e X.2 Y'.2)).zero, (h.single t).u_a_zero,
      hz.scalar h a b, one_mul]

/-! ## The response of a wire -/

section
variable (h : IsXP τ K b s P) (hw : W.In s)
include h hw

/-- Evaluation against a common fresh basis. -/
lemma read_aux (hx : RealRowIn s c x) (hy : RealRowIn s d y)
    (ok : OK K b T) (wire : Wire τ T g c d v w q)
    (F : Bases K (b ∪ axes T) c d) :
    ((e x v * e y w * g) • P T) W =
      ∑ i, (star (qb i) * q).re * ((F.fwd i).op x y • P {F.fwd i}) W := by
  have h' := (h.adjoin ok).op (wire.body.mono subset_union_right)
  have hc := F.contraction h' (hw.mono subset_union_left) (hx.mono subset_union_left)
    (hy.mono subset_union_left) (wire.src.mono subset_union_right)
    (wire.dst.mono subset_union_right)
  simp only [Pi.smul_apply, adjoin, union_empty, ← mul_smul] at hc
  rw [hc, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨ofw, dfw⟩ := ok_block_union.mp (F.fwd_is i).ok
  obtain ⟨orv, drv⟩ := ok_block_union.mp (F.rev_is i).ok
  rw [axes_singleton] at dfw drv
  have sp := h.split_union ofw (ok.insert orv drv.symm)
    (by rw [axes_singleton, axes_insert]; simp [F.disj i i, dfw.symm])
  rw [axes_singleton, axes_insert] at sp
  have hf : ((F.fwd i).op x y).On (s ∪ (F.fwd i).scope) :=
    (F.fwd i).op_on subset_union_right (hx.2.trans subset_union_left)
      (hy.2.trans subset_union_left)
  have hr : ((F.rev i).op w v * g).On ((F.rev i).scope ∪ axes T) :=
    .mul ((F.rev i).op_on subset_union_left (wire.dst.2.trans subset_union_right)
      (wire.src.2.trans subset_union_right)) (wire.body.mono subset_union_right)
  rw [mul_assoc _ _ g,
    show T ∪ {F.fwd i, F.rev i} = {F.fwd i} ∪ insert (F.rev i) T by simp [insert_comm],
    (sp.ops hf hr).left (hw.mono subset_union_left),
    wire.closes _ drv (F.rev_is i).src (F.rev_is i).dst, (F.rev_is i).label]
  ring

lemma read_aux_fwd (hx : RealRowIn s c x) (hy : RealRowIn s d y)
    (ht : t.Is K b c d q) (F : Bases K (b ∪ axes {t}) c d) :
    (t.op x y • P {t}) W =
      ∑ i, (star (qb i) * q).re * ((F.fwd i).op x y • P {F.fwd i}) W := by
  rcases ht with ⟨ht, rfl, rfl, rfl⟩
  rw [← read_aux h hw hx hy ht (fwd h.qt t) F, mul_one, e_comm y]
  rfl

lemma compare_fwd (hc : c ∈ K) (hd : d ∈ K)
    (hx : RealRowIn s c x) (hy : RealRowIn s d y)
    (ht : t.Is K b c d q) (hr : r.Is K b c d q) :
    (t.op x y • P {t}) W = (r.op x y • P {r}) W := by
  obtain ⟨F⟩ := Bases.exists_bases hc hd ((b ∪ axes {t}) ∪ (b ∪ axes {r}))
  exact (read_aux_fwd h hw hx hy ht (F.weaken subset_union_left)).trans
    (read_aux_fwd h hw hx hy hr (F.weaken subset_union_right)).symm

end

def probe (b : Scope) (c d : Color) (i : Fin 4) : Test :=
  (fresh c d (.mk _ (qb.norm_eq_one i)) b).choose

lemma probe_ok (hc : c ∈ K) (hd : d ∈ K) (i : Fin 4) :
    (probe b c d i).Is K b c d (qb i) := by
  unfold probe
  obtain ⟨h, a, f, e⟩ := (fresh c d (.mk _ (qb.norm_eq_one i)) b).choose_spec
  refine ⟨ok_singleton.mpr ⟨h, colors_test.mpr ?_⟩, a, f, congrArg UQuat.val e⟩
  exact ⟨by rw [a]; exact hc, by rw [f]; exact hd⟩

/-- Readout on raw rows. -/
def R (b : Scope) (P : Family) (W : Width) (c d : Color) (x y : MarkRow) : ℍ :=
  (-1/2 : ℝ) • ∑ i,
    (((probe b c d i).op x y • P {probe b c d i}) W) • star (qb i)

def RL (b : Scope) (P : Family) (W : Width) (c d : Color) (y : MarkRow) :
    MarkRow →ₗ[ℝ] ℍ where
  toFun x := R b P W c d x y
  map_add' x z := by
    simp only [R, Test.op_add_left, add_smul, Poly.add_apply, sum_add_distrib, smul_add]
  map_smul' r x := by
    simp only [R, Test.op_smul_left, smul_assoc, Poly.smul_apply, mul_smul,
      ← Finset.smul_sum, RingHom.id_apply]
    rw [smul_comm]

section

variable (h : IsXP τ K b s P) (hw : W.In s)
include h hw

lemma read (hc : c ∈ K) (hd : d ∈ K)
    (hx : RealRowIn s c x) (hy : RealRowIn s d y)
    (ok : OK K b T) (wire : Wire τ T g c d v w q) :
    -2 * (q * R b P W c d x y).re = ((e x v * e y w * g) • P T) W := by
  obtain ⟨F⟩ := Bases.exists_bases hc hd (b ∪ axes T)
  rw [read_aux h hw hx hy ok wire F, R, mul_smul_comm, Quaternion.re_smul,
    smul_eq_mul, ← mul_assoc, Finset.mul_sum, qre_sum]
  rw [show (-2 : ℝ) * (-1 / 2) = 1 by norm_num, one_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, Quaternion.re_smul, smul_eq_mul, qre_mul_comm, mul_comm,
    compare_fwd h hw hc hd hx hy (probe_ok hc hd i)
      ((F.fwd_is i).weaken subset_union_left)]

omit h hw in
lemma palette (ht : OK K b {t}) : t.a.color ∈ K ∧ t.b.color ∈ K :=
  colors_test.mp (ok_singleton.mp ht).2

lemma read_fwd (ht : t.Is K b c d q) (hx : RealRowIn s c x) (hy : RealRowIn s d y) :
    -2 * (q * R b P W c d x y).re = (t.op x y • P {t}) W := by
  rcases ht with ⟨ht, rfl, rfl, rfl⟩
  obtain ⟨hc, hd⟩ := palette ht
  rw [read h hw hc hd hx hy ht (fwd h.qt t), mul_one, e_comm y]
  rfl

lemma read_rev (ht : t.Is K b d c q) (hx : RealRowIn s c x) (hy : RealRowIn s d y) :
    -2 * (star q * R b P W c d x y).re = (t.op y x • P {t}) W := by
  rcases ht with ⟨ht, rfl, rfl, rfl⟩
  obtain ⟨hd, hc⟩ := palette ht
  rw [read h hw hc hd hx hy ht (rev h.qt t), mul_one, mul_comm (e x _), e_comm x]
  rfl

lemma herm (hc : c ∈ K) (hd : d ∈ K)
    (hx : RealRowIn s c x) (hy : RealRowIn s d y) :
    star (R b P W c d x y) = R b P W d c y x := by
  apply ext_test hd hc b
  intro t ht a e
  have ht' : t.Is K b d c t.q := ⟨ht, a, e, rfl⟩
  rw [← Quaternion.re_star, star_mul, star_star, qre_mul_comm, read_rev h hw ht' hx hy,
    read_fwd h hw ht' hy hx]

lemma read_path {m : Color} {p : ℍ} (ht : t.Is K b c m q) (hr : r.Is K b m d p)
    (d' : Disjoint t.scope r.scope) (hx : RealRowIn s c x) (hy : RealRowIn s d y) :
    -2 * (p * q * R b P W c d x y).re =
      ((e x t.a.row * e t.b.row r.a.row * e r.b.row y) • P {t, r}) W := by
  rcases ht with ⟨ht, rfl, rfl, rfl⟩
  rcases hr with ⟨hr, he, rfl, rfl⟩
  rw [read h hw (palette ht).1 (palette hr).2 hx hy (ht.pair hr d')
    (path h.qt d' he.symm), mul_right_comm (e x _), e_comm y]

lemma read_scalar (hc : c ∈ K) (hz : BasicScalar c z)
    (hx : RealRowIn s c x) (hy : RealRowIn s c y) :
    -2 * (Quaternion.ofComplex z * R b P W c c x y).re = (e (z • x) y • P ∅) W := by
  obtain ⟨t, ht, rfl, -, -⟩ := fresh_is hc hc b 1
  have h' := hx.csmul hz.real
  rw [read h hw hc hc hx hy ht (scalar h.qt t hz), mul_one, ← e_slide,
    e_comm (z • x), e_comm y, e_fork t.real_a h'.1 hy.1, mul_comm (u _),
    ((h.split_singleton ht).ops (.e h'.2 hy.2) (.u t.good_a.2)).left hw,
    (h.qt.single t).u_a_zero, mul_one]

/-- To accommodate the scalar on a row, connect a scalar wire to
the probe. This extends the path by one, multiplying its label. -/
lemma basic_linear (hc : c ∈ K) (hd : d ∈ K)
    (hx : RealRowIn s c x) (hy : RealRowIn s d y)
    (hz : BasicScalar c z) (un : ‖Quaternion.ofComplex z‖ = 1) :
    R b P W c d (z • x) y = Quaternion.ofComplex z * R b P W c d x y := by
  apply ext_test hc hd b
  rintro t ht rfl rfl
  have jt : t.Is K b _ _ t.q := ⟨ht, rfl, rfl, rfl⟩
  obtain ⟨r, jr0⟩ := fresh_is hc hc (b ∪ t.scope) (.mk _ un)
  have jr : r.Is K (b ∪ t.scope) t.a.color t.a.color (Quaternion.ofComplex z) := jr0
  have d : Disjoint r.scope t.scope := (jr.ok.disj_test.mono_left subset_union_right).symm
  rw [read_fwd h hw jt (hx.csmul hz.real) hy, ← mul_assoc (t.q : ℍ),
    read_path h hw (jr.weaken subset_union_left) jt d hx hy, pair_comm r]
  have h' := (h.insert ht).op (.e (t.good_b.2.trans subset_union_right)
    (hy.2.trans subset_union_left))
  have hw' : W.In (s ∪ t.scope) := hw.mono subset_union_left
  have x' := hx.mono (subset_union_left (s₂ := t.scope))
  have a' := t.good_a.toRealRowIn.mono (subset_union_right (s₁ := s))
  have e := (read_scalar h' hw' hc hz x' a').symm.trans (read_fwd h' hw' jr x' a')
  simp only [Pi.smul_apply, ← mul_smul] at e
  exact e

lemma linear (hc : c ∈ K) (hd : d ∈ K)
    (hx : RealRowIn s c x) (hy : RealRowIn s d y)
    (hz : c = .E → z.im = 0) :
    R b P W c d (z • x) y = Quaternion.ofComplex z * R b P W c d x y := by
  have e : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  change RL b P W c d y (z • x) = _ * RL b P W c d y x
  rw [← e, add_smul, smul_assoc, smul_assoc, one_smul, map_add, map_smul, map_smul,
      map_add, map_smul Quaternion.ofComplex, map_smul Quaternion.ofComplex, map_one, add_mul, smul_mul_assoc, one_mul]
  congr 1
  rw [smul_mul_assoc]
  cases c with
  | E => rw [hz rfl, zero_smul, zero_smul]
  | M =>
    refine congrArg (z.im • ·) (basic_linear h hw hc hd hx hy (.inr ⟨rfl, rfl⟩) ?_)
    rw [← show qb 1 = Quaternion.ofComplex Complex.I from qb_one_complex,
      qb.norm_eq_one]

end

/-! ## Extending to a Hermitian form -/

lemma matrix (s : Scope) (f : Axis → Axis → ℍ)
    (hf : ∀ i ∈ s, ∀ j ∈ s, star (f i j) = f j i) :
    ∃ g : QPair, g.On s ∧ ∀ i ∈ s, ∀ j ∈ s, g.entry i j = f i j := by
  let p := fun x y : QRow => ∑ i ∈ s, ∑ j ∈ s, x i * (f i j * star (y j))
  have l : QPairLaw p := {
    herm := by
      intro x y
      simp only [p, star_sum, star_mul, star_star]
      rw [sum_comm]
      refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
      rw [hf i hi j hj, mul_assoc]
    add_left := by intros; simp only [p, Finsupp.add_apply, add_mul, sum_add_distrib]
    smul_left := by
      intros
      simp only [p, Finsupp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  }
  refine ⟨.mk p l, ?_, ?_⟩
  · intro i hi j
    rw [QPair.entry, QPair.mk_apply]
    refine sum_eq_zero fun k hk => sum_eq_zero fun _ _ => ?_
    have h : i ≠ k := by rintro rfl; contradiction
    rw [Axis.qrow, Finsupp.single_apply, ite_eq_right h, zero_mul]
  · intro i hi j hj
    rw [QPair.entry, QPair.mk_apply]
    simp [p, Axis.qrow, Finsupp.single_apply, apply_ite star, hi, hj]

variable (h : IsXP τ K b s P)
include h

section
variable (hw : W.In s)
include hw

lemma extend (hc : c ∈ K) (hd : d ∈ K)
    (hx : RealRowIn s c x) (hy : RealRowIn s d y) (G : QPair)
    (he : ∀ i ∈ s, i.div = true → i.color = c →
      G i.row.toQ y.toQ = R b P W c d i.row y) :
    G x.toQ y.toQ = R b P W c d x y := by
  change _ = RL b P W c d y x
  rw [← MarkRow.sum_smul_row (x := x) Subset.rfl, MarkRow.toQ_sum, G.sum_left, map_sum]
  refine sum_congr rfl fun i hi => ?_
  have n := Finsupp.mem_support_iff.mp hi
  have e : i.color = c := by_contra fun e => n (hx.1.cross e)
  have di : i.div = true := by
    cases h : i.div
    · exact (n (hx.1.divided h)).elim
    · rfl
  rw [MarkRow.toQ_complex_smul, G.smul_left, he i (hx.2 hi) di e]
  exact (linear h hw hc hd (.axis (hx.2 hi) e di) hy (fun k => hx.1.real k i)).symm

lemma form :
    ∃ G : QPair, G.On (s.filter fun i => i.div = true) ∧
      ∀ ⦃c d x y⦄, c ∈ K → d ∈ K → RealRowIn s c x → RealRowIn s d y →
        G x.toQ y.toQ = R b P W c d x y := by
  let f := fun i j : Axis => R b P W i.color j.color i.row j.row
  let s' := s.filter fun i => i.div = true
  have hf : ∀ i ∈ s', ∀ j ∈ s', star (f i j) = f j i := by
    intro i hi j hj
    obtain ⟨hi, di⟩ := mem_filter.mp hi
    obtain ⟨hj, dj⟩ := mem_filter.mp hj
    exact herm h hw (h.colors hi di) (h.colors hj dj) (.axis hi rfl di) (.axis hj rfl dj)
  obtain ⟨G, supp, e⟩ := matrix s' f hf
  refine ⟨G, supp, ?_⟩
  intro c d x y hc hd hx hy
  apply extend h hw hc hd hx hy
  rintro i hi di rfl
  have xi := RealRowIn.axis hi rfl di
  apply star_injective
  rw [G.herm, herm h hw hc hd xi hy]
  apply extend h hw hd hc hy xi
  rintro j hj dj rfl
  rw [Axis.toQ_row, Axis.toQ_row]
  exact e j (mem_filter.mpr ⟨hj, dj⟩) i (mem_filter.mpr ⟨hi, di⟩)

end

lemma reading (W : Width) :
    ReadsOn b s (fun t => P {t}) W (H s P W) ∧
      ∀ ⦃c d x y⦄, c ∈ K → d ∈ K → RealRowIn s c x → RealRowIn s d y →
        H s P W x.toQ y.toQ = R b P (W.restrict s s) c d x y := by
  obtain ⟨G, supp, e⟩ := form h (W := W.restrict s s) .restrict
  have r : ReadsOn b s (fun t => P {t}) W G := by
    refine ⟨supp, ?_⟩
    intro t dt x y hx hy
    by_cases nx : x = 0
    · rw [nx, MarkRow.toQ_zero, QPair.zero_left, mul_zero, Quaternion.re_zero,
        mul_zero, t.op_zero_left, zero_smul, Poly.zero_apply]
    by_cases ny : y = 0
    · rw [ny, MarkRow.toQ_zero, QPair.zero_right, mul_zero, Quaternion.re_zero,
        mul_zero, t.op_zero_right, zero_smul, Poly.zero_apply]
    have hc := h.colors.mem hx nx
    have hd := h.colors.mem hy ny
    have ok := ok_singleton.mpr ⟨dt, colors_test.mpr ⟨hc, hd⟩⟩
    rw [e hc hd hx hy]
    exact read_fwd h .restrict ⟨ok, rfl, rfl, rfl⟩ hx hy
  rw [show H s P W = G from r.readH_eq]
  exact ⟨r, e⟩

/-! ## Arbitrary choices in the contraction formula -/

omit h in
lemma block (ht : t.Is K b c d q) (dis : Disjoint r.scope t.scope) :
    t.Is K (b ∪ r.scope) c d q :=
  ⟨ok_block_union.mpr ⟨ht.ok, by simpa⟩, ht.src, ht.dst, ht.label⟩

variable {x' y' : MarkRow}

lemma replace (hw : W.In s)
    (hx : RealRowIn s c x) (hy : RealRowIn s d y)
    (hx' : RealRowIn s c x') (hy' : RealRowIn s d y')
    {f n : Test} (hf : f.Is K b c d q) (hn : n.Is K b d c (star q))
    (ht : t.Is K b c d q) (hr : r.Is K b c d q)
    (dfn : Disjoint f.scope n.scope) (dfr : Disjoint f.scope r.scope)
    (dtr : Disjoint t.scope r.scope) :
    ((f.op x y * n.op y' x') • P {f, n}) W =
      ((t.op x y * r.op x' y') • P {t, r}) W := by
  trans ((f.op x y * r.op x' y') • P {f, r}) W
  · have a := (h.insert hf.ok).op
      (f.op_on subset_union_right (hx.2.trans subset_union_left) (hy.2.trans subset_union_left))
    have e := read_rev a (hw.mono subset_union_left) (block hn dfn)
      (hx'.mono subset_union_left) (hy'.mono subset_union_left)
    rw [star_star, read_fwd a (hw.mono subset_union_left) (block hr dfr)
      (hx'.mono subset_union_left) (hy'.mono subset_union_left)] at e
    rw [mul_comm, mul_comm (f.op _ _), mul_smul, mul_smul]
    exact e.symm
  · have a := (h.insert hr.ok).op
      (r.op_on subset_union_right (hx'.2.trans subset_union_left) (hy'.2.trans subset_union_left))
    have e := read_fwd a (hw.mono subset_union_left) (block ht dtr.symm)
      (hx.mono subset_union_left) (hy.mono subset_union_left)
    rw [read_fwd a (hw.mono subset_union_left) (block hf dfr.symm)
      (hx.mono subset_union_left) (hy.mono subset_union_left)] at e
    rw [mul_smul, mul_smul, pair_comm f, pair_comm t]
    exact e

lemma general_contraction (hw : W.In s)
    (hx : RealRowIn s c x) (hy : RealRowIn s d y)
    (hx' : RealRowIn s c x') (hy' : RealRowIn s d y')
    {t r : Fin 4 → Test}
    (ht : ∀ i, (t i).Is K b c d (qb i)) (hr : ∀ i, (r i).Is K b c d (qb i))
    (hd : ∀ i, Disjoint (t i).scope (r i).scope) :
    ((e x x' * e y y') • P ∅) W =
      -1 / 2 * ∑ i, (((t i).op x y * (r i).op x' y') • P {t i, r i}) W := by
  have pal : c ∈ K ∧ d ∈ K := by
    rw [← (ht 0).src, ← (ht 0).dst]
    exact palette (ht 0).ok
  obtain ⟨F⟩ := Bases.exists_bases pal.1 pal.2 (b ∪ axes (univ.image r))
  rw [(F.weaken subset_union_left).contraction h hw hx hy hx' hy']
  refine congrArg (_ * ·) (sum_congr rfl fun i _ => ?_)
  refine replace h hw hx hy hx' hy' ((F.fwd_is i).weaken subset_union_left)
    ((F.rev_is i).weaken subset_union_left) (ht i) (hr i) (F.disj i i) ?_ (hd i)
  exact (F.fwd_is i).ok.disj_test.symm.mono_right
    ((scope_subset_axes (mem_image_of_mem r (mem_univ i))).trans subset_union_right)

end OAI.NumberTheory.BSD.EP.Circuits

namespace OAI.NumberTheory.BSD.EP
open Circuits

public theorem testAPI : TestAPI where
  readsOn h W := (reading h W).1
  H_e_in {_ _ _ _ _} h {c x y W} hx hy hw := by
    by_cases n : x = 0
    · rw [n, MarkRow.toQ_zero, QPair.zero_left, Quaternion.re_zero, mul_zero,
        e_zero_left, zero_smul, Poly.zero_apply]
    have hc := h.colors.mem hx n
    rw [(reading h W).2 hc hc hx hy, hw.restrict_eq]
    simpa only [map_one, one_mul, one_smul] using read_scalar h hw hc (.inl rfl) hx hy
  H_path {_ _ _ _ _} h {t v x y W} ht hv hd hc hx hy hw := by
    rw [(reading h W).2 (palette ht).1 (palette hv).2 hx hy, hw.restrict_eq]
    exact read_path h hw ⟨ht, rfl, hc, rfl⟩ ⟨hv, rfl, rfl, rfl⟩ hd hx hy
  contraction {_ _ _ _ _} h {_ _ _ _ _ _ _} hx hx' hy hy' hw :=
    general_contraction h hw hx hy hx' hy'

end OAI.NumberTheory.BSD.EP
