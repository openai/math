module
public import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Read
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.PlaneFamily
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Plane
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.AmpleFacts
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Twist
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.GoodBasic
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Tight
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeEmbed
import OAI.NumberTheory.BSD.RADCOM.Cat.HomExtra
import OAI.NumberTheory.BSD.RADCOM.C11.World.Letter

/-!
# Upgrading the read-off family to rich words

Reading gives letter visibility and integral gauged transports
across a step transverse to the probe. With robustness from
visibility, the transports propagate gauge isometry at such probes.

One such step can be perturbed by multiples of torsion orders,
and three transverse lines determine isometry at any line, hence
this propagates gauge isometry everywhere.
-/

public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet AG C11EC CategoryTheory

variable {C : Sheet} [C.Linear KB] [C.Ab] {W : C.Ob}

namespace Op

variable {X Y : Space KB} {P : Op W X} {π : X ⟶ Y} {r : P.Edge π}
variable {S : Shell C} {c : Chart S ℝ} {q : S.Shapes} {F : S.F}

private theorem legIso (h : P.Robust c q F)
    (p : P.Pure c F r) (hy : Presentable Y)
    {L : Line X} {u} (hu : P.LFrame L u)
    {K : Line Y} (hk : r.spot.LFrame K 1) :
    P.LFrame (L + K.pull π) u ∧
    c.Isom (P.objL q F (L + K.pull π) u) (P.objL q F L u) W.id := by
  have k := r.map.lframe hk
  rw [map_one] at k
  constructor
  · rw [Spot.LFrame, Line.pull_add]
    simpa only [mul_one] using Line.Frame.mul hu k
  · have i := (h.twist hu).good.isom_pull_line hy (p.twist h.good hu) hk
    rw [map_one] at i
    simpa only [mul_one] using i.change_src h.good.law (h.isom_objL_twist hu k)

end Op

namespace GaugeOp

variable [C.Linear ℂ] [C.Tower KB ℂ] [C.Length] [C.Ranked] [AmpleFacts]
variable {Q : GaugeOp W (Fin 2)}

section
variable {S : Shell C} {c : Chart S ℝ} {q : S.Shapes} {F : S.F}
variable (minim : Q.Minimal) (hr : Q.Robust c q F) (hc : Op.RegularBase W c F)
  {v : Fin 2 → ℤ} (vis : Q.Visible c F (row 0 v))
include minim hr hc vis

private theorem leg (fin : ∀ r, FiniteXY (Q.y ≫ row r v)) (a r) :
    Q.LFrame (XY.leg a v r) (Q.base a) ∧
    c.Isom (Q.objL q F (XY.leg a v r) (Q.base a))
      (Q.objL q F (torLine a) (Q.base a)) W.id := by
  let π := axes (fun _ : Unit => row 0 v)
  obtain ⟨e,he⟩ := Q.minimal_edge minim.strong π (fun _ => fin 0)
  have pp := Op.pure_of_visible hc he (fun _ => vis)
  let f := axis () ≫ stepM r 1
  have eq : π ≫ f = row r v := by
    unfold f π; rw [← Category.assoc, axes_axis, row_stepM]; simp
  have kh : e.spot.LFrame (-(theta.pull f)) 1 := by
    have k := Op.edge_finite he.strong f (by rw [Category.assoc, eq]; exact fin r)
    rw [Spot.LFrame, Line.pull_neg, ← Line.pull_comp, k.pull_theta, neg_zero]
    exact Line.Frame.one
  have g := Op.legIso hr pp (AmpleFacts.presentable _) (Q.base_spec a) kh
  rw [Line.pull_neg, ← Line.pull_comp, eq] at g
  rw [XY.leg, sub_eq_add_neg]
  exact g

private theorem forward {S' : Subalgebra KB W.End} {a}
    (si : ∀ p ∈ S', c.Integral F F p.arr) (rd : XY.Reading Q a v S')
    (start : c.Isom (Q.objL q F (torLine a) (Q.base a)) F (Q.arrow a))
    (r : Γ) :
    let b := pathT a v r
    c.Isom (Q.objL q F (torLine b) (Q.base b)) F (Q.arrow b) := by
  intro b
  have law := hr.good.law
  obtain ⟨la,ia⟩ := leg minim hr hc vis rd.finite a 0
  obtain ⟨lb,ib⟩ := leg minim hr hc vis rd.finite b r
  obtain ⟨f,hf,u,e,w,_⟩ := rd.step r
  have j := ((hr.good.isom_val la lb hf.mem hf.unit).change_src law ia).change_tgt law ib
  rw [e] at j
  let t := Q.gauge b * u * (Q.gauge a)⁻¹
  have it := (si _ w).isom law (Ob.Hom.iso_coe_unit t) le_rfl
  have eq : Q.gauge b = t * Q.gauge a * u⁻¹ := by simp [t]
  rw [arrow, eq, Units.val_mul, Units.val_mul, Ob.Hom.arr_mul, Ob.Hom.arr_mul, arrowInverse]
  exact (it.comp law start).comp law (j.inv law)

end
end GaugeOp

open Energy

private theorem three_values {a b c m n : ℝ} (hn : n ≠ 0)
    (h : ∀ k : ℤ, a * (m + (k : ℝ) * n)^2 + b * (m + (k : ℝ) * n) + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h (-1)
  push_cast at h₀ h₁ h₂
  have e : a * n^2 = 0 := by linear_combination h₁ / 2 + h₂ / 2 - h₀
  have ea := (mul_eq_zero.mp e).resolve_right (pow_ne_zero _ hn)
  subst a
  have e : b * n = 0 := by linear_combination h₁ - h₀
  have eb := (mul_eq_zero.mp e).resolve_right hn
  subst b
  exact ⟨rfl,rfl,by simpa using h₀⟩

private def slopeProbe (q : UQuat) (n : ℤ) : PProbe := ⟨q, ![(n : ℝ), -1]⟩

private theorem three_slopes (A : SymMat (Fin 2)) (q : UQuat) (m n : ℤ) (hn : n ≠ 0)
    (h : ∀ k, let x := (slopeProbe q (m + k * n)).x; A.ev x x = 0)
    (x) : A.ev x x = 0 := by
  have e z : A.ev z z =
      A.mat 0 0 * (z 0)^2 + (A.mat 0 1 + A.mat 1 0) * z 0 * z 1 + A.mat 1 1 * (z 1)^2 := by
    simp [SymMat.ev_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have g : A.mat 0 0 = 0 ∧ -(A.mat 0 1 + A.mat 1 0) = 0 ∧ A.mat 1 1 = 0 := by
    refine three_values (m := m) (n := n) (Int.cast_ne_zero.mpr hn) fun k => ?_
    rw [neg_mul]
    simpa [e,slopeProbe] using h k
  simp [e,g.1,neg_eq_zero.mp g.2.1,g.2.2]

variable [C.Tensor] {β : Beta} {w : Plane β W}

namespace Plane

omit [C.Ab] [C.Linear KB] in
private theorem test_degree (p : PProbe) (m n : ℤ) (hn : n ≠ 0) {A B : w.letterShell.F} {X Y}
    (h : ∀ k, let c := w.letterChart (slopeProbe p.q (m + k * n)); c.deg A X = c.deg B Y) :
    (w.letterChart p).deg A X = (w.letterChart p).deg B Y := by
  obtain ⟨D,u⟩ := w.letter_free_degree_quad p.q A X
  obtain ⟨E,v⟩ := w.letter_free_degree_quad p.q B Y
  rw [u p.x, v p.x]
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← LinearMap.sub_apply,
    ← map_sub SymMat.ev D E]
  refine three_slopes _ p.q m n hn (fun k => ?_) p.x
  dsimp only
  rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, ← u, ← v]
  exact sub_eq_zero.mpr (h k)

omit [C.Ab] [C.Linear KB] in
private theorem test_isom (p : PProbe) (m n : ℤ) (hn : n ≠ 0)
    (law : ∀ z, (w.letterChart z).Law) {A B f}
    (h : ∀ k, (w.letterChart (slopeProbe p.q (m + k * n))).Isom A B f) :
    (w.letterChart p).Isom A B f := by
  have e := h 0
  have r : (w.letterChart p).Rational A B f := ⟨e.ok_src,e.ok_tgt,e.on,e.reg⟩
  have i := r.integral_of_le (law _) (test_degree p m n hn (fun k => (h k).deg_graph)).ge
  exact i.isom (law _) e.iso (test_degree p m n hn (fun k => (h k).d_eq (law _))).le

variable [C.Length] [C.Rectangle] [C.Complete]

omit [C.Ab] in
theorem Valid.transverse (t : w.Valid) (p : PProbe) :
    TransverseChart (w.words.letter p) :=
  ⟨t.law.law_letter p, t.law.columns_letter p,
    Words.Scalars.letter t.scalars p,
    Words.ZeroTotal.letter t.total p, Words.Nonpos.letter t.nonpos p⟩

end Plane

namespace GaugeOp

variable [C.Linear ℂ] [C.Length] [C.Rectangle] [C.Complete]

structure ReadLetter (Q : GaugeOp W (Fin 2)) (w : Plane β W) : Prop where
  valid : w.Valid
  scalars : w.words.Scalars ℂ
  minimal : Q.Minimal
  norm : Q.Normalized
  read (p : PProbe) a v :
    IsCoprime (v 0) (v 1) → (∑ i, (v i : ℝ) * p.x i) = 0 →
    XY.Reading Q a v (valid.transverse p).algebra

namespace ReadLetter

variable [Chart.FreeTheory] {Q : GaugeOp W (Fin 2)}
variable (h : Q.ReadLetter w)

include h in
private theorem int (p : PProbe) :
    ∀ u ∈ (h.valid.transverse p).algebra,
      (w.letterChart p).Integral W.familyBase W.familyBase u.arr :=
  fun _ j => (h.valid.transverse p).law.embed_integral.mpr
    ((h.valid.transverse p).integral_of_mem j)

include h in
private theorem clear : Q.ClearLetter w where
  minimal := h.minimal
  visible p v hv hz := by
    have r := h.read p 0 v hv hz
    obtain ⟨x,y⟩ := r.coords rfl h.norm
    exact ⟨r.finite _, h.int p _ x, h.int p _ y⟩

private def Station (Q : GaugeOp W (Fin 2)) (w : Plane β W) (a : Fin 2 → Γ) : Prop :=
  ∀ p, (w.letterChart p).Isom
    (Q.objL w.letterShapes W.familyBase (torLine a) (Q.base a)) W.familyBase (Q.arrow a)

variable [C.Tower KB ℂ] [Op.LiftService]
include h

private theorem robust (p : PProbe) :
    Q.Robust (w.letterChart p) w.letterShapes W.familyBase :=
  h.clear.robust h.valid.law h.scalars p

private theorem zero : Station Q w 0 := by
  intro p
  rw [torLine_zero, h.norm.base, arrow, h.norm.gauge]
  have g := (h.robust p).good
  exact g.isom_zero.symm g.law

variable [AmpleFacts]

private theorem step (m : ℤ) (r : Γ) {a} (s : Station Q w a) :
    Station Q w (pathT a ![1,m] r) := by
  intro p
  obtain ⟨n,hn,hr⟩ := Γ.exists_grid r
  refine Plane.test_isom p m n (by exact_mod_cast hn.ne') (fun z => (h.robust z).good.law)
    (fun k => ?_)
  let v := ![1,m + k * n]
  let z := slopeProbe p.q (m + k * n)
  have hv : IsCoprime (v 0) (v 1) := ⟨1,0,by simp [v]⟩
  have hz : (∑ i, (v i : ℝ) * z.x i) = 0 := by simp [v,z,slopeProbe,Fin.sum_univ_two]
  have e : pathT a ![1,m] r = pathT a v r := by
    ext i : 1
    fin_cases i
    · rfl
    · simp [v,pathT_apply,add_smul,mul_smul,Γ.mem_grid.mp hr]
  rw [e]
  exact forward h.minimal (h.robust z)
    ((Plane.liftBase_letter h.valid.law h.scalars z.q).regularBase z.x)
    (h.clear.visible z v hv hz) (h.int z) (h.read z a v hv hz) (s z) r

private theorem station (a) : Station Q w a := by
  have e : pathT (pathT 0 ![1,0] (a 0 - a 1)) ![1,1] (a 1) = a := by
    funext i
    fin_cases i <;> simp [pathT_apply]
  rw [← e]
  exact h.step _ _ (h.step _ _ h.zero)

theorem fine (p : PProbe) : Q.Fine (w.words.letter p) :=
  h.clear.fine h.valid.law h.scalars p (fun a => h.station a p)

theorem extend [C.Compatible KB] [C.Compatible ℂ] [C.Biexact] [C.ProductLength] :
    ∃ R : WordOps W, R.Extends Q ∧ R.Rich w.words :=
  h.clear.extend h.valid.law h.scalars h.fine

end ReadLetter
end GaugeOp
end OAI.NumberTheory.BSD.RADCOM.C11
