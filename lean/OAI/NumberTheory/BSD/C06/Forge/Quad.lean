module

public import OAI.NumberTheory.BSD.C06.Forge.Pairing
import OAI.NumberTheory.BSD.AG.Widths.Cross
import OAI.NumberTheory.BSD.C06.Poly.Nonneg
import OAI.NumberTheory.BSD.C06.Poly.Calc
import OAI.NumberTheory.BSD.AG.FMat.Order

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C06

open EP FMat
open scoped ComplexOrder

variable {s : Scope} {P : Poly} {x y x' y' : MarkRow}

def Aligned (x y : MarkRow) : Prop := ∃ c, RealRow c x ∧ RealRow c y

theorem Aligned.neg : Aligned x y → Aligned x (-y)
  | ⟨c, h, g⟩ => ⟨c, h, g.neg⟩

theorem Aligned.sub : Aligned x y → SqRow (x-y)
  | ⟨c, h, g⟩ => .inl ⟨c, h.sub g⟩

structure Bright (s : Scope) (P : Poly) : Prop where
  on' : P.On s
  nn : P.Nonneg 0

def ribbon (x y : MarkRow) (a b : ℝ) : Width :=
  a • outer x + b • outer y

def checkered (x y x' y' : MarkRow) (a b c d : ℝ) : Width :=
  ribbon x y a b + ribbon x' y' c d

structure Quad (s : Scope) (P : Poly) (x y x' y' : MarkRow) : Prop extends Bright s P where
  hx : SqRow x
  hy : SqRow y
  hx' : SqRow x'
  hy' : SqRow y'
  diag (a b c d : ℝ) : P (checkered x y x' y' a b c d) = (a+b) * (c+d)
  one : checkered x y x' y' 1 1 1 1 = projW s

theorem Quad.swap (h : Quad s P x y x' y') : Quad s P x' y' x y where
  toBright := h.toBright
  hx := h.hx'
  hy := h.hy'
  hx' := h.hx
  hy' := h.hy
  diag a b c d := by rw [checkered, add_comm, mul_comm]; exact h.diag ..
  one := by rw [checkered, add_comm]; exact h.one

theorem ribbon_comm (x y : MarkRow) (a b : ℝ) :
    ribbon x y a b = ribbon y x b a := add_comm ..

theorem Quad.left (h : Quad s P x y x' y') : Quad s P y x x' y' where
  __ := h
  hx := h.hy
  hy := h.hx
  diag a b c d := by rw [checkered, ribbon_comm, add_comm a]; exact h.diag ..
  one := by rw [checkered, ribbon_comm]; exact h.one

theorem Quad.right (h : Quad s P x y x' y') : Quad s P x y y' x' :=
  h.swap.left.swap

theorem Quad.replace (h : Quad s P x y x' y') {z w : MarkRow}
    (hz : SqRow z) (hw : SqRow w) (ez : outer z = outer x) (ew : outer w = outer y) :
    Quad s P z w x' y' where
  __ := h
  hx := hz
  hy := hw
  diag a b c d := by rw [checkered, ribbon, ez, ew]; exact h.diag ..
  one := by rw [checkered, ribbon, ez, ew]; exact h.one

theorem checkered_zero (x y x' y' : MarkRow) : checkered x y x' y' 0 0 0 0 = 0 := by
  simp [checkered, ribbon]

namespace Bright

variable (h : Bright s P)
include h

theorem diff (x : MarkRow) : Bright s (u x • P) :=
  ⟨h.on'.op _, h.nn.u x⟩

theorem dark (he : P (projW s) = 0) : P = 0 :=
  h.nn.eq_zero h.on' (by rw [sub_zero]; exact .proj) he

theorem frozen {c : ℝ} (hz : P 0 = c) (he : P (projW s) = c) (W : Width) : P W = c := by
  have g : Bright s (P - c • 1) := by
    refine ⟨(space s).sub_mem h.on' ((space s).smul_mem _ Poly.On.one), Poly.nonneg_sub.mpr ?_⟩
    intro V hv
    rw [Poly.smul_apply, Poly.one_apply, mul_one, ← hz]
    exact h.nn.le_of_ge hv
  have e := sub_eq_zero.mp (g.dark (by simp [he]))
  rw [e, Poly.smul_apply, Poly.one_apply, mul_one]

theorem polar_zero {W : Width} (hw : 0 ≤ W) (hz : (u x • P) W = 0) :
    (e x y • P) W = 0 := by
  have v := (h.nn.mono hw).e_sq_le x y
  rw [hz, mul_zero, zero_mul] at v
  exact sq_eq_zero_iff.mp (le_antisymm v (sq_nonneg _))

theorem polar_null (hz : u x • P = 0) : e x y • P = 0 :=
  Bright.dark ⟨h.on'.op _, .of_le (fun _ hw => (h.polar_zero hw (by rw [hz, Poly.zero_apply])).ge)⟩
    (h.polar_zero PD.proj.nonneg (by rw [hz, Poly.zero_apply]))

end Bright

open Bright

section

theorem us (hx : SqRow x) (P : Poly) (W : Width) :
    (u x • P) W = P (W + outer x) - P W := by
  simpa using (eq_sub_iff_add_eq'.mpr (P.add_smul_outer hx W 1).symm)

theorem stale (hx : SqRow x) (hz : u x • P = 0) (W : Width) (a : ℝ) :
    P (W + a • outer x) = P W := by rw [Poly.add_smul_outer _ hx, hz]; simp

namespace Quad

variable (h : Quad s P x y x' y')

include h

theorem diag_dx (a b c d : ℝ) : (u x • P) (checkered x y x' y' a b c d) = c+d := by
  have m : checkered x y x' y' a b c d + outer x = checkered x y x' y' (a+1) b c d := by
    simp only [checkered, ribbon, add_smul, one_smul]; abel
  rw [us h.hx, m, h.diag, h.diag]; ring

private theorem fixed {Q : Poly} (g : Bright s Q) (k : ℝ)
    (hk : ∀ a b c d : ℝ, Q (checkered x y x' y' a b c d) = k) (W : Width) :
    Q W = k :=
  g.frozen (checkered_zero x y x' y' ▸ hk ..) (h.one ▸ hk ..) W

theorem within : u x • u y • P = 0 := by
  rw [smul_comm]
  ext W
  rw [Poly.zero_apply]
  apply h.fixed ((h.diff x).diff y) 0
  intro a b c d
  have m : checkered x y x' y' a b c d + outer y = checkered x y x' y' a (b+1) c d := by
    simp only [checkered, ribbon, add_smul, one_smul]; abel
  rw [us h.hy, m, h.diag_dx, h.diag_dx, sub_self]

theorem across (W : Width) : (u x • u y' • P) W = 1 := by
  rw [smul_comm]
  apply h.fixed ((h.diff x).diff y') 1
  intro a b c d
  have m : checkered x y x' y' a b c d + outer y' = checkered x y x' y' a b c (d+1) := by
    simp only [checkered, ribbon, add_smul, one_smul]; abel
  rw [us h.hy', m, h.diag_dx, h.diag_dx]; ring

theorem drop : e x x' • u y • P = 0 :=
  (h.diff y).polar_null h.within

theorem dropX : e x x' • u x • P = 0 :=
  (h.diff x).polar_null (by rw [← mul_smul, u_mul_self h.hx, zero_smul])

theorem drop' : e x x' • u y' • P = 0 := by rw [e_comm, h.swap.drop]

theorem stale_e (T : Op) (b c d f : ℝ) :
    (T • e x x' • P) (checkered x y x' y' b c d f) = (T • e x x' • P) 0 := by
  have m {z : MarkRow} (hz : SqRow z) (dz : e x x' • u z • P = 0) :=
    stale hz (P := T • e x x' • P) (by rw [smul_comm, smul_comm (u z), dz, smul_zero])
  have dx : e x x' • u x' • P = 0 := by rw [e_comm, h.swap.dropX]
  rw [← zero_add (checkered ..)]
  simp only [checkered, ribbon, ← add_assoc]
  rw [m h.hy' h.drop', m h.hx' dx, m h.hy h.drop, m h.hx h.dropX]

theorem diag_e (b c d f : ℝ) :
    (e x x' • P) (checkered x y x' y' b c d f) = 0 := by
  have m := h.stale_e 1 b c d f
  rw [one_smul] at m
  rw [m]
  apply h.polar_zero le_rfl
  rw [← checkered_zero x y x' y', h.diag_dx, add_zero]

theorem diag_wide (a b c d : ℝ) :
    (u (x-x') • P) (checkered x y x' y' a b c d) = a+b+c+d := by
  rw [u_sub]
  simp only [add_smul, Poly.add_apply]
  rw [h.diag_dx, h.diag_e, checkered, add_comm (ribbon ..),
      ← checkered, h.swap.diag_dx]
  ring

private theorem expand (W : Width) :
    (u (x-x') • u (y-y') • P) W = 2 + (e x x' • e y y' • P) W := by
  rw [u_sub, u_sub]
  simp only [add_smul, smul_add, Poly.add_apply]
  rw [h.within, h.across, h.swap.across, h.swap.within,
      h.drop, h.drop', smul_comm (u x), h.left.right.drop,
      smul_comm (u x'), h.left.right.drop', Poly.zero_apply]
  ring

theorem wind (W : Width) :
    (u (x-x') • u (y-y') • P) W =
      2 - 2 * opTrace (e x x' * e y y') P := by
  apply h.fixed ((h.diff (y-y')).diff (x-x'))
  intro a b c d
  rw [h.expand, smul_comm, h.stale_e, opTrace_apply, mul_smul, smul_comm]
  ring

theorem trace_le : opTrace (e x x' * e y y') P ≤ 1 := by
  have w := ((h.diff (y-y')).diff (x-x')).nn.self
  rw [h.wind] at w
  linarith

theorem trace_shift (W : Width) :
    opTrace (e x x' * e y y') (shift W • P) = opTrace (e x x' * e y y') P := by
  rw [opTrace_apply, mul_smul, smul_comm (e y y'), smul_comm (e x x'), shift_apply, add_zero]
  have w := h.wind W
  rw [h.expand] at w
  linarith

variable (ax : Aligned x x') (ay : Aligned y y')
include ax ay

theorem swing (v : opTrace (e x x' * e y y') P = 1)
    (a b c d n : ℝ) :
    P (checkered x y x' y' a b c d + n • outer (x-x') + n • outer (y-y')) =
      (a+b)*(c+d) + n * 2 * (a+b+c+d) := by
  rw [Poly.add_smul_outer _ ay.sub, Poly.add_smul_outer _ ax.sub, Poly.add_smul_outer _ ax.sub, h.diag, h.diag_wide, h.wind, v]
  rw [checkered, ribbon_comm x, ribbon_comm x', ← checkered, h.left.right.diag_wide]
  ring

theorem swing_add (v : opTrace (e x x' * e y y') P = 1)
    (a b c d n : ℝ) :
    P (checkered x y x' y' a b c d + n • outer (x+x') + n • outer (y+y')) =
      (a+b)*(c+d) + n * 2 * (a+b+c+d) := by
  have on (z : MarkRow) : outer (-z) = outer z := by ext i j : 1; simp
  have en (z w : MarkRow) : e z (-w) = -e z w := by rw [e, crossW_neg_right, map_neg]; rfl
  have m {z w} : Aligned z w → SqRow (-w)
    | ⟨c, _, g⟩ => .inl ⟨c, g.neg⟩
  have g := (h.swap.replace (m ax) (m ay) (on _) (on _)).swap
  simpa only [sub_neg_eq_add, checkered, ribbon, on] using
    g.swing ax.neg ay.neg (by rw [en, en, neg_mul_neg, v]) a b c d n

end Quad

end

theorem diag_ribbon {a b : Axis} (h : a ≠ b) (f : Axis → ℝ) :
    diag {a, b} (fun i => (f i : ℂ)) = ribbon a.row b.row (f a) (f b) := by
  have m (i : Axis) : single i i (f i : ℂ) = f i • i.sq := by
    ext j k : 1
    rw [single_apply, FMat.smul_apply, Axis.sq_apply, Complex.real_smul]
    split <;> simp
  unfold diag
  rw [Finset.sum_pair h, m, m]
  rfl

theorem ribbon_one {a b : Axis} (h : a ≠ b) :
    ribbon a.row b.row 1 1 = projW {a, b} := by
  simpa [projW, proj] using (diag_ribbon h (fun _ => 1)).symm

theorem checkered_one {a b c d : Axis} (h : a ≠ b) (g : c ≠ d)
    (dis : Disjoint ({a, b} : Scope) {c, d}) :
    checkered a.row b.row c.row d.row 1 1 1 1 = projW ({a, b} ∪ {c, d}) := by
  rw [checkered, ribbon_one h, ribbon_one g]
  exact (Finset.sum_union dis).symm

variable {a b : Edge}

structure EdgeOk (a b : Edge) (P : Poly) : Prop extends Bright (a.scope ∪ b.scope) P where
  dis : Disjoint a.scope b.scope
  diag (f : Axis → ℝ) :
    P (FMat.diag (a.scope ∪ b.scope) (fun i => f i)) =
      (f a.a + f a.b) * (f b.a + f b.b)

theorem EdgeOk.quad (h : EdgeOk a b P) :
    Quad (a.scope ∪ b.scope) P a.a.row a.b.row b.a.row b.b.row where
  toBright := h.toBright
  hx := SqRow.axis _
  hy := SqRow.axis _
  hx' := SqRow.axis _
  hy' := SqRow.axis _
  one := checkered_one a.ne b.ne h.dis
  diag A B C D := by
    let f (i : Axis) :=
      if i ∈ a.scope then (if i=a.a then A else B) else (if i=b.a then C else D)
    have da := Finset.disjoint_left.mp h.dis.symm b.a_mem
    have db := Finset.disjoint_left.mp h.dis.symm b.b_mem
    have fa : f a.a = A := by simp [f]
    have fb : f a.b = B := by simp [f, a.ne.symm]
    have fc : f b.a = C := (ite_eq_right da).trans (ite_eq_left rfl)
    have fd : f b.b = D := (ite_eq_right db).trans (ite_eq_right b.ne.symm)
    have g := h.diag f
    let m (j : Scope) := FMat.diag j (fun i => (f i : ℂ))
    have e : m (a.scope ∪ b.scope) = m a.scope + m b.scope := Finset.sum_union h.dis
    unfold m Edge.scope at e

    unfold Edge.scope at g
    rw [e, diag_ribbon a.ne, diag_ribbon b.ne, fa, fb, fc, fd] at g
    exact g

theorem EdgeOk.quad_phase (h : EdgeOk a b P) :
    Quad (a.scope ∪ b.scope) P (Complex.I • a.a.row) (Complex.I • a.b.row) b.a.row b.b.row := by
  have m (x : MarkRow) : outer (Complex.I • x) = outer x := by
    ext i j : 1
    simp
    rw [mul_mul_mul_comm]
    simp
  exact h.quad.replace (.inr ⟨_, _, rfl⟩) (.inr ⟨_, _, rfl⟩) (m _) (m _)

theorem testPair_le (h : EdgeOk a b P) :
    testPair a b P ≤ 1 :=
  h.quad.trace_le

theorem testPair_shift (h : EdgeOk a b P) (W : Width) :
    testPair a b (shift W • P) = testPair a b P :=
  h.quad.trace_shift W

theorem testPhase_le (h : EdgeOk a b P) :
    testPhase a b P ≤ 1 :=
  h.quad_phase.trace_le

theorem testPhase_shift (h : EdgeOk a b P) (W : Width) :
    testPhase a b (shift W • P) = testPhase a b P :=
  h.quad_phase.trace_shift W

end OAI.NumberTheory.BSD.C06

namespace OAI.NumberTheory.BSD.C06.Scene

open EP FMat Bright

variable {A : Scene} {P : A.Piece → Poly} {i j k l : Color}

namespace Pair

variable (x : A.Pair i j)

def stripe : ℝ → ℝ → Width := ribbon x.a.row x.b.row

theorem stripe_in (a b : ℝ) : (x.stripe a b).In x.scope :=
  In.add (In.smul (In.sq x.am) _) (In.smul (In.sq x.bm) _)

theorem stripe_one : x.stripe 1 1 = projW x.scope := by
  rw [scope, x.scope_eq]; exact ribbon_one x.ne

theorem Normalized.stripe {x : A.Pair i j} (h : x.Normalized P) (a b : ℝ) :
    P x.p (x.stripe a b) = a+b :=
  h a b

end Pair

theorem proj_pair {s t : Scope} (d : Disjoint s t) : projW s + projW t = projW (s ∪ t) :=
  (Finset.sum_union d).symm

namespace Law

variable (h : A.Law P) (pos : A.Positive P)
include h pos

theorem bright (p : A.Piece) : Bright (A.scope p) (P p) :=
  ⟨h.on' p, pos p⟩

theorem quad {x : A.Pair i j} {y : A.Pair k l} (nx : x.Normalized P) (ny : y.Normalized P)
    (d : Disjoint x.scope y.scope) :
    Quad (A.scope (A.join x.p y.p)) (P (A.join x.p y.p)) x.a.row x.b.row y.a.row y.b.row where
  toBright := h.bright pos _
  hx := SqRow.axis _
  hy := SqRow.axis _
  hx' := SqRow.axis _
  hy' := SqRow.axis _
  diag a b c f := (h.split d (x.stripe_in ..) (y.stripe_in ..)).trans
    (congrArg₂ (· * ·) (nx.stripe a b) (ny.stripe c f))
  one := by
    change x.stripe 1 1 + y.stripe 1 1 = _
    rw [x.stripe_one, y.stripe_one, A.scope_join d]
    exact proj_pair d

theorem rawPair_le {x y : A.Pair i j} (nx : x.Normalized P) (ny : y.Normalized P)
    (d : Disjoint x.scope y.scope) : rawPair P x.arr y.arr ≤ 1 := by
  rw [Pair.rawPair_arr]
  exact (h.quad pos nx ny d).trace_le

end Law
end OAI.NumberTheory.BSD.C06.Scene

namespace OAI.NumberTheory.BSD.C06

open EP FMat Bright

private theorem mixed_zero {P : Poly} {x y : MarkRow}
    (hx : SqRow x) (hy : SqRow y) {V : Width} {c : ℝ}
    (e : ∀ a b : ℝ, P (ribbon x y a b + V) = (a+b)*c) (a b : ℝ) :
    (u x • u y • P) (ribbon x y a b + V) = 0 := by
  have m (a' b' : ℝ) : (u y • P) (ribbon x y a' b' + V) = c := by
    have t : ribbon x y a' b' + V + outer y = ribbon x y a' (b'+1) + V := by
      simp only [ribbon, add_smul, one_smul]; abel
    rw [us hy, t, e, e]; ring
  have t : ribbon x y a b + V + outer x = ribbon x y (a+1) b + V := by
    simp only [ribbon, add_smul, one_smul]; abel
  rw [us hx, t, m, m, sub_self]

namespace Scene.Law

variable {A : Scene} {P : A.Piece → Poly} {i j : Color}
    (h : A.Law P) (pos : A.Positive P)
    {x : A.Pair i j} (nx : x.Normalized P)

include h pos nx

theorem mixed_join (p : A.Piece) (d : Disjoint x.scope (A.scope p)) :
    u x.a.row • u x.b.row • P (A.join x.p p) = 0 := by
  apply (((h.bright pos (A.join x.p p)).diff _).diff _).dark
  have m (a b : ℝ) :
      P (A.join x.p p) (x.stripe a b + projW (A.scope p)) =
        (a+b)*P p (projW (A.scope p)) := by
    rw [h.split d (x.stripe_in ..) In.proj, nx.stripe]
  rw [A.scope_join d, ← proj_pair d, ← x.stripe_one]
  exact mixed_zero (SqRow.axis _) (SqRow.axis _) m 1 1

theorem drop_join (p : A.Piece) (d : Disjoint x.scope (A.scope p))
    (z : MarkRow) :
    e x.a.row z • u x.b.row • P (A.join x.p p) = 0 :=
  ((h.bright pos _).diff _).polar_null (h.mixed_join pos nx p d)

end Scene.Law
end OAI.NumberTheory.BSD.C06
