module

public import OAI.NumberTheory.BSD.C06.Forge.Cycles
public import OAI.NumberTheory.BSD.C06.Forge.Quad
public import OAI.NumberTheory.BSD.C06.Forge.Recipe
import OAI.NumberTheory.BSD.C06.XP.Parts
import OAI.NumberTheory.BSD.C06.Poly.Calc
import OAI.NumberTheory.BSD.C06.Poly.Change

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C06.Scene

open EP

/-- A map of scenes with laws, the target carrying a law too. -/
structure Forwards {A B : Scene} (P : A.Piece → Poly) (Q : B.Piece → Poly) where
  hom : A.Hom B
  law : B.Law Q
  eq_poly (p) : Q (hom.map p) = P p

namespace Forwards

variable {A B : Scene} {P : A.Piece → Poly} {Q : B.Piece → Poly}
variable (F : Forwards P Q)

def anchor (s : A.Anchor P) : B.Anchor Q :=
  F.hom.anchor s F.law F.eq_poly

variable {i j k : Color}

structure Solder (x : A.Pair i j) (y : A.Pair j k) (p : B.Piece) : Prop where
  scope : B.scope p = {x.a, y.b}
  poly {W : Width} (h : W.In {x.a, y.b}) :
    Q p W = (u (y.a.row-x.b.row) • P (A.join y.p x.p)) W
  join (r : A.Piece) (d : Disjoint (y.scope ∪ x.scope) (A.scope r))
      {W : Width} (h : W.In ({x.a, y.b} ∪ A.scope r)) :
    Q (B.join p (F.hom.map r)) W =
      (u (y.a.row-x.b.row) • P (A.join (A.join y.p x.p) r)) W

def Solders : Prop :=
  ∀ (i j k : Color) (x : A.Pair i j) (y : A.Pair j k),
    x.Normalized P → y.Normalized P → Disjoint y.scope x.scope →
      ∃ p, F.Solder x y p

variable {F}

namespace Solder

variable {x : A.Pair i j} {y : A.Pair j k} {p : B.Piece}
variable (new : F.Solder x y p) (d : Disjoint y.scope x.scope)

def pair (new : F.Solder x y p) (d : Disjoint y.scope x.scope) : B.Pair i k where
  p := p
  a := x.a
  b := y.b
  scope_eq := new.scope
  ne e := Finset.disjoint_left.mp d y.bm (e ▸ x.am)
  ac := x.ac
  bc := y.bc

variable (h : A.Law P) (pos : A.Positive P) (nx : x.Normalized P) (ny : y.Normalized P)
include h pos nx ny

theorem norm : (new.pair d).Normalized Q := by
  intro a b
  let g := (h.quad pos ny nx d).right
  have hw := (new.pair d).stripe_in a b
  rw [Pair.scope, (new.pair d).scope_eq] at hw
  refine (new.poly hw).trans ?_
  have t := g.diag_wide 0 b 0 a
  simp only [checkered, ribbon, zero_smul, zero_add, add_zero] at t
  rw [add_comm, add_comm b] at t
  exact t

include d

private theorem drop (t : A.Arr i k)
    (dt : Disjoint (y.scope ∪ x.scope) t.scope) :
    let R := P (A.join (A.join y.p x.p) t.p)
    let m := e x.a.row t.x * e y.b.row t.y * t.op
    m • u (y.a.row-x.b.row) • R = m • e y.a.row x.b.row • R := by
  intro R m
  obtain ⟨dy, dx⟩ := Finset.disjoint_union_left.mp dt
  have m₁ : e x.a.row t.x • u x.b.row • R = 0 := by
    unfold R
    rw [A.join_comm d, A.join_assoc d.symm dx dy]
    exact h.drop_join pos nx _ (by rw [A.scope_join dy]; simp [d.symm, dx]) _
  have m₂ : e y.b.row t.y • u y.a.row • R = 0 := by
    unfold R
    rw [A.join_assoc d dy dx]
    exact h.drop_join pos ny.rev _ (by rw [A.scope_join dx]; rw [Finset.disjoint_union_right]; exact ⟨d, dy⟩) _
  rw [u_sub, add_smul, smul_add]
  suffices m • (u y.a.row + u x.b.row) • R = 0 by rw [this, zero_add]
  rw [add_smul]
  unfold m
  rw [mul_comm, mul_smul, mul_smul, smul_add, m₂, zero_add, smul_comm (e x.a.row _), m₁,
    smul_zero, smul_zero]

set_option backward.isDefEq.respectTransparency false in
theorem raw (t : A.Arr i k) (dt : Disjoint (y.scope ∪ x.scope) t.scope) :
    rawPair Q (new.pair d).arr (F.hom.arr t) =
    rawPair P (y.arr.raw x.arr d) t := by
  let m := e x.a.row t.x * e y.b.row t.y * t.op
  let R := P (A.join (A.join y.p x.p) t.p)
  have ms : m.On ({x.a, y.b} ∪ t.scope) :=
    .mul (.mul (.e (Axis.support_row_subset (by simp))
      (t.xin.2.trans Finset.subset_union_right))
      (.e (Axis.support_row_subset (by simp)) (t.yin.2.trans Finset.subset_union_right)))
      (t.op_on.mono Finset.subset_union_right)
  rw [rawPair, Pair.arr_op, mul_one]
  rw [rawPair, Arr.op_raw, Pair.arr_op, Pair.arr_op, mul_one, mul_one,
    mul_right_comm _ _ t.op]
  rw [opTrace_apply, opTrace_apply, mul_smul _ (e _ _)]
  apply congrArg ((-1/2:ℝ) * ·)
  have e₁ :
      (m • Q (B.join p (F.hom.map t.p))) 0 = (m • u (y.a.row-x.b.row) • R) 0 :=
    ms.congr_zero fun _ => new.join t.p dt
  exact e₁.trans (congrArg (fun P : Poly => P 0) (drop d h pos nx ny t dt))

omit h in
theorem val (s : A.Anchor P) :
    (F.anchor s).val (new.pair d).arr = s.val y.arr * s.val x.arr := by
  rw [← s.raw _ _ d]
  exact F.hom.by_fresh s F.law F.eq_poly _ _ (y.scope ∪ x.scope)
    fun t _ _ => new.raw d s.law pos nx ny t

end Solder

theorem step (s : A.Anchor P) (pos : A.Positive P) (ok : F.Solders) :
    s.Step (F.anchor s) := by
  rintro i j p q ⟨x, nx, rfl⟩ h
  obtain ⟨y, ny, rfl, d⟩ := h.disjoint x.scope
  obtain ⟨p, new⟩ := ok _ _ _ x y nx ny d
  exact ⟨_, new.norm d s.law pos nx ny, new.val d pos nx ny s⟩

variable (F)

structure Expansion (p : A.Piece) (s : Scope) (M : Width) (d : Op) (q : B.Piece) : Prop where
  scope : B.scope q = s
  poly : Q q = pre M (d • P p)
  join (r : A.Piece) (dp : Disjoint (A.scope p) (A.scope r)) (ds : Disjoint s (A.scope r)) :
    Q (B.join q (F.hom.map r)) = pre (M + projW (A.scope r)) (d • P (A.join p r))

def Expands : Prop :=
  ∀ (p : A.Piece) {s} {M : Width} {d}, AllDiv s → RealSubst M →
    M.On s (A.scope p) → CanUse (A.scope p) d →
      ∃ q, F.Expansion p s M d q

variable {F}

theorem Expands.solders (h : F.Expands) : F.Solders := by
  intro i j k x y _ _ d
  let p := A.join y.p x.p
  have se : A.scope p = y.scope ∪ x.scope := A.scope_join d
  have il : y.scope ⊆ A.scope p := se ▸ Finset.subset_union_left
  have ir : x.scope ⊆ A.scope p := se ▸ Finset.subset_union_right
  let s : Scope := {x.a, y.b}
  have sub : s ⊆ A.scope p :=
    Finset.insert_subset (ir x.am) (Finset.singleton_subset_iff.mpr (il y.bm))
  have use : CanUse (A.scope p) (u (y.a.row - x.b.row)) :=
    .u (GoodRowIn.sub (.axis (il y.am) y.ac y.adiv) (.axis (ir x.bm) x.bc x.bdiv))
  have sh : (projW s).On s (A.scope p) :=
    ⟨FMat.In.proj.1, FMat.In.proj.2.mono sub⟩
  obtain ⟨q, e⟩ := h p ((A.allDiv p).mono sub) .proj sh use
  refine ⟨q, e.scope, ?_, ?_⟩
  · intro W hw
    rw [e.poly]
    exact cut_apply_in hw _
  · intro r d W hw
    have dp : Disjoint (A.scope p) (A.scope r) := se.symm ▸ d
    rw [e.join r dp (dp.mono_left sub), proj_pair (dp.mono_left sub)]
    exact cut_apply_in hw _

namespace Expansion

open FMat
open scoped Quaternion

private theorem mul_block {s : Scope} {x : MarkRow} {M N : Width}
    (h : projW s * N = M) (hx : x.support ⊆ s) : N.vecMul x = M.vecMul x := by
  rw [← h, ← vecMul_vecMul, vecMul_proj hx]

variable {x : A.Pair i j} {M : Width} {q : B.Piece}
    (new : F.Expansion x.p x.scope M 1 q)

private theorem block (t : A.Arr i j) (d : Disjoint x.scope t.scope)
    (hm : RealSubst M) (sh : M.Rows x.scope) :
    Op.subst (M + projW t.scope) (e x.a.row t.x * e x.b.row t.y * t.op) =
      e (M.vecMul x.a.row) t.x * e (M.vecMul x.b.row) t.y * t.op := by
  have h := hm.add_disjoint RealSubst.proj sh In.proj.1 d
  have p := FParts₂.mk d rfl
  have l := p.proj_mul_add_left sh In.proj.1
  have r := p.proj_mul_add_right sh In.proj.1
  rw [map_mul, map_mul, Op.subst_e h x.ain.1 t.xin.1, Op.subst_e h x.bin.1 t.yin.1,
      t.op_on.subst_right .proj sh d h, t.op_on.subst_proj,
      mul_block l x.ain.2, mul_block l x.bin.2, mul_block r t.xin.2, mul_block r t.yin.2,
      vecMul_proj t.xin.2, vecMul_proj t.yin.2]

def pair (new : F.Expansion x.p x.scope M 1 q) : B.Pair i j :=
  ⟨q, x.a, x.b, new.scope.trans x.scope_eq, x.ne, x.ac, x.bc⟩

variable {y : MarkRow} (s : A.Anchor P) (hy : RealRowIn x.scope j y)
    (hm : RealSubst M) (left : M.vecMul x.a.row = x.a.row)
    (right : M.vecMul x.b.row = y)

include hm left right in
theorem val (sh : M.Rows x.scope) :
    (F.anchor s).val new.pair.arr = s.simple x.p x.ain hy := by
  refine F.hom.by_fresh s F.law F.eq_poly _ (.bare _ _ _ x.ain hy) x.scope ?_
  intro t _ _ d
  have o : (Arr.bare _ _ _ x.ain hy).op = 1 := rfl
  rw [rawPair, Pair.arr_op, mul_one, rawPair, o, mul_one, opTrace_apply, opTrace_apply]
  apply congrArg ((-1/2:ℝ) * ·)
  change ((e x.a.row t.x * e x.b.row t.y * t.op) • Q (B.join q (F.hom.map t.p))) 0 = _
  have h := hm.add_disjoint RealSubst.proj sh In.proj.1 d
  rw [new.join t.p d d, one_smul, ← Op.subst_apply_zero h, block t d hm sh, left, right]
  rfl

variable (pos : A.Positive P) (nx : x.Normalized P)
include s pos nx

private theorem flat (W : Width) : (u x.a.row • P x.p) W = 1 := by
  have sq := SqRow.axis x.a
  have g := (s.law.bright pos x.p).diff x.a.row
  have one (a b : ℝ) : (u x.a.row • P x.p) (x.stripe a b) = 1 := by
    have m : x.stripe a b + outer x.a.row = x.stripe (a+1) b := by
      simp only [Pair.stripe, ribbon, add_smul, one_smul, add_right_comm]
    rw [us sq, m, nx.stripe, nx.stripe]
    ring
  exact g.frozen (by simpa [Pair.stripe, ribbon] using one 0 0)
    (x.stripe_one ▸ one 1 1) W

include hm left right

theorem norm (one : s.simple x.p hy hy = 1) : new.pair.Normalized Q := by
  intro a b
  have z : P x.p 0 = 0 := by simpa [Pair.stripe, ribbon] using nx.stripe 0 0
  have dy : (u y • P x.p) 0 = 1 := by
    rw [← trace_repeat hy, s.trace_val]
    exact congrArg (fun q : ℍ => q.re) one
  have w := (x.ain.1.outer.smul a).add (x.bin.1.outer.smul b)
  change Q q (a • outer x.a.row + b • outer x.b.row) = _
  rw [new.poly, one_smul, pre_real hm w, pullW_add, pullW_smul, pullW_smul,
      pullW_outer, pullW_outer, left, right, add_comm, ← zero_add (b • _),
      Poly.add_smul_outer _ (SqRow.axis _), flat s pos nx, Poly.add_smul_outer _ hy.1.sqRow, z, dy]
  ring

end Expansion

open FMat

private theorem matrix (x : A.Pair i j) {y : MarkRow} (hy : RealRowIn x.scope j y) :
    ∃ M : Width, RealSubst M ∧ M.In x.scope ∧
      M.vecMul x.a.row = x.a.row ∧ M.vecMul x.b.row = y := by
  refine ⟨rowAt x.a x.a.row + rowAt x.b y, ?_, ?_, ?_, ?_⟩
  · exact (x.ain.1.rowAt x.ac).add_disjoint (hy.1.rowAt x.bc)
      (.rowAt (Finset.mem_singleton_self _)) (.rowAt (Finset.mem_singleton_self _))
      (by simp [x.ne])
  · exact In.add (In.rowAt x.am x.ain.2) (In.rowAt x.bm hy.2)
  · simp [vecMul_add, Axis.row_apply, x.ne.symm]
  · simp [vecMul_add, Axis.row_apply, x.ne]

open scoped Quaternion

theorem Expands.mix (s : A.Anchor P) (pos : A.Positive P) (h : F.Expands)
    (q : ℍ) (hq : ‖q‖ = 1) : (F.anchor s).Has .M .M q := by
  obtain ⟨_, _, hy, xy, yy⟩ := s.mix q hq
  obtain ⟨M, hm, sh, l, r⟩ := matrix s.b hy
  obtain ⟨p, new⟩ := h s.b.p (A.allDiv _) hm sh .one
  exact ⟨new.pair, new.norm s hy hm l r pos s.nb yy, (new.val s hy hm l r sh.1).trans xy⟩

theorem three {C D : Scene} {R : C.Piece → Poly} {S : D.Piece → Poly}
    {G : Forwards Q R} {H : Forwards R S} (s : A.Anchor P)
    (p : A.Positive P) (q : B.Positive Q) (r : C.Positive R)
    (f : F.Expands) (g : G.Expands) (h : H.Expands) :
    (H.anchor (G.anchor (F.anchor s))).Enough :=
  Anchor.enough_of_two (f.mix s p) (step _ q g.solders) (step _ r h.solders)

end Forwards
end OAI.NumberTheory.BSD.C06.Scene
