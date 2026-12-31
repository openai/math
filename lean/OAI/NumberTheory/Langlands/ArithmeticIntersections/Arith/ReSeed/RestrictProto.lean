module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTensor
public import OAI.NumberTheory.Langlands.STFun.SubFrame
public import OAI.NumberTheory.Langlands.DistribFrame
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-!
# Proto restriction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


structure ReSeed (g : Gen) (R : Arith) where
  F : TFun g.G R.G
  p : ∀ X, Form (F X) → Prop
  exact : F.toAF.Exact
  rank (X) : R.rank (F X) = g.rank X
  ops : ClosedOps F p

namespace ReSeed

variable {g : Gen} {R : Arith} (s : ReSeed g R) {X Y : g.G} {P Q : R.G}

abbrev Sym (X : g.G) := {L // s.p X L}

def nil : s.Sym 0 := ⟨_,s.ops.zero⟩
def unit : s.Sym (tUnit _) := ⟨_,s.ops.unit⟩
def add (x : s.Sym X) (y : s.Sym Y) : s.Sym (bip X Y) := ⟨_,s.ops.bip x.2 y.2⟩
def mul (x : s.Sym X) (y : s.Sym Y) : s.Sym (X ⊗ₒ Y) := ⟨_,s.ops.tensor x.2 y.2⟩
def d (x : s.Sym X) (U : Sb X) : EReal := x.val.d (s.F.sub U)

def At (x : s.Sym X) (i : IsoA (s.F X) P) (L : Form P) := x.val.reframe i = L

theorem here (x : s.Sym X) : s.At x (.refl _) x.val := Form.reframe_refl _

theorem one : s.At s.unit s.F.unit.symm R.unit.form := by
  change (R.unit.form.reframe _).reframe _ = _
  rw [← Form.reframe_trans]; simp

variable {x : s.Sym X} {y : s.Sym Y} {i : IsoA (s.F X) P} {j : IsoA (s.F Y) Q}
  {L : Form P} {M : Form Q}

namespace At

variable {s} (hx : s.At x i L) (hy : s.At y j M)
include hx

theorem d_eq (U) : s.d x U = L.d (s.F.atSub i U) := by
  cases hx; exact (Form.d_reframe_push ..).symm

include hy

theorem add : s.At (s.add x y) (s.F.bipFrame i j) (L.bip M) := by
  cases hx; cases hy
  change ((x.val.bip y.val).reframe _).reframe _ = _
  rw [← Form.reframe_trans, AF.bipFrame, ← IsoA.trans_assoc,
    IsoA.symm_trans_self, IsoA.refl_trans, Form.bip_reframe]

theorem mul : s.At (s.mul x y) (s.F.mulFrame i j) (L.tensor M) := by
  cases hx; cases hy
  change ((x.val.tensor y.val).reframe _).reframe _ = _
  rw [← Form.reframe_trans, STFun.mulFrame, ← IsoA.trans_assoc,
    IsoA.self_trans_symm, IsoA.refl_trans, Form.tensor_reframe]

theorem push {f : Mor X Y} {k : Mor P Q} (e : s.F.atMor i j f = k)
    (h : ∀ u, M.d (k.push u) = L.d u) (U) : s.d y (f.push U) = s.d x U := by
  rw [hy.d_eq, hx.d_eq, s.exact.atSub_push i, e, h]

end At

@[implicit_reducible]
def addProto : ProtoAdd g.G where
  Sym := s.Sym
  nil := s.nil
  plus := s.add
  d := s.d
  d_ne_top x _ := x.val.d_ne_top _
  d_bot x := by simp [d]
  d_top_ne_bot x := by simp [d]
  d_super x U V := by
    simp only [d, s.exact.sub_sup, s.exact.sub_inf]
    exact x.val.d_add_d_le _ _
  d_plus x y U V := by
    rw [((s.here x).add (s.here y)).d_eq, s.exact.atSub_prod, Form.d_prod,
      (s.here x).d_eq, (s.here y).d_eq]
  d_swap x y := ((s.here x).add (s.here y)).push ((s.here y).add (s.here x))
    (s.F.atMor_swap ..) (R.protoAdd.d_swap _ _)
  d_assoc x y z :=
    (((s.here x).add (s.here y)).add (s.here z)).push
      ((s.here x).add ((s.here y).add (s.here z))) (s.F.atMor_assoc ..)
      (R.protoAdd.d_assoc _ _ _)
  d_diag x := by
    rw [(s.here x).d_eq, ((s.here x).add (s.here x)).d_eq, s.exact.atSub_graph,
      AF.atMor_aid, AF.atSub_top]
    exact R.protoAdd.d_diag _

variable {s}

theorem At.intg (hx : s.At x i L) (hy : s.At y j M)
    {f : Mor X Y} {k : Mor P Q} (e : s.F.atMor i j f = k)
    (h : R.protoAdd.Intg L M k) : s.addProto.Intg x y f := by
  change s.d x ⊤ ≤ s.d (s.add x y) _
  rw [hx.d_eq, (hx.add hy).d_eq, s.exact.atSub_graph, e, AF.atSub_top]
  exact h
theorem At.respects (hx : s.At x i L) (hy : s.At y j M)
    {f : IsoA X Y} {k : IsoA P Q} (e : s.F.atMor i j f.hom = k.hom)
    (h : R.protoAdd.Respects L M k) : s.addProto.Respects x y f :=
  ⟨hx.intg hy e h.1, hy.intg hx (s.F.atMor_inv_of_hom i j f k e) h.2⟩
variable (s)

theorem rank_sub (U : Sb X) : R.rank (s.F.sub U).obj = g.rank U.obj :=
  (R.rank_iso (s.exact.leftExact.objComp_isIso U).iso.symm).trans (s.rank _)

@[implicit_reducible]
def proto : ProtoTensor g where
  toProtoAdd := s.addProto
  unit := s.unit
  tensor := s.mul
  lunit x := (s.one.mul (s.here x)).respects (s.here x) (s.F.atMor_tLUnit ..)
    (R.protoTensor.lunit x.val)
  runit x := ((s.here x).mul s.one).respects (s.here x) (s.F.atMor_tRUnit ..)
    (R.protoTensor.runit x.val)
  braid x y := ((s.here x).mul (s.here y)).respects ((s.here y).mul (s.here x))
    (s.F.atMor_tBraid ..) (R.protoTensor.braid x.val y.val)
  assoc x y z := (((s.here x).mul (s.here y)).mul (s.here z)).respects
    ((s.here x).mul ((s.here y).mul (s.here z)))
    (s.F.atMor_tAssoc ..) (R.protoTensor.assoc x.val y.val z.val)
  distrib x y z := (((s.here x).add (s.here y)).mul (s.here z)).respects
    (((s.here x).mul (s.here z)).add ((s.here y).mul (s.here z)))
    (s.F.atMor_distrib ..) (R.protoTensor.distrib x.val y.val z.val)

  d_rect x y U V hu hv := by
    change s.d (s.mul x y) (U.tensor V) = _
    rw [((s.here x).mul (s.here y)).d_eq, s.F.atSub_tensor s.exact.rightExact, AF.atSub_refl,
      AF.atSub_refl, ← s.rank_sub, ← s.rank_sub]
    exact Form.d_tensor x.val y.val hu hv
  d_strip x y U U' V V' h k hu hu' hv hv' := by
    let m := s.mul x y
    change s.d m (U.tensor V' ⊔ U'.tensor V) + s.d m (U.tensor V)
      = s.d m (U.tensor V') + s.d m (U'.tensor V)
    simp only [m, ((s.here x).mul (s.here y)).d_eq, s.exact.atSub_sup,
      s.F.atSub_tensor s.exact.rightExact, AF.atSub_refl]
    exact Form.d_strip x.val y.val (s.F.sub_mono h) (s.F.sub_mono k) hu hu' hv hv'

end ReSeed
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
