module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Border.Tip
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Making the vertical plates — locked residue arcs
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

open FundamentalCurve Border TimeGroup

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
    {L : T.Lock} {J J' : Type} [Finite J] [Finite J'] {X : B.R.N}
local notation "P" => L.prod J
local notation "Q" => L.prod J'
local notation "R" => T.prod J
local notation "ιₚ" => WireSys.Sub.incl (L.prodSub J)

structure Carousel (A : T.Atlas) (L : T.Lock) (J J' : Type) [Finite J] [Finite J'] where
  x : J
  y : J
  i : J' ↪ J
  res : (L.prod J).Spec (L.prod J')
  hinge : Hinge x y i res

namespace Carousel

section Locked
omit [T.ProductLaws]

lemma fixedHere (p : (P).pred X) (y : J) {h} (hh : h ∈ L.H) :
    T.act (T.here y (1,h)) (ιₚ p) = ιₚ p := by
  classical
  let k j := if j = y then h else 1
  have e : T.here y (1,h) = fun j => (1,k j) := by
    funext j
    unfold k
    split
    · subst j; rw [T.here_self]
    · rename_i hj; rw [T.here_ne hj]; rfl
  rw [e]
  apply L.mem_prodSub.mp p.property
  intro j
  unfold k
  split
  · exact hh
  · exact L.H.one_mem

private theorem locked (p : (P).pred X) (y : J) {Y} {q : (R).pred Y}
    (h : ∀ h ∈ L.H, T.actAt y (1,h) q = q)
    (g : ∀ v, v y = 1 → T.act v (ιₚ p) = ιₚ p → T.act v q = q) :
    (L.prodSub J).mem q := by
  classical
  refine L.mem_prodSub.mpr fun k hk => ?_
  let r j := if j = y then 1 else k j
  let v : J → T.Z := fun j => (1,r j)
  have vy : v y = 1 := (Prod.ext rfl (show r y = 1 from ite_eq_left rfl))
  have f : T.act v (ιₚ p) = ιₚ p := by
    apply L.mem_prodSub.mp p.property
    intro j
    unfold r
    split
    · exact L.H.one_mem
    · exact hk j
  have e : (fun j => (1,k j)) = v * T.here y (1,k y) := by
    funext j
    rw [Pi.mul_apply]
    by_cases hj : j = y
    · rw [hj,vy,T.here_self,one_mul]
    · rw [T.here_ne hj,mul_one]
      exact Prod.ext rfl (show k j = r j from (ite_eq_right hj).symm)
  rw [e,T.act_mul,g v vy f,← T.actAt_eq]
  exact h _ (hk y)

def close {C : Ac.{0}} [Tensor C] {S : WireSys C} (sub : S.Sub) {X} (p : S.pred X) :
    sub.sys.pred X := by
  classical
  exact if h : sub.mem p then ⟨p,h⟩ else ⊥

private theorem close_ok {C : Ac.{0}} [Tensor C] {S : WireSys C} {sub : S.Sub} {X} {p : S.pred X}
    (h : sub.mem p) : sub.incl (close sub p) = p := by
  classical
  erw [close,dite_eq_left h]
  rfl

end Locked

variable {A : T.Atlas} (c : Carousel A L J J')
    {a b d t : ℝ} {u w : NNReal}

abbrev inc := L.reindex c.i

def wide : (Q).Emb (R) := (ιₚ).comp c.inc

theorem wide_const (p : (Q).pred X) : (T.const c.y).mem (c.wide p) :=
  T.reindex_mem_const_of_notMem c.i (fun h => (c.hinge.range _).mp h rfl) _

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [A.Valid] [LevelSourceAPI] [HaveDiagLength]

def slot (s : Bite T.K) (w) (b) (p : (P).pred X) :=
  close (L.prodSub J) (A.jet c.y w (s.layer b) (ιₚ p))

def slab (_ : Carousel A L J J') (s : Bite T.K) (w : NNReal) (b) :=
  close L.unarySub (A.unaryKernel w.property (s.layer b))

def kernel (s : Bite T.K) (w) (b) :=
  L.axis c.y (c.slab s w b)

def span (w : NNReal) (p : (P).pred X) :=
  close (L.prodSub J) (A.sections c.y w.property (ιₚ p))

omit [LevelSourceAPI] in
theorem vertical : A.VerticalLaws c.y := A.verticalLaws _

omit [LevelSourceAPI] in
theorem diag : A.DiagArcLaws c.y c.x := A.diagArcLaws c.hinge.ne

omit [A.Valid] [LevelSourceAPI] in
theorem diagLaws : T.DiagLaws c.y c.x := T.diagLaws c.hinge.ne

omit [B.Valid] [T.Valid] [SecondCountableTopology T.K] [LevelSourceAPI] [HaveDiagLength] in
theorem incl_span (w : NNReal) (p : (P).pred X) :
    ιₚ (c.span w p) = A.sections c.y w.property (ιₚ p) := by
  apply close_ok
  apply locked p c.y
  · intro h _
    exact T.mem_const.mp (A.sections_const _ _ _) _
  · intro v vy f
    rw [← A.sections_act vy,f]


variable {s : Bite T.K} (hs : s.Stable L.H)

include hs

omit [LevelSourceAPI] in
theorem incl_slot (hw : s.width b ≤ w) (p : (P).pred X) :
    ιₚ (c.slot s w b p) = A.jet c.y w (s.layer b) (ιₚ p) := by
  have hf : (s.layer b).mass ≤ w := hw
  apply close_ok
  apply locked p c.y
  · intro h hh
    rw [c.vertical.act_y hf, hs.right hh]
  · intro v vy f
    rw [c.vertical.act hf _ vy,f]

omit [HaveDiagLength] in
theorem incl_slab (w b) :
    L.unarySub.incl (c.slab s w b) = A.unaryKernel w.property (s.layer b) := by
  apply close_ok
  rw [← L.axis_mem c.y,← A.kernel_axis]
  apply L.mem_prodSub.mpr
  intro k hk
  rw [A.act_kernel, hs.right (hk _)]

omit [HaveDiagLength] in
theorem slab_eq (w b) :
    L.ambient (c.slab s w b) = A.label.kernel w (s.layer b) :=
  congrArg T.D.sub.incl.app (c.incl_slab hs w b)

theorem incl_kernel (w b) :
    ιₚ (c.kernel s w b) = (A.vertical c.y).kernel w (s.layer b) := by
  rw [kernel, L.incl_axis,c.incl_slab hs,c.vertical.kernel, A.kernel_axis]

omit [LevelSourceAPI] in
theorem res_slot (hw : s.width b ≤ w) (p : (P).pred X) :
    c.wide (c.res.sp (c.slot s w b p)) =
      (A.arc c.y c.x).wCut w (s.layer b) (ιₚ p) := by
  have hf : (s.layer b).mass ≤ w := hw
  have e := hs.right L.H.one_mem b
  change (s.layer b).right 1 = _ at e
  exact (c.hinge.residue _).trans (by rw [c.incl_slot hs hw,c.diag.residue_jet hf,e])

omit hs [HaveDiagLength] in
theorem turn (s w b) :
    c.inc (c.res.sp (c.kernel s w b)) = L.axis c.x (c.slab s w b) := by
  obtain ⟨j,hj⟩ := (c.hinge.range _).mpr c.hinge.ne
  rw [inc,kernel,c.hinge.turn j hj,L.reindex_axis,hj]

theorem res_kernel (w b) :
    c.wide (c.res.sp (c.kernel s w b)) = (A.arc c.y c.x).kernel w (s.layer b) := by
  change ιₚ (c.inc _) = _
  rw [c.turn,L.incl_axis,c.incl_slab hs,c.diag.kernel,A.kernel_axis]


omit hs

section
omit [LevelSourceAPI]
theorem vReady (hw : s.width b ≤ w) :
    (A.vertical c.y).Ready (kappa T.K) w (s.layer b) :=
  c.vertical.ready hw

theorem dReady (hw : s.width b ≤ w) :
    (A.arc c.y c.x).Ready (kappa T.K) w (s.layer b) :=
  c.diag.ready hw

include hs

theorem within (hw : s.width b ≤ w) (p : (P).pred X) :
    c.slot s w b ⊥ ≤ c.slot s w b p := by
  apply (ιₚ).app_le_app.mp
  rw [c.incl_slot hs hw,c.incl_slot hs hw]
  exact (c.vReady hw).wCut_mono ((ιₚ).app_le_app.mpr bot_le)

theorem anti (hab : a ≤ b) (hw : s.width b ≤ w) (p : (P).pred X) :
    c.slot s w b p ≤ c.slot s w a p := by
  apply (ιₚ).app_le_app.mp
  rw [c.incl_slot hs hw,c.incl_slot hs ((s.width_mono hab).trans hw)]
  exact (c.vReady hw).wCut_le (s.earlier hab) _

theorem probeY (hu : s.width b ≤ u) (h : u ≤ w) (p : (P).pred X) :
    (P).pre (X ◁ₐ probe A u w) (c.slot s w b p) = c.slot s u b p := by
  apply (ιₚ).injective
  rw [(ιₚ).app_pre,c.incl_slot hs (hu.trans h),c.incl_slot hs hu]
  exact (c.vertical.transport hu h pin).pre _

theorem probeX (hu : s.width b ≤ u) (h : u ≤ w) (p : (P).pred X) :
    (Q).pre (X ◁ₐ probe A u w) (c.res.sp (c.slot s w b p)) = c.res.sp (c.slot s u b p) := by
  apply c.wide.injective
  rw [c.wide.app_pre,c.res_slot hs (hu.trans h),c.res_slot hs hu]
  exact (c.diag.transport hu h pin).pre _

end

include hs

theorem bot (hw : s.width b ≤ w) (X) :
    c.slot s w b (⊥ : (P).pred X) = (P).ten.lcyl X (c.kernel s w b) := by
  apply (ιₚ).injective
  rw [c.incl_slot hs hw,(ιₚ).app_bot,(ιₚ).app_lcyl,c.incl_kernel hs]
  exact (c.vReady hw).wCut_bot

theorem probeKernel (hw : s.width b ≤ w) :
    (Q).pre (probe A (s.width b) w) (c.res.sp (c.kernel s w b)) = ⊥ := by
  apply c.wide.injective
  rw [c.wide.app_pre,c.wide.app_bot,c.res_kernel hs]
  have hu : s.width b ≤ s.width b := le_rfl
  symm
  apply eq_of_le_of_rk_ge bot_le
  rw [← one_mul (rk ((R).pre _ _)),← (R).mass_unit,← (R).rk_lcyl,(R).ten.lcyl_pre, ← Arc.den]
  have ht := (c.diag.transport hu hw pin).den_pre (c.dReady hu).toPacket (c.dReady hw).toPacket
  rw [probe,ht,(c.dReady hu).den_bot rfl,(R).rk_bot,(R).rk_bot]

end Carousel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
