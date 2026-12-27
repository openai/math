module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Seat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MarkDivision.Division
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid.BlochPt.BlochEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualWeil

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open MarkDivision Function

namespace FrameGrid.Seat

variable {R A : Type} [CommRing R] [AddCommGroup A]
variable {P : FrameGrid R A A} {r : ℕ}

variable (M : Seat P r)

/-- A symmetric marking; for convenience we require all grid positions
occupied (as is the case for a biextension over a local ring). -/
structure Mirror where
  whole (a b) : ∃ x, P.fst x = a ∧ P.snd x = b
  swap : P.Hom P.flip (.id _) (.id _) (.id _)
  involutive : Function.Involutive swap.app
  diagonal {x} : P.fst x = P.snd x → swap.app x = x
  marks (i j) : swap.app (M.h i j) = M.h j i

abbrev Raw (n : ℕ) := Rep n M.u
abbrev GroupW (n : ℕ) := W n M.u

variable {M} {n : ℕ}

lemma snd_eval (x : M.J) (y) : P.snd (x.eval y) = M.point y := x.snd_eval y
attribute [-simp] BlochPt.snd_eval
attribute [local simp] snd_eval

lemma bound_base (d : M.Raw n) : n • d.pt.base = M.point d.y := by
  rw [← BlochPt.nsmul_base,d.bound,u_base]

namespace Mirror

variable (m : Mirror M)

def reflect (x : P.E) : P.E := m.swap.app x

@[simp] lemma twice (x) : m.reflect (m.reflect x) = x := m.involutive x

@[simp] lemma fst_reflect (x) : P.fst (m.reflect x) = P.snd x := m.swap.snd_app _
@[simp] lemma snd_reflect (x) : P.snd (m.reflect x) = P.fst x := m.swap.fst_app _

@[simp] lemma reflect_smul (u : Rˣ) (x) : m.reflect (u • x) = u • m.reflect x :=
  m.swap.app_smul u x

@[simp] lemma reflect_hmul (k x) : m.reflect (P.h.mul k x) = P.v.mul k (m.reflect x) :=
  m.swap.app_h_mul ..

@[simp] lemma reflect_vmul (k x) : m.reflect (P.v.mul k x) = P.h.mul k (m.reflect x) :=
  m.swap.app_v_mul ..

@[simp] lemma reflect_vzero (a) : m.reflect (P.v.zero a) = P.h.zero a :=
  m.swap.app_v_zero a

@[simp] lemma reflect_marks (i j) : m.reflect (M.h i j) = M.h j i := m.marks i j

lemma reflect_eval (x : M.J) (y) : m.reflect (x.eval y) =
    P.h.sum x.base (fun i => P.h.mul (y i) (m.reflect (x.frame i))) := by
  simp_rw [← m.reflect_vmul]
  exact m.swap.app_v_sum (fun _ => by simp)

lemma reflect_hsum {x : Fin r → P.E} {b} (h : ∀ i, P.snd (x i) = b) :
    m.reflect (P.h.sum b x) = P.v.sum b (fun i => m.reflect (x i)) := m.swap.app_h_sum h

lemma reflect_u (y z) : m.reflect ((M.u y).eval z) = (M.u z).eval y := by
  rw [m.reflect_eval,BlochPt.eval]
  simp only [u_base,u_frame]
  simp [m.reflect_hsum, P.hmul_vsum, P.hmul_vmul, P.vmul_hsum]
  exact P.hsum_vsum _ (by simp) (by simp)

variable (d e : M.Raw n)

/-- Comparing d evaluated at e's index with e evaluated at d's index. -/
structure Datum where
  x : P.E
  left : P.fst x = d.pt.base
  right : P.snd x = e.pt.base
  a : Rˣ
  b : Rˣ
  hor : P.h.mul n x = a • m.reflect (e.pt.eval d.y)
  vert : P.v.mul n x = b • d.pt.eval e.y

lemma datum_exists {x : P.E} (hl : P.fst x = d.pt.base) (hr : P.snd x = e.pt.base) :
    ∃ z : m.Datum d e, z.x = x := by
  refine ⟨⟨x,hl,hr,_,_, (P.ratio_smul ?_ ?_).symm, (P.ratio_smul ?_ ?_).symm⟩,rfl⟩
  all_goals simp [hl,hr,bound_base]

lemma populated : Nonempty (m.Datum d e) := by
  obtain ⟨x,h,k⟩ := m.whole d.pt.base e.pt.base
  obtain ⟨z,-⟩ := m.datum_exists d e h k
  exact ⟨z⟩

def raw : Rˣ :=
  let z := Classical.choice (m.populated d e)
  z.a / z.b

lemma by_datum (t : m.Datum d e) : m.raw d e = t.a / t.b := by
  let z := Classical.choice (m.populated d e)
  change z.a / z.b = _
  let c := P.ratio z.x t.x
  have h : c • t.x = z.x := P.ratio_smul
    (z.left.trans t.left.symm) (z.right.trans t.right.symm)
  have ha : z.a = c ^ (n : ℤ) * t.a := P.smul_injective _ (show
      z.a • m.reflect (e.pt.eval d.y) = _ by
        rw [← z.hor,← h,P.h_mul_smul,t.hor,← mul_smul])
  have hb : z.b = c ^ (n : ℤ) * t.b := P.smul_injective _ (show
      z.b • d.pt.eval e.y = _ by
        rw [← z.vert,← h,P.v_mul_smul,t.vert,← mul_smul])
  rw [ha,hb,mul_div_mul_left_eq_div]

lemma raw_eq {x : P.E} (hl : P.fst x = d.pt.base) (hr : P.snd x = e.pt.base)
    {a b : Rˣ} (ha : P.h.mul n x = a • m.reflect (e.pt.eval d.y))
    (hb : P.v.mul n x = b • d.pt.eval e.y) :
    m.raw d e = a / b :=
  m.by_datum d e ⟨x,hl,hr,a,b,ha,hb⟩

lemma raw_self : m.raw d d = 1 := by
  obtain ⟨z⟩ := m.populated d d
  rw [m.by_datum d d z,div_eq_one]
  have e := congrArg m.reflect z.vert
  have : m.reflect z.x = z.x := m.diagonal (z.left.trans z.right.symm)
  rw [reflect_vmul,this,z.hor,reflect_smul] at e
  exact P.smul_injective _ e

lemma raw_skew : m.raw d e = (m.raw e d)⁻¹ := by
  obtain ⟨z⟩ := m.populated e d
  rw [m.by_datum _ _ z,inv_div]
  apply m.raw_eq d e (x := m.reflect z.x) (by rw [fst_reflect,z.right])
     (by rw [snd_reflect,z.left])
  · rw [← reflect_vmul,z.vert,reflect_smul]
  · rw [← reflect_hmul,z.hor,reflect_smul,twice]

lemma reflect_vadd {x y} (h : P.fst x = P.fst y) :
    m.reflect (P.v.add x y) = P.h.add (m.reflect x) (m.reflect y) :=
  m.swap.app_v h

lemma raw_add_left (d' : M.Raw n) : m.raw (d+d') e = m.raw d e * m.raw d' e := by
  obtain ⟨x⟩ := m.populated d e
  obtain ⟨y⟩ := m.populated d' e
  rw [m.by_datum _ _ x,m.by_datum _ _ y,div_mul_div_comm]
  have h := x.right.trans y.right.symm
  apply m.raw_eq (d+d') e (x := P.h.add x.x y.x)
    (by rw [P.fst_h_add h,x.left,y.left]; rfl) (by rw [P.snd_h_add h,x.right])
  · rw [P.h.mul_add _ h,x.hor,y.hor,Rep.add_y,BlochPt.eval_add,
      m.reflect_vadd (by simp),P.h_add_smul _ _ (by simp)]
  · rw [P.vmul_hadd _ h,x.vert,y.vert,Rep.add_pt,BlochPt.add_eval,
      P.h_add_smul _ _ (by simp)]

lemma raw_add_right (e' : M.Raw n) : m.raw d (e+e') = m.raw d e * m.raw d e' := by
  rw [raw_skew,raw_add_left,m.raw_skew e d,m.raw_skew e' d]
  simp [mul_comm]

lemma raw_rel (y) : m.raw (rel n M.u y) d = 1 := by
  rw [← div_self' (1 : Rˣ)]
  apply m.raw_eq _ d (x := m.reflect (d.pt.eval y))
    (by simp) (by simp)
  · rw [one_smul,rel_y,BlochPt.eval_nsmul,reflect_vmul]
  · rw [← reflect_hmul, ← BlochPt.nsmul_eval,d.bound,m.reflect_u,
      rel_pt,one_smul]

def rawRight : M.Raw n →+ Additive Rˣ :=
  AddMonoidHom.mk' (fun t => .ofMul (m.raw d t)) (fun _ _ => m.raw_add_right d ..)

def evalRight : M.GroupW n →+ Additive Rˣ :=
  descend (m.rawRight d) (fun y => by
    change m.raw d _ = 1
    rw [raw_skew,raw_rel,inv_one])

lemma evalRight_emit : (m.evalRight d (emit e)).toMul = m.raw d e := by
  unfold evalRight; rw [descend_emit]; rfl

/-- The alternating pairing. -/
def pair : M.GroupW n →+ M.GroupW n →+ Additive Rˣ :=
  descend (AddMonoidHom.mk' m.evalRight (fun a b => AddMonoidHom.ext fun w => by
    obtain ⟨c,rfl⟩ := emit_onto w
    apply Additive.toMul.injective
    simp [evalRight_emit,m.raw_add_left])) (fun y => AddMonoidHom.ext fun w => by
      obtain ⟨c,rfl⟩ := emit_onto w
      apply Additive.toMul.injective
      change (m.evalRight _ _).toMul = 1
      rw [evalRight_emit,raw_rel])

lemma pair_emit : (m.pair (emit d) (emit e)).toMul = m.raw d e := by
  unfold pair; rw [descend_emit]; exact m.evalRight_emit d e

lemma pair_self (w : M.GroupW n) : m.pair w w = 0 := by
  obtain ⟨a,rfl⟩ := emit_onto w
  exact Additive.toMul.injective ((m.pair_emit ..).trans (m.raw_self _))

lemma pair_skew (w z : M.GroupW n) : m.pair w z = -m.pair z w := by
  obtain ⟨a,rfl⟩ := emit_onto w
  obtain ⟨b,rfl⟩ := emit_onto z
  exact Additive.toMul.injective (by simp only [pair_emit,toMul_neg]; exact m.raw_skew ..)

lemma pair_pow (w z : M.GroupW n) : (m.pair w z).toMul ^ n = 1 := by
  have : n • m.pair w z = 0 := by rw [← map_nsmul,killed,map_zero]
  simpa using congrArg Additive.toMul this

lemma pair_middle (x y : ntors M.J n) (t : P.E)
    (hl : P.fst t = x.val.base) (hr : P.snd t = y.val.base) :
    (m.pair (incl n M.u x) (incl n M.u y)).toMul = P.weil n t := by
  have bound (z : ntors M.J n) : n • z.val.base = 0 := by
    rw [← BlochPt.nsmul_base,ntors.smul_val,BlochPt.zero_base]
  unfold incl FrameGrid.weil
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,pair_emit]
  apply m.raw_eq _ _ hl hr
  · rw [cell_y,BlochPt.eval_zero,reflect_vzero,cell_pt,← hr]
    exact (P.ratio_smul (by simp [hl,bound]) (by simp)).symm
  · rw [cell_y,BlochPt.eval_zero,cell_pt,← hl]
    exact (P.ratio_smul (by simp) (by simp [hr,bound])).symm

lemma pair_tail {x : ntors M.J n} {t} (hx : x.val = M.tor t) :
    m.pair (incl n M.u x) (emit d) = dot t d.y := by
  apply Additive.toMul.injective
  rw [incl,AddMonoidHom.comp_apply,pair_emit,← inv_inv (dot t d.y).toMul,← one_div]
  apply m.raw_eq (cell n M.u x) d (x := P.h.zero d.pt.base)
    (by rw [cell_pt,hx,P.fst_h_zero]; rfl) (by simp)
  · simp
  · rw [cell_pt,hx,P.vmul_hzero]
    simp only [tor,BlochPt.torus_eval,natCast_zsmul,bound_base,point,dot_apply,inv_smul_smul]

end Mirror
end FrameGrid.Seat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
