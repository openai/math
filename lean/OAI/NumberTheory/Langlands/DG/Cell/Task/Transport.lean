module

public import OAI.NumberTheory.Langlands.DG.Cell.Affine
public import OAI.NumberTheory.Langlands.DG.Cell.Saddle

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


variable {C : DGCat} {D : DGCat} {x : K.Obj → C.Obj} {w z : K.Obj → D.Obj}

/-- Lifting a transformation between two ends depending (affinely)
on an unknown diagram. -/
structure Task (x : K.Obj → C.Obj) (w z : K.Obj → D.Obj) where
  src : Side x w
  tgt : Side x z
  vert (i) : D.Z (w i) (z i)
  test (i j) : Chain (C.hom (x i) (x j)) (D.hom (w i) (z j))
  formula (i j u) :
    test i j u = D.comp (tgt.slope i j u) (vert i).1 - D.comp (vert j).1 (src.slope i j u)

namespace Task

variable (T : Task x w z) {p : K.Co C x x} {q : K.Co D w z}

def err (p : K.Co C x x) (q : K.Co D w z) : K.Co D w z :=
  twist (T.src.app p) (T.tgt.app p) 0 q

structure Initial (p : K.Co C x x) (q : K.Co D w z) : Prop where
  deg : Deg 1 p
  reduced : Reduced p
  deg₂ : Deg 0 q
  pt (i) : val q (K.point i) = (T.vert i).1

variable {T}

theorem Initial.err_deg (h : T.Initial p q) : Deg 1 (T.err p q) :=
  deg_twist (T.src.deg h.deg) (T.tgt.deg h.deg) h.deg₂

theorem Initial.err_red (h : T.Initial p q) : Reduced (T.err p q) := by
  intro i
  rw [err,twist_point (T.src.red h.reduced) (T.tgt.red h.reduced) h.deg₂,h.pt]
  exact (T.vert i).2.2


theorem Initial.low {S : Zone K} {t i j} {a : K.edge i j}
    (h : T.Initial p q) (H : Ready S t a)
    {u : C.hom (x i) (x j)} {b : K.Co D w w} {c : K.Co D z z} {n}
    (db : Deg n b) (nb : Null S b) (nc : Null S c)
    (eb : val b a = T.src.slope i j u) (ec : val c a = T.tgt.slope i j u) :
    val (conv c q - conv q b) a = T.test i j u := by
  rw [map_sub,LinearMap.sub_apply,H.left h.deg₂ nc,H.right _ db nb,
    zero_mul,sign_zero,one_smul,eb,ec,h.pt,h.pt,T.formula]

theorem Initial.obstruction {t i j} {a : K.edge i j} (h : T.Initial p q)
    (H : Ready (both (curve p) (T.err p q)) t a) :
    Obstruction (T.test i j) (1+t) (val (curve p) a) (val (T.err p q) a) := by
  refine ⟨?_, h.err_deg.val H.deg, H.curve_cycle h.deg h.reduced (both₁ ..), ?_⟩
  · rw [← add_assoc]
    exact (deg_curve h.deg).val H.deg
  · rw [← H.twisted (T.src.deg h.deg) (T.src.red h.reduced) (T.tgt.red h.reduced)
          h.err_deg (both₂ _ _)]
    rw [err,square h.deg₂ (T.tgt.deg h.deg)]
    refine h.low H (deg_curve (T.src.deg h.deg)) ?_ ?_ (T.src.cv ..) (T.tgt.cv ..)
    · intro _ _ _ ha
      rw [T.src.cv,both₁ _ _ ha,map_zero]
    · intro _ _ _ ha
      rw [T.tgt.cv,both₁ _ _ ha,map_zero]


theorem Initial.variation (h : T.Initial p q) {u v} (du : Deg 1 u) (dv : Deg 0 v)
    {S : Zone K} (nu : Null S u) (nv : Null S v)
    {t i j} {a : K.edge i j} (H : Ready S t a) :
    val (T.err p q) a - val (T.err (p-u) (q-v)) a =
      T.test i j (val u a) + (D.hom _ _).d (val v a) := by
  have d := h.deg.sub du
  have r : Reduced (p-u) := fun _ => by
    rw [map_sub,LinearMap.sub_apply,h.reduced _,H.reduced nu _,sub_zero]
  rw [err,err,← LinearMap.sub_apply,← map_sub,twist_variation,map_add,LinearMap.add_apply,
      H.twisted (T.src.deg d) (T.src.red r) (T.tgt.red r) dv nv]
  congr 1
  refine h.low H ((T.src.deg h.deg).sub (T.src.deg d)) ?_ ?_ (T.src.sub ..) (T.tgt.sub ..)
  · intro _ _ _ ha
    rw [T.src.sub,nu ha,map_zero]
  · intro _ _ _ ha
    rw [T.tgt.sub,nu ha,map_zero]

end Task

end Cell
end OAI.NumberTheory.Langlands.DG
