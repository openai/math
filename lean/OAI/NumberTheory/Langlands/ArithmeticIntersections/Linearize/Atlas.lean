module

public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
public import OAI.NumberTheory.Langlands.RawPP.PPOps
public import OAI.NumberTheory.Langlands.LMS.LampOps
import OAI.NumberTheory.Langlands.PP.Prod
import OAI.NumberTheory.Langlands.RankHomLimit

/-!
# The lamp embedding on predicates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

variable {C : Ac} [Tensor C] [Rows C]

/-- Representation of generic lamps as predicates in a wire system. -/
structure Atlas (G : LMS C) [∀ A, LampOK (G A)] (W : WireSys C) where
  cut {A} : Lamp (G A) → W.pred A.obj
  rk_cut {A} (a : Lamp (G A)) : rk (cut a) = A.dim * rk a
  cut_top (A) : cut (⊤ : Lamp (G A)) = ⊤
  cut_bot (A) : cut (⊥ : Lamp (G A)) = ⊥
  cut_sup {A} (a b : Lamp (G A)) : cut (a ⊔ b) = cut a ⊔ cut b
  cut_inf {A} (a b : Lamp (G A)) : cut (a ⊓ b) = cut a ⊓ cut b
  cut_act {A B} (e : Row.Iso A B) (a) :
    cut (G.lampAct e a) = W.map e.hom (cut a)
  cut_sum {A B} (h : Row.Same A B) (a b) :
    cut (G.lampSum h a b) = W.prod (cut a) (cut b)
  cut_cyl {A} (B : Row C) (a : Lamp (G A)) :
    cut (G.lampCyl B a) = W.ten.cyl B.obj (cut a)

namespace Atlas

variable {G : LMS C} [∀ A, LampOK (G A)] {W : WireSys C} (T : Atlas G W) {A B : Row C}

def hom (A : Row C) : RankHom (Lamp (G A)) (W.pred A.obj) where
  toFun := T.cut
  map_sup' := T.cut_sup
  map_inf' := T.cut_inf
  map_top' := T.cut_top _
  map_bot' := T.cut_bot _
  scale := A.dim
  scale_nonneg := A.dim_pos.le
  rk_apply' := T.rk_cut

@[simp] theorem hom_apply (a : Lamp (G A)) : T.hom A a = T.cut a := rfl
@[simp] theorem hom_scale (A : Row C) : (T.hom A).scale = A.dim := rfl

include T in
theorem mass (A : Row C) : W.mass A.obj = A.dim := by
  have h := T.rk_cut (⊤ : Lamp (G A))
  rwa [T.cut_top, G.rk_lamp_top, mul_one] at h

theorem dist_cut (a b : Lamp (G A)) :
    dist (T.cut a) (T.cut b) = A.dim * rdist a b := by
  rw [dist_eq_rdist]
  exact (T.hom A).rdist_apply ..

theorem cut_lcyl (A : Row C) (b : Lamp (G B)) :
    T.cut (G.lampLCyl A b) = W.ten.lcyl A.obj (T.cut b) := by
  have e : G.lampLCyl A b = G.lampAct (.mulComm B A) (G.lampCyl A b) :=
    Lamp.ext (G.act_mulComm b.val (0 : G A)).symm
  rw [e, T.cut_act, T.cut_cyl]
  rfl

theorem cut_rect (a : Lamp (G A)) (b : Lamp (G B)) :
    T.cut (G.lampCyl B a ⊓ G.lampLCyl A b) = W.ten.rect (T.cut a) (T.cut b) := by
  rw [T.cut_inf, T.cut_cyl, T.cut_lcyl]
  rfl

def push {V : WireSys C} (e : W.Emb V) : Atlas G V where
  cut a := e (T.cut a)
  rk_cut a := by rw [e.rk_app, T.rk_cut]
  cut_top A := by rw [T.cut_top, e.app_top]
  cut_bot A := by rw [T.cut_bot, e.app_bot]
  cut_sup a b := by rw [T.cut_sup, e.app_sup]
  cut_inf a b := by rw [T.cut_inf, e.app_inf]
  cut_act f a := by rw [T.cut_act, e.app_map]
  cut_sum h a b := by
    rw [T.cut_sum, PP.prod_eq_sup, PP.prod_eq_sup, e.app_sup, e.app_map, e.app_map]
  cut_cyl B a := by rw [T.cut_cyl, e.app_cyl]

@[simp] theorem push_cut {V : WireSys C} (e : W.Emb V) (a : Lamp (G A)) :
    (T.push e).cut a = e (T.cut a) := rfl

/-- Also identifies all predicates. -/
def Onto : Prop := ∀ A, Function.Surjective (T.cut (A := A))

namespace Onto

variable {T} (h : T.Onto)

/-- Lamp decoding. -/
def read (A : Row C) : W.pred A.obj ≃o Lamp (G A) :=
  OrderIso.symm {
    toEquiv := Equiv.ofBijective T.cut ⟨(T.hom A).injective A.dim_pos, h A⟩
    map_rel_iff' := (T.hom A).le_iff_le A.dim_pos _ _ }

@[simp] theorem symm_read (a : Lamp (G A)) : (h.read A).symm a = T.cut a := rfl
@[simp] theorem read_cut (a : Lamp (G A)) : h.read A (T.cut a) = a :=
  (h.read A).apply_symm_apply a
@[simp] theorem cut_read (A : Row C) (p : W.pred A.obj) : T.cut (h.read A p) = p :=
  (h.read A).symm_apply_apply p

def readHom (A : Row C) : RankHom (W.pred A.obj) (Lamp (G A)) where
  toFun := h.read A
  map_sup' := map_sup _
  map_inf' := map_inf _
  map_top' := map_top _
  map_bot' := map_bot _
  scale := A.dim⁻¹
  scale_nonneg := inv_nonneg.mpr A.dim_pos.le
  rk_apply' p := by
    have k := T.rk_cut (h.read A p)
    rw [cut_read] at k
    rw [k, inv_mul_cancel_left₀ A.dim_ne_zero]

theorem continuous_read (A : Row C) :
    letI := Ranked.metricSpace (Lamp (G A))
    Continuous (h.read A) := by
  let := Ranked.metricSpace (Lamp (G A))
  exact (h.readHom A).continuous

open scoped RankMetric in
include h in
theorem complete (A : Row C) : CompleteSpace (W.pred A.obj) := by
  let := Ranked.metricSpace (Lamp (G A))
  let e : W.pred A.obj ≃ᵤ Lamp (G A) :=
    { toEquiv := (h.read A).toEquiv
      uniformContinuous_toFun := (h.readHom A).lipschitz.uniformContinuous
      uniformContinuous_invFun := (T.hom A).lipschitz.uniformContinuous }
  exact e.completeSpace_iff.mpr inferInstance

end Onto

theorem continuous_cut (A : Row C) :
    letI := Ranked.metricSpace (Lamp (G A))
    Continuous (T.cut (A := A)) := by
  let := Ranked.metricSpace (Lamp (G A))
  exact (T.hom A).continuous

end Atlas
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize
