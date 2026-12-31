module

public import OAI.NumberTheory.Langlands.Cloud.Emb.EmbExtension
public import OAI.NumberTheory.Langlands.Wires.RunPort

/-!
# Descent of embeddings and specializations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline

open Filter
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K]

section
variable {S T U : WireSys K} (e : T.Emb U) (l : ∀ {X}, S.pred X → T.pred X)

def reachEmb (f : S.Emb U) (h : ∀ {X} (p : S.pred X), e (l p) = f p) :
    S.Emb T where
  app := l
  app_top {X} := by apply e.injective; simp [h]
  app_bot {X} := by apply e.injective; simp [h]
  app_sup p q := by apply e.injective; simp [h]
  app_inf p q := by apply e.injective; simp [h]
  app_map f p := by apply e.injective; simp [h]
  app_pre f q := by apply e.injective; simp [h]
  app_cyl Y X p := by apply e.injective; simp [h]
  rk_app p := (e.rk_app (l p)).symm.trans (by rw [h, f.rk_app])

def reachSpec (f : S.Spec U) (h : ∀ {X} (p : S.pred X), e (l p) = f.sp p) :
    S.Spec T where
  sp := l
  sp_top {X} := by apply e.injective; simp [h]
  sp_bot {X} := by apply e.injective; simp [h]
  inc k _ _ hl := e.app_le_app.mp (by rw [e.app_map, h, h]; exact f.inc k hl)
  sp_cyl Y X p := by apply e.injective; simp [h]
  rk_sp p := (e.rk_app (l p)).symm.trans (by rw [h, f.rk_sp])

end

variable [Wires.ExtensionKit.{0,0}] {A B : Cloud}
  (F : TFun K A.N) (e : A.Emb B) {d : ℝ}

/-- An embedding of cloud windows into any porthole with the right cylinder law. -/
def view (hd : 0 < d)
    (q : Porthole ((F.seq e.F).toAF.seq (B.W.eval d))) (weight : q.W = d)
    (cyl : ∀ {X} (Y : K) (p : Sb (B.W.eval d (e.F (F X)))),
      q.cyl Y p =
        ((B.W.eval d).map ((F.seq e.F).mul X Y).hom).push
          (B.R.cyl (e.F (F Y)) p)) :
    ((A.R.port hd).pull F).Emb q where
  app p := e.sub p
  app_top := e.sub_top d _
  app_bot := e.sub_bot d _
  app_sup p r := e.sub_sup p r
  app_inf p r := e.sub_inf p r
  app_map f p := (e.sub_push ((A.W.eval d).map (F.map f)) p).trans (by rw [e.arr_eval]; rfl)
  app_pre f r := (e.sub_pull ((A.W.eval d).map (F.map f)) r).trans (by rw [e.arr_eval]; rfl)
  app_cyl Y X p := by
    change e.sub (((A.W.eval d).map (F.mul X Y).hom).push (A.R.cyl (F Y) p)) =
      q.cyl Y (e.sub p)
    rw [cyl, e.sub_push, e.arr_eval, e.sub_cyl, ← Mor.seq_push, ← AF.map_seq]
    rfl
  rk_app p := by
    change (len B.C).sb (e.sub p) / q.W = (len A.C).sb p / d
    rw [e.sb_sub, weight]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline
