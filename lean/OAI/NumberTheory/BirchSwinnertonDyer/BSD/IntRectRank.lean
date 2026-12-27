module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Rank.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Presentation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.EvalRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Rep.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Pointwise

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Rank on integral and rational scalar rings
-/

namespace BSD.P2.Realization

open P3.Vol Log Box

variable (R : Realization)

abbrev rankA : Rank R.A := R.W.logRankA R.W_dim
abbrev rankΛ : Rank R.Λ := R.W.logRank R.W_dim

/-- Lattice evaluation. -/
abbrev evalLat : Raw R.A ⥤ Lat R.sat := Lat.evalRaw R.W.actA

variable {m n : Type} [Fintype m] [Fintype n]

lemma rankA_scalar (a : R.A) : R.rankA.scalar a = (R.W.actA a).coeHom.rank :=
  R.W.logRankA_scalar R.W_dim a

lemma rankΛ_scalar (a : R.Λ) : R.rankΛ.scalar a = (R.W.act a).coeHom.rank :=
  R.W.logRank_scalar R.W_dim a

lemma rankA_mat (f : Matrix m n R.A) :
    R.rankA.mat f = (Lat.matrixPi (f.map R.W.actA)).rank :=
  Lat.rankOf_mat ..

lemma rankΛ_mat (f : Matrix m n R.Λ) :
    R.rankΛ.mat f = (Lat.matrixPi (f.map R.W.act)).rank :=
  Lat.rankOf_mat ..

lemma rankΛ_toΛ (f : Matrix m n R.A) :
    R.rankΛ.mat (f.map R.W.toΛ) = R.rankA.mat f :=
  R.W.logRank_toΛ R.W_dim _

lemma rankA_raw {X Y : Raw R.A} (f : X ⟶ Y) :
    R.rankA.raw f = (R.evalLat.map f).rank :=
  Lat.rankOf_matrix ..

lemma rankΛ_raw {X Y : Raw R.Λ} (f : X ⟶ Y) :
    R.rankΛ.raw f = ((Lat.evalRaw R.W.act).map f).rank :=
  Lat.rankOf_matrix ..

lemma rankA_proj (X : Raw R.A) :
    R.rankA.mat X.proj = (R.evalLat.obj X).dim :=
  Lat.rankOf_proj ..

lemma rankΛ_proj (X : Raw R.Λ) :
    R.rankΛ.mat X.proj = ((Lat.evalRaw R.W.act).obj X).dim :=
  Lat.rankOf_proj ..

variable {D E : R.Rect}

lemma rankA_read (f : R.rectW.obj D ⟶ R.rectW.obj E) :
    R.rankA.raw f = (R.rep.native.read f).rank :=
  (R.rankA_raw f).trans (Lat.rank_rawFrame _ (R.rep.native.frame D)
    (R.rep.native.frame E) f).symm

lemma rankA_rectW (D : R.Rect) :
    R.rankA.mat (R.rectW.obj D).proj = D.volume := by
  change R.rankA.raw (𝟙 (R.rectW.obj D)) = _
  rw [R.rankA_read, Rep.Action.read_id, Lat.rank_id]
  exact (R.V_dim D).trans (R.vol_volume D)

lemma rankA_eval {u : Route ℝ Pole} (h : u.Valid D E) :
    R.rankA.raw (h.eval R.rectW) = (h.eval R.VDiagram).rank := by
  rw [R.rankA_read, Rep.Action.read_eval]

lemma rankA_inc (h : D ≤ E) :
    R.rankA.raw (inc R.rectW h) = D.volume := by
  rw [R.rankA_read, Rep.Action.read_inc, ← Category.id_comp (inc _ h),
    Lat.rank_post_retract _ _ _ (inc_back ..), Lat.rank_id]
  exact (R.V_dim D).trans (R.vol_volume D)

end BSD.P2.Realization

namespace BSD.P3.Vol.Lat

open Log

variable {P : Probe} [P.Saturated] (W : Lat P)

instance : W.plot.HasPoints where
  point a := W.plot_tame_const 0 a

instance : W.plotA.HasPoints where
  point a := W.plotA_tame_const 0 a

end BSD.P3.Vol.Lat

end OAI.NumberTheory.BirchSwinnertonDyer
