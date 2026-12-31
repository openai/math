module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.TierAPI
public import OAI.NumberTheory.Langlands.IndepPair.PairSlice

/-!
# Additive tensor projection

`Additive`: projection onto a subsystem commutes with tensor of bounded scores.
`Laminates`: interval version uses *any* windows with endpoints in the base.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open scoped Ac

variable {W : Ac.{0}} [Tensor W] {B H : WireSys W}

def Additive [B.Complete] [B.Independent] [H.Complete] [H.Independent] (i : B.Emb H) : Prop :=
  ∀ ⦃X Y : W⦄ ⦃F : Score (H.pred X)⦄ ⦃G : Score (H.pred Y)⦄,
    F.Bounded → G.Bounded →
    proj i ((H.pair X Y).tensor F G) = (B.pair X Y).tensor (proj i F) (proj i G)

/-- Window in base and its image window upstairs. -/
structure Pane (i : B.Emb H) (X : W) where
  a : B.pred X
  b : B.pred X
  lo : H.pred X
  hi : H.pred X
  base : a ≤ b
  whole : lo ≤ hi
  mapLo : i a = lo
  mapHi : i b = hi

namespace Pane

variable {i : B.Emb H} {X Y : W} (p : Pane i X)

def hom : RankHom (RankIcc p.base) (RankIcc p.whole) where
  toFun x := ⟨i x.val, p.mapLo ▸ i.app_le_app.mpr x.lower, p.mapHi ▸ i.app_le_app.mpr x.upper⟩
  map_sup' x y := RankIcc.ext (i.app_sup _ _)
  map_inf' x y := RankIcc.ext (i.app_inf _ _)
  map_bot' := RankIcc.ext p.mapLo
  map_top' := RankIcc.ext p.mapHi
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := by
    change rk (i x.val) - rk p.lo = 1 * (rk x.val - rk p.a)
    rw [← p.mapLo, i.rk_app, i.rk_app, one_mul]

def project [B.Complete] [H.Complete] (F : Score (RankIcc p.whole)) :
    Score (RankIcc p.base) :=
  bearing p.hom F

def cell [B.Independent] [H.Independent] (q : Pane i Y) : Pane i (X ⊗ₒ Y) where
  a := (B.pair X Y).rect p.a q.b ⊔ (B.pair X Y).rect p.b q.a
  b := (B.pair X Y).rect p.b q.b
  lo := (H.pair X Y).rect p.lo q.hi ⊔ (H.pair X Y).rect p.hi q.lo
  hi := (H.pair X Y).rect p.hi q.hi
  base := (B.pair X Y).cell_le p.base q.base
  whole := (H.pair X Y).cell_le p.whole q.whole
  mapLo := by simp [p.mapLo, q.mapHi, p.mapHi, q.mapLo]
  mapHi := by simp [p.mapHi, q.mapHi]

end Pane

def Laminates [B.Complete] [B.Independent] [H.Complete] [H.Independent] (i : B.Emb H) : Prop :=
  ∀ ⦃X Y : W⦄ (p : Pane i X) (q : Pane i Y)
    ⦃F : Score (RankIcc p.whole)⦄ ⦃G : Score (RankIcc q.whole)⦄,
    F.Bounded → G.Bounded →
    (p.cell q).project (((H.pair X Y).slice p.whole q.whole).tensor F G) =
      ((B.pair X Y).slice p.base q.base).tensor (p.project F) (q.project G)

end OAI.ArithmeticGeometry.Langlands.Viaduct
