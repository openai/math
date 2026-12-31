module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.TestCap
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.WarpCap
public import OAI.NumberTheory.Langlands.BlochKato.TP.RCEnd

/-!
# Kummer test actions on towers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R]
  {p : ℕ} [Fact p.Prime] {W : Warp R (Paint K)}


open scoped LiftChain

def TestAct.assemble {A : Type} [Semiring A] (S : LiftChain R)
    (u : ∀ m, A →ₙ+* (S.X m ⟶d S.X m))
    (h : ∀ {m k} (i : m ≤ k) r x, (S.down i).f ((u k r).f x) = (u m r).f ((S.down i).f x)) :
    A →ₙ+* (S ⟶l S) where
  toFun r := ⟨fun m => u m r, fun i => h i r⟩
  map_zero' := S.hom_ext fun m => map_zero (u m)
  map_add' _ _ := S.hom_ext fun m => map_add (u m) _ _
  map_mul' _ _ := S.hom_ext fun m => map_mul (u m) _ _

namespace TestAct

variable {V : Venue p W} {b : ℝ} {I J : Gap p} {i : ℤ}
  (D : TestAct V b I J i)
  {S S' : List (ℝ →+o Paint K)} {s s' : Set (Paint K)} {d d' : Paint K}

def warpSlot (h : ∀ n, V.Over n s d) : D.A →ₙ+* (W.slot s d ⟶l W.slot s d) :=
  assemble _ (fun n => D.act (h n)) (fun j => D.down _ _ j)

theorem warpSlot_f (h : ∀ n, V.Over n s d) (a n) :
    (D.warpSlot h a).f n = D.act (h n) a := rfl

theorem warpSlot_to (src : ∀ n, V.Over n s d) (tgt : ∀ n, V.Over n s' d')
    (le : d ≤ d') (j : ∀ n, (W.F n).To s d s' d') (a) :
    (W.to j).comp (D.warpSlot src a) = (D.warpSlot tgt a).comp (W.to j) := by
  ext n x
  exact D.natural (src n) (tgt n) le (j n) a x

def warpCap (h : ∀ n, V.OverCap n S s d) : D.A →ₙ+* (W.cap S s d ⟶l W.cap S s d) :=
  assemble _ (fun n => D.capAct (h n)) (fun j =>
    D.cap_down _ _ j _ (fun _ _ _ => rfl))

theorem warpCap_f (h : ∀ n, V.OverCap n S s d) (a n) :
    (D.warpCap h a).f n = D.capAct (h n) a := rfl

theorem warpCap_to (src : ∀ n, V.OverCap n S s d) (tgt : ∀ n, V.OverCap n S' s' d')
    (j : ∀ n, (W.F n).CapTo S s d S' s' d') (a) :
    (W.capMap j).comp (D.warpCap src a) = (D.warpCap tgt a).comp (W.capMap j) := by
  ext n x : 3
  exact D.cap_natural (src n) (tgt n) (j n) a x

end TestAct

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
