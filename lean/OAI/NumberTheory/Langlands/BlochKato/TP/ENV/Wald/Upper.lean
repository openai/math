module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.River
public import OAI.NumberTheory.Langlands.BlochKato.TP.Illustrated
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools.Mark
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Kit.Wing.WingInk
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cowl
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tech
public import OAI.NumberTheory.Langlands.BlochKato.TP.HopAPI

/-!
# Upper wing interface

Full-vector vertex inputs of scalar cycles to Laurent kit sections. An
edge discrepancy solving the decoded wing-difference equation with nominal
right component gives a Laurent lift identity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald


open Studio Local BKF CMP
open Shader
open scoped DC

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {S : Spools R (Paint K)} {B : Album S.nominal}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {k : Kit p I}
  {T : Staff (S.warp p) I}

variable (S k) in
/-- Cap columns at a vertex (all coordinates of the extension). -/
abbrev sky (x : ℕ) (m : ℕ) :=
  k.Wide → (((S.warp p).F m).cap [timer p (tack K x)] ∅ 0).cycles 0

variable (B k) in
/-- Upper component: the remaining component of the lift, on inputs
of interest, has nominal right coordinates. -/
structure Upper where
  upper (x : ℕ) (r : ℝ) (m : ℕ) :
    sky S k x m →ₗ[R] (B.curve (digits p m I) (Fan.vertex x).test).L (rat p).toPlace

/-- Decoded equation for a wing discrepancy (u,v restricted full lifts).
M is the wing hop matrix. -/
def Difference (O : Coat (ofKit k) T) (W : k.Wing)
    (g : Gleam p (S.warp p) (tack K)) (x y E) (r a c) (f : Holes) (nn : 0 ≤ -drip K x f)
    (M : Matrix k.Wide k.Wide
      (LiftChain.Hom ((g.venue x y E).towerCap 0) ((g.venue x y E).towerCap (-drip K x f))))
    (m)
    (u v : k.Wide → (g.venue x y E).cap m 0)
    (z : (feeder T x {seam x y E} a c f (tuner p) m).cycles 0) :=
  let V := g.venue x y E
  DC.matVec (M.map (·.f m)) v -
      across (V.up m nn) (glide (V.capL m 0) ((ofKit W.over).rise r r a c) u) =
    Sum.elim (O.cab x a c m {seam x y E} (-drip K x f) z.val) 0

/-- Laws on upper components; including an exact edge equation with
flash at the right end nominal input. No extra limits or inversions. -/
structure WingFin (O : Coat (ofKit k) T) (W : k.Wing)
    (g : Gleam p (S.warp p) (tack K))
    (ρ : AbsGal ℚ →* Matrix I I ℤ_[p])
    (H : River p B T) (U : Upper B k) : Prop where
  down (x r) {m n} (i : m ≤ n) (u : sky S k x n) :
    U.upper x r m (fun j => ((((S.warp p).cap _ _ _).down i).cycles 0) (u j)) =
      (B.map (digits.down p I i) (Fan.vertex x).test).loc (rat p).toPlace (U.upper x r n u)
  edge (X : Fan) {x y E}
      (root : X.root = x) (leaves : X.leaves = {y})
      (he : turn ((X.win y).run K) = E)
      (qx : X.test ≤ (Fan.vertex x).test) (qy : X.test ≤ (Fan.vertex y).test) (ne : x ≠ y)
      {l h b} (sash : E.Sash l h b) (pos : 0 < b)
      {r s a c} (step : (ofKit W.over).Step r r a c)
      (f : Holes) (nn : 0 ≤ -drip K x f)
      {M} (hop : (ofKit W.over).Hop (g.venue x y E) a c s s
        (d := 0) (d' := -drip K x f) M)
      (m : ℕ)
      (rx : ((S.warp p).F m).CapTo [timer p (tack K x)] ∅ 0 [timer p (tack K x)] {seam x y E} 0)
      (ry : ((S.warp p).F m).CapTo [timer p (tack K y)] ∅ 0 [timer p (tack K x)] {seam x y E} 0)
      (u : sky S k x m) (v : sky S k y m)
      (z : (feeder T x {seam x y E} a c f (tuner p) m).cycles 0)
      (eq : Difference O W g x y E r a c f nn M m
        (fun i => rx.map.f (u i).val) (fun i => ry.map.f (v i).val) z)
      (t : S.nominal.val (digits p m k.Pos))
      (nom : ∀ i, (v (.inr i)).val =
        (((S.warp p).F m).slotCap _ ∅ 0).f (S.mark p k.Pos m i ∅ t).val) :
    H.ins X x {seam x y E} a c f (rat p).toPlace (tuner p) m z =
      (B.switch ((W.ink ρ).a m) qy).loc (rat p).toPlace (U.upper y s m v) -
        (B.plain _ qx).loc (rat p).toPlace (U.upper x r m u) +
        B.flash ((W.ink ρ).a m) (rat p).toPlace ((W.ink ρ).l m) X.test x y t

end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald
