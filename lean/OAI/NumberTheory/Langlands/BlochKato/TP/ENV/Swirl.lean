module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Motion
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat.LitPair

/-!
# Light equivariance of authentic movements

At any price on the edge, inflate up to a hop to see light equivariance,
then descend it by injectivity in decoded coordinates. It extends to
extra cuts and either timer by lifting light pairs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


namespace ENV

open Studio Local Fabric DC
open scoped LiftChain

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {S : Shader p I} {T : Staff X I} {O : Coat S T}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {D : Finset (Place ℚ)}
  {g : Gleam p X (tack K)}
  {x y : ℕ} {E : Seam K}
  {ax cx ay cy l h b : ℝ}
  {m n : ℕ} {r d : Paint K}

local notation "sp" m:max => Fabric.powSpokes (Warp.F X m) I
local notation "Y" => Staff.patch T y ay cy
local notation "Z" => Staff.patch T x ax cx
local notation "C" => ({seam x y E} : Set (Paint K))
local notation "Price'" => Coat.Price O D x y E ax cx ay cy l h b
local notation "move'" m:max r:max => Fabric.Op (Warp.F Y m) (Warp.F Z m) C r

local notation "E₀" => tariff K D (Coat.c O) x b
local notation "dx" => Coat.due O x ax cx m
local notation "dy" => Coat.due O y ay cy m
local notation "tx" => timer p (tack K x)
local notation "ty" => timer p (tack K y)

/-- Increase a target length at the endpoints to accommodate also a second fee. -/
theorem Oars.enlarge {s d'} (a : Oars x y r) (a' : Oars x y s) (i : d + r ≤ d') :
    ∃ w, Oars x y w ∧ 0 ≤ w ∧ d + s ≤ d' + w := by
  obtain ⟨u,v,hu,hv,k⟩ := (a'.sub a).bound
  refine ⟨_,.add .left .right,add_nonneg (map_nonneg _ hu) (map_nonneg _ hv),?_⟩
  calc
    _ = d+r+(s-r) := by abel
    _ ≤ _ := add_le_add i k

namespace Mesa

variable (k : Mesa S ρ D g O.c) (c : O.Cushioned ρ g)
include k c
open Coat

variable {f : ((T.patch y ay cy).F m).Op ((T.patch x ax cx).F m) {seam x y E} r}
    {d' : Paint K}

local notation "gx" => Fabric.capGuard_one (Warp.F X m) tx C
local notation "Pair" => LitPair O g
local notation "tn" => timer p (tack K n)

section
-- single edge
private theorem swirl (e : Price' r) (a : O.Authentic ρ f)
    (i : d + r ≤ d') (l : d + E₀ ≤ d')
    (pin : n = x ∨ n = y) (q : (X.F m).CapGuard tn [tx] C)
    {qy u z z'} (p : Pair y ay cy m qy q u d z z') :
    Pair x ax cx m gx q u d' ((f.capMap [tx] i).f z) ((f.capMap [tx] i).f z') := by
  obtain ⟨H,w⟩ := k.hop e l
  unfold LitPair at *
  change O.cab x ax cx m C d' _ = across _ (O.cab x ax cx m C d' _)
  rw [k.read c e a i w qy, k.read c e a i w qy,p]
  funext j
  rw [across_apply]
  refine matVec_congr ((g.lit m n).capAct (q.capSeen d) u) _ ?_ (fun _ => rfl) j
  intro s t
  rcases pin with h | h <;> subst n
  · exact w.comm_left s t m u
  · exact w.comm_right (k.tune e).toPairGood s t m u

private theorem whirl (e : Price' r) (a : O.Authentic ρ f)
    (i : d + r ≤ d')
    (pin : n = x ∨ n = y) (q : (X.F m).CapGuard tn [tx] C)
    {qy u z z'} (p : Pair y ay cy m qy q u d z z') :
    Pair x ax cx m gx q u d' ((f.capMap [tx] i).f z) ((f.capMap [tx] i).f z') := by
  obtain ⟨w,o,nn,l⟩ := e.oars.enlarge (s := E₀) .tariff i
  apply LitPair.reflect_up (le_add_of_nonneg_right nn) (((k.couple e m).infl o nn).inj_add _)
  rw [Op.capMap_post,Op.capMap_post]
  exact k.swirl c e a _ l pin q p
end

theorem commute (e : Price' r) (a : O.Authentic ρ f) (i : d + r ≤ d')
    {L} (j : C ⊆ L) {J} (jj : J = [tx] ∨ J = [ty])
    (qx : (X.F m).CapGuard tx J L)
    (qy : (X.F m).CapGuard ty J L)
    (pin : n = x ∨ n = y) (q : (X.F m).CapGuard tn J L)
    {u z z'} (h : Pair y ay cy m qy q u d z z') :
    Pair x ax cx m qx q u d' (((f.cut j).capMap J i).f z) (((f.cut j).capMap J i).f z') := by
  have sc := k.couple e m
  have x' := k.couple_patch c e x ax cx m
  have y' := k.couple_patch c e y ay cy m
  have yy : ((Y).F m).CapGuard ty J L := by
    rcases jj with rfl | rfl
    · exact (y'.xy.restrict (Fabric.covers_subset _ j)).guard
    · exact Fabric.capGuard_one _ _ _
  obtain ⟨v,w,rfl,rfl,h'⟩ :=
    h.pull (qx := sc.xy.guard) (q := sc.guard pin) (y'.depth j jj d) (sc.depth j jj d)
      ((c.ok y ay cy).good m) (y'.depth_surj j jj d) y'.xy.guard yy
  rw [Op.cut, f.capMap_restrict _ _ (x'.depth j jj d'), f.capMap_restrict _ _ (x'.depth j jj d')]
  exact (k.whirl c e a i pin _ h').lift _ (sc.depth j jj d')

end Mesa
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
