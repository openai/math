module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Mesa
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat.Authentic
import OAI.NumberTheory.Langlands.BlochKato.TP.Test
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat.Cushioned.HullForge
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Attest

/-!
# Existence of movement operators

We forge at tariff tolerance, matching the single tinted meter value.
All larger or discounted prices follow by grants; all ordinary tintings
then compare by authenticity. The same pull test identifies the cap map
for any available hop.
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

namespace Mesa

variable (k : Mesa S ρ D g O.c) (c : O.Cushioned ρ g)
include k c
open Coat

private theorem arrive (e : Price' E₀) :
    ∃ f : move' m E₀, O.Authentic ρ f := by
  obtain ⟨t,ht,V,v⟩ := k.meter m e.ne e.sash e.pos
  have a := k.couple e m
  have a' := k.couple_patch c e x ax cx m
  let p₀ := tx t
  let u := p₀ + dx + dy
  have cost : E₀ + dx ≤ E₀ + u := by
    apply add_le_add le_rfl
    exact (le_add_of_nonneg_left (map_nonneg tx ht)).trans
      (le_add_of_nonneg_right (O.due_nonneg k.pos.le ..))
  have extra : dy + (E₀ + p₀) ≤ E₀ + u := by
    unfold u
    rw [add_comm dy,← add_assoc E₀ (p₀ + dx)]
    exact add_le_add (add_le_add le_rfl
      (le_add_of_nonneg_right (O.due_nonneg k.pos.le ..))) le_rfl
  have near {F : Fabric R (Paint K)} (q : F.Couple p x y C) :
      F.NearPin tx C (E₀ + u - E₀) := by
    rw [add_sub_cancel_left]
    exact ((q.nearX ht).add (q.nearX (O.cost_nonneg k.pos.le ..))).add
      (q.nearY (O.cost_nonneg k.pos.le ..))

  suffices ∃ f : move' m E₀,
      ((O.peekAt x ax cx m C).comp f).Matches (bib V O ay cy) from
    this.imp fun _ i => Authentic.of_one k.orchestra e v i
  apply c.forge k.counter (a.silent.radReg p x) (a'.silent.radReg p x)
    (bib V O ay cy) cost extra (near a') (near a).monic
  intro d z
  obtain ⟨H,w⟩ := k.hop e (d := d) le_rfl
  exact ⟨_, c.test k.counter.cont k.res (k.tune e) v.nn v.tint w
    (add_le_add le_rfl (sub_nonneg.mp (near a).monic.nonneg)) (add_le_add le_rfl extra) a.xy.guard z⟩

theorem maneuver : O.Maneuver ρ D :=
  fun _ _ _ _ _ _ _ _ _ _ _ e =>
    funded k.orchestra e (c.ok _ _ _) (c.ok _ _ _) fun i _ => k.arrive c i

theorem read (e : Price' r) {f : move' m r} (auth : O.Authentic ρ f)
    {d'} (i : d + r ≤ d') {H}
    (w : S.Hop (g.venue x y E) ax cx ay cy (d := d) (d' := d') H)
    (q : (X.F m).CapGuard ty [tx] C) (z) :
    O.cab x ax cx m C d' ((f.capMap [tx] i).f z) =
      matVec (H.map (·.f m)) (O.cabin y ay cy m q d z) := by
  have a := k.couple e m
  obtain ⟨t,_,V,v⟩ := k.meter m e.ne e.sash e.pos
  let s := dy + (E₀ + tx t)
  have ns : 0 ≤ s := add_nonneg (O.due_nonneg k.pos.le ..) v.nn
  have nx : 0 ≤ dx := O.due_nonneg k.pos.le ..
  have infl := a.infl (.add .left (.add .right (.add .tariff .left))) (add_nonneg nx ns)
  have uv : d' ≤ d' + (dx + s) := le_add_of_nonneg_right infl.nonneg
  have lo : d' + dx ≤ d' + (dx + s) := add_le_add le_rfl (le_add_of_nonneg_right ns)
  have hi : d + s ≤ d' + (dx + s) := add_le_add w.le (le_add_of_nonneg_left nx)
  exact c.identify k.counter (a.silent.radReg p x) (auth v.nn v.tint)
    i lo hi uv (infl.inj_add _) z _
    (c.test k.counter.cont k.res (k.tune e) v.nn v.tint w uv hi q z)

end Mesa
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
