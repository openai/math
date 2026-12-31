module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyDeep

/-!
# Agreement and its locality

Part of the interface assembled in Galaxy.API (`[GalaxyAPI]`). See Galaxy.Defs.
`Agree x y i` says `x` and `y` agree up to L²-negligible errors in the
galaxy of `i`. For L² data controlled by some polynomial bound we have
(after diagonalization):

* Equivalent definitions via compact windows, or via testing against fields
  concentrated in the galaxy.
* Stability under deep operators.
* The canonical localization `Wide i x` agrees in the galaxy, and is
  concentrated in a larger halo.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro Ultra

section
variable [Request] [Design] [Scene] {I : Type} {i j : HPane}
  {x y : Hy (CField I)}

theorem Agree.center (h : Agree x y i) (g : Galaxy i j) : Agree x y j :=
  fun k l => h k (g.trans l)

theorem Agree.moot_pane (h : Agree x y i) : Moot (pane i (x - y)) :=
  h i .rfl

theorem agree_zero_iff :
    Agree x 0 i ↔ ∀ j : HPane, Galaxy i j → Moot (pane j x) := by
  simp only [Agree, sub_zero]

theorem agree_sub_iff : Agree (x - y) 0 i ↔ Agree x y i := agree_zero_iff

theorem Agree.sub_zero_right (h : Agree x y i) : Agree (x - y) 0 i :=
  agree_sub_iff.mpr h

theorem Near.around (h : Near x i) : Around x i :=
  fun k g => h k fun e => g e.halo

theorem Near.center (h : Near x i) (g : Galaxy i j) : Near x j :=
  fun k l => h k fun a => l (g.symm.trans a)

theorem Around.center (h : Around x i) (g : Halo i j) : Around x j :=
  fun k l => h k fun a => l (g.symm.trans a)

theorem Near.away (h : Near x i) (g : ¬ Galaxy i j) : Agree x 0 j :=
  agree_zero_iff.mpr fun k e => h k fun f => g (f.trans e.symm)

theorem Around.away (h : Around x i) (g : ¬ Halo i j) : Agree x 0 j :=
  agree_zero_iff.mpr fun k e => h k fun f => g (f.trans e.halo.symm)

theorem near_iff : Near x i ↔ ∀ j : HPane, ¬ Galaxy i j → Agree x 0 j :=
  ⟨fun h _ => h.away, fun h j e => agree_zero_iff.mp (h j e) j .rfl⟩

theorem around_iff : Around x i ↔ ∀ j : HPane, ¬ Halo i j → Agree x 0 j :=
  ⟨fun h _ => h.away, fun h j e => agree_zero_iff.mp (h j e) j .rfl⟩

end

/-! ## Elementary operations -/

class StarFacts.Agreement : Prop where
  refl [Request] [Design] [Scene] {I} (x : Hy (CField I)) (i : HPane) : Agree x x i
  symm [Request] [Design] [Scene] {I} {x y : Hy (CField I)} {i : HPane}
    (h : Agree x y i) : Agree y x i
  trans [Request] [Design] [Scene] {I} {x y z : Hy (CField I)} {i : HPane}
    (h : Agree x y i) (g : Agree y z i) : Agree x z i
  congr [Request] [Design] [Scene] {I} {x y x' y' : Hy (CField I)} {i : HPane}
    (h : Agree x y i) (hx : Ev (x = x')) (hy : Ev (y = y')) : Agree x' y' i
  add [Request] [Design] [Scene] {I} {x y x' y' : Hy (CField I)} {i : HPane}
    (h : Agree x y i) (g : Agree x' y' i) : Agree (x + x') (y + y') i
  sub [Request] [Design] [Scene] {I} {x y x' y' : Hy (CField I)} {i : HPane}
    (h : Agree x y i) (g : Agree x' y' i) : Agree (x - x') (y - y') i
  neg [Request] [Design] [Scene] {I} {x y : Hy (CField I)} {i : HPane}
    (h : Agree x y i) : Agree (-x) (-y) i
  smul [Request] [Design] [Scene] {I} {x y : Hy (CField I)} {i : HPane} {c : Hy ℂ}
    (h : Agree x y i) (hc : ‖c‖ ≲[coarse] 1) : Agree (c • x) (c • y) i
  smul_real [Request] [Design] [Scene] {I} {x y : Hy (CField I)} {i : HPane} {c : Hy ℝ}
    (h : Agree x y i) (hc : c ≲[coarse] 1) : Agree (c • x) (c • y) i
  sum [Request] [Design] [Scene] {I} {i : HPane} {α : Type} (s : Finset α)
    (x y : Hy (α → CField I)) (h : ∀ p ∈ s, Agree (x p) (y p) i) :
    Agree (∑ p ∈ s, x p) (∑ p ∈ s, y p) i
  hsum [Request] [Design] [Scene] {I} {i : HPane} {α : Hy Type}
    (hne : ∀ [UIdx], Nonempty α) (s : [UIdx] → Finset α)
    (x y : [UIdx] → α → CField I) (hs : Nat.cast s.card ≲[coarse] 1)
    (h : ∀ p : [UIdx] → α, Ev (p ∈ s) → Agree (x p) (y p) i) :
    Agree (∑ p ∈ s, x p) (∑ p ∈ s, y p) i
  bar [Request] [Design] [Scene] {I} [Fintype I] {x y : Hy (CField I)} {i : HPane}
    (h : Agree x y i) : Agree (barOp x) (barOp y) i

  of_moot [Request] [Design] [Scene] {I} [Fintype I] {x y : Hy (CField I)} {i : HPane}
    (h : Moot (x - y)) : Agree x y i
  moot_of_agree [Request] [Design] [Scene] {I} {x y : Hy (CField I)}
    (h : ∀ i : HPane, Agree x y i) : Moot (x - y)

namespace Agree
export StarFacts.Agreement
  (refl symm trans congr add sub neg smul smul_real sum hsum bar of_moot)
end Agree

export StarFacts.Agreement (moot_of_agree)

section
variable [StarFacts.Agreement] [Request] [Design] [Scene] {I : Type}
  {x y : Hy (CField I)} {i : HPane}

theorem Agree.rfl : Agree x x i := .refl _ _

theorem Agree.of_ev_eq (h : Ev (x = y)) : Agree x y i :=
  Agree.rfl.congr (.of_forall (Eq.refl _)) h

theorem agree_of_moot [Fintype I] (h : Moot x) : Agree x 0 i :=
  .of_moot (by simpa only [sub_zero])

theorem moot_of_agree_zero (h : ∀ i : HPane, Agree x 0 i) : Moot x := by
  simpa only [sub_zero] using moot_of_agree h

theorem Near.moot (h : Near x i) (g : Agree x 0 i) : Moot x :=
  moot_of_agree_zero fun j =>
    (em (Galaxy i j)).elim (fun e => g.center e) (fun e => h.away e)

end

/-! ## Locality -/

class StarFacts.AgreeTests : Prop where
  pair [Request] [Design] [Scene] {I} [Fintype I] {x y z : Hy (CField I)} {i : HPane}
    (h : Agree x y i) (g : Near z i)
    (hd : OBall coarse 1 (x - y) 1) (hz : OBall coarse 1 z 1) :
    ‖Micro.pair z (x - y)‖ ≺[coarse] 1
  of_test [Request] [Design] [Scene] [BrightSky]
    {I} [Fintype I] {x y : Hy (CField I)} {i : HPane} (hd : OBall coarse 1 (x - y) 1)
    (h : ∀ z : Hy (CField I), Near z i → OBall coarse 1 z 1 →
      ‖Micro.pair z (x - y)‖ ≺[coarse] 1) :
    Agree x y i
  moot_film [Request] [Design] [Scene] {I} [Fintype I] {x y : Hy (CField I)} {i : HPane}
    (h : Agree x y i) (hd : OBall coarse 1 (x - y) 1) :
    Moot (film i (x - y))
  moot_tile [Request] [Design] [Scene] {I} [Fintype I] {x y : Hy (CField I)} {i : HPane}
    (h : Agree x y i) (hd : Ev (Fits 1 (x - y))) :
    Moot (tile i (x - y))
  of_tile [Request] [Design] [Scene] [BrightSky]
    {I} [Fintype I] {x y : Hy (CField I)} {i : HPane}
    (hd : OBall coarse 1 (x - y) 1)
    (h : ∀ j : HPane, Galaxy i j → Moot (tile j (x - y))) :
    Agree x y i

namespace Agree
export StarFacts.AgreeTests (pair of_test moot_film moot_tile of_tile)
end Agree

class StarFacts.AgreeOps : Prop where
  op [Request] [Design] [Scene] [BrightSky] {I J} [Fintype I] [Fintype J]
    {x y : Hy (CField I)} {i : HPane} {T : Hy (COp I J)}
    (h : Agree x y i) (g : Deep T) (ht : OMB coarse 1 1 T 1)
    (hd : OBall coarse 1 (x - y) 1) :
    Agree (T x) (T y) i
  op_high [Request] [Design] [Scene] [BrightSky] {I J} [Fintype I] [Fintype J]
    {x y : Hy (CField I)} {i : HPane} {T : Hy (COp I J)} {a : Lane} {r s : ℝ}
    (h : Agree x y i) (g : Deep T) (ht : OMB coarse (a.wt r) 1 T 1)
    (hd : OBall coarse (a.wt s) (x - y) 1) (hs : 0 ≤ s) (hrs : r < s) :
    Agree (T x) (T y) i

namespace Agree
export StarFacts.AgreeOps (op op_high)
end Agree

class StarFacts.Localize : Prop where
  near_film [Request] [Design] [Scene] [BrightSky] {I} [Fintype I]
    (i : HPane) {x : Hy (CField I)} (hx : OBall coarse 1 x 1) : Near (film i x) i
  near_pane [Request] [Design] [Scene] [BrightSky] {I} [Fintype I]
    (i : HPane) {x : Hy (CField I)} (hx : OBall coarse 1 x 1) : Near (pane i x) i
  near_tile [Request] [Design] [Scene] [BrightSky] {I} [Fintype I]
    (i : HPane) {x : Hy (CField I)} (hx : OBall coarse 1 x 1) : Near (tile i x) i
  near_windowOp [Request] [Design] [Scene] [BrightSky] {I} [Fintype I]
    (i : HPane) {x : Hy (CField I)} (hx : OBall coarse 1 x 1) : Near (windowOp i x) i
  moot_mosaic [Request] [Design] [Scene] {I}
    (s : [UIdx] → Finset Pane) {x y : Hy (CField I)}
    (h : ∀ i : HPane, Ev (i ∈ s) → Agree x y i) :
    Moot (mosaic s (x - y))
  agree_mosaic_zero [Request] [Design] [Scene] [BrightSky] {I} [Fintype I]
    (s : [UIdx] → Finset Pane) {x : Hy (CField I)} {i : HPane}
    (hx : OBall coarse 1 x 1) (h : ∀ j : HPane, Galaxy i j → Ev (j ∉ s)) :
    Agree (mosaic s x) 0 i
  agree_mosaic [Request] [Design] [Scene] [BrightSky] {I} [Fintype I]
    (s : [UIdx] → Finset Pane) {x : Hy (CField I)} {i : HPane}
    (hx : OBall coarse 1 x 1) (h : ∀ j : HPane, Galaxy i j → Ev (j ∈ s)) :
    Agree (mosaic s x) x i

  agree_Wide [Request] [Design] [Scene] [BrightSky] {I} [Fintype I]
    (i : HPane) {x : Hy (CField I)} (hx : OBall coarse 1 x 1) :
    Agree (Wide i x) x i
  around_Wide [Request] [Design] [Scene] [BrightSky] {I} [Fintype I]
    (i : HPane) {x : Hy (CField I)} (hx : OBall coarse 1 x 1) :
    Around (Wide i x) i
  moot_Wide [Request] [Design] [Scene] {I} {x y : Hy (CField I)} {i : HPane}
    (h : ∀ j : HPane, Halo i j → Agree x y j) :
    Moot (Wide i (x - y))
  Wide_moot [Request] [Design] [Scene] {I} {x : Hy (CField I)} {i : HPane}
    (h : Near x i) : Moot (Wide i x - x)

export StarFacts.Localize
  (near_film near_pane near_tile near_windowOp moot_mosaic agree_mosaic_zero agree_mosaic
   agree_Wide around_Wide moot_Wide)

namespace Near
export StarFacts.Localize (Wide_moot)
end Near

/-! ## Also for Near and Around -/

namespace Near

variable [Request] [Design] [Scene] {I : Type} {i : HPane}
  {x y : Hy (CField I)}

section
variable [StarFacts.Agreement]

theorem zero : Near (I := I) 0 i :=
  near_iff.mpr fun _ _ => .rfl

theorem congr (h : Near x i) (g : Ev (x = y)) : Near y i :=
  near_iff.mpr fun _ e => (h.away e).congr g (.of_forall rfl)

theorem add (h : Near x i) (g : Near y i) : Near (x + y) i :=
  near_iff.mpr fun _ e => by simpa only [add_zero] using (h.away e).add (g.away e)

theorem sub (h : Near x i) (g : Near y i) : Near (x - y) i :=
  near_iff.mpr fun _ e => by simpa only [sub_zero] using (h.away e).sub (g.away e)

theorem neg (h : Near x i) : Near (-x) i :=
  near_iff.mpr fun _ e => by simpa only [neg_zero] using (h.away e).neg

theorem smul (h : Near x i) {c : Hy ℂ} (hc : ‖c‖ ≲[coarse] 1) : Near (c • x) i :=
  near_iff.mpr fun _ e => by simpa only [smul_zero] using (h.away e).smul hc

theorem smul_real (h : Near x i) {c : Hy ℝ} (hc : c ≲[coarse] 1) : Near (c • x) i :=
  near_iff.mpr fun _ e => by simpa only [smul_zero] using (h.away e).smul_real hc

theorem of_moot [Fintype I] (h : Moot x) : Near x i :=
  near_iff.mpr fun _ _ => agree_of_moot h

theorem bar [Fintype I] (h : Near x i) : Near (barOp x) i :=
  near_iff.mpr fun _ e => by simpa only [map_zero] using (h.away e).bar

end

variable [StarFacts.AgreeOps] [BrightSky] {J : Type} [Fintype I] [Fintype J] {T : Hy (COp I J)}

theorem op (h : Near x i) (g : Deep T) (ht : OMB coarse 1 1 T 1)
    (hx : OBall coarse 1 x 1) :
    Near (T x) i :=
  near_iff.mpr fun _ e => by
    simpa only [map_zero] using (h.away e).op g ht (by simpa only [sub_zero])

theorem op_high {a : Lane} {r s : ℝ} (h : Near x i) (g : Deep T)
    (ht : OMB coarse (a.wt r) 1 T 1)
    (hx : OBall coarse (a.wt s) x 1) (hs : 0 ≤ s) (hrs : r < s) :
    Near (T x) i :=
  near_iff.mpr fun _ e => by
    simpa only [map_zero] using (h.away e).op_high g ht (by simpa only [sub_zero]) hs hrs

end Near

namespace Around

variable [Request] [Design] [Scene] {I : Type} {i : HPane}
  {x y : Hy (CField I)}

section
variable [StarFacts.Agreement]

theorem zero : Around (I := I) 0 i :=
  around_iff.mpr fun _ _ => .rfl

theorem congr (h : Around x i) (g : Ev (x = y)) : Around y i :=
  around_iff.mpr fun _ e => (h.away e).congr g (.of_forall rfl)

theorem add (h : Around x i) (g : Around y i) : Around (x + y) i :=
  around_iff.mpr fun _ e => by simpa only [add_zero] using (h.away e).add (g.away e)

theorem sub (h : Around x i) (g : Around y i) : Around (x - y) i :=
  around_iff.mpr fun _ e => by simpa only [sub_zero] using (h.away e).sub (g.away e)

theorem neg (h : Around x i) : Around (-x) i :=
  around_iff.mpr fun _ e => by simpa only [neg_zero] using (h.away e).neg

theorem smul (h : Around x i) {c : Hy ℂ} (hc : ‖c‖ ≲[coarse] 1) : Around (c • x) i :=
  around_iff.mpr fun _ e => by simpa only [smul_zero] using (h.away e).smul hc

theorem smul_real (h : Around x i) {c : Hy ℝ} (hc : c ≲[coarse] 1) : Around (c • x) i :=
  around_iff.mpr fun _ e => by simpa only [smul_zero] using (h.away e).smul_real hc

theorem of_moot [Fintype I] (h : Moot x) : Around x i :=
  around_iff.mpr fun _ _ => agree_of_moot h

theorem bar [Fintype I] (h : Around x i) : Around (barOp x) i :=
  around_iff.mpr fun _ e => by simpa only [map_zero] using (h.away e).bar

end

variable [StarFacts.AgreeOps] [BrightSky] {J : Type} [Fintype I] [Fintype J] {T : Hy (COp I J)}

theorem op (h : Around x i) (g : Deep T) (ht : OMB coarse 1 1 T 1)
    (hx : OBall coarse 1 x 1) :
    Around (T x) i :=
  around_iff.mpr fun _ e => by
    simpa only [map_zero] using (h.away e).op g ht (by simpa only [sub_zero])

theorem op_high {a : Lane} {r s : ℝ} (h : Around x i) (g : Deep T)
    (ht : OMB coarse (a.wt r) 1 T 1)
    (hx : OBall coarse (a.wt s) x 1) (hs : 0 ≤ s) (hrs : r < s) :
    Around (T x) i :=
  around_iff.mpr fun _ e => by
    simpa only [map_zero] using (h.away e).op_high g ht (by simpa only [sub_zero]) hs hrs

end Around

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
