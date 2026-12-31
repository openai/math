module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Certify
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Bench.Casting
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Play

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry

section Sealed
/-! Edge tester expressed on wood-wide sections. -/

open FIN CMP Studio
open scoped NNReal

open Filter

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

variable (Q : Bench A p I) (w : VPlace) (t t' : ℝ≥0) (le : t ≤ t') (n : ℕ) (e : Edge Q.J)

abbrev Stockwide (x : ↥Q.J) := ((Q.vx x).Γ (Q.wide w t)).X n

def diff (x : Stockwide Q w t n e.x) (y : Stockwide Q w t n e.y) :=
  (Q.leafRay e (Q.wide w t) (Q.wide w t')).Γ.f n y -
  (Q.rootRay e (Q.wide_anti le)).Γ.f n x

def Gap (x y a b c) :=
  diff Q w t t' le n e x y =
    (((Q.y e).up Q.wide_le_hot).Γ.f n ((Q.east e (Q.hot t')).Γ.f n a)) +
    (((Q.y e).up Q.wide_le_hot).Γ.f n ((Q.west e (Q.hot t) (Q.hot t')).Γ.f n b)) +
    ((Q.y e).up Q.wide_le_stake).Γ.f n c

def Passes (x y) := ∃ a b c, Gap Q w t t' le n e x y a b c
def Even (x y) := ∃ c, Gap Q w t t' le n e x y 0 0 c

theorem witness (x y) :
    Witness (Q.rack w t t' le n) e x y ↔
    Passes Q w t t' le n e
      ((Q.restore e.x _).Γ.f n x) ((Q.restore e.y _).Γ.f n y) := by
  have vx : (Q.rack w t t' le n).evx e = ((Q.mill w t t' le).evx e).f n := rfl
  have vy : (Q.rack w t t' le n).evy e = ((Q.mill w t t' le).evy e).f n := rfl
  rw [Witness,vx,vy,Q.evx,Q.evy]
  rfl

end Sealed

section PanelBook
/-! Wood tester: stripe calculation. -/

open FIN CMP Studio
open scoped NNReal

open Filter

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

open Bench Function

section
variable (Q : Bench A p I) (w : VPlace) (t t' : ℝ≥0) (le : t ≤ t') (n : ℕ)

abbrev Book := ∀ x, Stockwide Q w t n x

structure Ribbon (ok : Holes → Holes → Prop) : Prop where
  ne : w ≠ arch
  cool : Q.Cool ok
  hot : Q.Hot w t
  trip : LongTrip Q.toRoute ok w t t'
  manifest : Q.Manifest n w t t' le

end

private theorem nick {R : Type} [Ring R] {X : Stop R} (c : X.Cart) (n : ℕ)
    (snd : (X.outer n).Sound) (z a b) :
    (∃ d, z = (X.hw.f n).cycles 0 a + (X.hw.f n).cycles 0 b + (X.sw.f n).cycles 0 d) ↔
    c.stencil n z = (X.stripe n).ink (a + b) := by
  rw [← c.stencil_hot, ← sub_eq_zero, ← map_sub, c.exact_stencil n snd]
  simp only [map_add, Set.mem_range, eq_sub_iff_add_eq']
  exact exists_congr fun _ => eq_comm

namespace Ribbon

variable {Q : Bench A p I} {w : VPlace} {t t' : ℝ≥0} {le : t ≤ t'} {n : ℕ}
  {ok} (r : Ribbon Q w t t' le n ok)

include r
theorem cart (x) : (Q.sealed w t (Q.vx x)).Cart :=
  Quad.cart (r.cool.held.vx x) (Quad.cross_frozen _ r.ne _)

theorem splice (e) : (Q.sealed w t' (Q.y e)).Cart :=
  Quad.cart (r.cool.held.y e) (Quad.cross_frozen _ r.ne _)

def film (u : Book Q w t n) : Q.Bands n (Q.pole t) :=
  fun x => wax n (r.cart x) (u x)

theorem full : Surjective r.film :=
  fun z => by
    choose u hu using fun x => wax_onto n (r.cart x)
      (r.cool.held.vx x) (r.hot.stake.vx x) (z x)
    exact ⟨u,funext hu⟩

theorem tag (u) (x) :
    Q.address n (Q.pole t) (r.film u) x = (r.cart x).step n (u x) := by
  have g := (r.cart x).send_stencil n (r.cool.Vsound n (Q.pole t) x) (u x)
  exact g

theorem stable (u v : Book Q w t n)
    (h : ∀ x, ∃ a, ((Q.vx x).up Q.wide_le_stake).Γ.f n a = u x - v x) :
    r.film u = r.film v := by
  funext x
  have z := ((r.cart x).exact_stencil n (outerSound n (r.cool.held.vx x))
    (u x - v x)).mpr (h x)
  have k := sub_eq_zero.mp ((map_sub ((r.cart x).stencil n) (u x) (v x)).symm.trans z)
  exact k

variable (u : Book Q w t n)

theorem diff (e) :
    wax n (r.splice e) (Marquetry.diff Q w t t' le n e (u e.x) (u e.y)) =
      Q.gap n (Q.reach le) e (r.film u) := by
  have a := wax_root n e le (r.cart _) (r.splice e) (u e.x)
  have b := wax_leaf n e r.cool r.trip (r.cart _) (r.splice e) (u e.y)
  unfold Marquetry.diff
  rw [map_sub, a, b]
  rfl

theorem fits (e a b) :
    (∃ c, Gap Q w t t' le n e (u e.x) (u e.y) a b c) ↔
    Q.gap n (Q.reach le) e (r.film u) =
      (Q.Estripe n (Q.pole t') e).ink
        ((Q.east e (Q.hot t')).Γ.f n a + (Q.west e (Q.hot t) (Q.hot t')).Γ.f n b) := by
  rw [← r.diff]
  have k := nick (r.splice e) n (outerSound n (r.cool.held.y e))
    (Marquetry.diff Q w t t' le n e (u e.x) (u e.y))
    ((Q.east e (Q.hot t')).Γ.f n a)
    ((Q.west e (Q.hot t) (Q.hot t')).Γ.f n b)
  exact k

theorem passes :
    (∀ e, Passes Q w t t' le n e (u e.x) (u e.y)) ↔
    Q.Suffix n (Q.reach le) (r.film u) :=
  forall_congr' fun e => exists_congr fun a => exists_congr fun b => r.fits u e a b

theorem even :
    (∀ e, Even Q w t t' le n e (u e.x) (u e.y)) ↔
    ∀ e, Q.gap n (Q.reach le) e (r.film u) = 0 := by
  refine forall_congr' fun e => ?_
  rw [Even, r.fits, map_zero, map_zero, add_zero]
  have z := map_zero (Q.Estripe n (Q.pole t') e).ink
  exact ⟨fun h => h.trans z, fun h => h.trans z.symm⟩

end Ribbon

end PanelBook

section Backlight
/-! Dawn book lift to pole/arch-band width. -/

open FIN CMP Studio
open scoped NNReal

open Filter

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

open Bench Function

abbrev blue (r : FIN.Route) (w : VPlace) (t : ℝ≥0) : Quad :=
  ⟨r.cold,r.day,r.stake w t,r.sunStake w t,r.day_le_cold,r.stake_le_cold,
    r.sunStake_le_day,r.sunStake_le_stake⟩

-- Variant FIN.Play cross_out
private theorem cross (r : FIN.Route) {w : VPlace} (hne : w ≠ arch) (t) :
    (blue r w t).Cross := by
  have k : r.day - r.sunStake w t = r.cold - r.stake w t := by
    simp [FIN.Route.sunStake, FIN.Route.stake]
  refine ⟨le_antisymm ?_ (le_inf (sub_nonneg.mpr r.day_le_cold)
    (sub_nonneg.mpr r.stake_le_cold)), k⟩
  intro v
  change min (r.cold v - r.day v) (r.cold v - r.stake w t v) ≤ 0
  rcases eq_or_ne v arch with rfl|hv
  · rw [r.stake_ne hne.symm, sub_self]
    exact min_le_right ..
  · rw [r.day_ne hv, sub_self]
    exact min_le_left ..

open scoped DC in
private theorem square {R : Type} [Ring R] (N : Node K R) (n)
    {a b c d} (h : b ≤ a) (k : c ≤ a) (s : d ≤ b) (t : d ≤ c) :
    ((N.up s).slot.f n).comp ((N.up h).slot.f n) =
      ((N.up t).slot.f n).comp ((N.up k).slot.f n) :=
  congrArg (fun B => (Beam.slot B).f n) ((N.up_trans h s).trans (N.up_trans k t).symm)

section
variable (Q : Bench A p I) (w : VPlace) (t t' : ℝ≥0) (le : t ≤ t') (n : ℕ)

abbrev Dawn := ∀ x, ((Q.vx x).Γ (Q.sunStake w t)).X n
abbrev widen (u : Dawn Q w t n) : Book Q w t n :=
  fun x => ((Q.vx x).up Q.wide_le_sunStake).Γ.f n (u x)

end

namespace Ribbon

variable {Q : Bench A p I} {w : VPlace} {t t' : ℝ≥0} {le : t ≤ t'} {n : ℕ}
  {ok} (r : Ribbon Q w t t' le n ok)

include r

theorem sky (x) : ((blue Q.toRoute w t).slot (Q.vx x)).Cart :=
  Quad.cart (r.cool.held.vx x) (cross _ r.ne _)

def back (u : Dawn Q w t n) : Q.Bands n Q.dawn :=
  fun x => (r.sky x).stencil n (u x)

theorem onto : Surjective r.back := by
  intro z
  have a (x) : Surjective ((r.sky x).stencil n) :=
    (r.sky x).surjective_stencil n
      ((r.cool.held.vx x).up_inj Q.sunStake_le_stake n)
      (r.hot.stake.vx x n 1 (by decide))
  choose u hu using fun x => a x (z x)
  exact ⟨u,funext hu⟩

theorem film_widen (u) :
    r.film (widen Q w t n u) = Q.longer n Q.pole_le (r.back u) := by
  funext x
  let l : Q.hot t ≤ Q.day := Q.hot_le_day
  let m : Q.wide w t ≤ Q.sunStake w t := Q.wide_le_sunStake
  have i := square (Q.vx x) n Q.day_le_cold le_rfl l Q.hot_le_cold
  have j := square (Q.vx x) n Q.sunStake_le_stake le_rfl m Q.wide_le_stake
  have k := square (Q.vx x) n Q.sunStake_le_day l m Q.wide_le_hot
  have h := (r.sky x).stencil_map n (r.cart x)
    (lo := ((Q.vx x).up (le_refl Q.cold)).slot.f n)
    (stakes := ((Q.vx x).up (le_refl (Q.stake w t))).slot.f n)
    (hi := ((Q.vx x).up l).slot.f n)
    (wide := ((Q.vx x).up m).slot.f n) i j k (u x)
  exact h

end Ribbon

end Backlight

end OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry
