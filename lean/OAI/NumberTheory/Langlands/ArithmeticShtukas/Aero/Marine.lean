module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Passport
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Hear
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts

/-!
# Forecast on sea routes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission Pair Illum Cuisine Anchor
open Windrose Windrose.Air

set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] [DG.Db.Law]
variable {q p : Pole g K} {b : Spark g} {a : Pilot q p}
variable {A : Air g K} {e : A.Spool}

variable {s : Droit} {n : ℕ} {Ω : Plaque g.setup} {f : Fieldbook e (Plaque g.setup)} {y x : Wage A.D A.gov}
variable [Theme.GrowLaw] [PlotAPI.{1,1,1}] [ValueAPI.{1,1}]

theorem recruit {br : A.Broker b a (Plaque g.setup)}
    {P : Profile A.gov} {r : A.Ration P.i (Plaque g.setup)} {L : ℝ}
    {χ : (A.obj (base b a).x P.i).C → ℂ}
    (ready : f.Ready (outpost (A := A) y) (outpost (A := A) x) b a s Ω) (ad : Admits br f)
    (issue : br.Issued (base b a) P r) (wish : s.blade.Wishes P.lo n)
    (pos : 0 < L) (h : Wage.Mandate y x b s.dial s.fee n L a P.i χ) :
    Bid (booth A) b (rail s.blade (pairOf b) n) Ω s.fee n
      (100 * L) (s.threshold b) (br.pay (base b a)) P.i r χ := by
  obtain ⟨front,back,ix,iy,bk⟩ := ad _ _ issue
  let c := charter br P r front back ix iy
  obtain ⟨z⟩ := (ready.sounds bk).reads wish
  obtain ⟨u,k,j,v,rfl⟩ := h
  have ht := Cabin.tune ready bk wish z pos v.signal v.left v.right v.left_funds v.right_funds
  let mx : Aero.Mast e P.i.data b.face A.mode s.blade :=
    ⟨_,_,_,_,z.mx.caliper⟩
  let my : Aero.Mast e P.i.data b.twin.face A.mode s.blade :=
    ⟨_,_,_,_,z.my.caliper⟩

  have swap : mx.sale my r (br.pay (base b a)) = c.minDeal.swap :=
    (Deal.swap_swap _).symm
  refine ⟨Payroll.wide_charge ready.fairX v.left ..,e,mx,my,
    z.sizeX,z.sizeY,Cabin.listening z, A.bank,
    Cabin.backPay (outpost (A := A) y) b a P.i k u, ?_⟩
  rewrite [swap]
  exact ht

open _root_.Filter

theorem SeaRoute.forecast {B : Brokers A b} (h : SeaRoute b B y x)
    (l : ℚ) (fee : Rates g) :
    Forecast b (passport (q := q) B l fee) fee y x := by
  obtain ⟨s,Ω,service⟩ := h
  refine ⟨s.d,s.blade,Ω,s.fee,s.dial,s.fee_pos,?_,?_⟩
  · intro q p a v full
    obtain ⟨_,_,h,_⟩ := service _ _ _ v full
    have z := h.test
    rw [Feed.dues,Feed.dues] at z
    exact z
  filter_upwards [s.blade.eventually_wishes (l+1)] with n wish
  intro L pos
  refine ⟨100*L,s.threshold b,mul_pos (by norm_num) pos,s.threshold_pos b,?_⟩
  rintro p a _ i r ⟨rfl,extra,pass,issue,rfl⟩ χ mand
  have va : a.Valid b ∧ a.Full y.G x.G := by
    obtain ⟨_,_,_,c,_⟩ := mand
    exact ⟨c.valid,c.full⟩
  obtain ⟨_,_,ready,ad⟩ := service _ _ _ va.1 va.2
  exact recruit (P := ⟨extra,i,pass⟩) ready ad issue wish pos mand

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
