module

public import OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.Coriolis
public import OAI.NumberTheory.EllipticRank.Ambient.Radio.SpectrumKey
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.StageRight
public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Headliner
public import OAI.NumberTheory.RankCircuits.Frost.Twist

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NumberField DeskTheory Gate Gems FQ Spectrum
set_option synthInstance.maxSize 4096

namespace Flyer.Released
variable [PrismAPI] {z : Scenery} {r : Shard} {p : z.Demo r}
    {s : Stamp} {u w : ℝ} {a : z.Col}

lemma masked (h : (single z s u w a).Released p) (v : z.Seat r)
    (b : z.Rings s) :
    (Frost.dyeMask z.theater.P z.n (z.core s b) a).check p.desk.2
      (fun i => (z.album (p.signal i) (.inl 0) v, z.album (p.signal i) (.inr 0) v)) := by
  have m : (Frost.crayon z.theater.P z.L z.n (z.core s b)).check
      p.desk.2 (fun i => (single z s u w a).flicker (p.signal i) v) := h.flicker v ⟨b⟩
  simp_rw [h.linear 0 (fun _ n => ite_eq_right n)] at m
  exact m

end Flyer.Released

namespace Production.Panel
variable {P : Production} {S R : P.Shape} (F : P.Panel S)
    {p : Nat.Primes} {A : P.Port p} {x : P.Ore R}
    (D : P.Trial A x F.Seats)

abbrev windward (g : R.Hom F.Sock) := (F.spool (.inl 0)).comp g
abbrev leeward (g : R.Hom F.Sock) := (F.spool (.inr 0)).comp g

abbrev floatLine (f : R.Hom S) (t) :=
  F.voiced x f t D.seat.1 D.seat.2

variable [PrismAPI] {s : Stamp} {u w : ℝ} {a : P.Col}
    {k : P.U} {g : R.Hom F.Sock}
    (pr : Projects x (F.lot k) g)
    (stamp : (Flyer.single P.toScenery s u w a).Print (P.item k).sku P.tix)
    (cover : P.Curtained) (l : s.b ≤ P.bar) (safe : P.Safe s D.c)
include pr stamp cover l safe

lemma post {d} (hd : Frost.Denomu a d) (σ i) :
    (D.c.room s).Posted D.ray D.w σ (fun t =>
      d * F.floatLine D (F.leeward g) t i -
        Track.act ((d : P.K) • a σ) (F.floatLine D (F.windward g) t) i) := by
  obtain ⟨j,_,_,release,val⟩ := F.active pr stamp cover D.seat.1
  have h := D.post l safe j (fun b => (Frost.twist_tag hd _).mp
    (release.masked D.seat.2 b) σ i)
  convert h using 1
  funext t
  simp only [floatLine,windward,leeward,val,Function.comp_apply,
    Frost.twist,Pi.sub_apply,Pi.smul_apply]
  rw [nsmul_eq_mul]

end Production.Panel

end OAI.NumberTheory.EllipticRank.Casting
