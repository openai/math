module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Tie

/-!
# Testing lifts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.post DGCat.instCategoryObj
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

variable [Probe.PricingAPI]
variable {p} {b : U.Branch V} {H : Flight z w b g}
variable {ap : Aperture z F d} {ap' : Aperture w F d}
  {R : Antenna H ap ap'} {m : S.Move}

variable {T : Type}
variable {W : Wake H r.a r.o r.η}
  {t : T → z.Y F L}
  {a : Chart p F d} {u : Cider p ap r.a m}

variable {Q : Pot (castle r W R t a u)}

open Press DG.Brand
open scoped Ac

variable {X Y Z Z' : x.Spool}
variable {e : Stock.Tandem (warehouse p)} {k : Ties p L d z F} {c : Q.Cycle}

local notation "Rho" => rainbow p
local notation "Lft" => light Rho e d


local notation "pear" => pearl Q
local notation "D" => Q.γ.c
variable {τ : Sight Q} (q : King Q) (g₀ : Prism c e k τ)


open Probe Filter
namespace King
include q
variable [PrismLaw]

lemma shows {v} {f : (Rho).arr X Y} (F : gem p ap r.a m v X ⟶ gem p ap r.a m v Y)
    (h : ∀ᶠ s in probeHigh d, Across (well p ap r.a m v X s) (well p ap r.a m v Y s)
      (printWire Rho ((Rho).A.wr f (ap.page v s))) (atV F (corner d s.level))) :
    u.act v f = F :=
  (clear Rho a.currency.color).faithful (flame _ q.medal.ink v X).lit
    (flame _ q.medal.ink v Y).lit (u.act v f) F
    (((fragrant q.medal.ink q.medal.spark v f).and h).mono fun _ e => e.1.unique e.2)

lemma action_seq (v) (f : (Rho).arr X Y) (g : (Rho).arr Y Z) :
    u.act v (f ≫ₐ g) = u.act v f ≫ u.act v g := by
  apply q.shows
  have h := fragrant q.medal.ink q.medal.spark
  filter_upwards [h v f, h v g] with s i j
  rw [Active.wr_seq,print_seq,atV_comp]
  exact i.comp j


variable [S.Pulls] [PIT.Rollout.Tools]

abbrev timbre (v) (f : x.Ws.arr X Y) :=
  (z.staff F L q.medal.royal.snug).emit v f

lemma action_pigment (v) (f : x.Ws.arr X Y) :
    u.act v ((pigment p).map f) =
      (sky p ap r.a m).h.map (r.a.batch.map (q.timbre v f)) := by
  apply q.shows
  rw [probeHigh, eventually_map]
  have h := edge_base (fun v => v) q.medal.ink p (i := ⟨v,X⟩) (j := ⟨v,Y⟩) (q.timbre v f)
  have a := (q.medal.ink.opens.photo_high.staff q.medal.royal.snug).emit v f
  filter_upwards [h,a] with s k e
  erw [e, Stock.Fuse.map_wr] at k
  exact k

end King


variable [PrismLaw]
include q

lemma Seen.seq {v} {f : (Rho).arr X Y} {g : (Rho).arr Y Z} {u w}
    (h : Seen Q v f u) (k : Seen Q v g w) :
    Seen Q v (f ≫ₐ g) (u ≫ w) := by
  unfold Seen at *
  rw [q.action_seq,(D).h.map_comp]
  exact h.comp k

variable [S.Pulls] [PIT.Rollout.Tools]

lemma King.seen_pigment (v) (f : x.Ws.arr X Y) :
    Seen Q v ((pigment p).map f) (Q.c.j.h.map (r.a.batch.map (q.timbre v f))) := by
  unfold Seen
  rw [q.action_pigment]
  exact q.drenched (q.timbre v f)

lemma King.passive (v) (f : Mor X Y) :
    ∃ g, Seen Q v ((Rho).F.map f) g := by
  rw [← (pigment p).passive]
  exact ⟨_,q.seen_pigment ..⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
