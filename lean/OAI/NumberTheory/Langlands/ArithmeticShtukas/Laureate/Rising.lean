module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.View
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Pot.Glaze
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Bright.Stock

/-!
# Dawn from prism
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp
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


namespace King
variable [PrismLaw] [S.Pulls] [PIT.Rollout.Tools]
include q

theorem seen (l : LitUp c) (v) (f : (Rho).arr X Y) :
    ∃ g, Seen Q v f g := by
  obtain ⟨r,tiny,s⟩ := (Rho).stored.exists_tiny f
  obtain ⟨m,n,d,mf,_⟩ := Store.apart tiny (warehouse p).tiny_bot disjoint_bot_right
  let e : Stock.Tandem (warehouse p) := ⟨m,n,d⟩
  obtain ⟨_,_,p⟩ := l e
  obtain ⟨_,h⟩ := p.horiz q v (tUnit _) f
  rw [show (Rho).stored.move e.l f = f from s.fix mf] at h
  obtain ⟨_,a⟩ := q.passive v (tRUnit X).inv
  obtain ⟨_,b⟩ := q.passive v (tRUnit Y).hom
  have k := a.seq q (h.seq q b)
  rw [Active.wr_unit,← Mor.seq_assoc, ← AF.map_seq, IsoA.inv_hom, AF.map_aid,
    Mor.aid_seq] at k
  exact ⟨_,k⟩


end King

/-- Dawn with displayed calibration. -/
def Gloss (Q : Pot (castle r W R t a u)) (v : Enamel p Q.c) : Prop :=
  v.To u Q.γ.c Q.γ.blue⁻¹

namespace King

include q

theorem dawn [PrismLaw] [S.Pulls] [PIT.Rollout.Tools] (l : LitUp c) :
    ∃ v, Gloss Q v := by
  choose F H using fun v X Y f => q.seen (X := X) (Y := Y) l v f
  exact ⟨⟨fun v => F v _ _⟩, q.fuel.small.fits, fun v _ _ f => H v _ _ f⟩

lemma pearlBright (v) : Bright Q.c.priceC (panel Q.c v) :=
  (q.medal.booth.basis.bright.map (Speed.one.mpr q.fuel.clear.plain)).reindex (fun X => ⟨v,X⟩)

lemma gleams {v} (g : Gloss Q v) : Q.Dawn v :=
  Pot.glaze q.fuel.helm q.fuel.toCuredPot q.pearlBright g

end King

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
