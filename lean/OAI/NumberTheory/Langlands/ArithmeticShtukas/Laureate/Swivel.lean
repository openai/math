module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Suit

/-!
# Reading relay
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

open Camera Press DG.Brand
open scoped Ac

variable {G : Sweep.Grid} {s : Snapshot G r.a ap}
variable {X Y Z : x.Spool} {c : Q.Cycle} {l : Q.Pendant}

local notation "Rho" => rainbow p
local notation "star" => pearl Q s.y (tUnit _)
local notation "crown" => Q.diadem l c

namespace Showday

variable (h : Showday l c s)
variable (i : Pixel G)
local notation "page" => s.page i
local notation "lens" => iris Q (s.pixel i)
local notation "stamp" => blot Q (s.pixel i) s.y


lemma swab_join {Z' : x.Spool} (e : Stock.Tandem (SSP.Depot U S)) (f : x.Ws.arr X Y)
    (g : x.Ws.arr Z Z') :
    x.Ws.join e (x.Ws.A.wr f h.P) g ≫ₐ x.Ws.F.map (swab ..).hom =
      x.Ws.F.map (swab ..).hom ≫ₐ x.Ws.A.wl h.P (x.Ws.join e f g) := by
  unfold Stock.join Active.map
  rw [Stored.move_wr,Mor.seq_assoc,swab_page, ← Mor.seq_assoc,swab_wire,Mor.seq_assoc,
    Active.wl_seq]

variable [PrismLaw]

lemma axis (X) :
    h.suit.label m i X =
      (neutral Rho (swab X h.P page))⁻¹ *
        h.prism.charge h.q h.gloss s.y (s.pixel i) (X ⊗ₒ h.P) := by
  change h.book i X * map lens (h.tie X)⁻¹ = _
  rw [book,tie,mul_inv_rev,inv_inv,map_mul,mul_assoc,inv_mul_cancel_left,mul_assoc]
  rfl

variable [S.Pulls] [U.CI] [InkLaw]

local notation "reel" => c (lane p h.k)
local notation "row" => ground h.k' U

lemma relay {D : r.a.D.Obj} (g : s.meter ⟶ D) (j : x.Ws.arr page Z)
    (f : x.Ws.arr X Y) (know : (feeTint x).Reads (s.lettering i) j ((s.fee i).map g)) :
    Dot h.jar (h.suit.label m i X) (x.Ws.join row f j)
      ((lens).map ((reel).map (h.suit.left f) (h.suit.right g))) := by
  have b := h.prism.both h.q h.gloss (h.live i) h.warp
    (h.q.listen (h.live i) know) ((pigment p).map (x.Ws.A.wr f h.P))
  rw [← pigment_join] at b
  have e := congrArg (pigment p).map (h.swab_join row f j)
  rw [Stock.Fuse.map_seq,Stock.Fuse.map_seq,Stock.Fuse.passive,Stock.Fuse.passive] at e
  rw [h.axis]
  exact b.after (neutral_across Rho e).symm

end Showday

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
