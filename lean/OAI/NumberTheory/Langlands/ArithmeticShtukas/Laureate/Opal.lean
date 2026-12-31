module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Blaze
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Pear

/-!
# Spectating packets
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

open SSP DG.Brand Vat
open scoped Ac

variable {X Y Z : x.Spool} {X' Y' Z' : x.Spool}

variable {b : U.Branch V} {H : Galley.Flight z w b g}
variable {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D} (W : Wake H A B η)

open Probe Filter
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

variable {a : Aperture z F d} {a' : Aperture w F d}
variable (R : Antenna H a a') (m : S.Move)


open Press
variable {T : Type} (t : T → z.Y F L)


abbrev gem (a : Aperture z F d) (A : Dock z F L) (m) (v) (X) :=
  (turret p d).j.ob ((a.lamp A m).ob (A.cell v X))

variable {p m} {e : Stock.Tandem (warehouse p)}

local notation "Rho" => rainbow p
local notation "little" => gem p a A m

abbrev Ties (p : Prize Λ g base core) (L : Layout S) (d : σ → ℕ) (z : Galley.Bow x)
   (F : Face) := x.Spool → z.Y F L → x.Spool → Brand (turret p d).C.Obj

structure Opal (a : Aperture z F d) (A : Dock z F L) (m : S.Move)
    (e : Stock.Tandem (warehouse p)) (k : Ties p L d z F) : Prop where
  currency : Currency p
  ink : a.Inked A m
  fits (Z v X) : Fits (k Z v X)
    ((light Rho e d Z).ob (gem p a A m v X)) (gem p a A m v (Z ⊗ₒ X))
  sees (Z v X s) : a.Sees v s →
    bulb Rho e Z X (a.page v s) (well p a A m v X s) *
      vertex (corner d s.level) (k Z v X) =
    well p a A m v (Z ⊗ₒ X) s

variable [PrismLaw]

lemma opal (c : Currency p) (l : a.Inked A m) (e) :
    ∃ k, Opal (p := p) a A m e k := by
  choose k h j using fun Z v X =>
    ((flame p l v X).blaze e Z).link (flame p l v _) (clear _ c.color)
  exact ⟨k,c,l,h,j⟩


variable {k : Ties p L d z F} {v v' : z.Y F L}

lemma Opal.reflect (o : Opal a A m e k)
    {f : (light Rho e d Z).ob (little v X) ⟶ (light Rho e d Z').ob (little v' X')}
    {g : little v (Z ⊗ₒ X) ⟶ little v' (Z' ⊗ₒ X')}
    (h : ∀ᶠ s : Level σ in atTop,
      let b := bundle d s
      ∃ l : (Rho).arr ((Z ⊗ₒ X) ⊗ₒ a.page v b) ((Z' ⊗ₒ X') ⊗ₒ a.page v' b),
        Across (bulb Rho e Z X (a.page v b) (well p a A m v X b))
          (bulb Rho e Z' X' (a.page v' b) (well p a A m v' X' b))
          (printWire Rho l) (atV f (corner d s)) ∧
        Across (well p a A m v (Z ⊗ₒ X) b) (well p a A m v' (Z' ⊗ₒ X') b)
          (printWire Rho l) (atV g (corner d s))) :
    Across (k Z v X) (k Z' v' X') f g := by

  refine test_corner ⟨Db.integral _,o.currency.color⟩ (flame p o.ink v _).lit
    (flame p o.ink v' _).lit (o.fits ..) (o.fits ..) ?_
  have b (w) : ∀ᶠ s in atTop, a.Sees w (bundle d s) := o.ink.opens.high w
  rw [probeHigh, eventually_map]
  filter_upwards [h, b v,b v'] with s hs hv hv'
  obtain ⟨l,i,j⟩ := hs
  rw [← o.sees _ _ _ _ hv, ← o.sees _ _ _ _ hv'] at j
  simpa only [inv_mul_cancel_left] using! i.symm.trans j

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
