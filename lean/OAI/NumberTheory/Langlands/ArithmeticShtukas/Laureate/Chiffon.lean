module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Showday
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Still
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Robe

/-!
# Dressing receipts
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


open Brine

local notation "ho" => Recipe.stir (hoist h.P)
local notation "belt" => harness h.P

abbrev cash (X) :=
  (neutral x.Ws (swab X h.P page))⁻¹ * sig (s.load i (X ⊗ₒ h.P)) *
  (map (s.fee i) (h.hoop X))⁻¹

abbrev book (X) :=
  (neutral Rho (swab X h.P page))⁻¹ * stamp (X ⊗ₒ h.P) * (map lens (h.band X))⁻¹

lemma dressed [S.Pulls] [U.CI] [InkLaw] (X) :
    Strung (pigment p) (s.fee i) (Q.c.j.h ⋙ lens) (h.P ⊗ₒ (X ⊗ₒ page)) (h.dress.a.ob (s.source X))
      (h.cash i X) (h.book i X) := by
  have k := ((h.q.strung (h.live i) (X ⊗ₒ h.P)).left (swab X h.P page)).right (h.hoop_fits X)
  rw [Brand.map_comp] at k
  exact k

variable (robe : ap.Robe r.a 1 h.P (harness h.P))

abbrev endcap (X) := sig ((robe.snap (s.pixel i)).app (s.source X))


omit [Serre.Available] [Db.Law] [Probe.PricingAPI] in
private lemma five {C : Type} [Category C] {x y z r s t : C}
    {a : x ≅ y} {b : y ≅ z} {c : z ≅ r} {d : r ≅ s} {e : s ≅ t} {f : x ≅ t}
    (h : a.hom ≫ b.hom ≫ c.hom ≫ d.hom ≫ e.hom = f.hom) :
    sig a * sig b * sig c * sig d * sig e = sig f := by
  simp only [mul_assoc]
  simp only [← sig_trans]
  exact congrArg sig (Iso.ext h)

lemma cash_eq (X) :
    h.cash i X =
      sig ((belt).cmp (X ⊗ₒ page)) * push ho (sig (s.load i X)) * h.endcap i robe X := by
  symm
  rw [cash,eq_mul_inv_iff_mul_eq,eq_inv_mul_iff_mul_eq]
  simp only [← mul_assoc]
  have := h.hem.left.iso s.y X
  rw [neutral, endcap, push, hoop, trail_eq, ← sig_map, ← sig_map]
  with_unfolding_all refine five ?_
  with_unfolding_all exact robe.ink s.y X _ (h.live i)


variable [S.Pulls] [U.CI] [SealLaw] [InkLaw] [PrismLaw] [Probe.ComparisonAPI] [PIT.Rollout.Tools]

lemma profits {M : Type} {D : r.a.D.Obj}
    {f : M → (s.source X ⟶ D)} {g : M → x.Ws.arr (X ⊗ₒ s.page i) Z}
    (b : Beam (sig (s.load i X)) (fun m => printWire x.Ws (g m))
      (fun m => (s.fee i).map (f m))) :
    Beam (h.book i X) (fun m => printWire Rho ((pigment p).map (x.Ws.A.wl h.P (g m))))
      (fun m => (lens).map (Q.c.j.h.map (h.dress.a.h.map (f m)))) := by
  apply h.dressed i X (fun m => x.Ws.A.wl h.P (g m)) (fun m => h.dress.a.h.map (f m))
  obtain ⟨r⟩ := h.q.inkedOne.robe (bay_one L) belt h.height h.hem.left
  rewrite [h.cash_eq i r X]
  refine ((mark belt).emit (f := g) b).trans ?_
  let α := r.snap (s.pixel i)
  exact ⟨Brand.fits _,_,Brand.fits (α.app D),fun m => (across ..).mpr (α.hom.naturality (f m))⟩

end Showday

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
