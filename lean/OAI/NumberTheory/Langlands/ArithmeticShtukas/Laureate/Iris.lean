module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Tie
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Blow

/-!
# Pixel viewer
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

open Probe
variable {v : z.Y F L} {s : Line ℚ d}

local notation "page" => ap.page v s
local notation "pt" => corner d s.level
local notation "wide" => Recipe.stir (expand p m)


section
variable (Q s)
omit [Probe.PricingAPI]

/-- Viewer, reading the probe corner then re-expanding. -/
abbrev iris : Q.c.C.Obj ⥤ (Db p.Z.C).Obj :=
  Q.γ.c.h ⋙ (vert (Db p.Z.C) pt).enh.h ⋙ (wide).h

lemma iris_map {i j} (f : i ⟶ j) :
    (iris Q s).map f = (wide).h.map (atV (Q.γ.c.h.map f) pt) :=
  congrArg (wide).h.map ((vert _ pt).enh_h_map _)

lemma iris_path (a) :
    map (iris Q s) a = push wide (vertex pt (push Q.γ.c a)) := by
  rw [iris, Brand.map_comp,Brand.map_comp, ← push_vert]
  rfl

abbrev raw (v X) := well p ap r.a m v X s * (vertex pt (flood Q v X))⁻¹
abbrev blot (v X) := spread p m (X ⊗ₒ ap.page v s) (raw Q s v X)
end

variable (live : ap.Sees v s)
include q live

lemma raw_fits (X) :
    Fits (raw Q s v X) ((Rho).wearing (X ⊗ₒ page)) (((D).ob (pear v X)).ob pt) :=
  (well_fits q.medal.ink X live).trans ((q.floodFits v X).vertex pt).symm


lemma blot_fits (X) :
    Fits (blot Q s v X) ((Rho).wearing (X ⊗ₒ page)) ((iris Q s).obj (pear v X)) :=
  spread_fits m (raw_fits q live X)

lemma Seen.blot {f : (Rho).arr X Y} {a} (h : Seen Q v f a) :
    Across (blot Q s v X) (blot Q s v Y)
      (printWire Rho ((Rho).A.wr ((expand p m).map f) page)) ((iris Q s).map a) := by
  have b := spread_across m ((q.medal.spark v f s live).trans ((Across.vertex h pt).symm))
  have e : (expand p m).map ((Rho).A.wr f page) = (Rho).A.wr ((expand p m).map f) page :=
    (Rho).stored.move_wr ..
  rw [e] at b
  rewrite [iris_map]
  exact b

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
