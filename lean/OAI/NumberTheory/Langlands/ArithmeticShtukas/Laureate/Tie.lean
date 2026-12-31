module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Gala

/-!
# Tying the spectator at a big cell
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp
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

local notation "rim" => outer Q e k

/-- A calibrated lift of the colored arrow on a big cell. -/
def Seen (Q : Pot (castle r W R t a u)) (v)
    (f : (Rho).arr X Y) (a : pearl Q v X ⟶ pearl Q v Y) : Prop :=
  Across (flood Q v X) (flood Q v Y) (Q.γ.c.h.map a) (u.act v f)

/-- Calibrated tie, identifying a reel on a cell. -/
def Tie (c : Q.Cycle) (e : Stock.Tandem (warehouse p)) (k : Ties p L d z F)
    (τ : Sight Q) (v : z.Y F L) (X Z : x.Spool) (pt : Brand Q.c.C.Obj) : Prop :=
  Fits pt (c e ((rainbow p).on Z) (pearl Q v X)) (pearl Q v (Z ⊗ₒ X)) ∧
    push Q.γ.c pt = τ Z (pearl Q v X) * outer Q e k Z v X

include q g₀

lemma Prism.face [PrismLaw] (v X)
    {f : (Rho).arr Z Z'} :
    Across
      ((τ Z (pear v X) * rim Z v X) * flood Q v (Z ⊗ₒ X))
      ((τ Z' (pear v X) * rim Z' v X) * flood Q v (Z' ⊗ₒ X))
      ((D).h.map ((c e).map (f : Mor ((Rho).on Z) ((Rho).on Z')) (𝟙 (pear v X))))
      (u.act v ((Rho).A.wr ((Rho).stored.move e.l f) X)) := by
  unfold outer
  simp only [mul_assoc,inv_mul_cancel,mul_one]
  obtain ⟨β,h⟩ := gleam Rho e f
  exact (g₀.left h (pear v X)).trans
    ((natural_vertex (post2 _ β) (q.floodFits v X)).trans
      (g₀.opal.face (fragrant q.medal.ink q.medal.spark) h v X))


lemma Prism.acts [PrismLaw] {v} {i j} (h : Tie c e k τ v X Z i)
    (h' : Tie c e k τ v X Z' j) (f : (Rho).arr Z Z') :
    ∃ w, Seen Q v ((Rho).A.wr ((Rho).stored.move e.l f) X) w ∧
      Across i j ((c e).map (f : Mor ((Rho).on Z) ((Rho).on Z')) (𝟙 (pear v X))) w := by
  obtain ⟨w,a⟩ := h.1.reach h'.1
    ((c e).map (f : Mor ((Rho).on Z) ((Rho).on Z')) (𝟙 (pear v X)))
  refine ⟨w,?_,a⟩
  have b := g₀.face q v X (f := f)
  rw [← h.2, ← h'.2] at b
  simpa only [Seen, inv_mul_cancel_left] using! (a.push D).symm.trans b

lemma Prism.horiz [PrismLaw] (v X) (f : (Rho).arr Z Z') :
    ∃ w, Seen Q v ((Rho).A.wr ((Rho).stored.move e.l f) X) w := by
  obtain ⟨_,a⟩ := g₀.lift Z v X
  obtain ⟨_,b⟩ := g₀.lift Z' v X
  obtain ⟨_,c,_⟩ := g₀.acts q a b f
  exact ⟨_,c⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
