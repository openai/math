module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Wheel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Facet
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Chart.Lines
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Basis.Breadth
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Cure

/-!
# Roll over big plate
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

variable {q : King Q} {s : Playbill (c e)} {b₀ : Fringe Q} (h : Coach q k s b₀)
variable {l : Layer Q}

abbrev pearl (Q : Pot (castle r W R t a u)) (v X) :=
  Q.c.j.h.obj (r.a.cell v X)

local notation "pear" => pearl Q
local notation "D" => Q.γ.c

lemma King.floodFits (q : King Q) (v X) :
    Fits (flood Q v X) ((D).ob (pear v X)) (gem p ap r.a m v X) :=
  by with_unfolding_all exact q.fuel.small.fits.vertex (r.a.cell v X)

lemma King.drenched (q : King Q) {i j} (g : (z.plate F L).edge i j) :
    Across (flood Q i.y i.X) (flood Q j.y j.X) ((D).h.map (Q.c.j.h.map (r.a.batch.map g)))
      ((sky p ap r.a m).h.map (r.a.batch.map g)) := by
  have h := vertex_natural q.fuel.small.fits (r.a.batch.map g)
  erw [DGCat.Obj.comp_h_map] at h
  with_unfolding_all exact h

/-- From displayed post-action to the big cell. -/
abbrev outer (Q : Pot (castle r W R t a u)) (e : Stock.Tandem (warehouse p))
    (k : Ties p L d z F) (Z v X) :=
  push (light (rainbow p) e d Z) (flood Q v X) *
    k Z v X * (flood Q v (Z ⊗ₒ X))⁻¹

variable (rl : Rolls k s b₀ l)
local notation "rim" => outer Q e k
local notation "sid" => slid e q.medal.royal.snug
include h
lemma Coach.outerFits (Z v X) :
    Fits (rim Z v X) ((Lft Z).ob ((D).ob (pear v X))) ((D).ob (pear v (Z ⊗ₒ X))) :=
  (((q.floodFits ..).push _).trans (h.opal.fits ..)).trans (q.floodFits ..).symm

include rl

omit [Probe.PricingAPI] h in
lemma smallRim (Z iX) :
    vertex (Q.t.rep.obj iX) (l Z) * rim Z (t iX.y) iX.X = push D (b₀ Z iX) := by
  rw [(rl Z).key iX]
  let ff := flood Q (t iX.y)
  let psh := push (Lft Z)
  let k' := k Z (t iX.y) iX.X
  change push D (b₀ Z iX) * (ff (Z ⊗ₒ iX.X) * k'⁻¹) * psh (ff iX.X)⁻¹ *
    (psh (ff iX.X) * k' * (ff (Z ⊗ₒ iX.X))⁻¹) = _
  rw [map_inv]
  group

variable [S.Pulls] [PIT.Rollout.Tools] [PrismLaw]

omit rl in
lemma Coach.outerEdge (Z) {i j} (g : (z.plate F L).edge i j) :
    Across (rim Z i.y i.X) (rim Z j.y j.X)
      ((Lft Z).h.map ((D).h.map (Q.c.j.h.map (r.a.batch.map g))))
      ((D).h.map (Q.c.j.h.map (r.a.batch.map (sid Z g)))) :=
  (((q.drenched g).push (Lft Z)).trans
    (h.opal.slid (fragrant q.medal.ink q.medal.spark) q.medal.royal.snug g Z)).trans
    (q.drenched (sid Z g)).symm

variable [Price.Brody]

/-- Extend from small to big: breadth bootstraps pointwise
lifting of the `rim` path. The big path is natural after
display (`outerEdge`). The lifts over small vertices are the
original selvedge data (`smallRim`). -/
theorem Coach.lifts (Z v X) :
    ∃ p, Fits p ((s.act Z).ob (pear v X)) (pear v (Z ⊗ₒ X)) ∧
      push D p = vertex (pear v X) (l Z) * rim Z v X := by
  let w : (z.plate F L).graph.Rep Q.c.C.Obj :=
    ⟨fun i => pear i.y (Z ⊗ₒ i.X),fun g => Q.c.j.h.map (r.a.batch.map (sid Z g))⟩
  have path : Path (r.a.batch.post ((D).comp ((s.act Z).comp Q.c.j)).h)
      (w.post (D).h) (fun i => vertex (pear i.y i.X) (l Z) * rim Z i.y i.X) := by
    rw [nest,nest]
    have v := Path.vertex (rl Z).fits (r.a.batch.post Q.c.j.h)
    rw [nest,nest] at v
    exact v.trans ⟨fun i => by with_unfolding_all exact h.outerFits Z i.y i.X, fun g => h.outerEdge Z g⟩
  obtain ⟨p,w,z⟩ := q.fuel.helm.anchored.breadth q.fuel.clear.color.rich a.color.rich
    q.medal.booth.basis (fun i => ⟨t i.y,i.X⟩) (fun _ => rfl)
    ((Speed.one.mpr q.fuel.clear.plain).pre (h.speed Z))
    q.fuel.cured.speed path (fun i => ⟨b₀ Z i,by with_unfolding_all exact h.hem.fits Z i,(smallRim rl Z i).symm⟩)
  exact ⟨p _,by with_unfolding_all exact w.fits ⟨v,X⟩,z ⟨v,X⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
