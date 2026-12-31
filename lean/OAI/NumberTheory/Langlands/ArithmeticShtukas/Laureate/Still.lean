module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Listen
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Snapshot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Register
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Suffix
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Paint

/-!
# Still photography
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


open Camera

variable {G : Sweep.Grid} {s : Snapshot G r.a ap}
variable (q : King Q)


variable {i : Pixel G} (live : ap.Sees s.y (s.pixel i))
local notation "page" => s.page i
local notation "lens" => iris Q (s.pixel i)
local notation "stamp" => blot Q (s.pixel i) s.y

omit [Probe.PricingAPI] in
lemma load_mark (s : Snapshot G r.a ap) (i : Pixel G) (X) :
    trail (ap.ink r.a 1 s.y X (s.pixel i)) = sig (s.load i X) := by
  have := s.iso i X
  rw [trail_eq]
  rfl

omit [Probe.PricingAPI] in
lemma letter_mark (s : Snapshot G r.a ap) (i : Pixel G) :
    sig (s.lettering i) = up x.Ws (s.page i) * sig (s.load i (tUnit _)) := by
  rw [up,neutral,← sig_trans]
  apply congrArg; ext; rfl

variable [S.Pulls] [U.CI] [InkLaw]
include q live

lemma King.strung (X) :
    Strung (pigment p) (s.fee i) (Q.c.j.h ⋙ lens) (X ⊗ₒ page) (s.source X)
      (sig (s.load i X)) (stamp X) := by
  rw [← load_mark]
  intro M Y D g f h
  exact q.register live h

lemma King.listen {D : r.a.D.Obj}
    {f : s.meter ⟶ D} {g : x.Ws.arr page Y}
    (h : (feeTint x).Reads (s.lettering i) g ((s.fee i).map f)) :
    Flash (listen Q s.y (s.pixel i)) (printWire Rho ((pigment p).map g))
      ((lens).map (Q.c.j.h.map f)) := by
  have b : Flash (sig (s.lettering i)) (printWire x.Ws g) ((s.fee i).map f) :=
    (dot (T := feeTint x) _).mpr h
  rw [letter_mark, up,neutral_symm] at b
  rw [Laureate.listen, up,neutral_symm]
  exact (q.strung live (tUnit _)).left (tLUnit page) (fun _ => g) (fun _ => f) b

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
