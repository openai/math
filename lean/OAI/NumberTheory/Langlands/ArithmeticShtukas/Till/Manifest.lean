module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Winch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Dock
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Luff
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Beam.Lodge
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.WinchCost
import OAI.NumberTheory.Langlands.Price.Complete

/-!
# Bare carriage

A bare Leg out of coefficients, whether or not dressed, is priced
boundedly. On bare cargo (pure inputs) we can read what cell it
delivers. Its word determines home membership. A snapshot of the
cell at any seeing tick is pure.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Till

open DG _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe
open Galley Brine Podium Mountain
open scoped Ac

section
variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I}
  [Serre.Available.{0}] {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S}
  {A : Dock z F L} [Db.Law]

def Lands (A : Dock z F L) (v : z.Y F L) (X : A.D.Obj) : Prop :=
  ∃ W, Nonempty (X ≅ A.cell v W)

variable {v : z.Y F L} {l : Luff z F L}
  {f : A.D.Obj ⥤ A.D.Obj}
  {D : x.C.Obj ⥤ A.D.Obj}
  {σ : Type} [Fintype σ] {d : σ → ℕ} {a : Aperture z F d} {m : S.Move}

theorem lands
    (e : D ≅ (l.send A).h ⋙ f) (h : l.Tight A)
    (costume : ∀ W, Lands A l.v (f.obj (A.cell l.v W)))
    (X : x.C.Obj) (b : x.metal.price.Icc 0 0 X) :
    Lands A l.v (D.obj X) := by
  let x₀ : x.metal.price.heart (-1 / 2) :=
    ⟨X, b.1 (by norm_num), Cuts.low_mono _ b.2 (by norm_num)⟩
  obtain ⟨Y, ⟨j⟩⟩ := x.Ws.hit_heart x₀
  let j' := (l.send A).h.mapIso j.symm ≪≫ h.grip Y
  obtain ⟨W, ⟨i⟩⟩ := costume (l.V ⊗ₒ Y)
  exact ⟨W, ⟨e.app X ≪≫ f.mapIso j' ≪≫ i⟩⟩

theorem Lands.snap {t X} (h : Lands A v X) (p : a.Inked A m) (ht : a.Sees v t) :
    x.metal.price.Icc 0 0 ((a.snapshot A m t).obj X) := by
  obtain ⟨W, ⟨j⟩⟩ := h
  have := p.iso v W t ht
  let i := asIso (a.ink A m v W t) ≪≫ (a.snapshot A m t).mapIso j.symm
  have b := x.Ws.wearing_pure (W ⊗ₒ a.page v t)
  exact ⟨fun _ q => Cuts.high_iso _ (b.1 q) i, Cuts.low_iso _ b.2 i⟩

-- The bound is valid even without purity.
theorem bounded [WinchLaw] [S.Pulls] [U.CI] (p : F → ℂ)
    (e : D ≅ (l.send A).h ⋙ f) (h : l.Tight A)
    (b : (A.price p).MapBounded (A.price p) f) :
    x.metal.price.MapBounded (A.price p) D :=
  ((h.bounded p).trans b).of_iso e.symm

end

theorem Lands.home {K : Ac} [Tensor K] {S : Store} {r : S.Routes} [Serre.Available.{0}]
    {o : Room K r} {F : Face} {L : Layout S} {v : o.bow.Y F L}
    {X} (h : Lands (o.dock F L) v X) (b : Beam F) {t} (w : v.width = b.width (-t)) :
    X ∈ b.home (o.years L) o.U o.recd t := by
  obtain ⟨W, ⟨j⟩⟩ := h
  exact ⟨(o.bow.name F L ⟨v, W⟩).1, w, ⟨j⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Till
