module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Key
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Aperture
public import OAI.NumberTheory.Langlands.Price.CompareDefs
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Edge.ColumnKit

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open DG LatticeModifications Emission PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory SSP Galley

/-! Warm sensors in dock coordinates for color calibration. -/

variable {K : Ac.{0}} [Tensor K] {Ω : Store.{0}} [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {x : Brine K Ω U} {y : Brine K Ω V}
  {z : Bow x} {t : Bow y} {F : Face} {L : Layout Ω}
  {m : Ω.Move}

abbrev bell (b : Dock z F L) := b.cell ∅ (tUnit _)

structure Bell (Λ : Type) (b : Dock z F L) where
  sink : Λ → b.D.Obj
  u : ∀ i, bell b ⟶ sink i

@[expose] def chime (b : Dock z F L) (hm : Snug L m) (f : Shelf x.W) :
    bell b ⟶ bell b :=
  b.send ((Parcel.pack hm.symm.le (coil x f)).arrow ∅)

variable {Λ : Type} {a : Dock z F L} {b : Dock t F L}

@[expose] def Bell.panel (B : Bell Λ b) (hm : Snug L m) (p : Price b.D.triCat)
    (q : b.D.Obj → ℂ) : Panel Λ (Shelf y.W) where
  C := b.D.triCat
  price := p
  y := q
  W := b.D.triCat.pack (bell b)
  J l := b.D.triCat.pack (B.sink l)
  u l := b.D.triCat.packMor (B.u l)
  play f := b.D.triCat.packMor (chime b hm f)

@[expose] def Bell.Chimes (A : Bell Λ a) (B : Bell Λ b) (η : Enh a.D b.D)
    (w : η.h.obj (bell a) ≅ bell b) : Prop :=
  ∀ l, ∃ j : η.h.obj (A.sink l) ≅ B.sink l, η.h.map (A.u l) ≫ j.hom = w.hom ≫ B.u l

/-! At a dock we want the **indicator witness** (Pattern) after
the PP confirmation. No need to normalize the indicator yet.
This Flicker is what a chooser of Bells can offer. Burst below
is what a colored contradiction argument can consume. -/

@[expose] def Bell.Flicker [Finite Λ]
    {g : Gate x.W y.W} {base : J → I} {core : Ω.Region}
    (B : Bell Λ b) (p : Prize Λ g base core) (hm : Snug L m)
    (r : Price b.D.triCat) (q : b.D.Obj → ℂ) : Prop :=
  g.Equalizes core (B.panel hm r q) → p.Pattern (B.panel hm r q)

/-- One witness in color: for every pin, a proxy in the receiving
dock, whose reading sees the distinguished entry. -/
@[expose] def Burst (b : Dock t F L) (q : b.D.Obj → ℂ)
    {C P : DGCat.{0}} (d : Enh b.D P) (u : Equiv.Perm ℕ → Enh C P) : Prop :=
  ∃ c : C.Obj, ∃ v : ℂ, v ≠ 0 ∧ ∀ σ, ∃ o : b.D.Obj,
    Nonempty ((u σ).h.obj c ≅ d.h.obj o) ∧ q o = if σ 0 = 0 then v else 0

/-! Cup of colored disagreement. -/

variable
  {g : Gate x.W y.W} {base : J → I} {core : Ω.Region}
  {C P : DGCat.{0}}

/-- A step of palette expansion lifts every unit coefficient to
a coupon on the warm cell, computing in the dock through all pins. -/
@[expose] def Spark (η : Enh a.D b.D) (w : η.h.obj (bell a) ≅ bell b)
    (p : Prize Λ g base core) (hm : Snug L m)
    (j : Enh a.D C) (d : Enh b.D P) (u : Equiv.Perm ℕ → Enh C P)
    (bond : ∀ σ, j.h ⋙ (u σ).h ≅ η.h ⋙ d.h) : Prop :=
  ∀ f : Shelf p.Z, ∃ lift : j.h.obj (bell a) ⟶ j.h.obj (bell a),
    ∀ σ,
      let e := (bond σ).app (bell a) ≪≫ d.h.mapIso w
      (u σ).h.map lift ≫ e.hom =
        e.hom ≫ d.h.map (chime b hm (p.gate.send ((p.perm σ).map f)))

omit [Serre.Available] in
private theorem low {A B D : TriCat.{0}} {F : A ⥤ D} {G : B ⥤ D}
    {p : Price A} {q : Price B} {r : Price D}
    (f : p.Display r F) (g : q.Display r G) (t : ℝ) {a : A} {b : B}
    (e : Nonempty (F.obj a ≅ G.obj b)) :
    Nonempty (F.obj (p.lower t a) ≅ G.obj (q.lower t b)) :=
  ⟨(f.lower t a).some.symm ≪≫ (r.lower_iso t e.some).some ≪≫ (g.lower t b).some⟩

theorem Spark.burst [Finite Λ] [Stable C] [Stable P]
    {A : Bell Λ a} {B : Bell Λ b}
    {η : Enh a.D b.D} {w : η.h.obj (bell a) ≅ bell b}
    {p : Prize Λ g base core} {hm : Snug L m}
    {j : Enh a.D C} {d : Enh b.D P} {u : Equiv.Perm ℕ → Enh C P}
    {bond}
    {r : Price b.D.triCat} {q : b.D.Obj → ℂ}
    (h : Spark η w p hm j d u bond)
    (hc : A.Chimes B η w)
    {pc : Price C.triCat} {pp : Price P.triCat}
    (hd : r.Display pp d.h) (hu : ∀ σ, pc.Display pp (u σ).h)
    (pattern : p.Pattern (B.panel hm r q)) :
    Burst b q d u := by
  obtain ⟨v,hv,pat⟩ := pattern
  choose s hs using fun l => h (p.z l)
  choose y hy using hc
  let x := Edge.charge C.triCat (fun l => s l ≫ j.h.map (A.u l))
  refine ⟨pc.lower (1/2) x, v, hv, fun σ => ⟨(B.panel hm r q).low (p.color σ), ?_, pat σ⟩⟩
  let t := fun l => chime b hm (p.color σ l)
  apply low (hu σ) hd
  refine Edge.cast_column (D := a.D.triCat)
    (hu σ).exact hd.exact (bond σ) A.u B.u s t
    (d.h.mapIso w) (fun l => d.h.mapIso (y l)) (fun l => ?_) (fun l => hs l σ)
  change d.h.map (η.h.map (A.u l)) ≫ d.h.map _ = d.h.map _ ≫ d.h.map _
  rw [← d.h.map_comp, ← d.h.map_comp, hy]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch
