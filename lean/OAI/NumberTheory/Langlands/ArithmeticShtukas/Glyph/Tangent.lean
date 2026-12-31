module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph.Sharp
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Arrival
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph

open _root_.CategoryTheory UpperHalfPlane ArithmeticGeometry.Langlands.Slot LatticeModifications Sweep Replay DG
open Laureate Galley Supply

/-! ## Tangency in the probe plane

A left-axis slice display on the silver side refills the color
side using the crown-upgrade property. The slice commutes
as a DMap and is bounded on the upper venue (thanks to
arrival at a single route).
-/

open Probe

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {ι J : Type}
  {U : UFrame ι} {V : UFrame J} [Serre.Available.{0}]
  {x : Brine K S U} {y : Brine K S V}
  {z : Galley.Bow x} {w : Galley.Bow y} {F : Face} {L : Galley.Layout S}
  {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → ι} {core : S.Region} {Λ : Type}
  {p : SSP.Prize Λ g base core}

/-- Extrapolation across the pin upgrade (consumes Carousel). -/
@[expose] def Refill (c : Laureate.Cup r) : Prop :=
  ∀ {D : DGCat.{0}} [Stable D] {P : Price D.triCat}, P.Complete →
  ∀ {j : c.P ⟶ D} {t : Zone F},
    (c.priceP t).MapBounded P j.h →
    (DMap.mk c.d ≫ j).Shows (r.o.price t) P 1 →
    j.Shows (c.priceP t) P 1

theorem bell_display [Db.Law] (p : SSP.Prize Λ g base core) (i) :
    (gold p).Display (silver y) (Vat.bell p i).h :=
  letI := p.sound
  Pace.one.mp (Pace.of_shows ((Vat.pinFit p i).shows one_pos
    (fun _ => by rw [one_mul]; exact (p.pin.rank _).symm)))

variable [Db.Law] {E : Type} [Fintype E] {d : ℕ} {e : E → ℕ}
  {c : Crown p r (Sum.elim (Probe.one d) e)}
  {f : Hall.Leg r.pier (turret p (Sum.elim (Probe.one d) e)).toPier}

omit [Serre.Available] [Db.Law] in
private theorem mk_show {A B : DGCat.{0}} [Stable A] [Stable B]
    {P : Price A.triCat} {Q : Price B.triCat} {h : Enh A B}
    (k : P.Display Q h.h) : (DMap.mk h).Shows P Q 1 :=
  DMap.shows_one.mpr (k.of_iso (DMap.hMk h).symm)

variable [PricingAPI]

/-- Silver slice along the one-coordinate direction. -/
@[expose] def Tangent (cp : Currency p)
    (f : Hall.Leg r.pier (turret p (Sum.elim (Probe.one d) e)).toPier) : Prop :=
  ∀ t : ℍ, 1 ≤ t.im →
    (sl (C := r.o.D) (DMap.mk f.o)).Shows (r.o.price (hue F t))
      (cp.pinPrice (one d) (here t)) 1

/-- Same on the color venue. -/
@[expose] def Colored (cp : Currency p)
    (c : Crown p r (Sum.elim (Probe.one d) e)) : Prop :=
  ∀ t : ℍ, 1 ≤ t.im →
    (sl (DMap.mk c.γ.c)).Shows (c.cup.priceC (hue F t))
      (cp.colorPrice (one d) (here t)) 1

theorem refill [ComparisonAPI] {cp : Currency p}
    (hf : (c.pass f).Fits) (clear : c.cup.Clear)
    (fills : Refill c.cup) (tan : Tangent cp f)
    {u} (hu : u ∈ upper) {v}
    (arrives : (c.cup.priceP v).Display
      (cp.pinPrice (Sum.elim (one d) e) u) c.γ.p.h) :
    Colored cp c := by
  let Q : {q : Price (Db y.W.C).triCat // q.Complete} := ⟨silver y,cp.pin⟩
  let R : {q : Price (Db p.Z.C).triCat // q.Complete} := ⟨gold p,cp.color⟩
  intro t ht
  have pin : (sl (DMap.mk c.γ.p)).Shows (c.cup.priceP (hue F t))
      (price (one d) Q (here t)) 1 := by
    refine fills ((model _ Q).complete _) ?_ ?_
    · exact sl_bound (clear.closeP _ _) hu (here_mem t) (mk_show arrives)
    · refine sl_across (Q := Q) (j := DMap.mk (Db y.W.C).eta) ?_ ?_ (here_mem t) (tan t ht)
      · rw [DMap.diag_mk, ← DMap.mk_comp, ← DMap.mk_comp]
        exact DMap.mk_eq.mpr ⟨hf.mint.iso.symm⟩
      · apply mk_show
        rw [DGCat.eta_h]
        exact .refl _
  refine sl_down (Q := R) (j := DMap.mk (Vat.bell p 1)) ?_
    (mk_show (clear.pin _ 1)) (mk_show (bell_display p 1)) (here_mem t) pin
  rw [DMap.diag_mk, ← DMap.mk_comp, ← DMap.mk_comp]
  exact DMap.mk_eq.mpr ⟨(hf.yellow 1).iso.symm⟩

omit [Fintype E]
theorem mono_sharp (c : Crown p r (Sum.elim (one d) e)) {cp : Currency p}
    (h : Tangent cp f) :
    Sharp d (pin r.o (typeface c f).N).slot :=
  sharp_of_slice (B := r.o.D) (f := f.o)
    (P := fun t => r.o.price (fun _ => t)) (Q := ⟨silver y,cp.pin⟩)
    (fun t ht => by rw [← hue_safe (F := F) ht]; exact h t ht)
    (Db.integral _) (stock_split _)

theorem color_sharp (f : Hall.Leg r.pier (turret p (Sum.elim (one d) e)).toPier)
    {cp : Currency p} (h : Colored cp c) :
    Sharp d (typeface c f).C :=
  letI := p.sound
  sharp_of_slice (f := c.γ.c)
    (Q := ⟨gold p,cp.color⟩) h (Db.integral _) (stock_split _)

theorem drives_of_color {cp : Currency p} (h : Colored cp c)
    {G : Grid} (le : d ≤ G.d) (n : S.Move) :
    Camera.Driven G (screen c f n) := by
  refine drives (B := c.cup.C) (Q := ⟨gold p,cp.color⟩) le (h I le_rfl)
    (expandDisplay p n) ?_
  intro u
  change Nonempty ((pic c.γ.c u).h ⋙ _ ≅ c.see _ _)
  unfold pic
  rw [DGCat.Obj.comp_h]
  exact ⟨Functor.associator ..⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glyph
