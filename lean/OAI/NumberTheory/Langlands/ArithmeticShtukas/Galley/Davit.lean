module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Aperture.Moonbeam
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Boarding
import OAI.NumberTheory.Langlands.Probe.Show
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Recovering and lifting at a bay
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S}
variable [Db.Law]
open Brine

theorem Brine.dye_injective (V W : x.Spool) :
    Function.Injective (dye (V := V) (W := W)) := by
  intro f g e
  exact (Db.seed x.E).faithful (X := x.Ws.F V) (Y := x.Ws.F W) e

namespace Aperture

variable {σ : Type} [Fintype σ] {d : σ → ℕ}
    (a : Aperture z F d) (b : Dock z F L) (m : S.Move)

abbrev signal (u : z.Cell F L) {t t' : Line ℚ d} (k : t ⟶ t') :=
  x.Ws.F.map (u.X ◁ₐ a.tick u.y k)

variable {a b m} [S.Pulls]

theorem Inked.natural (h : a.Inked b 1) (hm : Bay L m) : (a.log m L).Natural := by
  intro u v e t t' k p q r s
  let f := Bow.read e
  suffices a.signal u k ≫ₐ a.stroke m f t' = a.stroke m f t ≫ₐ a.signal v k by
    have g := congrArg dye this
    rw [dye_seq, dye_seq] at g
    exact g
  apply x.Ws.stored.move_injective (U.std m)
  unfold signal
  dsimp only
  rw [Stored.move_seq, Stored.move_seq, Stored.move_passive, Stored.move_passive,
    a.restore hm f (fits_live h.opens q) (fits_live h.opens s),
    a.restore hm f (fits_live h.opens p) (fits_live h.opens r)]
  apply dye_injective
  rw [dye_seq, dye_seq]
  exact h.mirror.natural e k p q r s

variable (x d m) in
abbrev davit := (x.haul m).stir.post (shape ℚ d)

omit [S.Pulls] in
theorem draft_comm {V W : x.Spool} {f g : x.Ws.arr V W}
    (e : x.Ws.stored.move (U.std m) f = g) :
    dye g ≫ ((x.draft m).cmp W).hom =
      ((x.draft m).cmp V).hom ≫ (x.haul m).stir.h.map (dye f) :=
  e ▸ (x.draft m).comm f

/-- Recover uncompressed readings. -/
theorem recover (o : a.Opens b) (hm : Bay L m)
    {X : (z.plate F L).graph.Rep (x.metal.probe d).Obj}
    {p : Badge (a.log m L) X} (h : Mirror p) :
    Mirror (R := a.log 1 L) (X := X.post (davit x d m).h)
      (fun u t => ((x.draft m).cmp _).hom ≫ (x.haul m).stir.h.map (p u t)) := by
  refine (h.post (x.haul m).stir).adjust (R' := a.log 1 L) (fun _ _ e => e)
    (fun u t => ((x.draft m).cmp (a.row u t)).hom)
    (fun _ _ _ => Iso.isIso_hom _) ?_ ?_
  · intro u t t' k _ _
    exact draft_comm (Stored.move_passive _ _ (u.X ◁ₐ a.tick u.y k))
  · intro u v e t s r
    exact draft_comm (a.restore hm (Bow.read e) (fits_live o s) (fits_live o r))

namespace Inked

variable [PrismLaw] (h : a.Inked b 1) (g : x.metal.Good) (hm : Bay L m)
include h g hm

private theorem draws :
    ∃ X : (z.plate F L).graph.Rep (x.metal.probe d).Obj,
      (x.metal.portrait d).Draws (a.log m L) X ∧
      Nonempty (b.batch.post (a.light b 1).h ≅ X.post (DMap.mk (davit x d m)).h) := by
  have prism := PrismLaw.clean d g
  let y := h.mirror.frame
  obtain ⟨X, w⟩ := prism.draws (log_positive h.opens m) (h.natural hm)
    (fun i => ⟨_, ⟨⟨(y.vertex i).iso, (y.vertex i).naturality⟩⟩⟩)
  obtain ⟨_, p, _⟩ := Mirror.fromFrame w.some
  obtain ⟨e, _⟩ := h.mirror.align (recover h.opens hm p) g (log_positive h.opens 1)
  exact ⟨X, w, ⟨e ≪≫ X.postIso (DMap.hMk _).symm⟩⟩

variable [SealLaw] [PricingAPI] [ComparisonAPI] (r : b.Ready)
include r

theorem raise : a.Inked b m := by
  obtain ⟨X, w, n⟩ := h.draws g hm
  obtain ⟨c, t⟩ := Course.exists_runs h.opens.cover
  obtain ⟨j, _, e, ⟨i⟩⟩ := Dock.board (r := 1) r
    (fun _ => c.complete g b.mode) (fun _ => c.complete g b.mode)
    (fun _ => c.shows_post g g (x.shows_haul m))
    (by rw [one_mul]; exact c.runs g t h.shines) n
  obtain ⟨_, p, _⟩ := Mirror.fromFrame (w.some.ofIso (DG.Graph.Rep.isoPost i _))
  refine start_from h.opens (j := j) ?_ p
  intro w hw k
  refine ⟨fun _ => ?_⟩
  have l : (DMap.mk (davit x d m)).Shows
      (x.metal.tariff g d w) (x.metal.tariff g d w) 1 := by
    unfold davit
    rw [← DMap.diag_mk]
    exact shows_diag d g.complete g.complete (x.shows_haul m) hw
  apply DMap.shows_of_trans l
  rw [e, one_mul]
  exact (h.shines hw k).shows g

theorem paid : Nonempty (a.Ticket b m) := by
  have v := h.raise g hm r
  obtain ⟨i, e⟩ := (recover h.opens hm v.mirror).align h.mirror g (log_positive h.opens 1)
  let G := (davit x d m).comp (a.lamp b m)
  let l : b.batch.post G.h ≅ b.batch.post (a.lamp b 1).h :=
    DG.Graph.Rep.isoMk (fun u => DG.Graph.Rep.isoAt i u) (by
      intro u v f
      change ((davit x d m).comp (a.lamp b m)).h.map _ ≫ _ = _
      rw [DGCat.Obj.comp_h_map]
      exact i.hom.naturality f)
  obtain ⟨c, t⟩ := Course.exists_runs h.opens.cover
  have k : b.Runs (c.price d g) 1 (DMap.mk (a.lamp b 1)) := by
    rw [lamp, DMap.mk_rep]
    exact c.runs g t h.shines
  have n : b.Runs (c.price d g) (1*1) (DMap.mk G) := by
    unfold G
    rw [DMap.mk_comp, lamp, DMap.mk_rep]
    exact fun _ hw => (c.runs g t v.shines hw).trans (c.shows_post g g (x.shows_haul m) hw)
  obtain ⟨j, e'⟩ := Dock.compare r (fun _ => c.complete g b.mode) n k l
  refine ⟨⟨j, ?_⟩⟩
  intro y V u live
  have eq : atV j.hom (b.cell y V) = i.hom.app ⟨y, V⟩ := e' ⟨y, V⟩
  rw [← Category.assoc, eq]
  exact e ⟨y, V⟩ u live

end Inked
end Aperture
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

