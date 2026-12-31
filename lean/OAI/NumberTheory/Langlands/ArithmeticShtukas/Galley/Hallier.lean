module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Collar

/-!
# Realizing the winch from a collar
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
    {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S} {A : Dock z F L}

variable {N : Layout S} {D : Dock z F N}

variable {σ : Type} [Fintype σ] {d : σ → ℕ}
    {a : Aperture z F d} {m n : S.Move} {w : Winch z F L N}
    {r : Press.Recipe x.Ws x.Ws}

variable [S.Pulls] [U.CI] [Db.Law] [PricingAPI] [PrismLaw] [InkLaw] [Rollout.Tools]
open Limits

theorem Dock.Open.isZero_cell (o : A.Open) (v) (X) (hz : x.Ws.rank X = 0) :
    IsZero (A.cell v X) := by
  have e : aid (x.Ws.F X) = 0 := len_faithful _ _ ((x.Ws.len_eq X).trans hz)
  have h := o.parcel_add v (Stored.supports_aid _ _ X) (Stored.supports_aid _ _ X)
  rw [o.parcel_id, show aid (x.Ws.F X) + aid (x.Ws.F X) = _ from
    (congrArg (· + aid _) e).trans (zero_add _), o.parcel_id] at h
  exact (IsZero.iff_id_eq_zero _).mpr (add_left_cancel (h.symm.trans (add_zero _).symm))

namespace Winch.Clear

variable (b : w.Clear A D)

include b in
theorem works_zero (hw : w.weight = 0) :
    w.Works A D (w.raise A D) := by
  have t (v X) : IsZero (w.load D v X) := by
    apply b.starboard.isZero_cell
    have e : x.Ws.rank (w.wire X) = x.Ws.rank X * w.weight := by
      cases w with
      | boost => exact (mul_one _).symm
      | lay | insert => exact x.Ws.port.rank_tensor _ _
    rw [e, hw, mul_zero]
  open scoped ZeroObject in
  let f : Enh A.D D.D := 0
  have u X : IsZero (f.ob X) :=
    Functor.map_isZero (vert D.D X).h (isZero_zero _)
  exact Classical.epsilon_spec (p := w.Works A D)
    ⟨⟨f, fun v X => ((u _).iso (t v X)).hom⟩, fun e => (e.ne' hw).elim,
      fun _ => u, fun v X => Iso.isIso_hom _, fun _ => (t _ _).eq_of_tgt _ _⟩

include b in
theorem works [SealLaw] [ComparisonAPI]
    (c : w.Collar a m n r) (law : r.Lawful) (scale : r.Measures w.weight)
    (h : (w.inlet a).Inked A m) (k : a.Inked D n) :
    w.Works A D (w.raise A D) := by
  rcases w.weight_nonneg.eq_or_lt with e|hp
  · exact b.works_zero e.symm
  let i := r.dye law
  let j := (r.stir.post (shape ℚ d)).comp ((w.inlet a).lamp A m)
  let d' := a.lamp D n
  obtain ⟨l, -⟩ := c.aligned i h k
  obtain ⟨e, he⟩ := Course.exists_runs h.opens.cover
  obtain ⟨f, run, _, ⟨t⟩⟩ := Dock.board (r := w.weight) (p := D.price ∘ w.forward)
    (j := DMap.mk j) (d := DMap.mk d') (X := w.batch D)
    b.port.ready
    (fun _ hz => (b.starboard.ready.complete D.mode (w.safe hz)).mono b.le)
    (fun _ => e.complete x.good A.mode) (fun _ hz => outlet k he hz)
    (by rw [mul_one]; exact inlet_runs i h he hp scale)
    ⟨A.batch.postIso (DMap.hMk j) ≪≫ l ≪≫ (w.batch D).postIso (DMap.hMk d').symm⟩
  exact Classical.epsilon_spec (p := w.Works A D)
    ⟨⟨f.rep, fun v X => t.hom.app ⟨v, X⟩⟩,
      fun _ => (DMap.mk_rep f).symm ▸ run, fun e => (hp.ne' e).elim,
      fun v X => Iso.isIso_hom (DG.Graph.Rep.isoAt t ⟨v, X⟩),
      t.hom.naturality⟩

end Winch.Clear

namespace Winch.Collar

variable (c : w.Collar a 1 1 r)

/-- Full-bay compatibility with payload wires. -/
def Handles : Prop :=
  ∀ v {X Y} (f : x.Ws.arr X Y) t, (w.inlet a).Sees v t →
    x.Ws.A.wr (w.take f) _ ≫ₐ c.zip v Y t =
      c.zip v X t ≫ₐ r.map (x.Ws.A.wr f _)

omit [U.CI] [PricingAPI] [PrismLaw] [InkLaw] in
theorem labels (s : c.Handles) (h : (w.inlet a).Inked A 1)
    (k : a.Inked D 1) (v) {X Y} (p : Parcel L X Y) :
    a.Sticker D 1 (w.word v) (D.send (w.turn (p.arrow v))) (w.take p.arr) := by
  intro t e
  have g := (w.sees a v t).mpr e
  have z := (w.inlet a).stroke_parcel (bay_one L) _ p (Aperture.fits_live h.opens g)
  have l : a.stroke 1 (w.turn (p.arrow v)) t = x.Ws.A.wr (w.take p.arr) _ := by
    apply (c.iso v Y t g).cancel_right.mp
    rw [c.turn _ t g g, s v _ t g, ← z]
    erw [x.Ws.stored.move_one]
  rw [← l]
  exact k.send _ _ e e

theorem tight [SealLaw] [ComparisonAPI] (b : w.Clear A D)
    (h : (w.inlet a).Opens A) (k : a.Opens D)
    (law : r.Lawful) (scale : r.Measures w.weight)
    (s : c.Handles) : w.Tight A D := by
  have i := h.inked b.port.ready (bay_one L)
  have j := k.inked b.starboard.ready (bay_one N)
  have work := b.works c law scale i j
  refine ⟨b, work, ?_⟩
  intro v X Y f hf
  obtain ⟨p, rfl, e⟩ := A.ship b.port.valid v hf
  rw [← (c.labels s i j v p).eq
    (j.parcel_one b.starboard.valid _ (w.stored hf)) j, ← e]
  exact work.edge (z.write F L (p.arrow v))

end Winch.Collar
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
