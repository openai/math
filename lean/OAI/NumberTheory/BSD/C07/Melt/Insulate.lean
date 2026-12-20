module

public import OAI.NumberTheory.BSD.C07.Melt.Airlock.Spec
public import OAI.NumberTheory.ShaFiniteness.Flags.Maps

import OAI.NumberTheory.ShaFiniteness.Flags.Push
import OAI.NumberTheory.BSD.C07.Melt.Frost
import OAI.NumberTheory.BSD.C07.Melt.Cell
import OAI.NumberTheory.BSD.C14.Register.BlockEmbed
import OAI.NumberTheory.BSD.C04.Packet.Point
import OAI.NumberTheory.BSD.C03.RegularOps

/-!
# Lattice support for crossed measurements

Insulation protects packet prefixes from projectors inserted based on tail
events. Also some transport lemmas for embedding lattices of events into
larger ones, as in tensoring.
-/

@[expose] public section

set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C07.Trial

open ShaFiniteness Stage Obj HeckeWeil.AR OrderDual
open scoped HeckeWeil.AR.DualLen

variable {G L M : Type*} [RankLat L] [RankLat M] {s : Set L} {x : L}
  {f : L → M} {r : ℝ}

/-- Tail cells preserve x. -/
def Insulates (s : Set L) (x : L) : Prop :=
  ∀ p : Cell L, p.yes ∈ closure (hull s : Set L) →
    p.no ∈ closure (hull s : Set L) → p.Preserves x

theorem Insulates.subset {s' : Set L} (h : Insulates s x) (le : s' ⊆ s) :
    Insulates s' x :=
  fun p y n => h p (closure_mono (hull_mono le) y) (closure_mono (hull_mono le) n)

theorem FlatSpec.insulates (h : FlatSpec f s) (hx : x ∈ s) : Insulates s x :=
  fun _ y n => (h.id.finish continuous_id).preserves (.base y) (.base n)
    (.base (subset_closure (mem_hull.mpr (.base hx))))

theorem Gen.stable {P : Panel L G} (hx : Gen s x) (h : ∀ y ∈ s, P.Stable y) :
    P.Stable x := by
  induction hx with
  | bot => exact P.stable_bot
  | top => exact P.stable_top
  | base hx => exact h _ hx
  | inf _ _ ih jh => exact ih.inf jh
  | sup _ _ ih jh => exact ih.sup jh

theorem insulates_pkt [Infinite G] {P : Panel L G}
    (h : ∀ y ∈ s, P.Stable y) (g d) : Insulates s (P.pkt g d) := by
  have k : closure (hull s : Set L) ⊆ {x | P.Stable x} :=
    closure_minimal (fun _ hx => (mem_hull.mp hx).stable h) P.isClosed_stable
  intro p y n
  rw [Cell.Preserves, ← Panel.Stable.pkt_inf_sup (k y) (k n), p.sup_eq_top, inf_top_eq]

private lemma spread (e : Embed r f) (P : Panel L G) : P.Spread f r where
  mono := e.mono
  map_len := e.len_eq
  top := e.top
  bot := e.toGrade.bot
  spans u d h := by
    rw [← e.top, ← P.span h.ge, Finset.sup_eq_iSup, Finset.sup_eq_iSup]
    simp only [e.map_iSup]

theorem insulates_image_pkt [Infinite G] (e : Embed r f) (P : Panel L G)
    {t : Set M} (h : ∀ x ∈ t, ∃ y, P.Stable y ∧ f y = x) (g d) :
    Insulates t (f (P.pkt g d)) := by
  refine insulates_pkt (P := (spread e P).panel) ?_ g d
  intro x hx
  obtain ⟨_,hy,rfl⟩ := h x hx
  exact (spread e P).stable hy

theorem Insulates.primal {p : Cell L} {t : Set Lᵒᵈ} {z : Lᵒᵈ}
    (h : Insulates t z) (y : toDual p.yes ∈ closure (hull t : Set Lᵒᵈ))
    (n : toDual p.no ∈ closure (hull t : Set Lᵒᵈ)) :
    p.Preserves (ofDual z) :=
  (p.dual_preserves z).mp (h p.dual n y)

theorem Insulates.guard {A : AC} [A.Tensor] {v : A.Place} {t : ℝ} {X : A.Bundle}
    {c : Cell X.Cut} {u : v.R t X ⟶ₒ v.R t X} {s : Set X.DCut} {x : X.DCut}
    (h : Insulates s x) (y : toDual c.yes ∈ closure (hull s : Set X.DCut))
    (n : toDual c.no ∈ closure (hull s : Set X.DCut))
    (hu : v.Sync t _ _ c.proj u) :
    Guard v t _ u x :=
  Hom.dmap_le_iff_le_dcomap.mpr (hu.respect (Cell.preserves_iff_stable.mp (h.primal y n)))


/-! ## Transfer -/

theorem scales_of_embed (h : Embed r f) : Scales f r :=
  ⟨h.mono, h.len_eq, h.toGrade.bot, h.top⟩

theorem FlatSpec.image_embed (h : FlatSpec _root_.id s) (e : Embed r f) :
    FlatSpec _root_.id (f '' s) :=
  transfer ⟨h.distrib, fun _ _ => e.inf .., fun _ _ => e.sup ..⟩ (scales_of_embed e)

/-! ## Diagonal tests -/

variable {B B' : Box} {slot : Box → L} {slot' : Box → M}
  {rect : G → ℝ → ℝ → L} {rect' : G → ℝ → ℝ → M}

theorem embed_diagCut (h : Embed r f) (hB : B = B')
    (hs : ∀ b ≤ B, f (slot b) = slot' b)
    (hr : ∀ g d k, f (rect g d k) = rect' g d k) (l e) :
    f (diagCut B slot rect l e) = diagCut B' slot' rect' l e := by
  subst B'
  simp only [diagCut, triCut, h.map_iSup, h.inf, hr]
  exact iSup_congr fun _ => iSup_congr fun j => by rw [hs _ j.sub]

theorem stable_diagCut {H : Type*} {P : Panel L H}
    (hs : ∀ b ≤ B, P.Stable (slot b)) (hr : ∀ g d k, P.Stable (rect g d k)) (l e) :
    P.Stable (diagCut B slot rect l e) :=
  .iSup fun _ => .iSup fun j => (hs _ j.sub).inf (hr _ _ _)

theorem dmap_inf_le {C : Stage} {X Y : C.Obj} {u : Y ⟶ₒ X}
    {x x' : X.DCut} {y y' : Y.DCut}
    (h : u.dmap x ≤ y) (h' : u.dmap x' ≤ y') :
    u.dmap (x ⊓ x') ≤ y ⊓ y' :=
  le_inf ((u.dmap_mono inf_le_left).trans h) ((u.dmap_mono inf_le_right).trans h')

theorem dmap_diagCut_le {C : Stage} [C.Full] {X Y : C.Obj} (u : Y ⟶ₒ X)
    {slot : Box → X.DCut} {slot' : Box → Y.DCut}
    {rect : G → ℝ → ℝ → X.DCut} {rect' : G → ℝ → ℝ → Y.DCut}
    (hB : B ≤ B')
    (hs : ∀ b ≤ B, u.dmap (slot b) ≤ slot' b)
    (hr : ∀ g d k, u.dmap (rect g d k) ≤ rect' g d k) (l e) :
    u.dmap (diagCut B slot rect l e) ≤ diagCut B' slot' rect' l e :=
  Hom.dmap_le_iff_le_dcomap.mpr (diagCut_le fun _ j =>
    Hom.dmap_le_iff_le_dcomap.mp ((dmap_inf_le (hs _ j.sub) (hr ..)).trans
      (le_diagCut (j.sub.trans hB) j.hd j.hk j.bound)))

end OAI.NumberTheory.BSD.C07.Trial
