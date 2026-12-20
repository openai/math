module

public import OAI.NumberTheory.BSD.C14.Many.Packet
public import OAI.NumberTheory.BSD.C14.Many.Palette
import OAI.NumberTheory.BSD.C04.Packet.Point

/-!
# The many-word loom sector

Build a good scored sector from the vertical packets. For crossings,
we use a finite sector cover on which labels can be moved simultaneously
without changing the key. Here the key is abstract; later it will label
the orbit of the key vector under all simultaneous automorphisms.

Our cell complements at the fresh label needn't be respected individually
by relabeling, but the upper slices are downward closed in depth, so
packet compatibility on the main labels is enough.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C14.Many

set_option autoImplicit false
open ShaFiniteness Stage Obj HeckeWeil.AR Loom OrderDual
open scoped HeckeWeil.AR.DualLen BigOperators

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {p r : pr} {G κ : Type*} {d : ℕ}

def Tags.Motion (t : Tags G Dyad) (zone : (Fin d → G) → κ) (rel : Relabel V) : Prop :=
  ∀ q : pr, ∃ (ι : Type) (_ : Fintype ι) (x : ι → A.BarePlace),
    (V.place q).Splits x ∧ ∀ i g, ∃ g', zone g' = zone g ∧
      ∀ a, rel q 1 (x i) (t.label (g a)) (t.label (g' a))

variable [Fintype G] (X : Loom V p r) (b : Bins G d)
    (t : Tags G Dyad) (y : PacketData (Fin d) X.toBDiag)

namespace Bins

def sector (zone : (Fin d → G) → κ) (P : ℝ) : X.Sector b.Ticket κ where
  key i := zone i.1
  cell B := b.cell t (y B 0)
  score := b.z P

lemma sector_slice (zone : (Fin d → G) → κ) (P : ℝ) (k : κ) (l : ℝ) :
    (b.sector X t y zone P).slice k l =
      (fun B => b.pick t (y B 0) {i | zone i.1 = k ∧ l ≤ b.z P i}) := by
  funext B
  simp only [Sector.slice, sector, pick, Set.mem_ofPred_eq, iSup_and]

variable {X y b} {rel : Relabel V}

structure Warp (b : Bins G d) (X : Loom V p r)
    (y : PacketData (Fin d) X.toBDiag) (rel : Relabel V) : Prop where
  ok : X.OK
  law : PacketLaw V rel (Fin d) X.toBDiag (fun _ => b.W) y

namespace Warp

variable (hy : Warp b X y rel) {B C : Box}
include hy

lemma rest_pick (h : C ≤ B) (s) :
    b.pick t (y C 0) s ≤ X.rest h (b.pick t (y B 0) s) := by
  rw [← X.incl_le_iff]
  refine b.map_pick_le t (fun _ _ => X.incl_le_iff h) (fun a x u => ?_) s
  rw [X.incl_le_iff]
  exact (hy.law.one a).res h 0 x u

omit [Fintype G] in
lemma valid (B) (w) : b.Valid (y B w) :=
  ⟨_, fun _ => rfl, hy.law.pairwise B w, rfl⟩

section Place
variable [A.TorsionComplete] (q : pr) (τ w : ℝ)

omit [Fintype G] in
private lemma red_valid (B) :
    b.Valid (fun a x u => (V.place q).dwrapR τ _ (X.red q τ B w (y B 0 a x u))) := by
  refine ⟨_, fun _ => rfl, hy.law.place_pairwise q τ B w, ?_⟩
  funext a x u
  rw [red, hy.ok.read_pkt (hy.law.one a)]
  rfl

variable [Nonempty G]

private lemma red_pick (B) (s) :
    (V.place q).dwrapR τ _ (X.red q τ B w (b.pick t (y B 0) s)) =
      b.pick t (fun a x u => (V.place q).dwrapR τ _ (X.red q τ B w (y B 0 a x u))) s := by
  let f := fun z => (V.place q).dspec τ _ (X.read B w z)
  have len_f z : len (f z) = max τ 0 * len z := by
    rw [show f z = (V.place q).dspec τ _ _ from rfl, AC.Place.len_dspec, hy.ok.len_read]
  have top : f ⊤ = ⊤ := by dsimp only [f]; rw [hy.ok.read_top, AC.Place.dspec_top]
  exact (hy.valid B 0).map_pick t (hy.red_valid q τ w B)
    (((V.place q).dspec_mono τ _).comp (X.read_mono B w)) len_f
    ((congrArg len top.symm).trans (len_f _)) (fun _ _ _ => le_rfl) s

/-- The (coarser) sectors still span after specializing. -/
lemma span_red [Fintype κ] (zone : (Fin d → G) → κ) (P : ℝ) (B : Box) :
    Finset.univ.sup (fun k => X.red q τ B w ((b.sector X t y zone P).block k B)) = ⊤ := by
  apply ((V.place q).dwrapR τ _).injective
  rw [map_top, map_finset_sup]
  apply top_unique
  rw [← (hy.red_valid q τ w B).cover t]
  refine iSup_le (fun i => Finset.le_sup_of_le (Finset.mem_univ (zone i.1)) ?_)
  have e : (b.sector X t y zone P).block (zone i.1) B =
      b.pick t (y B 0) {j | zone j.1 = zone i.1} := rfl
  rw [Function.comp_apply, e, hy.red_pick]
  exact b.le_pick _ _ (show i ∈ {j : b.Ticket | zone j.1 = zone i.1} from rfl)

private lemma red_cross (x : A.BarePlace) (ht : 0 < τ) (hc : CrossAt q 1 τ B C)
    (s) (hs : b.Down s)
    (h : ∀ g i, (g,i) ∈ s → ∃ g', (g',i) ∈ s ∧
      ∀ a, rel q 1 x (t.label (g a)) (t.label (g' a))) :
    (x.sel _ ∘ₒ X.cross (V.place q) τ B C w).dmap (X.red q τ C w (b.pick t (y C 0) s)) ≤
      X.red q τ B w (b.pick t (y B 0) s) := by
  let f := x.sel _ ∘ₒ X.cross (V.place q) τ B C w
  let e (D : Box) := (V.place q).dwrapR τ (X.slot D w)
  rw [← (e B).le_iff_le, ← (e C).symm_apply_apply (X.red q τ C w _),
    hy.red_pick, hy.red_pick]
  have gc := (e C).symm.to_galoisConnection.compose (f.dgc.compose (e B).to_galoisConnection)
  refine (hy.red_valid q τ w B).map_pick_down t gc hs ?_
  intro g i hi
  obtain ⟨g', hi', hrel⟩ := h g i hi
  refine ⟨g', hi', fun a u => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, (e B).le_iff_le, (e C).symm_apply_apply]
  exact hy.ok.red_cross_pkt (hy.law.one a) q ht hc w (hrel a) u

end Place

variable [Nonempty G] [A.TorsionComplete] [SlotAPI] {t} {zone : (Fin d → G) → κ}

lemma good_pick (hm : t.Motion zone rel) (s : Set b.Ticket) (hs : b.Down s)
    (hz : ∀ ⦃g g' i⦄, (g,i) ∈ s → zone g' = zone g → (g',i) ∈ s)
    (hst : ∀ B, X.Stable (b.pick t (y B 0) s))
    (hc : X.Cheap (fun B => b.pick t (y B 0) s)) :
    X.Good (fun B => b.pick t (y B 0) s) (b.share s) where
  stable := hst
  le_rest h := hy.rest_pick t h s
  len_eq B := by rw [(hy.valid B 0).len_pick, hy.ok.total_core]
  cheap := hc
  crossing q τ ht h w := by
    obtain ⟨ι, _, x, hx, hm⟩ := hm q
    refine hy.ok.crossing_of_splits hx h (fun i => hy.red_cross t q τ w (x i) ht h s hs ?_)
    intro g j hj
    obtain ⟨g', hk, hr⟩ := hm i g
    exact ⟨g', hz hj hk, hr⟩

/-- Sector criterion. The stability and cheapness of selections are
kept separate here; derived subsequently by finite closure. -/
lemma sector_ok_of_pick [Fintype κ] {P : ℝ} (hm : t.Motion zone rel) (hp : 0 ≤ P)
    (h : ∀ s, (∀ B, X.Stable (b.pick t (y B 0) s)) ∧ X.Cheap (fun B => b.pick t (y B 0) s)) :
    (b.sector X t y zone P).OK where
  span B := (hy.valid B 0).cover t
  len_eq B i := by
    change len (b.cell t (y B 0) i) = _
    rw [(hy.valid B 0).len_cell, hy.ok.total_core]
  center := by
    have hn : (0:ℝ) < Fintype.card b.Ticket := Nat.cast_pos.mpr Fintype.card_pos
    have hw := b.center P
    rw [Fintype.expect_eq_sum_div_card, div_eq_zero_iff] at hw
    exact hw.resolve_right hn.ne'
  good k l := by
    rw [sector_slice]
    refine ⟨_, hy.good_pick hm _ ?_ ?_ (h _).1 (h _).2⟩
    · intro r i j hi hj
      exact ⟨hi.1, hi.2.trans (b.anti_score hp hj)⟩
    · intro g g' i hi e
      exact ⟨e.trans hi.1, hi.2⟩
  span_red q τ _ B w := hy.span_red t q τ w zone P B

end Warp
end Bins
end OAI.NumberTheory.BSD.C14.Many
