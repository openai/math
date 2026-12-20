module
public import OAI.NumberTheory.BSD.C04.Packet.Point
public import OAI.NumberTheory.BSD.C04.Slot.Nodes

@[expose] public noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD
namespace Panel

variable {G : Type*}

theorem Stable.gap_inf_pkt {L : Type*} [RankLat L] [Infinite G] {P : Panel L G}
    {x y : L} (hx : P.Stable x) (hy : P.Stable y) (g : G) (d : ℝ) :
    gap (x ⊓ P.pkt g d) y = gap x y * min 1 (max d 0 / P.width) := by
  unfold gap
  rw [inf_right_comm, hx.len_inf_pkt, (hx.inf hy).len_inf_pkt, sub_mul]

variable {C : Stage} {X Y Z : C.Obj}

/-- Preservation of panels along an arrow (written in primal arrow order). -/
structure Intertwine (P : Panel X.DCut G) (Q : Panel Y.DCut G) (f : X ⟶ₒ Y) : Prop where
  width : P.width = Q.width
  le (g : G) (d : ℝ) : f.dmap (Q.pkt g d) ≤ P.pkt g d

variable {P : Panel X.DCut G} {Q : Panel Y.DCut G} {f : X ⟶ₒ Y}

namespace Intertwine

theorem id (P : Panel X.DCut G) : P.Intertwine P X.id where
  width := rfl
  le _ _ := le_rfl

theorem comp {T : Panel Z.DCut G} {e : Y ⟶ₒ Z}
    (k : Q.Intertwine T e) (h : P.Intertwine Q f) :
    P.Intertwine T (e ∘ₒ f) where
  width := h.width.trans k.width
  le g d := (f.dmap_mono (k.le g d)).trans (h.le g d)

variable (h : P.Intertwine Q f)
include h

theorem stable_dmap {y} (hy : Q.Stable y) : P.Stable (f.dmap y) := by
  classical
  intro s d hd
  have he := hy s d (hd.trans h.width)
  refine le_antisymm (Finset.sup_le fun _ _ => inf_le_left) ?_
  calc f.dmap y
    _ = f.dmap (s.sup fun g => y ⊓ Q.pkt g (d g)) := congrArg f.dmap he.symm
    _ = s.sup fun g => f.dmap (y ⊓ Q.pkt g (d g)) := by
        clear hd he
        induction s using Finset.induction_on with
        | empty => simp
        | @insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, f.dmap_sup, ih]
    _ ≤ _ := Finset.sup_mono_fun fun g _ => le_inf (f.dmap_mono inf_le_left)
      ((f.dmap_mono inf_le_right).trans (h.le g (d g)))

theorem stable_drange [C.Strict] : P.Stable f.drange :=
  h.stable_dmap (show Q.Stable ⊤ from fun _ _ hd => by simp; exact Q.span hd.ge)

variable [C.Full] [Infinite G]

theorem stable_dcomap {x} (hx : P.Stable x) : Q.Stable (f.dcomap x) := by
  apply stable_of_le
  intro g d
  have he := gap_mono_left (le_inf (f.dmap_le_drange _) (h.le g d)) x
  rw [h.stable_drange.gap_inf_pkt hx, ← f.dmap_top, f.gap_dmap, f.gap_dmap, h.width] at he
  unfold gap at he
  rw [Q.len_pkt, inf_comm (Q.pkt ..), top_inf_eq, sub_mul] at he
  exact (sub_le_sub_iff_left _).mp he

theorem stable_dker : Q.Stable f.dker := h.stable_dcomap P.stable_bot

theorem dmap_inf_pkt {y} (hy : Q.Stable y) (g : G) (d : ℝ) :
    f.dmap (y ⊓ Q.pkt g d) = f.dmap y ⊓ P.pkt g d := by
  apply eq_of_len_eq (le_inf (f.dmap_mono inf_le_left)
    ((f.dmap_mono inf_le_right).trans (h.le g d)))
  rw [(h.stable_dmap hy).len_inf_pkt, f.len_dmap, f.len_dmap,
    hy.gap_inf_pkt h.stable_dker, h.width]

theorem dmap_pkt (g : G) (d : ℝ) :
    f.dmap (Q.pkt g d) = f.drange ⊓ P.pkt g d := by
  simpa using h.dmap_inf_pkt Q.stable_top g d

theorem dcomap_pkt (g : G) (d : ℝ) :
    f.dcomap (P.pkt g d) = f.dker ⊔ Q.pkt g d := by
  rw [← f.dcomap_dmap, h.dmap_pkt, f.dcomap_inf, (f.dcomap_eq_top _).mpr le_rfl, top_inf_eq]

end Intertwine

variable [C.Full] [Infinite G] {ι : Type*}
    {P : ι → Panel X.DCut G} {Q : ι → Panel Y.DCut G}

theorem dmap_inf_rect [Finite ι] (h : ∀ i, (P i).Intertwine (Q i) f)
    (hc : Pairwise fun i j => (Q i).Comm (Q j))
    {y} (hy : ∀ i, (Q i).Stable y) (g : ι → G) (d : ι → ℝ) :
    f.dmap (y ⊓ rect Q g d) = f.dmap y ⊓ rect P g d := by
  classical
  have := Fintype.ofFinite ι
  rw [← fRect_univ, ← fRect_univ]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hc' : ∀ j ∈ s, (Q i).Comm (Q j) :=
      fun _ hj => hc (by rintro rfl; contradiction)
    have hs := (hy i).inf (stable_fRect hc' g d)
    rw [fRect_insert, fRect_insert, inf_comm _ (fRect Q s ..), ← inf_assoc,
      (h i).dmap_inf_pkt hs, ih, inf_assoc, inf_comm (fRect P s ..)]

theorem dmap_rect [Finite ι] (h : ∀ i, (P i).Intertwine (Q i) f)
    (hc : Pairwise fun i j => (Q i).Comm (Q j))
    (g : ι → G) (d : ι → ℝ) :
    f.dmap (rect Q g d) = f.drange ⊓ rect P g d := by
  simpa using dmap_inf_rect h hc (fun i => (Q i).stable_top) g d

end Panel

open AC

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr} {P : A.Point}

section

variable {G : Type*} [Infinite G] {B C : A.Bundle}
    {a b : ℝ} {y : G → ℝ → B.DCut} {z : G → ℝ → C.DCut}
    {hy : LocalPanel V B a y} {hz : LocalPanel V C b z}
    {f : B ⟶ᵦ C} (h : hy.panel.Intertwine hz.panel f.fiber)

include h

theorem Panel.Intertwine.point (hP : P.Good V.place) :
    (hy.point hP).Intertwine (hz.point hP) (P.map f) where
  width := h.width
  le g d := P.drespect f (h.le g d)

theorem Panel.Intertwine.place (p : pr) (t : ℝ) :
    (hy.place p t).Intertwine (hz.place p t) (((V.place p).redL t).map f.obj) where
  width := h.width
  le g d := (V.place p).dmap_dspec_le t f (h.le g d)

end

variable {R : RDiag A pr} {rel : Relabel V}

namespace PacketLaw

variable {ι : Type*} {a : ι → ℝ} {y : PacketData ι R} (h : PacketLaw V rel ι R a y)
    {B C : Box}

theorem res (e : C ≤ B) (w : ℝ) (i : ι) :
    (h.panel B w i).Intertwine (h.panel C w i) (R.res e w).fiber where
  width := rfl
  le g d := Hom.dmap_le_iff_le_dcomap.mpr ((h.one i).res e w g d)

theorem rad (B : Box) (p : pr) {u w : ℝ} (e : u ≤ w) (i : ι) :
    (h.panel B u i).Intertwine (h.panel B w i) (R.srad B p e).fiber where
  width := rfl
  le g d := Hom.dmap_le_iff_le_dcomap.mpr ((h.one i).rad B p e g d)

theorem stable_slotCut (B : Box) (w : ℝ) (i : ι) (C : Box) :
    (h.panel B w i).Stable (R.slotCut B w C) := by
  by_cases e : C ≤ B
  · rw [R.slotCut_eq e]
    exact (h.res e w i).stable_drange
  · rw [BDiag.slotCut, dite_eq_right e]; exact (h.panel B w i).stable_bot

include h in
theorem dmap_res (e : C ≤ B) (w : ℝ) (i : ι) (g : Dyad) (d : ℝ) :
    (R.res e w).fiber.dmap (y C w i g d) = R.slotCut B w C ⊓ y B w i g d := by
  rw [R.slotCut_eq e]
  exact (h.res e w i).dmap_pkt g d

theorem dmap_res_rect [Finite ι] (e : C ≤ B) (w : ℝ) (g : ι → Dyad) (d : ι → ℝ) :
    (R.res e w).fiber.dmap (Panel.rect (h.panel C w) g d) =
      R.slotCut B w C ⊓ Panel.rect (h.panel B w) g d := by
  rw [R.slotCut_eq e]
  exact Panel.dmap_rect (h.res e w) (h.pairwise C w) g d

section

variable (hP : P.Good V.place)

theorem point_res (e : C ≤ B) (w : ℝ) (i : ι) :
    (h.point hP B w i).Intertwine (h.point hP C w i) (P.map (R.res e w)) :=
  (h.res e w i).point hP

theorem point_rad (B : Box) (p : pr) {u w : ℝ} (e : u ≤ w) (i : ι) :
    (h.point hP B u i).Intertwine (h.point hP B w i) (P.map (R.srad B p e)) :=
  (h.rad B p e i).point hP

theorem point_stable_slotCut (B : Box) (w : ℝ) (i : ι) (C : Box) :
    (h.point hP B w i).Stable (P.dspec (R.slot B w) (R.slotCut B w C)) :=
  (h.law B w i).point_stable hP (h.stable_slotCut B w i C)

end

variable (p : pr) (t : ℝ)

theorem place_res (e : C ≤ B) (w : ℝ) (i : ι) :
    (h.place p t B w i).Intertwine (h.place p t C w i)
      (((V.place p).redL t).map (R.res e w).obj) :=
  (h.res e w i).place p t

theorem place_rad (B : Box) (p' : pr) {u w : ℝ} (e : u ≤ w) (i : ι) :
    (h.place p t B u i).Intertwine (h.place p t B w i)
      (((V.place p).redL t).map (R.srad B p' e).obj) :=
  (h.rad B p' e i).place p t

theorem place_stable_slotCut [A.TorsionComplete] (B : Box) (w : ℝ) (i : ι) (C : Box) :
    (h.place p t B w i).Stable ((V.place p).dspec t (R.slot B w) (R.slotCut B w C)) :=
  (h.law B w i).place_stable p t (h.stable_slotCut B w i C)

theorem place_cross_le (ht : 0 < t) {j : ℤ} (e : CrossAt p j t B C) (w : ℝ)
    (i : ι) {x : A.BarePlace} {g g' : Dyad} (hg : rel p j x g g') (d : ℝ) :
    ((V.place p).wrapRHom t (R.slot B w) t (R.slot C w)
        ((x.sel _).comp (R.cross (V.place p) t B C w))).dmap
      ((h.place p t C w i).pkt g d) ≤
        (h.place p t B w i).pkt g' d :=
  Hom.dmap_le_iff_le_dcomap.mpr ((h.one i).cross p ht e w hg d)

end PacketLaw

end OAI.NumberTheory.BSD
