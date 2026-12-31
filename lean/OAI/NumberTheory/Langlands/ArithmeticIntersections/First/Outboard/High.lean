module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Yoke.Offer

/-!
# Coordinates everywhere by zoom

The slot has coordinate arrows to tapes even when widths are mismatched.
Unlike evaluation itself, these need not be integral arrows. Instead:
generic coordinates, and coordinates on every window; compatible with
everything. Use evaluation after zooming far enough, along isomorphisms.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
open OrdFrame Mixed
open scoped Ac
variable {o : OrdFrame} {T : PlaceTower} {n : ℕ}
local notation "K" => T.K n


lemma higher (o : OrdFrame) (t : ℝ) : ∃ U : o.Width, t ≤ U.w :=
  ⟨o.width (max t 0), by rw [width_w (le_max_right ..)]; exact le_max_left ..⟩

namespace Chart
variable {F : GField}

/-- Chart zoom. -/
@[implicit_reducible] def high (c : Chart F) {w : ℝ} (h : c.w ≤ w) : Chart F :=
  { c with w, fits := c.fits.trans_le (by gcongr) }

lemma lower (c : Chart F) {w : ℝ} (h : c.w ≤ w) : Move (c.high h) c 0 :=
  ⟨.zero h,le_rfl,le_rfl⟩

end Chart

inductive Seat (F : GField)
  | gen
  | seg (v : FinPlace F) (a b : ℝ) (h : a ≤ b)

namespace Yoke

variable (y : Yoke o T n)

@[implicit_reducible] def hall : Seat K → Ac
| .gen => y.L.G
| .seg v _ _ _ => y.L.L v

@[implicit_reducible] def see : (r : Seat K) → AF y.L.C (y.hall r)
| .gen => y.L.gen
| .seg v a b _ => y.L.winAt v a b

variable (r : Seat (T.K n))
variable {c d : Chart (T.K n)} {U V W : o.Width}

instance : Abel (y.hall r) := match r with
| .gen => inferInstanceAs (Abel y.L.G)
| .seg v _ _ _ => inferInstanceAs (Abel (y.L.L v))

lemma see_eq {X Y : y.L.C} {f g : Mor X Y} (h : y.L.gen.map f = y.L.gen.map g) :
    (y.see r).map f = (y.see r).map g := by
  cases r with
  | gen => exact h
  | seg v a b _ => exact y.L.winAt_map_congr v h a b

lemma zip_iso (m : Move c d 0) (e : c.p = d.p) :
    ((y.see r).map (y.shuttle c d 0)).IsIso := by
  cases r with
  | gen => exact y.shuttle_iso m e
  | seg v a b h => exact y.shuttle_win_iso m e v rfl h

lemma drop_iso (c : Chart K) {w : ℝ} (h : c.w ≤ w) :
    ((y.see r).map (y.shuttle (c.high h) c 0)).IsIso :=
  y.zip_iso r (c.lower _) rfl

local notation "F" => y.see r

private def sound (c : Chart K) (W : o.Width) (z : Mor (F (y.slot c)) (F (y.carrier W)))
    (U : o.Width) (h : c.w ≤ U.w) :=
  (F).map (y.shuttle (c.high h) c 0) ≫ₐ z =
    (F).map (y.ev (c.high h) U ≫ₐ y.rod U W 0)

private lemma level (z : Mor (F (y.slot c)) (F (y.carrier W)))
    (hu : c.w ≤ U.w) (hv : c.w ≤ V.w) (hw : W.w ≤ U.w) (h : U.w ≤ V.w) :
    y.sound r c W z U hu ↔ y.sound r c W z V hv := by
  have m : Move (c.high hv) (c.high hu) 0 := ⟨.zero h,le_rfl,le_rfl⟩
  rw [sound,sound, ← (y.zip_iso r m rfl).epic.cancel,
    ← Mor.seq_assoc, ← AF.map_seq, y.see_eq r (y.shuttle_comp m (c.lower hu)), add_zero,
    ← AF.map_seq, ← Mor.seq_assoc _ _ (y.rod U W 0), AF.map_seq _ _ (y.rod U W 0),
    ← y.see_eq r (y.ev_comm m (U:=V) (W:=U) rfl rfl), ← AF.map_seq,Mor.seq_assoc,
    y.rod_comp (.zero h) (.zero hw), add_zero]

private lemma high_exists (c : Chart K) (W : o.Width) :
    ∃ z, ∀ U (h : c.w ≤ U.w), W.w ≤ U.w → y.sound r c W z U h := by
  obtain ⟨U,h⟩ := higher o (max c.w W.w)
  obtain ⟨hc,hw⟩ := max_le_iff.mp h
  let i := (y.drop_iso r c hc).iso
  let z := i.inv ≫ₐ (F).map (y.ev (c.high hc) U ≫ₐ y.rod U W 0)
  have u : y.sound r c W z U hc := by
    change i.hom ≫ₐ i.inv ≫ₐ _ = _
    rw [← Mor.seq_assoc,i.hom_inv,Mor.aid_seq]
  refine ⟨z,fun V hv h' => ?_⟩
  rcases le_total U.w V.w with g|g
  · exact (y.level r z hc hv hw g).mp u
  exact (y.level r z hv hc h' g).mpr u

@[no_expose] def coord (c : Chart K) (W : o.Width) : Mor (F (y.slot c)) (F (y.carrier W)) :=
  (y.high_exists r c W).choose

lemma high (c : Chart K) (h : c.w ≤ U.w) (hw : W.w ≤ U.w) :
    (F).map (y.shuttle (c.high h) c 0) ≫ₐ y.coord r c W =
      (F).map (y.ev (c.high h) U ≫ₐ y.rod U W 0) :=
  (y.high_exists r c W).choose_spec U h hw

lemma coord_ev (h : W.w = c.w) :
    y.coord r c W = (F).map (y.ev c W) := by
  apply (y.drop_iso r c h.ge).epic.cancel.mp
  rw [y.high r c h.ge le_rfl, ← AF.map_seq]
  exact y.see_eq r (y.ev_comm (c.lower h.ge) rfl h)

lemma coord_step {i : Ix} (m : Move c d i) (g : Rise W.w V.w i) :
    y.coord r c W ≫ₐ (F).map (y.rod W V i) =
      (F).map (y.shuttle c d i) ≫ₐ y.coord r d V := by
  obtain ⟨Z,h⟩ := higher o (max d.w V.w)
  obtain ⟨hd,hv⟩ := max_le_iff.mp h
  obtain ⟨U,h⟩ := higher o (max (max c.w W.w) (Z.w + i.degree))
  rw [max_le_iff,max_le_iff] at h
  obtain ⟨⟨hc,hw⟩,le⟩ := h
  have rise : Rise U.w Z.w i := ⟨m.nn,le⟩
  have k : Move (c.high hc) (d.high hd) i := ⟨rise,m.sub,m.decrease⟩
  apply (y.drop_iso r c hc).epic.cancel.mp
  rw [← Mor.seq_assoc, y.high r c hc hw, ← AF.map_seq,
    Mor.seq_assoc,y.rod_comp (.zero hw) g,
    ← Mor.seq_assoc, ← AF.map_seq,y.see_eq r (y.shuttle_comp (c.lower _) m),add_comm 0 i,
    ← y.see_eq r (y.shuttle_comp k (d.lower _)),
    AF.map_seq _ _ (y.shuttle (d.high hd) d 0), Mor.seq_assoc,
    y.high r d hd hv, ← AF.map_seq, ← Mor.seq_assoc _ _ (y.rod Z V 0),
    AF.map_seq _ _ (y.rod Z V 0),
    ← y.see_eq r (y.ev_comm k (U:=U) (W:=Z) rfl rfl),← AF.map_seq,
    Mor.seq_assoc,y.rod_comp rise (.zero hv)]

lemma coord_zoom (c : Chart K) (g : V.w ≤ W.w) :
    y.coord r c W ≫ₐ (F).map (y.rod W V 0) = y.coord r c V := by
  have h : y.L.gen.map (y.shuttle c c 0) = y.L.gen.map (aid _) :=
    by rw [y.shuttle_id,AF.map_aid]
  rw [y.coord_step r (Move.id c) (.zero g), y.see_eq r h,AF.map_aid,Mor.aid_seq]

end Yoke
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
