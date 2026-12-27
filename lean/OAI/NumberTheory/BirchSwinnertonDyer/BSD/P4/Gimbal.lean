module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Furnace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Ground
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Anthem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Landing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.JetPack

/-!
# Movement of a packet slot in normalized coordinates

We compute over finite realizations: after the charge and cutoff are
normalized, local dispatch in horizontal coordinates just acts on the
scalar component by restriction. This is on the thick slot, before
projection to the residue. `Anchor.steer`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory Log Rect

variable {C : Context}

namespace Rect

/-- Base change along the finite place. -/
abbrev fwd (C : Context) (l : Nat.Primes) :=
  Raw.baseChange (C.R.af l)


theorem fwd_inj (l : Nat.Primes) {X Y : QA C} {f g : X ⟶ Y}
    (e : (fwd C l).map f = (fwd C l).map g) : f = g :=
  Proj.Hom.ext_matrix (Matrix.ext fun i j =>
    C.R.af_injective l (congrArg (·.matrix i j) e))

end Rect

namespace Pool.HdrLaw
variable {P : Pool C}
variable {V : Primary} {X X' M M' : QA C}
variable {j : Native C V X M} {k : Native C V X' M'} {s s' : Set ℝ}

theorem widen (h : P.HdrLaw j s) (e : s ⊆ s') (d : Disjoint s' P.supp) :
    P.HdrLaw j s' where
  toReads := h.toReads
  src a b := C.R.paletteAQ.live.mono e (h.src a b)
  tgt a b := C.R.paletteAQ.live.mono e (h.tgt a b)
  row l u a b := (C.R.paletteFPlus l).live.mono e (h.row l u a b)
  disjoint := d
  over := h.over.mono (C.R.paletteAQ.live.mono (Set.union_subset_union_left _ e))


@[reassoc] theorem map_reads (h : P.HdrLaw j s) (h' : P.HdrLaw k s)
    {f : X ⟶ X'} (hf : f.over (C.R.paletteAQ.live s)) (l : Nat.Primes) (u) :
    (fwd C l).map ((P.hdr j).map (P.hdr k) f (𝟙 _)) ≫ k l u =
    j l u ≫ (fwd C l).map f := by
  have g : ((fwd C l).map f).over ((C.R.paletteFPlus l).live s) :=
    fun i a => C.R.le_paletteFPlus_live l _ ((C.R.af_mem_paletteF l _).mpr (hf i a))

  have a := h.src.toFinitePlus l
  have b := h'.src.toFinitePlus l
  have c := (C.R.paletteFPlus l).live.crossUnion h.disjoint
  have w := (simple_unit_finite C l)
  have w' := (w.over ((C.R.paletteFPlus l).live P.supp)).id
  rw [← w.waist_map ((fwd C l).map f)]
  rw [← h.read, ← h'.read,Knot.push_map, (fwd C l).map_id,
    (h'.tight.push _).map_comp _ _ c b g ((P.jetD_over V l).row u),
    (w.tight _).map_comp _ _ c a a.id w',
    Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]

end Pool.HdrLaw


namespace Rect.Backdrop

variable {D E : Backdrop C} {p q : Packet}

theorem hdr_anthem_wider (Y : Primary)
    {s : Set ℝ} (sub : D.foot p.face ⊆ s) (ax : s ⊆ C.model.axes)
    (h : Here C p.face) {P : Pool C} (e : Free P s) :
    P.HdrLaw (D.anthem Y p) (C.model.spread s) :=
  (D.hdr_anthem Y h (e.mono_right sub)).widen (C.model.spread_mono sub)
    (C.model.spread_disjoint ax P.active_subset e.symm)


variable (P : Pool C) (b : D ≤ E) (Y : Primary)

def haul (t : Contact Y.height p q) : D.warm Y p ⟶ E.warm Y q :=
  (P.hdr (D.anthem Y p)).map (P.hdr (E.anthem Y q)) (plumb b t.spanway) (𝟙 _)

variable {P}

@[reassoc] theorem haul_row (t : Contact Y.height p q)
    (hq : Here C q.face)
    (e : Free P (D.foot p.face ∪ E.foot q.face)) (l u) :
    (fwd C l).map (haul P b Y t) ≫ E.anthem Y q l u =
      D.anthem Y p l u ≫ (fwd C l).map (plumb b t.spanway) :=
  have h := here_of_spanway t.spanway hq
  have z := Set.union_subset (D.foot_axes h) (E.foot_axes hq)
  (hdr_anthem_wider Y Set.subset_union_left z h e).map_reads
    (hdr_anthem_wider Y Set.subset_union_right z hq e)
    (plumb_over b t.spanway hq) l u


/-- Test if a square realizes normalized slot movement. -/
theorem realizes (t : Contact Y.height p q)
    (hq : Here C q.face)
    (e : Free P (D.foot p.face ∪ E.foot q.face))
    {X : QA C} {f : X ⟶ D.warm Y p} {g : X ⟶ E.warm Y q}
    (l : Nat.Primes)
    (read : ∀ u, (fwd C l).map g ≫ E.anthem Y q l u =
      (fwd C l).map f ≫ D.anthem Y p l u ≫ (fwd C l).map (plumb b t.spanway)) :
    g = f ≫ haul P b Y t := by
  apply fwd_inj l
  apply ((E.hdr_anthem Y hq (e.mono_right Set.subset_union_right)).columns l).row_ext
  intro u
  rw [Pool.HdrLaw.columns_row,read,(fwd C l).map_comp,Category.assoc,haul_row b Y t hq e]

end Rect.Backdrop


namespace WX.Anchor

open P2 SharedCat
open scoped ObjLinear

variable {W : WX C} {i : W.α} {D : Backdrop C} {p : Packet} {ps rs : List (Cut W.T)} {x : W.I}
variable (Y : Primary) (h : W.Anchor i D Y.height p ps x)
variable (l : Nat.Primes)
variable {a : Rect.Caps} {s t : W.T}

local notation "gg" => Glass.towerPlus C.R l


theorem fwd_preheat
    (hs : W.Deck i D p a s) (e : h.base ≤ s) :
    (fwd C l).map (D.preheat Y p a) =
    (h.hot gg h.base_stamp Y).send (h.cuff gg hs Y p.slab.hi)
      ((Γ (W.stage gg ps (W.voice Y x p.slab.hi))).map (homOfLE e)) :=
  ((h.hot gg h.base_stamp Y).send_raise (h.cuff _ hs Y p.slab.hi) e).symm


theorem fwd_ratchet (hs : W.Deck i D p a s) {c d : ℝ} (e : c ≤ d) :
    (fwd C l).map (D.ratchet Y h.here a e) =
      (h.cuff gg hs Y c).send (h.cuff _ hs Y d) (W.flexAt _ ps Y x c d s) :=
  (h.send_flex Y gg hs e).symm



theorem base_le (hs : W.Deck i D p a s) (ha : 0 ≤ a) : h.base ≤ s := by
  obtain rfl := h.of_deck hs
  exact h.level_mono ha


/-- Reading a normalized slot value via a row imposed by any later restriction.

The Ward/witness may come on the target slot by a quite different root datum.
The leg cut itself is not used here. -/
theorem temper_end {X : Dress C}
    (hs : W.Deck i D p a s) (ha : 0 ≤ a)
    (z : ((W.shelf rs 1).box t).SeesG gg i X)
    (r : W.station.Restr ps rs) (e : s ≤ t)
    {c : ℝ} (g : p.slab.hi ≤ c)
    (hx : W.Ward rs x c) (u) :
    (fwd C l).map (D.temper Y h.here c a) ≫ D.anthem Y p l u ≫
      (h.baseFloor gg h.base_stamp).send z
        (Gspan (hx.orderly.drop gg r W.one_ok) ((h.base_le Y hs ha).trans e)) =
    (h.cuff gg hs Y c).send z (Gspan (hx.endRow Y l r u) e) := by
  have b := h.base_le Y hs ha
  have := (D.iso_ratchet Y h.here a le_rfl g).iso
  have := (D.iso_preheat Y h.here ha).iso
  rw [← cancel_epi ((fwd C l).map (D.ratchet Y h.here a g)),
    ← cancel_epi ((fwd C l).map (D.preheat Y p a))]
  rw [← Category.assoc _ ((fwd C l).map (D.temper ..)), ← (fwd C l).map_comp,
    Backdrop.ratchet_temper, ← Category.assoc, ← (fwd C l).map_comp,
    D.preheat_temper Y h.here ha, (fwd C l).map_id, Category.id_comp]

  have hy : W.Ward ps x c := h.holster.ward h.band_restr g
  erw [← h.send_anthem Y h.base_stamp l, h.fwd_preheat Y l hs b, h.fwd_ratchet Y l hs,
    ← Box.SeesG.send_comp, ← Box.SeesG.send_comp, ← Box.SeesG.send_comp,
    flexAt, before_Gspan,before_Gspan, rise_Gspan,
    hx.endRow_of_src Y l u hy, ← Category.assoc]
  rw [← h.ward_top.cutoff_row Y l g u]


variable {E : Backdrop C} {q : Packet} {n : ℕ} {y : W.I}
variable (k : W.Anchor i E n q rs y)

theorem fwd_plumb (b : D ≤ E) (α : Spanway Y.height p n q) :
    (fwd C l).map (Backdrop.plumb b α) =
    (h.baseFloor gg h.base_stamp).send (k.baseFloor gg k.base_stamp)
      (Gspan (k.orderly.drop gg (h.contact k α) W.one_ok) (h.base_mono k b)) :=
  (h.send_base k gg α b).symm.trans
    (congrArg _ ((h.sends k gg α (h.base_mono k b) 1).hom_eq_res (h.restr k gg α 1)))


include h k
theorem end_ward (α : Spanway Y.height p n q) {c} (g : p.slab.hi ≤ c) :
    W.Ward rs x c :=
  k.holster.ward (h.band_restr.trans (h.contact k α)) g


theorem read_plumb (b : D ≤ E) (α : Spanway Y.height p n q)
    (hs : W.Deck i D p a s) (ha : 0 ≤ a) (e : s ≤ k.base)
    {c : ℝ} (g : p.slab.hi ≤ c) (u) :
    (fwd C l).map (D.temper Y h.here c a) ≫ D.anthem Y p l u ≫
      (fwd C l).map (Backdrop.plumb b α) =
    (h.cuff gg hs Y c).send (k.baseFloor gg k.base_stamp)
      (Gspan ((h.end_ward Y k α g).endRow Y l (h.contact k α) u) e) := by
  rw [h.fwd_plumb Y l k]
  exact h.temper_end Y l hs ha _ (h.contact k α) e g _ u


theorem read_plumb_wider (b : D ≤ E) (α : Spanway Y.height p n q)
    (hs : W.Deck i D p a s) (ha : 0 ≤ a)
    {X : Dress C} (z : ((W.shelf rs 1).box t).SeesG gg i X)
    (f : k.base ≤ t) (e : s ≤ t)
    {c : ℝ} (g : p.slab.hi ≤ c) (u) :
    (fwd C l).map (D.temper Y h.here c a) ≫ D.anthem Y p l u ≫
      (fwd C l).map (Backdrop.plumb b α) ≫
        (k.baseFloor gg k.base_stamp).send z
          ((Γ (W.stage gg rs 1)).map (homOfLE f)) =
    (h.cuff gg hs Y c).send z
      (Gspan ((h.end_ward Y k α g).endRow Y l (h.contact k α) u) e) := by
  rw [h.fwd_plumb Y l k]
  erw [← Box.SeesG.send_comp]
  have eq : Gspan (k.orderly.drop gg (h.contact k α) W.one_ok) (h.base_mono k b) ≫
      (Γ (W.stage gg rs 1)).map (homOfLE f) =
      Gspan (k.orderly.drop gg (h.contact k α) W.one_ok) ((h.base_mono k b).trans f) := by
    rw [Gspan,Category.assoc, ← (Γ _).map_comp]
    rfl
  erw [eq]
  exact h.temper_end Y l hs ha z (h.contact k α) e g _ u


end WX.Anchor

namespace WX.Anchor
open P2 SharedCat
open scoped ObjLinear

variable {W : WX C} {i : W.α} {x y : W.I} {ps rs : List (Cut W.T)}
variable {D E : Backdrop C} {p q : Packet} (Y : Primary)
variable (h : W.Anchor i D Y.height p ps x) (k : W.Anchor i E Y.height q rs y)
variable {c d : ℝ} {s t : W.T} {w : Spoke}

variable (e : Leap Y.height p q c d w) (α : Contact Y.height p q) (b : D ≤ E)
variable (hs : W.Deck i D p 0 s) (ht : W.Deck i E q (w.cost Y) t)

def courierSlot :
    D.uq Y p c 0 ⟶ E.uq Y q d (w.cost Y) :=
  (h.cuff (.rat _) hs Y c).send (k.cuff _ ht Y d)
    ((h.dispatch k e α Y (.rat _)).Γ.app s t (h.leap_fee k e b Y hs ht))


variable (l : Nat.Primes)
local notation "ℊ" => Glass.towerPlus C.R l

theorem fwd_courierSlot :
    (fwd C l).map (h.courierSlot Y k e α b hs ht) =
      (h.cuff ℊ hs Y c).send (k.cuff ℊ ht Y d)
        ((h.dispatch k e α Y ℊ).Γ.app s t (h.leap_fee k e b Y hs ht)) :=
  Box.SeesG.send_rel (Glass.ratTowerPlus _ l)
    (h.cuff (.rat _) hs Y c) (k.cuff _ ht Y d)
    ((h.courier k e).cast_ship_rel Y _ _ k.orderly (h.contact k α.spanway))
    (h.leap_fee k e b Y hs ht)


theorem mono_bump {a : Rect.Caps} (ht : W.Deck i E q a t) (ha : 0 ≤ a) :
    Mono ((k.baseFloor ℊ k.base_stamp).send (k.pocket ℊ ht)
      ((Γ (W.stage ℊ rs 1)).map (homOfLE (k.base_le Y ht ha)))) := by
  rw [Box.SeesG.send_raise]
  obtain rfl := k.of_deck ht
  have := (k.isoOver_raise ha
    (k.baseFloor _ ((W.deck_zero i E).mp (k.deck 0))) (k.pocket _ ht)).iso
  change Mono ((fwd C l).map (C.Q.map _))
  infer_instance



private theorem cross_mono {C : Type*} [Category* C] {U V W X Y Z R : C}
    (z : Z ⟶ R) [Mono z]
    {a : U ⟶ V} {b : V ⟶ W} {c : W ⟶ Z}
    {d : U ⟶ X} {e : X ⟶ Y} {f : Y ⟶ Z}
    {k : V ⟶ R} {j : U ⟶ R}
    (bk : b ≫ c ≫ z = k) (j' : d ≫ e ≫ f ≫ z = j) (w : a ≫ k = j) :
    a ≫ b ≫ c = d ≫ e ≫ f := by
  rw [← cancel_mono z, Category.assoc, Category.assoc, bk, w,
    Category.assoc, Category.assoc, j']

theorem steer_row
    (g : p.slab.hi ≤ c) (g' : q.slab.hi ≤ d) (u) :
    (fwd C l).map (h.courierSlot Y k e α b hs ht ≫ E.temper Y k.here d (w.cost Y)) ≫
      E.anthem Y q l u =
    (fwd C l).map (D.temper Y h.here c 0) ≫ D.anthem Y p l u ≫
      (fwd C l).map (Backdrop.plumb b α.spanway) := by
  have ha : 0 ≤ w.cost Y := e.valid.cost_nonneg Y
  have f := k.base_le Y ht ha
  have m := k.mono_bump Y l ht ha
  have st : s ≤ t := (le_add_of_nonneg_right ((h.courier k e).nonneg Y)).trans (h.leap_fee k e b Y hs ht)
  have eq := k.read_plumb_wider Y l k le_rfl (.refl _ _) ht ha (k.pocket _ ht) f le_rfl g' u
  erw [E.plumb_id _ k.here,(fwd C l).map_id,Category.id_comp] at eq
  rw [(fwd C l).map_comp,Category.assoc]
  refine cross_mono ((k.baseFloor ℊ k.base_stamp).send (k.pocket ℊ ht)
      ((Γ (W.stage ℊ rs 1)).map (homOfLE f))) eq
    (h.read_plumb_wider Y l k b α.spanway hs le_rfl (k.pocket _ ht) f st g u) ?_
  rw [h.fwd_courierSlot]

  have := h.one
  erw [← Box.SeesG.send_comp]
  exact congrArg _ (sat_Gspan (h.dispatch k e α Y ℊ) _ _ ((h.courier k e).nonneg Y)
    ((h.courier k e).ship_end Y l (h.end_ward Y k α.spanway g) (k.end_ward Y k (.refl _ _) g')
      k.orderly (h.contact k α.spanway) W.station.restr_self (h.gate_restr k e α) u)
    _ le_rfl st)


theorem steer (g : p.slab.hi ≤ c) (g' : q.slab.hi ≤ d)
    {P : Pool C} (free : Free P (D.foot p.face ∪ E.foot q.face)) :
    h.courierSlot Y k e α b hs ht ≫ E.temper Y k.here d (w.cost Y) =
      D.temper Y h.here c 0 ≫ Backdrop.haul P b Y α :=
  Backdrop.realizes b Y α k.here free default (h.steer_row Y k e α b hs ht default g g')

end WX.Anchor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
