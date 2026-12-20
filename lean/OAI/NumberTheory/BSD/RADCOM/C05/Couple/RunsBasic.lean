module
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Runs
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.SlotBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Basic

/-!
# Running grids: reference change and mass

* Changing test width and anchor, with corresponding mass change, does not
  affect whether a grid runs or is sound.
* For padded systems, the grid at each level runs with common mass.
* Basic identities on response. Here we do not yet tackle freezing or
  spectator independence.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet Couple
open scoped Classical

variable {T : Tower} {C : Sheet} {k : Kinds}
  {s t : Shape k} {P : HMat ℕ} {F : Face} {rw : Bool} {m : ℝ}
  {L R L' R' : Slot k}

/-! ## Changing reference -/

namespace Shape.Same

theorem dom (h : s.Same t) (rw) : s.dom rw = t.dom rw := by
  simp only [Shape.dom]
  rw [h.wall]
  congr 1
  · exact funext fun _ => propext h.allows
  · exact funext fun _ => propext h.node

theorem all (h : s.Same t) (rw) : s.all rw = t.all rw := by
  simp only [Shape.all]
  rw [h.dom]
  congr 1
  exact funext fun _ => propext h.face

theorem sections (h : s.Same t) (W : Grid T C) :
    W.sections s = W.sections t :=
  congrArg W.complete (funext fun _ => propext h.node)

variable [C.Length]

theorem vol (h : s.Same t) (W : Grid T C) (F A) :
    W.vol s F A = W.vol t F A := by
  rw [Grid.vol, Grid.vol, h.sections]

theorem ratio [HMat.RegionTheory] (h : s.Same t) (hf : s.IsFace F)
    (W : Grid T C) (m A) :
    W.ratio s m F A = W.ratio t (m * s.I.relDelta t.I) F A := by
  rw [Grid.ratio, Grid.ratio, h.vol, h.cap hf, mul_assoc]

theorem deficit [HMat.RegionTheory] (h : s.Same t) (hf : s.IsFace F)
    (W : Grid T C) (m A) :
    W.deficit s m F A = s.I.relDelta t.I * W.deficit t (m * s.I.relDelta t.I) F A := by
  rw [Grid.deficit, Grid.deficit, h.vol, h.cap hf, mul_sub, ← div_div,
    mul_div_cancel₀ _ h.relDelta_pos.ne']

end Shape.Same

namespace Grid

section
variable [C.Length] [HMat.RegionTheory] {W : Grid T C}

theorem Full.rebase (g : W.Full s rw m F) (h : s.Same t) (hf : s.IsFace F) :
    W.Full t rw (m * s.I.relDelta t.I) F := by
  intro A ha
  rw [← h.vol, g (h.valid.mpr ha), h.cap hf, mul_assoc]

variable [C.Linear KB]

theorem IsGrid.rebase (g : W.IsGrid s rw m) (h : s.Same t) :
    W.IsGrid t rw (m * s.I.relDelta t.I) where
  toRegular := by rw [← h.dom]; exact g.toRegular
  cuts := by rw [← h.dom]; exact g.cuts
  rk hf ha := by
    rw [g.rk (h.node.mpr hf) (h.valid.mpr ha), h.cap (h.face.mpr hf.face), mul_assoc]

theorem Good.rebase (g : W.Good s P m) (h : s.Same t) :
    W.Good t P (m * s.I.relDelta t.I) where
  toIsGrid := g.toIsGrid.rebase h
  full hf ho := (g.full (h.face.mpr hf) ho).rebase h (h.face.mpr hf)
  cofinal hm c _ ha hp ε he := by
    have hm' := (mul_pos_iff_of_pos_right h.relDelta_pos).mp hm
    obtain ⟨B,hb,hbp,hbe,hv⟩ := g.cofinal hm' c (h.valid.mpr ha)
      ((h.cap_pos s.face_empty).mpr hp) ε he
    exact ⟨B, h.valid.mp hb, (h.cap_pos s.face_empty).mp hbp, hbe, by rwa [← h.ratio s.face_empty]⟩

theorem IsGrid.massAt (g : W.IsGrid L.shape rw m) (hi : L.Independent) :
    W.massAt L = m := by
  rw [Grid.massAt, anchorOb, g.rk hi.node (L.valid_width.ofRat rw), hi.cap, mul_one]

theorem IsGrid.massAt_change (g : W.IsGrid L.shape rw m) (hi : L.Independent)
    (h : L.Same R) :
    W.massAt R = m * L.width.relDelta R.width :=
  (g.rebase h.shape).massAt (hi.congr h)

theorem Good.sound (g : W.Good L.shape L.pair m) (hi : L.Independent) :
    W.Sound L :=
  ⟨by rw [g.massAt hi]; exact g, hi⟩

theorem Good.runs (g : W.Good L.shape L.pair m) (hi : L.Independent) (hm : 0 < m) :
    W.Runs L :=
  ⟨g.sound hi, by rwa [g.massAt hi]⟩

theorem Sound.mass_change (g : W.Sound L) (h : L.Same R) :
    W.massAt R = W.massAt L * L.width.relDelta R.width :=
  g.massAt_change g.ind h

theorem Sound.change (g : W.Sound L) (h : L.Same R) : W.Sound R :=
  ((h.pair ▸ g.toGood.rebase h.shape : W.Good R.shape R.pair _)).sound (g.ind.congr h)

theorem Runs.change (g : W.Runs L) (h : L.Same R) : W.Runs R :=
  ⟨g.toSound.change h, by rw [g.mass_change h]; exact mul_pos g.pos h.relDelta_pos⟩

end

/-! ## Response syntax -/

@[simp] theorem after_zero (W : Grid T C) : W.after (0 : Slot k) = W := by
  simp [after]

theorem after_after (W : Grid T C) (L R : Slot k) :
    (W.after L).after R = W.after (L+R) :=
  W.freeze_freeze ..

theorem after_comm (W : Grid T C) (L R : Slot k) :
    (W.after L).after R = (W.after R).after L := by
  rw [after_after, after_after, add_comm]

variable [C.Length]

@[simp] theorem response_zero (W : Grid T C) (L : Slot k) :
    W.response L 0 = W.dens L := by rw [response, after_zero]

theorem response_after (W : Grid T C) (L R R' : Slot k) :
    (W.after R).response L R' = W.response L (R+R') := by
  rw [response, response, after_after]

theorem massAt_nonneg (W : Grid T C) (L : Slot k) : 0 ≤ W.massAt L :=
  Ob.rk_nonneg _

theorem dens_nonneg (W : Grid T C) (L : Slot k) : 0 ≤ W.dens L :=
  div_nonneg (Ob.rk_nonneg _) (W.massAt_nonneg L)

theorem response_nonneg (W : Grid T C) (L R : Slot k) : 0 ≤ W.response L R :=
  dens_nonneg ..

variable [HMat.RegionTheory]

theorem dens_ratio (W : Grid T C) (L : Slot k) :
    W.dens L = W.ratio L.shape (W.massAt L) ∅ L.width := by
  rw [dens, ratio, Slot.width, L.shape.cap_empty_self, mul_one]

theorem dens_deficit (W : Grid T C) (L : Slot k) :
    1 - W.dens L = W.deficit L.shape (W.massAt L) ∅ L.width := by
  rw [dens, deficit, Slot.width, L.shape.cap_empty_self]

variable [C.Linear KB] {W : Grid T C}

theorem IsGrid.dens_ratio_change (g : W.IsGrid L.shape rw m) (hi : L.Independent)
    (h : L.Same R) :
    W.dens R = W.ratio L.shape m ∅ R.width := by
  rw [h.shape.ratio L.shape.face_empty, dens_ratio, g.massAt_change hi h]

theorem IsGrid.dens_deficit_change (g : W.IsGrid L.shape rw m) (hi : L.Independent)
    (h : L.Same R) :
    L.width.relDelta R.width * (1 - W.dens R) = W.deficit L.shape m ∅ R.width := by
  rw [h.shape.deficit L.shape.face_empty, dens_deficit, g.massAt_change hi h]

theorem Sound.dens_eq (g : W.Sound L) (h : L.Same R) (he : L.width = R.width) :
    W.dens L = W.dens R := by
  rw [g.dens_ratio_change g.ind h, dens_ratio, he]

theorem Runs.dens_full (g : W.Runs L) (h : L.pair = 0) : W.dens L = 1 := by
  have ho : (∅ : Face).Ortho L.pair := h ▸ HMat.TEq.refl _ _
  rw [dens, g.full L.shape.face_empty ho L.valid_width, Slot.width, L.shape.cap_empty_self,
    mul_one, div_self g.pos.ne']

theorem Runs.exists_dens (g : W.Runs L) (c : Bool) {ε : ℝ} (he : 0 < ε) :
    ∃ R, L.Same R ∧ L.shape.part (!c) = R.shape.part (!c) ∧ 1 - ε ≤ W.dens R := by
  obtain ⟨A,ha,hp,he,hv⟩ := g.cofinal g.pos c L.valid_width L.shape.face_empty.cap_self_pos ε he
  obtain ⟨R,h,rfl⟩ := Slot.exists_change ha hp
  exact ⟨R,h,Shape.I_injective he.symm,by rwa [g.dens_ratio_change g.ind h]⟩

end Grid

/-! ## Padding -/

namespace PadGrid

variable {p a : Finset ℕ} {W Y : PadGrid T C}

@[simp] theorem after_zero (W : PadGrid T C) : W.after (0 : Slot k) = W := by
  cases W
  simp [after, freeze]

theorem after_after (W : PadGrid T C) (L R : Slot k) :
    (W.after L).after R = W.after (L+R) := by
  simp [after, freeze, Grid.freeze_freeze, Finset.union_assoc, add_assoc]

theorem after_comm (W : PadGrid T C) (L R : Slot k) :
    (W.after L).after R = (W.after R).after L := by
  rw [after_after, after_after, add_comm]

variable [C.Tensor]

theorem Split.rebase (g : W.Split s rw p Y) (h : s.Same t) : W.Split t rw p Y where
  left ha hb hd hf hv := g.left ha hb hd
    ((h.add (.refl _)).point.mpr hf) ((h.add (.refl _)).valid.mpr hv)
  right ha hb hd hf hv := by
    rw [← (h.add (.refl _)).dom]
    exact g.right ha hb hd hf hv
  assoc ha hb hc hd hd' hd'' hf hg hi hA hB hC := g.assoc ha hb hc hd hd' hd''
    ((h.add (.refl _)).point.mpr hf) hg hi ((h.add (.refl _)).valid.mpr hA) hB hC

variable [C.Length] [C.Linear KB]

theorem Good.good_ground (g : W.Good s P p Y m) : W.ground.Good s P m := by
  simpa only [ground, Kinds.coord_empty, add_zero] using g.good (Finset.empty_subset p)

theorem Good.good_level (g : W.Good L.shape L.pair p Y m) (ha : a ⊆ p) :
    (W.grid a).Good (L + Slot.bare (k.coord a)).shape (L + Slot.bare (k.coord a)).pair m := by
  simpa using g.good ha

theorem Sound.ground (g : W.Sound p Y L) : W.ground.Sound L :=
  ⟨g.good_ground,g.ind⟩

theorem Runs.ground (g : W.Runs p Y L) : W.ground.Runs L :=
  ⟨g.toSound.ground,g.pos⟩

theorem Sound.ind_level (g : W.Sound p Y L) (ha : a ⊆ p) :
    (L + Slot.bare (k.coord a)).Independent :=
  Slot.independent_add_bare g.ind (g.apart.smaller_right (k.fits_coord ha))

variable [HMat.RegionTheory]

theorem Sound.level (g : W.Sound p Y L) (ha : a ⊆ p) :
    (W.grid a).Sound (L + Slot.bare (k.coord a)) :=
  (g.good_level ha).sound (g.ind_level ha)

theorem Sound.mass_level (g : W.Sound p Y L) (ha : a ⊆ p) :
    (W.grid a).massAt (L + Slot.bare (k.coord a)) = W.ground.massAt L :=
  (g.good_level ha).massAt (g.ind_level ha)

theorem Runs.level (g : W.Runs p Y L) (ha : a ⊆ p) :
    (W.grid a).Runs (L + Slot.bare (k.coord a)) :=
  (g.good_level ha).runs (g.ind_level ha) g.pos

theorem Good.sound (g : W.Good L.shape L.pair p Y m) (hi : L.Independent)
    (ha : L.shape.Apart (k.coord p)) (ht : Y.Trailing k p) : W.Sound p Y L :=
  ⟨by rw [g.good_ground.massAt hi]; exact g, hi, ha, ht⟩

theorem Good.runs (g : W.Good L.shape L.pair p Y m) (hi : L.Independent)
    (ha : L.shape.Apart (k.coord p)) (ht : Y.Trailing k p) (hm : 0 < m) :
    W.Runs p Y L :=
  ⟨g.sound hi ha ht, by rwa [g.good_ground.massAt hi]⟩

theorem Sound.change (g : W.Sound p Y L) (h : L.Same R) : W.Sound p Y R where
  toSplit := g.toSplit.rebase h.shape
  trail := g.trail
  ind := g.ind.congr h
  apart := (h.shape.apart (.refl _)).mp g.apart
  good {a} ha := by
    have hb := h.add_right (Slot.bare (k.coord a))
    have hc := (g.good_level ha).toIsGrid.massAt_change (g.ind_level ha) hb
    rw [h.relDelta_add (.refl _) (g.ind_level ha), HMat.relDelta_self (Slot.nonneg _),
      mul_one, ← g.ground.mass_change h] at hc
    have hz := ((g.level ha).change hb).toGood
    rw [hc] at hz
    simpa using hz

theorem Runs.change (g : W.Runs p Y L) (h : L.Same R) : W.Runs p Y R :=
  ⟨g.toSound.change h, (g.ground.change h).pos⟩

end PadGrid

end OAI.NumberTheory.BSD.RADCOM.C05
