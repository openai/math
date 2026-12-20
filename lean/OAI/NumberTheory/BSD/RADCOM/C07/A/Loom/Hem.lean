module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Direct
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Balance

/-!
# Horizontal shortening

On cells, cone rank after horizontal shortening gives the cost of
touching a horizontal slab. This yields the horizontal input to tangency.
Also, vertical discount is inherited.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones
open Set

open Single Sheet

variable {W : Coh} [W.Here] [W.TorComplete] {Ps : GoodSet}
  {s : CombStage W Ps} {Λ : Type*}

structure Hem {C : Sheet} (F G : Frame Λ C.Cut) (B : Box) (r : C.Charge)
    (m a c d : ℝ) (i : Λ) (f : C.Arr) : Prop where
  long : F.Base B r m a c
  short : G.Base B r (m * ((c-d)/c)) a (c-d)
  src : f.src.full = G.hi
  tgt : f.tgt.full = F.hi
  im : f.im = F.z i d
  box ⦃A : Box⦄ : A ≤ B → f.comap (F.box A) = G.box A
  slab ⦃A : Box⦄ : A ≤ B → ∀ g y,
    f.comap (F.slab .vert g y A) = G.slab .vert g y A
  other ⦃A : Box⦄ : A ≤ B → ∀ g, g ≠ i → ∀ y z,
    f.comap (F.rect g y z A) = G.rect g y z A
  same ⦃A : Box⦄ : A ≤ B → ∀ y z,
    f.comap (F.rect i y z A) = G.rect i y (z-d) A

namespace Hem
variable {C : Sheet} {F G : Frame Λ C.Cut} {B A : Box} {r : C.Charge}
  {m a c d : ℝ} {i : Λ} {f : C.Arr}
  (h : Hem F G B r m a c d i f)
  {P : Price} {D : Cell}
include h

lemma comap_span {test : Λ → ℝ → ℝ → Prop}
    (ha : A ≤ B) (neq : ∀ g y z, test g y z → g ≠ i) :
    f.comap (F.span P test A) = G.span P test A := by
  apply le_antisymm
  · refine h.short.le_span ha ((f.comap_le_full _).trans h.src.le) ?_
    intro g y z hg _ le py
    rw [← h.other (le.trans ha) _ (neq g y z hg)]
    exact f.comap_mono (h.long.span_le_rect ha le hg py)
  · have m' : G.span P test A ≤ f.src.full := (h.short.span_le_hi ha).trans h.src.ge
    rw [← Arr.map_le_iff_le_comap m']
    refine h.long.le_span ha ((f.map_le_full _).trans h.tgt.le) ?_
    intro g y z hg _ le py
    rw [Arr.map_le_iff_le_comap m', h.other (le.trans ha) _ (neq g y z hg)]
    exact h.short.span_le_rect ha le hg py

variable [Infinite Λ]

lemma comap_cone (ha : A ≤ B) (hp : P.Valid A.band) :
    f.comap (F.cone P A) = G.cone P A := by
  have inf := (finite_singleton i).infinite_compl
  rw [← h.long.generate ha hp inf, ← h.short.generate ha hp inf]
  exact h.comap_span ha fun _ _ _ hf => hf

lemma inherit_discount (hD : D.box ≤ B) (hp : P.Valid D.band) {g} (neq : g ≠ i)
    {e} (discount : F.Discount D P .vert g e) :
    G.Discount D P .vert g e := by
  have tri : f.comap (F.triangle (bump P .vert e) g D.box) =
      G.triangle (bump P .vert e) g D.box :=
    h.comap_span hD (by rintro _ _ _ rfl; exact neq)
  have le := f.comap_mono discount
  unfold Grid.onCell at le
  simp only [Arr.comap_inf,h.box (D.floor_le.trans hD),h.comap_cone hD hp,
    h.slab hD,tri] at le
  exact le

lemma discount (hD : D.box ≤ B) (hp : P.Valid D.band) :
    F.Discount D P .horiz i d := by
  refine le_inf (inf_le_left.trans inf_le_left)
    (le_trans (inf_le_inf inf_le_right inf_le_right) ?_)
  refine h.long.le_span hD (inf_le_left.trans (h.long.nested_cone.bound hD).2) ?_
  rintro _ y z rfl A le paid
  rcases le_total z d with zd | zd
  · exact inf_le_right.trans (h.long.slab_le_rect hD le zd)
  have p : Paid P y (z-d) A := by
    refine ⟨paid.y_nonneg, sub_nonneg.mpr zd, ?_⟩
    intro t ht
    have u := paid.le t ht
    simp only [bump_surplus, Side.scale, one_mul] at u
    linarith only [u]
  rw [inf_comm, Frame.slab,
    sup_inf_assoc_of_le _ (h.long.nested_cone.bound hD).1]
  refine sup_le ((h.long.grid.anti le hD).trans (h.long.nested_rect.bound (le.trans hD)).1) ?_
  rw [Frame.packet, ← h.im, ← Arr.map_comap,
    Arr.map_le_iff_le_comap (f.comap_le_full _), h.comap_cone hD hp, h.same (le.trans hD)]
  exact h.short.cone_le_rect hD le p

omit [Infinite Λ] in
lemma touch_eq (hD : D.box ≤ B) :
    F.touch P .horiz i d D =
      (F.onCell (F.cone P) D ⊔ f.im) ⊓ F.box D.floor := by
  have raw : F.onCell (F.slab .horiz i d) D =
      F.slab .horiz i d D.box ⊓ F.box D.floor := inf_comm ..
  rw [sup_inf_assoc_of_le _ Grid.onCell_le,
    Frame.touch, raw,
    Frame.slab, sup_inf_assoc_of_le _ (h.long.grid.anti D.floor_le hD),
    ← sup_assoc, sup_eq_left.mpr (h.long.nested_cone.le_onCell h.long.grid hD),
    h.im]
  rfl

lemma amount_diff (hD : D.box ≤ B) (hp : P.Valid D.band) :
    F.amount r (F.cone P) D - G.amount r (G.cone P) D =
      F.earn r P .horiz i d D := by
  have fl := h.box (D.floor_le.trans hD)
  have k : f.comap (F.onCell (F.cone P) D) = G.onCell (G.cone P) D := by
    rw [Grid.onCell,Arr.comap_inf, fl, h.comap_cone hD hp]
    rfl
  have vt := r.val (F.onCell (F.cone P) D ⊔ f.im) (F.box D.floor)
  rw [← h.touch_eq hD, sup_right_comm, sup_eq_right.mpr Grid.onCell_le] at vt
  unfold Grid.amount Frame.earn
  rw [← fl, ← k]
  linarith only [CombStage.q_comap r (f := f) rfl (F.box D.floor),
    CombStage.q_comap r (f := f) rfl (F.onCell (F.cone P) D), vt]

lemma touchRank (hD : D.box ≤ B) (hp : P.Valid D.band) (bal : Balance P D a c)
    (hd : d ≤ c/2) :
    F.TouchRank r m a c D P .horiz i d := by
  change F.earn .. = m * D.integral (touchDensity P .horiz d a c)
  rw [← h.amount_diff hD hp, h.long.rank hD hp, h.short.rank hD hp, mul_assoc,
    ← bal.frac_diff_horiz h.long.a_pos h.long.c_pos hp hd]
  ring

end Hem

namespace Weaves

variable [Infinite Λ] {v : Warp W Λ} {z : ℝ → Weft s Λ} {a c : ℝ}
  (w : Weaves v z a) (rc : RatReal c) (hc : 0 < c)
include w rc hc

lemma base :
    (v.frame (z c)).Base v.B s.q (v.mass s (z c).obj) a c :=
  let f := w.good.regular (w.shuttle.good rc hc)
  let direct := w.direct rc hc
  ⟨f,direct,f.rank_of_db (w.db rc hc) direct f.coneSplit⟩

lemma hem {d} (rd : RatReal d) (hd : 0 ≤ d) (lt : d < c) (i : Λ) :
    ∃ f, Hem (v.frame (z c)) (v.frame (z (c-d))) v.B s.q
      (v.mass s (z c).obj) a c d i f := by
  obtain ⟨f,t⟩ := w.shuttle.shorten rc rd hd lt i
  have on := s.on_id_mul t.on v.obj
  have l := w.shuttle.good rc hc
  have p := sub_pos.mpr lt
  have rp := rc.sub rd
  have r := w.shuttle.good rp p
  refine ⟨_, w.base rc hc, ?_, congrArg _ on.src, congrArg _ on.tgt, ?_,
    fun A _ => s.comap_cylinder (w.good.host A) r.bundle l.bundle t.on t.mono,
    ?_, ?_, ?_⟩
  · have mass : v.mass s (z c).obj * ((c-d)/c) = v.mass s (z (c-d)).obj := by
      unfold LoomBed.mass
      rw [w.shuttle.rank rc hc,w.shuttle.rank rp p]
      field_simp
    rw [mass]
    exact w.base rp p
  · rw [Arr.im_mul,Ob.im_id,t.im]
    rfl
  · intro A hA g y
    rw [v.slab_vert,v.slab_vert,← w.good.sup_vert s hA]
    exact s.comap_cylinder (w.good.host_slab A g y) r.bundle l.bundle t.on t.mono
  · intro A hA g ne y x
    rw [w.good.rect _ _ _ _ hA,w.good.rect _ _ _ _ hA,
      s.comap_cross (w.good.host_slab A g y) r.bundle l.bundle t.on (l.fan.mem ..).2,
      t.other ne]
  · intro A hA y x
    rw [w.good.rect _ _ _ _ hA,w.good.rect _ _ _ _ hA,
      s.comap_cross (w.good.host_slab A i y) r.bundle l.bundle t.on (l.fan.mem ..).2,
      t.same]

lemma steady :
    (v.frame (z c)).Steady v.B s.q (v.mass s (z c).obj) a c := by
  refine ⟨w.base rc hc, ?_⟩
  intro D hD P hp bal g d rd hd le
  obtain ⟨_,t⟩ := w.hem rc hc rd hd (le.trans_lt (half_lt_self hc)) g
  exact ⟨t.discount hD hp, t.touchRank hD hp bal le⟩

end Weaves
end OAI.NumberTheory.BSD.RADCOM.Cones
