module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Negative
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tea
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Optics
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Kindling
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Notch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Transmission

/-!
# Integral rectangle control of bands

Raise by pins to fill the desired interval of a local scalar
band, not just with finite coefficients but integrally.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Raw
open SharedCat Common P2 P4 Cabin

variable {C : Context} {b : Cabin C} {a : Spokes} {D E F : Sheet C} {v : Place ℚ} {k l : ℝ}

/-- An integral feed compatible with the finite-coefficient tap. -/
def Feed (a : Spokes) (D E : Sheet C) (v : Place ℚ) (k l : ℝ)
    (f : E.lamp ⟶ ((D.source a).band v).B k l) : Prop :=
     ∀ (M : FAb),
       ∃ u : E.W.obj M.obj ⟶ ((D.wide a M).band v).J k,
         (u ≫ ((D.wide a M).band v).jetι k ≫ ((D.shift E a a M).localMap v).mapL =
           E.kindling a M v ≫ ((E.wide a M).band v).jetι 0) ∧
         (E.litAt _).hom ≫ (C.R.eval.obj M.obj).map f =
           u ≫ ((D.wide a M).band v).jetπ k l ≫ (D.evalB a M v k l).hom

/-- Raised wiring heats the integral band, compatibly with the
finite-coefficient tap. -/
def Fever (a : Spokes) (D E : Sheet C) (v : Place ℚ) (k l : ℝ) : Prop :=
  ∃ f, IsSplitEpi f ∧ Feed a D E v k l f

namespace Fever

section Wide

lemma corners (a : Spokes) (p : Cut Pole) :
    ∃ r : ℝ, ∀ (b : Cabin C), b.Fits a → ∀ D : Sheet C,
      (∀ i ∈ a.face, r ≤ D.width i) →
      Corners (b.stamp a p :: b.spokes a) (b.rect D) Twist.Wide := by
  obtain ⟨r,c⟩ := Tea.all (C := C) a
  let z : Tea.Block a := -Twist.unary ⟨a.root,a.root_mem⟩ p.val
  obtain ⟨s,d⟩ := Tea.corners (C := C) a z (leaves a).toList
    (fun _ m => Finset.mem_of_mem_erase (Finset.mem_toList.mp m))
  refine ⟨max r s, fun b h D g => (Corners.cons ..).mpr ⟨c b h D (fun i m => (le_max_left ..).trans (g i m)),?_⟩⟩
  have e := d h D (fun i m => (le_max_right ..).trans (g i m))
  rw [Twist.extend_neg,Twist.extend_unary,← sub_eq_add_neg] at e
  exact e

lemma regular (h : b.Fits a) (p) :
    QSlot.Regular b.backing (b.stamp a p :: b.spokes a) :=
  b.backing_sheaf.regular (b.backing_frame.forest_clean .edgeFrame (h.forest_mark ..))

variable (h : b.Covers D a)
include h

lemma epi_res {p} (c : Corners (b.stamp a p :: b.spokes a) (b.rect D) Twist.Wide)
    (f : Folio.Sends (b.backing) (b.cover D) (b.notch a p (b.rect D))) :
    Epi f.res := by
  rw [f.res_of_proj]
  exact ((regular h.fits p).isProjection
    (c.mono fun _ hw => b.backing_frame.concentrated hw)).epi

lemma epi_prefix (c : Corners (b.stamp a (mark v l) :: b.spokes a) (b.rect D) Twist.Wide) :
    IsSplitEpi (D.rawPrefix a v l) := by
  have e : b.slice D a v 0 l = b.notch a (mark v l) (b.rect D) := by simp [slice,marked,notch]
  have g : b.cover D ≤ b.slice D a v 0 l := by
    rw [e]
    exact Folio.le_of_subset le_rfl (List.nil_subset _)
  have : Epi (Folio.restrict (b.backing) g) := by
    revert g; rw [e]; intro g; exact epi_res h c _
  exact raw_epi h.room.caption (h.shot.captionB ..) g this

lemma self (c : Corners (b.stamp a (mark v l) :: b.spokes a) (b.rect D) Twist.Wide) :
    Fever a D D v 0 l := by
  refine ⟨_,epi_prefix h c,fun M => ⟨D.kindling a M v, ?_, ?_⟩⟩
  · simp [D.shift_refl h.valid M]
  rw [D.kindling_eval _ _ h.valid]

end Wide

section Shift
open Wide Subobject

variable {X Y : Band (Curr C)} {k' l' : ℝ}

structure InStep (f : X ⟶ Y) (k k' : ℝ) : Prop where
  depth : (Y.depth k').pull f.mapL = X.depth k
  iso : IsIso f

variable {f : X ⟶ Y}

lemma InStep.allows (h : InStep f k k') : f.Allows k k' :=
  (f.allows_iff_depth ..).mpr h.depth.ge

lemma InStep.jet (h : InStep f k k') : IsIso (f.mapJ h.allows) := by
  have := h.iso
  have d : (inv f).Allows k' k := by
    rw [Band.Hom.allows_iff_depth,← h.depth,← pull_comp,← Band.Hom.mapL_comp]
    simp
  refine ⟨(inv f).mapJ d, ?_, ?_⟩
  · rw [Band.Hom.mapJ_mapJ,Band.Hom.congr_mapJ (IsIso.hom_inv_id _),Band.Hom.mapJ_id _ le_rfl]
    simp
  · rw [Band.Hom.mapJ_mapJ,Band.Hom.congr_mapJ (IsIso.inv_hom_id _),Band.Hom.mapJ_id _ le_rfl]
    simp

variable (h : b.Covers D a) (h' : b.Covers E a)
variable (m : b.slice D a v k l ≤ b.slice E a v k' l')

abbrev raised (h : b.Covers D a) (h' : b.Covers E a) (v : Place ℚ) (k l k' l' : ℝ) :
    ((D.source a).band v).B k l ⟶ ((E.source a).band v).B k' l' :=
  (h.shot.wire.dressB v k l).res (h'.shot.wire.dressB v k' l')

include m in
@[reassoc] lemma raised_map (d : D ≤ E) (M : FAb) (r : b.Reads M D E a a v k l k' l')
    (hk : ((D.shift E a a M).localMap v).Allows k k')
    (hl : ((D.shift E a a M).localMap v).Allows l l') :
    (D.evalB a M v k l).hom ≫ (C.R.eval.obj M.obj).map (raised h h' v k l k' l') =
    ((D.shift E a a M).localMap v).app hk hl ≫ (E.evalB a M v k' l').hom := by
  rw [← cancel_epi (h.tape M v k l).hom,h.tape_shift_assoc h' M v d le_rfl r,
    Covers.tape_eq,Covers.tape_eq,Covers.imageB_eval_assoc,Covers.imageB_eval]
  exact (b.camera.res (h.shot.captionB ..) (h'.shot.captionB ..) m M.obj).symm

include h h' in
lemma transfer (d : D ≤ E) (e : E ≤ F)
    (r : ∀ M, b.Reads M D E a a v k l k' l')
    (s : IsIso (Folio.restrict (b.backing) m))
    (hk : ∀ M, InStep ((D.shift E a a M).localMap v) k k')
    (hl : ∀ M, InStep ((D.shift E a a M).localMap v) l l')
    (g : Fever a E F v k' l') : Fever a D F v k l := by
  obtain ⟨u,epi,hu⟩ := g
  have iso : IsIso (raised h h' v k l k' l') :=
    raw_iso (h.shot.captionB ..) (h'.shot.captionB ..) m s
  refine ⟨u ≫ inv (raised h h' v k l k' l'),inferInstance,fun M => ?_⟩
  obtain ⟨x,a₁,a₂⟩ := hu M
  have := (hk M).jet
  refine ⟨x ≫ inv (((D.shift E a a M).localMap v).mapJ (hk M).allows), ?_, ?_⟩
  · have p : Pass D E a a := ⟨d,le_rfl,h.valid,h.valid⟩
    have q : Pass E F a a := ⟨e,le_rfl,h.valid,h.valid⟩
    rw [← p.shift_shift q,Hom.localMap_comp,Band.Hom.mapL_comp,
      Category.assoc,Band.Hom.jetι_mapL_assoc _ (hk M).allows,IsIso.inv_hom_id_assoc,a₁]
  rw [← cancel_mono ((C.R.eval.obj M.obj).map (raised h h' v k l k' l'))]
  simp only [Category.assoc]
  rw [← Functor.map_comp,Category.assoc,IsIso.inv_hom_id,Category.comp_id,a₂, raised_map h h' m d M (r M) (hk M).allows (hl M).allows,
    ← Band.Hom.mapJ_π_assoc,IsIso.inv_hom_id_assoc]

end Shift

section Away

variable {i : ℝ} {q : Cut Pole}

lemma neutral (h : b.Fits a) (hi : i ∈ a.face)
    (hq : Away q.val v) (t) :
    SlotAcyclic (RΓ (b.backing))
      (b.nick i q :: b.stamp a (mark v t) :: b.spokes a) := by
  obtain rfl|ne := eq_or_ne i a.root
  · apply SlotAcyclic.subset (b.backing_frame.cr (b.axis a.root) (hq.sep t))
    simp [nick,stamp]
  · obtain ⟨r,c⟩ := mark_back a i v t
    have hi' : a.Leaf i := ⟨hi,ne⟩
    apply (b.backing_frame.paid (h.rule_back hi' c) (hq.sep r)).subset
    simp [nick,b.seam_mem a hi']

lemma away_iso (h : b.Fits a) (hi : i ∈ a.face)
    (hq : Away q.val v) (t) {J K : b.T}
    (s : Folio.Sends (b.backing) (b.notch a (mark v t) J) (b.notch a (mark v t) K))
    (e : J + (b.nick i q).val = K) : IsIso s.res := by
  have e' : J = K - (b.nick i q).val := eq_sub_of_add_eq e
  subst J
  rw [s.res_of_deg]
  have w : IsIso (QSlot.inc (QSlot (b.backing) (b.stamp a (mark v t) :: b.spokes a)) (b.nick i q) K) := (b.backing_sheaf.iso_qslot_iff (regular h _)).mpr
    (neutral h hi hq t) K
  exact inferInstanceAs (IsIso ((sections ..).map (QSlot.inc
    (QSlot (b.backing) (b.stamp a (mark v t) :: b.spokes a)) (b.nick i q) K)))

lemma away (ha : Valid C a) (hi : i ∈ a.face)
    {t} {w} {U : Zones w} (p : Beam D E i U t) (ne : v ≠ w)
    (e : E ≤ F) (g : Fever a E F v k l) : Fever a D F v k l := by
  obtain ⟨b,h⟩ := (eventually_covers D ha).exists
  have h' := p.covers h (h.fits hi)
  have m : b.slice D a v k l ≤ b.slice E a v k l :=
    Folio.le_of_subset (b.top_mono _ _ p.le rfl le_rfl) (fun _ => id)
  have s (k) (M) : InStep ((D.shift E a a M).localMap v) k k :=
    ⟨p.depth_other hi ha M ne k,(p.strictIso hi ha M ne).isIso⟩
  refine transfer h h' m p.le e (fun M => b.reads_same M p.le rfl v le_rfl le_rfl)
    ?_ (s k) (s l) g
  have q : Away (part w U t).val v := by
    intro x hw
    simp only [part,Pole.smul_apply]
    rw [Pole.sector_off]
    · simp
    · simp [hw,ne]
  exact away_iso h.fits hi q (l-k) _ (p.top (h.fits hi) a _)

end Away

lemma here (ha : Valid C a) {t} (p : Beam D E a.root (⊤ : Zones v) t)
    (e : E ≤ F) (g : Fever a E F v (k+t) (l+t)) : Fever a D F v k l := by
  obtain ⟨b,h⟩ := (eventually_covers D ha).exists
  have h' := p.covers h h.fits.hub
  have u (k : ℝ) :
      b.top D a (Finsupp.single v (-k)) = b.top E a (Finsupp.single v (-(k+t))) := by
    rw [top,top,b.rect_add D h.fits.hub p.rootLift.root (fun i n => (p.rootLift.off i n).symm),
      ← rise_apply,add_assoc,← map_add,← Finsupp.single_add]
    congr 3
    abel
  have m : b.slice D a v k l = b.slice E a v (k+t) (l+t) := by
    rw [slice,slice,marked,marked,u,add_sub_add_right_eq_sub]
  have s (k) (M) : InStep ((D.shift E a a M).localMap v) k (k+t) := by
    have := p.rootLift.inflate.isIso ha M
    refine ⟨p.depth_here ha M k,
      (inv (D.shift E a a M)).localMap v, ?_, ?_⟩ <;> simp [← Wide.Hom.localMap_comp]
  refine transfer h h' m.le p.le e (fun M => ?_) ?_ (s k) (s l) g
  · apply b.reads_of_both M (u _).le
    rw [max_add_add_right]
    exact (u _).le
  · exact Folio.Sends.res_iso _ (Folio.sends _ m.ge)

lemma at_source (ha : Valid C a) (v : Place ℚ) (l : ℝ) :
    ∃ r, ∀ D : Sheet C, (∀ i ∈ a.face, r ≤ D.width i) → Fever a D D v 0 l := by
  obtain ⟨r,u⟩ := corners (C := C) a (mark v l)
  refine ⟨r,fun D g => ?_⟩
  obtain ⟨b,h⟩ := (eventually_covers D ha).exists
  exact self h (u _ h.fits D g)

end Fever
end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
