module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Band
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sonar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.FullMotion

/-!
# Viewing in the full-cap convention

`markChart` is the viewer of R, obtained by sonar on
`markIntegral` (the integral viewer). Thus all reduction
rules (peer_sonar_red etc.) apply as-is.
At the single-place cap this equals `bandChart`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Viewer
open P2 _root_.CategoryTheory CategoryTheory

universe h
variable {P Q : Type*} [Category.{h} P] [Category.{h} Q] [Preadditive P] [Preadditive Q]
variable {F : P ⥤ Q} [F.Additive]
    {X X' Y Y' : Obj P} {x y : Q}
    (r : Viewer F X x) (s : Viewer F Y y)

lemma peer_back (e : X ≅ X') :
    (r.along e).peer r e.inv = 𝟙 _ := by
  have := peer_comp r (r.along e) r e.hom e.inv
  simpa [peer_along] using this.symm

lemma peer_along_left (e : X ≅ X') (f : X' ⟶ Y) :
    (r.along e).peer s f = r.peer s (e.hom ≫ f) := by
  rw [peer_comp _ (r.along e), peer_along, Category.id_comp]

lemma peer_along_right (e : Y ≅ Y') (f : X ⟶ Y') :
    r.peer (s.along e) f = r.peer s (f ≫ e.inv) := by
  rw [peer_comp _ (s.along e), peer_back, Category.comp_id]

lemma along_refl : r.along (Iso.refl _) = r := by
  apply (RepBy.ray_inj F).mp
  simpa using (r.peer_eq _ _ _).mp (r.peer_along (Iso.refl _))

end BSD.P4.Viewer

namespace BSD.P4.WX.Pose.Lays

open P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} {W : WX C} {p q : W.Pose} {X Y : W.α → Ribbon}
    (hx : p.Lays X) (hy : q.Lays Y)
    (s : W.Probe)

attribute [local irreducible] Γ Γmap

open Log

variable {a b : W.Cap} {k k' : W.Depth}
    (v : W.Plc) (l l' : W.Depth) (ha : v.get a = -k) (hb : v.get b = -k')

/-- Integral viewer B. -/
abbrev bandIntegral (i : W.α) (v : W.Plc) (k l : W.Depth) :
    Viewer (VP.eval i) (hx.wireBox.boxB v k l).sec
      ((((X i).wide C).band (v i)).B (k i) (l i)) :=
  (hx.bandFilm ..).sees.see

/-- Integral viewer R. -/
abbrev markIntegral (i : W.α) (v : W.Plc) (l : W.Depth) (ha : v.get a = -k) :
    Viewer (VP.eval i) (hx.wireBox.boxR v a (l-k)).sec
      ((((X i).wide C).band (v i)).B (k i) (l i)) :=
  (hx.bandIntegral i v k l).along (hx.records.valid.toBand v a k l ha).symm

/-- Full-cap band viewer. -/
abbrev markChart :
    Viewer s.forget (hx.sMarked s v a (l-k))
      (s.raw.obj ((((X s.i).wide C).band (v s.i)).B (k s.i) (l s.i))) :=
  Box.sonar s (hx.solidR ..) (hx.markIntegral s.i v l ha)

lemma markIntegral_single (i) :
    hx.markIntegral i v l (v.get_single (-k)) = hx.bandIntegral i v k l := by
  have eq : hx.records.valid.toBand v _ k l (v.get_single _) = Iso.refl _ :=
    Iso.ext (hx.records.valid.toBand_single v k l)
  unfold markIntegral
  rw [eq]
  exact Viewer.along_refl _

lemma markChart_single :
    hx.markChart s v l (v.get_single (-k)) = hx.bandChart s v k l := by
  unfold markChart
  rw [markIntegral_single]
  rfl

section Formula

variable {hx hy v l l' ha hb}

lemma peer_onR_integral {m f}
    (h : hx.records.OnR hy.records v l l' ha hb m f)
    (i) :
    (hx.markIntegral i v l ha).peer (hy.markIntegral i v l' hb) f =
      (m i).app (h.start i) (h.stop i) := by
  rw [markIntegral, markIntegral, Viewer.peer_along_right, Viewer.peer_along_left]
  exact h.onB.lifts i

/-- Tracker criterion with full caps. -/
lemma peer_onR {m f}
    (h : hx.records.OnR hy.records v l l' ha hb m f)
    {g : hx.sMarked s v a (l-k) ⟶ hy.sMarked s v b (l'-k')}
    (t : Box.Tracks s (hx.solidR ..) (hy.solidR ..) f g) :
    (hx.markChart s v l ha).peer (hy.markChart s v l' hb) g =
      s.raw.map ((m s.i).app (h.start s.i) (h.stop s.i)) :=
  (Box.peer_sonar_tracks _ _ _ _ _ t).trans (congrArg s.raw.map (peer_onR_integral h s.i))

end Formula

section Transition

variable {l l'}
variable (ab : a ≤ b) (ll : l' ≤ l)
include ha hb ab ll

lemma markStep :
    s.sense.Step (hx.bCuts s v k l) (hx.sTop s a)
      (hx.bCuts s v k' l') (hx.sTop s b) :=
  (hx.wireBox.refines_mark v ab ha hb ll).towards s

lemma peer_mark_tr (kk : k' s.i ≤ k s.i) :
    (hx.markChart s v l ha).peer (hx.markChart s v l' hb)
      ((hx.markStep s v ha hb ab ll).sec (p.word X s.i)) =
      s.raw.map ((((X s.i).wide C).band (v s.i)).tr kk (ll s.i)) :=
  (peer_onR s (hx.records.onR_tr v l l' ha hb ab ll)
    ((hx.wireBox.refines_mark v ab ha hb ll).tracks s _ _)).trans
      (congrArg s.raw.map (Wide.Band.Hom.app_id _ kk (ll s.i)))

end Transition

section Increase

variable (ab : a ≤ b)

include ab

lemma sTop_mono :
    hx.sTop s a ≤ hx.sTop s b :=
  (s.tw W.dial).monotone (hx.wireBox.level_mono ab)

/-- Ordinary increase on sensor marker. -/
abbrev markUp (t) :
    hx.sMarked s v a t ⟶ hx.sMarked s v b t :=
  (Γ _).map (homOfLE (hx.sTop_mono s ab))

lemma markUp_tracks (t) :
    Box.Tracks s (hx.solidR ..) (hx.solidR ..) (hx.wireBox.refinesR v t ab).hom
      (hx.markUp s v ab t) := by
  let k : s.sense.Step (hx.sMark s v t) (hx.sTop s a)
    (hx.sMark s v t) (hx.sTop s b) := s.sense.step_inc (hx.sTop_mono s ab)
  have e : hx.markUp s v ab t = k.sec (p.word X s.i) :=
    (k.sec_map _).symm
  rw [e]
  exact (hx.wireBox.refinesR v t ab).tracks s _ _

lemma isIso_markUp (t) (e : v.get a = v.get b) :
    IsIso (hx.markUp s v ab t) := by
  have := hx.records.valid.isoR v t ab e
  exact (hx.markUp_tracks s v ab t).isIso

lemma peer_markUp (hb : v.get b = -k) :
    (hx.markChart s v l ha).peer (hx.markChart s v l hb)
      (hx.markUp s v ab (l-k)) = 𝟙 _ := by
  have := hx.peer_mark_tr s v ha hb ab (le_refl l) le_rfl
  rw [Sense.Step.sec_map, Wide.BandData.tr_refl, s.raw.map_id] at this
  exact this

end Increase

/-- Compare two full caps on a band map. -/
lemma peer_markUp_comp {a' b' : W.Cap} (ha' : v.get a' = -k) (hb' : v.get b' = -k')
    (ia : a ≤ a') (ib : b ≤ b')
    {f : hx.sMarked s v a (l-k) ⟶ hy.sMarked s v b (l'-k')}
    {g : hx.sMarked s v a' (l-k) ⟶ hy.sMarked s v b' (l'-k')}
    (e : f ≫ hy.markUp s v ib _ = hx.markUp s v ia _ ≫ g) :
    (hx.markChart s v l ha).peer (hy.markChart s v l' hb) f =
    (hx.markChart s v l ha').peer (hy.markChart s v l' hb') g := by
  have h := congrArg ((hx.markChart s v l ha).peer (hy.markChart s v l' hb')) e
  rw [Viewer.peer_comp _ (hy.markChart s v l' hb),
    Viewer.peer_comp _ (hx.markChart s v l ha'), peer_markUp, peer_markUp,
    Category.id_comp, Category.comp_id] at h
  exact h

section Restrict

variable (one : Subsingleton W.α) (h : (X s.i).Restrict (Y s.i))
include one h

lemma resMarkStep (a t) :
    s.sense.Step (hx.sMark s v t) (hx.sTop s a)
      (hy.sMark s v t) (hy.sTop s a) :=
  ((hx.wireRestrict hy s one h).boxR v a t).towards s

abbrev resMark (a t) :
    hx.sMarked s v a t ⟶ hy.sMarked s v a t :=
  (hx.resMarkStep hy s v one h a t).mail (congrFun (hx.wireRestrict_w hy s one h) s.i)

lemma resMark_up (t) (ab : a ≤ b) :
    hx.resMark hy s v one h a t ≫ hy.markUp s v ab t =
      hx.markUp s v ab t ≫ hx.resMark hy s v one h b t := by
  have ex : hx.markUp s v ab t =
      (s.sense.step_inc (ps := hx.sMark s v t) (hx.sTop_mono s ab)).mail rfl :=
    ((s.sense.step_inc (hx.sTop_mono s ab)).sec_map _).symm
  have ey : hy.markUp s v ab t =
      (s.sense.step_inc (ps := hy.sMark s v t) (hy.sTop_mono s ab)).mail rfl :=
    ((s.sense.step_inc (hy.sTop_mono s ab)).sec_map _).symm
  rw [ex,ey,resMark,resMark,Sense.Step.mail_comp,Sense.Step.mail_comp]

lemma peer_resMark_same (hb : v.get b = -k) (ab : a ≤ b) :
    (hx.markChart s v l ha).peer (hy.markChart s v l ha)
      (hx.resMark hy s v one h a (l-k)) =
    (hx.markChart s v l hb).peer (hy.markChart s v l hb)
      (hx.resMark hy s v one h b (l-k)) :=
  hx.peer_markUp_comp hy s v l l ha ha hb hb ab ab (hx.resMark_up hy s v one h _ ab)

lemma peer_resMark
    (al : ((Ribbon.res C (X s.i) (Y s.i)).localMap (v s.i)).Allows (k s.i) (k s.i))
    (ah : ((Ribbon.res C (X s.i) (Y s.i)).localMap (v s.i)).Allows (l s.i) (l s.i)) :
    (hx.markChart s v l ha).peer (hy.markChart s v l ha)
      (hx.resMark hy s v one h a (l-k)) =
      s.raw.map (((Ribbon.res C (X s.i) (Y s.i)).localMap (v s.i)).app al ah) := by
  have eq : v.get (a ⊔ v.single (-k)) = -k := by
    rw [Places.get_sup,Places.get_single,ha,sup_idem]
  rw [hx.peer_resMark_same hy s v l ha one h eq le_sup_left,
    ← hx.peer_resMark_same hy s v l (v.get_single (-k)) one h eq le_sup_right,
    markChart_single, markChart_single]
  exact hx.peer_res hy s one h v k l al ah

end Restrict

end BSD.P4.WX.Pose.Lays

end OAI.NumberTheory.BirchSwinnertonDyer
