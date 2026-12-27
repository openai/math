module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Cup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.Model.Puncture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Push
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.RescaleTame

/-!
# Calibrating the prefix

The connecting band maps to a vessel identify it canonically with
the Laurent-model prefix. At *every* band this identification gives
the Laurent projection, and it's natural on operations carrying
cups.

We give the proof via writing the principal-part map on literal
depth matrices. For the quotient assertion itself we can lean on a
single-place puncture.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Wide.Cup

open Laurent Depth Depth.DSeq

variable {V : Type} {C : Type*} [Category* C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]

variable {X : Wide V C} {s : Finset V} {p : Pole V} {U : C}
variable (c : X.Coords) {d k : ℤ} (J : X.Cup (fill s p (-(d:ℝ))) U)

section
variable (v : s) {i : ℤ}

lemma at_fill (v : s) : (d:ℝ) = -(fill s p (-(d:ℝ))) v := by simp

/-- Contribution from a single column. -/
private def fleck (i : ℤ) : core ((X.areas s v).obj i) ⟶ core U :=
  (X.areas s v).ιCore i ≫ (c.band v).proj (min i d) d ≫
    coreMap (J.pour v (at_fill v) (Int.cast_le.mpr (min_le_right ..)))

private lemma iniAllows (hi : k ≤ i) :
    ((X.areas s v).ιCore i).Allows 0 k :=
  (ιCore_drop ..).allows (by simpa using hi)

private lemma fleck_zero (hi : d ≤ i) : J.fleck c v i = 0 := by
  have hf := iniAllows (X:=X) v hi
  rw [fleck, ← Category.assoc, ((c.band v).proj_zero
    (iniAllows v (min_le_left i d))).mpr hf, Limits.zero_comp]

/-- Evaluate all polar coordinates at a place. -/
private def rim : X.areas s v ⟶ core U :=
  fromCols (fun i => J.fleck c v i) (by
    intro l
    refine ⟨d, ?_⟩
    intro i hi
    rw [J.fleck_zero c v hi]
    exact .zero ..)

private lemma mask_rim (h : (k:ℝ) ≤ d) :
    (X.areas s v).mask ((X.areas s v).ge k) ≫ J.rim c v =
      (c.band v).proj k d ≫ coreMap (J.pour v (at_fill v) h) := by
  apply ιCore_ext; intro (i : ℤ)
  by_cases hi : (X.areas s v).ge k i
  · have g : (k:ℝ) ≤ ↑(min i d) := Int.cast_le.mpr (le_min hi (Int.cast_le.mp h))
    have g' : ((min i d : ℤ):ℝ) ≤ d := Int.cast_le.mpr (min_le_right ..)
    rw [ιCore_mask_assoc _ _ hi,rim,ιCore_fromCols,fleck,
      ← J.tr v (at_fill v) g' g, ← coreMap_comp,
      (c.band v).proj_tr_col_assoc (iniAllows v (min_le_left ..))]
  · rw [ιCore_mask_zero_assoc _ _ hi, Limits.zero_comp]
    rw [← (c.band v).mask_proj_of_le ((X.areas s v).ge k) (fun _ h' _ => h'),
      Category.assoc, ιCore_mask_zero_assoc _ _ hi, Limits.zero_comp]

private lemma col_rim {W : C} (f : core W ⟶ X.areas s v) (hf : f.Allows 0 k)
    (h : (k:ℝ) ≤ d) :
    f ≫ J.rim c v = f ≫ (c.band v).proj k d ≫ coreMap (J.pour v (at_fill v) h) := by
  rw [← J.mask_rim c v h, ← Category.assoc, (col_allows_iff _).mp hf]

end

/-- The principal part below depth d, evaluated in the cup. -/
private def flood : X.LA s ⟶ core U := σdesc (fun v => J.rim c v)

private lemma expand_flood (r : ℤ) (hr : (-↑r : ℝ) ≤ d)
    (hs : s.Nonempty) (hb : X.High (fill s p r)) :
    c.expandAll s hb ≫ J.flood c = 0 := by
  have ab : fill s p (-(d:ℝ)) ≤ fill s p r := fill_mono _ _ (by linarith)
  have h := J.ash hb ab hs ((fill_covers ..).trans (covers_fill ..))
  rw [Coords.expandAll, flood, lift_desc]
  rw [← Finset.sum_attach] at h
  have h' := congrArg coreMap h
  rw [coreMap_sum, coreMap_zero] at h'
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) h'
  have hv : ((-r:ℤ):ℝ) = -(fill s p r) v := by simp
  have hk : ((-r:ℤ):ℝ) ≤ d := by simpa using hr
  rw [J.col_rim c v _ (c.expand_allows v hb hv.le) hk,c.expand_proj_assoc _ _ hv.le,
    coreMap_comp,J.soot _ hb ab hv (at_fill v) hk]

private lemma head_flood :
    (X.LA s).mask ((X.LA s).lt d) ≫ J.flood c = J.flood c := by
  apply ιCore_ext
  intro i
  by_cases hi : (X.LA s).lt d i
  · rw [ιCore_mask_assoc _ _ hi]
  · rw [ιCore_mask_zero_assoc _ _ hi,Limits.zero_comp]
    rcases i with ⟨v,j⟩
    rw [← ιCore_σι (X.areas s), Category.assoc,flood,σι_desc,rim,ιCore_fromCols,
      J.fleck_zero c v (le_of_not_gt hi)]

variable {c} (M : Model c s p)

private lemma incl_flood (hd : M.H ≤ d) : M.incl ≫ J.flood c = 0 := by
  apply ιCore_ext; intro i
  have hr : (-(M.width i : ℝ)) ≤ d := by
    have t : -M.width i ≤ d := by linarith [M.width_ge i,M.pos]
    exact_mod_cast t
  rw [← M.gen_expand_assoc,J.expand_flood c _ hr M.nonempty, Limits.comp_zero,
    Limits.comp_zero]

private def calibrationMap : M.Y.head d ⟶ core U :=
  M.Y.incl _ ≫ M.sec ≫ J.flood c

private lemma factored (hd : M.H ≤ d) :
    M.proj ≫ M.Y.proj (M.Y.lt d) ≫ J.calibrationMap M = J.flood c := by
  rw [calibrationMap,proj_incl_assoc, ← J.head_flood c,
    (M.sec_allows (M.pos.trans_le hd)).mask_head_assoc,
    J.head_flood, M.factor_proj _ (J.incl_flood M hd)]

private lemma puncture_map (hd : M.H ≤ d) (v : s) (hk : (k:ℝ) ≤ d) :
    M.punctureOut v k d ≫ J.calibrationMap M =
      coreMap (J.pour v (at_fill v) hk) := by
  rw [Model.punctureOut,Category.assoc, Category.assoc, Category.assoc, J.factored M hd,
    flood,σι_desc,J.col_rim c v _ ((c.band v).incl_allows ..) hk,
    Band.Coords.incl_proj_assoc]

/-! A sufficiently high pole obtained by overriding at one place. -/

@[expose] def start (q : ℝ) (a : Pole V) (v : V) : ℤ :=
  ⌊-(raiseTo q a v) v⌋

@[expose] def post (q : ℝ) (a : Pole V) (v : V) : Pole V :=
  (raiseTo q a v).update v (-(start q a v : ℝ))

section
variable (q : ℝ) (a : Pole V) (v : V)

lemma bump_post_aux : Bump v (raiseTo q a v) (post q a v) :=
  Bump.update (le_neg.mp (Int.floor_le _))

lemma bump_post : Bump v a (post q a v) :=
  (raiseTo_bump ..).trans (bump_post_aux ..)

lemma post_deg : q ≤ deg (post q a v) :=
  (raiseTo_deg ..).trans (deg_mono (bump_post_aux ..).le)

lemma post_edge : (start q a v : ℝ) = -(post q a v) v := by rw [post, update_self_apply, neg_neg]

lemma start_le : (start q a v : ℝ) ≤ -a v := by
  rw [post_edge]
  exact neg_le_neg ((bump_post ..).le v)

end

lemma puncture_post (hd : M.H ≤ d) (v : s) :
    M.Puncture (post X.ceil (fill s p (-(d:ℝ))) v) v
      (start X.ceil (fill s p (-(d:ℝ))) v) d where
  depth := hd
  le := Int.cast_le (R:=ℝ) |>.mp ((start_le ..).trans_eq (at_fill v).symm)
  high := post_deg ..
  edge := post_edge ..
  others w h := by
    rw [← (bump_post ..).away (fun e => h (Subtype.ext e))]
    simp
  closed {w} hw := by
    rw [← (bump_post ..).away (fun (e : w = (v:V)) => hw (e ▸ v.property))]
    simp [hw]

variable (F : X.Frame)

include F in
private lemma iso_calibrationMap (hd : M.H ≤ d) : IsIso (J.calibrationMap M) := by
  let v : s := ⟨_,M.nonempty.choose_spec⟩
  have e := puncture_post M hd v
  apply Splits.isIso_of_comm ⟨M.punctureSplit F e⟩ _ _ (J.puncture_map M hd v (Int.cast_le.mpr e.le))
  obtain ⟨sp⟩ := J.split' v e.high (bump_post ..) e.edge (at_fill v) (Int.cast_le.mpr e.le)
  exact ⟨sp.map (coreFunctor C)⟩

/-- Canonical isomorphism: the Y prefix models the cup. One characterizes
it already by matching a single sufficiently long puncture; it matches all. -/
def calibrate (hd : M.H ≤ d) : M.Y.head d ≅ core U :=
  haveI := J.iso_calibrationMap M F hd
  asIso (J.calibrationMap M)

@[reassoc] lemma puncture_calibrate (hd : M.H ≤ d) (v : s) (hk : (k:ℝ) ≤ d) :
    M.punctureOut v k d ≫ (J.calibrate M F hd).hom =
      coreMap (J.pour v (at_fill v) hk) :=
  J.puncture_map M hd v hk

variable {X' : Wide V C} {c' : X'.Coords} {p' : Pole V}
  (N : Model c' s p') (F' : X'.Frame) {U' : C} {d' : ℤ}
  {J} {J' : X'.Cup (fill s p' (-(d':ℝ))) U'}

/-- Naturality from the entire quotient. -/
lemma Carries.calibrate {f : X ⟶ X'} {u : U ⟶ U'} (h : J.Carries J' f u)
    (hd : M.H ≤ d) (hd' : N.H ≤ d') :
    M.actY N f ≫ N.Y.proj _ ≫ (J'.calibrate N F' hd').hom =
      M.Y.proj _ ≫ (J.calibrate M F hd).hom ≫ coreMap u := by
  have off : f.AllowsOff s p p' := fun v hv => by simpa [hv] using h.allows v
  have r (v) (hv : v ∈ s) : (f.localMap v).Allows d d' := by simpa [hv] using h.allows v
  have tail := M.actY_allows N (M.pos.trans_le hd) hd' r
  suffices e : (M.Y.incl (M.Y.lt d) ≫ M.actY N f ≫ N.Y.proj _) ≫
      (J'.calibrate N F' hd').hom = (J.calibrate M F hd).hom ≫ coreMap u by
    rw [← e, ← Category.assoc (M.Y.proj _),proj_incl_assoc,tail.head,Category.assoc]
  let v : s := ⟨_,M.nonempty.choose_spec⟩
  let k := start X.ceil (fill s p (-(d:ℝ))) v
  have peg := puncture_post M hd v
  have : Epi (M.punctureOut v k d) := (M.punctureSplit F peg).ses.epi
  obtain ⟨r',t⟩ := (f.localMap v).low k
  let k' := ⌊min r' (d':ℝ)⌋
  have hk : (k:ℝ) ≤ d := Int.cast_le.mpr peg.le
  have hk' : (k':ℝ) ≤ d' := (Int.floor_le _).trans (min_le_right ..)
  have lo : (f.localMap v).Allows k k' :=
    t.mono le_rfl ((Int.floor_le _).trans (min_le_left ..))
  rw [← cancel_epi (M.punctureOut v k d), ← Category.assoc,
    M.punctureOut_natural N v f off tail hd' lo (r v v.property),
    Category.assoc,J'.puncture_calibrate N F' hd' v hk',
    J.puncture_calibrate_assoc M F hd v hk,coreMap_comp,coreMap_comp,
    h.app (at_fill v) hk (at_fill v) hk' lo (r v v.property)]

end BSD.P4.Wide.Cup

namespace BSD.P4.Wide.Cup

open Laurent Depth Depth.DSeq _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {V I : Type} {C : Type*} [Category* C] [Preadditive C]
  {X : I → Wide V C} {a : I → Pole V} {U : I → C}

/-- Estimates needed for calibration, formulated solely on the
family itself. Not a universal-reindexing condition. -/
structure Sound (T : TameSys C) (h : V → ℝ) (u : I → ℝ)
    (J : ∀ i, (X i).Cup (a i) (U i)) : Prop where
  obj : T.GoodObj u U
  test {v : I → V} {k l : I → ℝ} (mv : Moderate u (fun i => h (v i)))
      (mk : Moderate u k) (ml : Moderate u l)
      (hl : ∀ i, l i = -a i (v i)) (hk : ∀ i, k i ≤ l i) :
    T.GoodMap u (fun i => (J i).pour (v i) (hl i) (hk i)) ∧
    ∀ {b : I → Pole V}, (∀ i, (X i).High (b i)) → (∀ i, Bump (v i) (a i) (b i)) →
      (∀ i, k i = -b i (v i)) →
      ∃ s, (∀ i, s i ≫ (J i).pour (v i) (hl i) (hk i) = 𝟙 _) ∧ T.GoodMap u s

variable {T : TameSys C} {h : V → ℝ} {u : I → ℝ}

lemma Sound.rescale {J : ∀ i, (X i).Cup (a i) (U i)} (hJ : Sound T h u J)
    {d : I → Dilation} (md : Dilation.Soft u d) {p : I → Pole V}
    (e : ∀ i, (d i).pole (p i) = a i) :
    Sound T h u (fun i => (J i).rescale (d i) (e i)) := by
  refine ⟨hJ.obj, ?_⟩
  intro v k l mv mk ml hl hk
  obtain ⟨t,g⟩ := hJ.test mv (md.val mk) (md.val ml) (fun i => edge _ (e i) (hl i))
    (fun i => (d i).mono (hk i))
  exact ⟨t, fun hb ab ek => g (fun i => (hb i).of_rescale)
    (fun i => e i ▸ (ab i).rescale (d i)) (fun i => edge _ rfl (ek i))⟩

variable [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] [T.Law]

/-- The calibration is tame as a literal depth matrix, in both
directions. -/
lemma Sound.calibrate {c : ∀ i, (X i).Coords} {s : I → Finset V}
    {M : ∀ i, Model (c i) (s i) (a i)} {d : I → ℤ}
    {F : ∀ i, (X i).Frame}
    {J : ∀ i, (X i).Cup (fill (s i) (a i) (-(d i:ℝ))) (U i)}
    (hJ : Sound T h u J) (hM : Model.Tame T h u M)
    (hF : Frame.Tame T h u F) (md : Moderate u fun i => d i) (hd : ∀ i, (M i).H ≤ d i) :
    DSeq.Tame T u (fun i => ((J i).calibrate (M i) (F i) (hd i)).hom) ∧
    DSeq.Tame T u (fun i => ((J i).calibrate (M i) (F i) (hd i)).inv) := by
  -- Use one puncture and its two split quotient presentations.
  let v (i) : s i := ⟨_, (M i).nonempty.choose_spec⟩
  let p i := fill (s i) (a i) (-(d i : ℝ))
  let k i := start (X i).ceil (p i) (v i)
  have mv := hM.ms.mem (fun i => (v i).property)
  have m := (hM.ma.fill hM.ms md.neg).raiseTo hF.obj.here.ceil mv
  have mk : Moderate u (fun i => k i) := (m.eval (fun i => v i)).neg.floor
  have peg (i) := puncture_post (M i) (hd i) (v i)
  have t := hM.punctureSplit hF (m.update mv mk.neg) mk md peg
  have mb := (hF.obj.here.band mv).B mk md
  have hk (i) : (k i:ℝ) ≤ d i := Int.cast_le.mpr (peg i).le
  obtain ⟨g,e⟩ := hJ.test mv mk md (fun i => at_fill (v i)) hk
  obtain ⟨u',eu,tu⟩ := e (fun i => (peg i).high) (fun i => bump_post ..)
    (fun i => (peg i).edge)
  refine ⟨(t.s.comp (.coreMap mb hJ.obj g)).congr ?_,
    ((DSeq.Tame.coreMap hJ.obj mb tu).comp t.proj).congr ?_⟩
  · intro i
    rw [← (J i).puncture_calibrate (M i) (F i) (hd i) (v i) (hk i),
      Splitting.s_p_assoc]
  · intro i
    rw [← cancel_mono ((J i).calibrate (M i) (F i) (hd i)).hom, Category.assoc,
      (J i).puncture_calibrate (M i) (F i) (hd i) (v i) (hk i),coreMap_comp,eu,
      coreMap_id,Iso.inv_hom_id]

end BSD.P4.Wide.Cup

end OAI.NumberTheory.BirchSwinnertonDyer
