module

public import OAI.NumberTheory.BSD.AG.Deck.Arithmetic
public import OAI.NumberTheory.BSD.AG.Metric.Bridge
public import OAI.NumberTheory.BSD.AG.Curve.Degree
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Grade.API
import OAI.NumberTheory.BSD.AG.Deck.ShiftMore
import OAI.NumberTheory.BSD.AG.Marks.Dictionary
import OAI.NumberTheory.BSD.AG.Stage.SubComp
import OAI.NumberTheory.BSD.AG.Grade.Mul
import OAI.NumberTheory.BSD.AG.Widths.Restrict
import OAI.NumberTheory.BSD.AG.Jet.Order

noncomputable section

set_option autoImplicit false

-- For performance of Kalg instance synthesis, as in Marks.Encode
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo Pt)
open AG

namespace DeckImpl

variable {E : Geo} {I J : Scope} {k : ℕ} {V W A : Width}
  {T T' : Axis → Pt} {s t : MarkVal} {L : Line (stage E Kalg false J)}

variable {M : Line (stage E Kalg false J)}

lemma val_val {X Y Z : Space} (f : Hom X Y) (g : Hom Y Z) (x : Val Z) :
    f.val (g.val x) = (g.comp f).val x := by rfl

lemma rel_mul [stage.GradeAPI] (E : Geo) {A : Type} [CommRing A] (u : A)
    (J : Scope) {W : Width} (hw : RawWidth false W) (k : ℕ) :
    stage.Rel ((stage.line E u false J W).pull (stage.mul E A false J k))
      (stage.line E u false J (k^2 • W)) := by
  simpa only [← Int.natCast_pow, natCast_zsmul] using
    stage.rel_pull_line_mul_width E u J hw (k : ℤ)

lemma rel_deckLine [stage.GradeAPI] (E : Geo) (J : Scope) (k : ℕ) (hw : RawWidth false W) :
    stage.Rel (deckLine E J k W) (stage.line E Kalg.I false J (k^2 • W)) :=
  rel_mul E Kalg.I J hw k

/-! ## Changing lines downstairs -/

section

variable [EncodeAPI]

lemma shiftM_encode {x : Val (stage E Kalg false J)} (hx : L.Section x) (T : Axis → Pt) :
    shiftM L T (encode L x) = encode L ((stage.shift E ShaFiniteness.alg J T).val x) := by
  rw [shiftM_apply, decode_encode hx]

lemma shiftM_pull {g : Hom (stage E Kalg false I) (stage E Kalg false J)}
    (hg : EncodePull g A) (hs : s ∈ realized L)
    (he : (stage.shift E ShaFiniteness.alg J T').comp g = g.comp (stage.shift E ShaFiniteness.alg I T)) :
    pullM A (shiftM L T' s) = shiftM (L.pull g) T (pullM A s) := by
  rw [shiftM_apply, shiftM_apply, hg.decode_pull hs, val_val, ← he, ← val_val, hg]

lemma shiftM_eq_of_rel (h : stage.Rel L M)
    (hf : (stage.shift E ShaFiniteness.alg J T).val (stage.ratio L M).val = (stage.ratio L M).val) :
    shiftM L T = shiftM M T := by
  refine LinearMap.ext fun s => ?_
  rw [shiftM_apply, shiftM_apply, decode_ratio h, map_mul, hf, encode_ratio h]

lemma shiftM_mul_eq [stage.RegAPI] (ht : k • T = 0) (h : stage.Rel L M) :
    shiftM (L.pull (stage.mul E Kalg false J k)) T =
      shiftM (M.pull (stage.mul E Kalg false J k)) T := by
  have ho := stage.mul_comp_origin (E := E) (A := Kalg) (t := false) (J := J) k
  refine shiftM_eq_of_rel (h.pull ho) ?_
  rw [stage.ratio_pull h ho]
  change (stage.shift _ _ _ _).val ((stage.mul E Kalg false J k).val _) = _
  rw [val_val, stage.mul_comp_shift E ShaFiniteness.alg J ht]
  rfl

end

/-! ## Change of scope -/

lemma width [stage.GradeAPI] (E : Geo) (k : ℕ) (hw : RawWidth false W) (hj : W.In J) :
    HasWidth (deckLine E J k W) (k^2 • W) :=
  ⟨hw.nsmul _, hj.smul _, rel_deckLine E J k hw⟩

lemma resize [stage.GradeAPI] (E : Geo) (I : Scope) (k : ℕ) (hj : W.In J) :
    (deckLine E J k W).pull (stage.resize E Kalg false I J) = deckLine E I k W := by
  rw [deckLine, ← Line.pull_comp, stage.mul_comp_resize, Line.pull_comp,
    stage.pull_line_resize E Kalg.I false I hj, deckLine]

lemma sect (E : Geo) (J : Scope) (ht : k • T = 0) (W : Width) (s : MarkVal) :
    (deckLine E J k W).Section
      ((stage.shift E ShaFiniteness.alg J T).val (decode (deckLine E J k W) s)) := by
  have := (decode_section (deckLine E J k W) s).pull (stage.shift E ShaFiniteness.alg J T)
  rwa [deckLine_shift E J ht] at this

variable [EncodeAPI] [stage.GradeAPI]

lemma scope_mono (E : Geo) (hw : RawWidth false W) (hj : W.In J) (ht : k • T = 0)
    (hi : J ⊆ I) :
    shiftM (deckLine E J k W) T = shiftM (deckLine E I k W) T := by
  refine LinearMap.ext fun s => ?_
  have h := width E k hw hj
  rw [← resize E I k hj, shiftM_apply, shiftM_apply, h.decode_resize (h.scope.mono hi),
    val_val, stage.resize_comp_shift E ShaFiniteness.alg T hi, ← val_val]
  exact (h.encode_resize (h.scope.mono hi) (sect E J ht W s)).symm

lemma scope (E : Geo) (hw : RawWidth false W) (hj : W.In J) (ht : k • T = 0)
    (hi : W.In I) :
    shiftM (deckLine E J k W) T = shiftM (deckLine E I k W) T :=
  (scope_mono E hw hj ht (Finset.subset_union_left (s₂ := I))).trans
    (scope_mono E hw hi ht Finset.subset_union_right).symm

/-! ## Independence of torsion exponent -/

variable [stage.RegAPI]

lemma multiple (E : Geo) (J : Scope) (hw : RawWidth false W)
    (ht : k • T = 0) (m : ℕ) :
    shiftM (deckLine E J (k*m) W) T = shiftM (deckLine E J k (m^2 • W)) T := by
  rw [deckLine, mul_comm k m, Nat.cast_mul, stage.mul_mul_eq_comp, Line.pull_comp]
  exact shiftM_mul_eq ht (rel_deckLine E J m hw)

lemma spec (E : Geo) (hw : RawWidth false W) (hj : W.In J)
    (hk : k ≠ 0) (ht : k • T = 0) :
    deck E (k^2 • W) T = shiftM (deckLine E J k W) T := by
  have hd := addOrderOf_dvd_of_nsmul_eq_zero ht
  have hk' := ne_zero_of_dvd_ne_zero hk hd
  have ht' := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_refl (addOrderOf T))
  obtain ⟨m,rfl⟩ := hd
  rw [multiple E J hw ht', mul_pow, mul_smul]
  obtain ⟨I,hi,e⟩ := deck_impl E ((addOrderOf T)^2 • (m^2 • W)) T
  rw [e, DeckWidth.recover hk']
  exact scope E (hw.nsmul _) (DeckWidth.recover_in hk' hi) ht' (hj.smul _)

/-! ## Encoding, decoding and substitution -/

lemma encoding {x : Val (stage E Kalg false J)} (hw : RawWidth false W)
    (hj : W.In J) (hk : k ≠ 0) (ht : k • T = 0) (hx : (deckLine E J k W).Section x) :
    deck E (k^2 • W) T (encode (deckLine E J k W) x) =
      encode (deckLine E J k W) ((stage.shift E ShaFiniteness.alg J T).val x) := by
  rw [spec E hw hj hk ht, shiftM_encode hx]

lemma decoding (E : Geo) (hw : RawWidth false W)
    (hj : W.In J) (hk : k ≠ 0) (ht : k • T = 0) (s : MarkVal) :
    decode (deckLine E J k W) (deck E (k^2 • W) T s) =
      (stage.shift E ShaFiniteness.alg J T).val (decode (deckLine E J k W) s) := by
  rw [spec E hw hj hk ht, shiftM_apply, decode_encode (sect E J ht W s)]

lemma decoding_rel (hv : DeckWidth k V) (ht : k • T = 0)
    (hj : V.In J) (hL : stage.Rel L (stage.line E Kalg.I false J V)) :
    ∃ e : (L.pull (stage.shift E ShaFiniteness.alg J T)).Iso L, ∀ s : MarkVal,
      decode L (deck E V T s) = e.val * (stage.shift E ShaFiniteness.alg J T).val (decode L s) := by
  obtain ⟨hk,W,hw,rfl⟩ := hv
  have hj' := DeckWidth.recover_in hk hj
  have h := hL.trans (width E k hw hj').rel.symm
  obtain ⟨mid,hm⟩ : ∃ i : ((deckLine E J k W).pull (stage.shift E ShaFiniteness.alg J T)).Iso
      (deckLine E J k W), i.val = 1 := by
    rw [deckLine_shift E J ht]
    exact ⟨.refl _, rfl⟩
  refine ⟨((h.iso.pull _).trans mid).trans h.symm.iso, fun s => ?_⟩
  rw [decode_ratio h.symm (deck _ _ _ _), decoding E hw hj' hk ht, decode_ratio h s, map_mul,
    Line.Iso.trans_val, Line.Iso.trans_val, hm, one_mul, Line.Iso.pull_val,
    stage.Rel.iso_val, stage.Rel.iso_val, mul_assoc]

lemma pull (hw : RawWidth false W) (hj : W.In J) (hk : k ≠ 0)
    (ht : k • T = 0) (ht' : k • T' = 0)
    (hs : s ∈ sections E false (k^2 • W)) (ha : AGSubst false false A)
    (hi : A.Cols I) (hp : PullOK false false A W)
    (hshift : (stage.shift E ShaFiniteness.alg J T').comp (stage.sub E Kalg.I false I false J A) =
      (stage.sub E Kalg.I false I false J A).comp (stage.shift E ShaFiniteness.alg I T)) :
    pullM A (deck E (k^2 • W) T' s) = deck E (k^2 • pullW A W) T (pullM A s) := by
  have h := (HasWidth.line E hw hj).pull ha hi hp
  rw [spec E hw hj hk ht', spec E h.raw h.scope hk ht,
    shiftM_pull (.sub E J ha hi) ((width E k hw hj).mem_realized hs) hshift,
    deckLine, ← Line.pull_comp, ← stage.sub_comp_mul, Line.pull_comp,
    shiftM_mul_eq ht h.rel]
  rfl

lemma fixed (hw : RawWidth false W) (hj : W.In J) (hk : k ≠ 0) (ht : k • T = 0)
    (hs : s ∈ sections E false W) :
    deck E (k^2 • W) T (pullM (k • projW J) s) = pullM (k • projW J) s := by
  obtain ⟨x,hx,rfl⟩ := mem_realized.mp ((HasWidth.line E hw hj).mem_realized hs)
  have ha : AGSubst false false (projW J) := .proj
  have hi : (projW J).Cols J := FMat.In.proj.2
  have hp := EncodePull.sub E J (ha.nsmul k) (hi.smul k)
  rw [stage.sub_nsmul_projW] at hp
  rw [← hp]
  change deck E _ T (encode (deckLine E J k W) _) = _
  have hx' : (deckLine E J k W).Section ((stage.mul E Kalg false J k).val x) := hx.pull _
  rw [encoding hw hj hk ht hx', val_val, stage.mul_comp_shift E ShaFiniteness.alg J ht]
  rfl

/-! ## Algebra laws -/

lemma product (hv : DeckWidth k V) (hw : DeckWidth k W) (ht : k • T = 0)
    (hs : s ∈ sections E false V) (ht' : t ∈ sections E false W) :
    deck E (V + W) T (s * t) = deck E V T s * deck E W T t := by
  obtain ⟨hk,V,hv,rfl⟩ := hv
  obtain ⟨_,W,hw,rfl⟩ := hw
  obtain ⟨J,hj,hj'⟩ : ∃ J, V.In J ∧ W.In J := by
    obtain ⟨i,hi⟩ := V.exists_in
    obtain ⟨j,hj⟩ := W.exists_in
    exact ⟨i ∪ j, hi.mono Finset.subset_union_left, hj.mono Finset.subset_union_right⟩
  have e : deckLine E J k (V + W) = deckLine E J k V + deckLine E J k W := by
    unfold deckLine
    rw [stage.line_add_right E Kalg.I false J V hw, Line.add_pull]
  have sv := (width E k hv hj).mem_realized hs
  have sw := (width E k hw hj').mem_realized ht'
  rw [spec E hv hj hk ht, spec E hw hj' hk ht, ← smul_add,
    spec E (hv.add hw) (hj.add hj') hk ht, e,
    shiftM_apply, decode_mul sv sw, map_mul, encode_mul, shiftM_apply, shiftM_apply]

lemma power (hv : DeckWidth k V) (ht : k • T = 0)
    (hs : s ∈ sections E false V) (n : ℕ) :
    deck E (n • V) T (s ^ n) = deck E V T s ^ n := by
  obtain ⟨hk,V,hv,rfl⟩ := hv
  obtain ⟨J,hj⟩ := V.exists_in
  have e : deckLine E J k (n • V) = n • deckLine E J k V := by
    unfold deckLine
    rw [stage.line_nsmul E Kalg.I false J hv, Line.nsmul_pull]
  rw [spec E hv hj hk ht, smul_comm n (k^2),
    spec E (hv.nsmul n) (hj.smul n) hk ht, e, shiftM_apply,
    decode_pow ((width E k hv hj).mem_realized hs), map_pow, encode_pow, shiftM_apply]

lemma translation (hv : DeckWidth k V) (ht : k • T = 0) (ht' : k • T' = 0)
    (E : Geo) (s : MarkVal) :
    deck E V (T + T') s = deck E V T (deck E V T' s) := by
  obtain ⟨hk,V,hv,rfl⟩ := hv
  obtain ⟨J,hj⟩ := V.exists_in
  have h : k • (T + T') = 0 := by rw [smul_add, ht, ht', zero_add]
  rw [spec E hv hj hk h, spec E hv hj hk ht, shiftM_apply, shiftM_apply,
    decoding E hv hj hk ht', val_val, stage.shift_comp_alg E J hk ht ht']

lemma trivial_action (hv : DeckWidth k V) (hs : s ∈ sections E false V) :
    deck E V 0 s = s := by
  obtain ⟨hk,V,hv,rfl⟩ := hv
  obtain ⟨J,hj⟩ := V.exists_in
  rw [spec E hv hj hk (smul_zero k), shiftM_apply, stage.shift_zero]
  exact encode_decode ((width E k hv hj).mem_realized hs)

/-! ## Assemble -/

public theorem witness : DeckAPI where
  deck_mem {k _ _} hv ht E s := by
    obtain ⟨hk,V,hv,rfl⟩ := hv
    obtain ⟨J,hj⟩ := V.exists_in
    rw [spec E hv hj hk ht, shiftM_apply]
    exact (width E k hv hj).encode_mem (sect E J ht V s)
  deck_zero hv hs := trivial_action (.one hv) hs
  deck_add := translation
  deck_congr hv ht ht' hj he E := by
    obtain ⟨hk,V,hv,rfl⟩ := hv
    have hj' := DeckWidth.recover_in hk hj
    rw [spec E hv hj' hk ht, spec E hv hj' hk ht']
    exact LinearMap.ext fun _ => by rw [shiftM_apply, shiftM_apply, stage.shift_congr E ShaFiniteness.alg he]
  deck_one {k _} hk ht E := by
    have e := spec E .zero (J := ∅) .zero hk ht
    rw [smul_zero, deckLine, stage.line_zero, Line.zero_pull] at e
    rw [e, shiftM_apply, decode_one, map_one, encode_one]
  deck_mul := product
  deck_pow := power
  pullM_deck := pull
  deck_pullM := fixed
  deck_encode := encoding
  decode_deck E {_ _ _ _} hw := decoding E hw
  exists_decode_deck := decoding_rel

end DeckImpl

/-! ## Arithmetic properties
* The construction on `[k]^* line` is defined over a field of
  definition of the torsion shift (coordinatewise on a supporting
  scope) and of the width.
* Also the metric on that line, being likewise pulled through `[k]`,
  is unchanged under shift.
* For unary sections, translation carries jets, so changes order
  at `P` to order at `P+T`.
-/

open RankCircuits.EC (World)

namespace DeckArithmeticImpl
open DeckImpl (rel_mul val_val)

variable {E : Geo} {V : Width} {k : ℕ} {T : Axis → Pt} {J : Scope}

section Sup

open AG.stage

lemma mul_double_comm (E : Geo) (J : Scope) (n : ℤ) :
    (mul E Kalg false J n).comp (mul E Kalg false J 2) =
      (mul E Kalg false J 2).comp (mul E Kalg false J n) := by
  rw [← mul_mul_eq_comp, ← mul_mul_eq_comp, mul_comm]

variable [GradeAPI] [MetricAPI]

lemma fee_shift (E : Geo) (J : Scope) (W : Width) (ht : k • T = 0)
    (w : World) (x : Val (stage E Kalg false J)) (p) :
    fee (deckLine E J k W) w ((shift E ShaFiniteness.alg J T).val x) p =
      fee (deckLine E J k W) w x (shift E ShaFiniteness.alg J T p) := by
  have h := metric_pull (thetalike_line E Kalg.I false J W) (mul_double_comm E J k) w
  rw [fee, fee, deckLine, h, h, ← Hom.comp_apply, mul_comp_shift E ShaFiniteness.alg J ht]
  rfl

lemma sNorm_shift (E : Geo) (J : Scope) (W : Width) (ht : k • T = 0)
    (e : Kalg →+* ℂ) (w : World) (x : Val (stage E Kalg false J)) :
    sNorm (deckLine E J k W) e w ((shift E ShaFiniteness.alg J T).val x) =
      sNorm (deckLine E J k W) e w x := by
  have hs : Function.Surjective (fun p => (shift E ShaFiniteness.alg J T (R := .of ℂ) (e,p)).2) := by
    intro q
    refine ⟨(shift E ShaFiniteness.alg J (-T) (R := .of ℂ) (e,q)).2, ?_⟩
    change (((shift E ShaFiniteness.alg J T).comp (shift E ShaFiniteness.alg J (-T))) (R := .of ℂ) (e,q)).2 = q
    rw [shift_comp_neg]
    rfl
  unfold sNorm
  conv_rhs => rw [← hs.iSup_comp]
  exact iSup_congr fun p => fee_shift E J W ht w x (e,p)

lemma sup_deck [SupOrdBridge] [DeckAPI]
    (E : Geo) (hv : DeckWidth k V) (ht : k • T = 0) (w : World) (s : MarkVal) :
    supOrd E V w (deck E V T s) = supOrd E V w s := by
  obtain ⟨hk,W,hw,rfl⟩ := hv
  obtain ⟨J,hj⟩ := W.exists_in
  have hL : Thetalike (deckLine E J k W) :=
    (thetalike_line ..).pull (mul_double_comm E J k)
  have h := supOrd_eq_decode (hw.nsmul _) (hj.smul _) hL (rel_mul E Kalg.I J hw k) w
  rw [h, h, decode_deck E hw hj hk ht, sNorm_shift E J W ht]

end Sup

section Defined

open AG.stage

lemma defined_deck [GradeAPI] [DefinedOrdAPI] [Curve.PtAPI] [DeckAPI]
    {s : MarkVal} {F : ShaFiniteness.Amb} (hv : DeckWidth k V) (ht : k • T = 0) (hj : V.In J)
    (hd : ∀ i ∈ J, T i ∈ ShaFiniteness.Defined (i.color.geo E) F) (hs : DefinedOrd E V F s) :
    DefinedOrd E V F (deck E V T s) := by
  obtain ⟨hk,W,hw,rfl⟩ := hv
  have hj' := DeckWidth.recover_in hk hj
  have hf := hs.le_alg
  have ho := hs.real_or.imp_left (DeckWidth.recover_real hk)
  let L := (line E (iu F) false J W).pull (mul E F false J k)
  have eL : L.pull (incl E hf false J) = deckLine E J k W := by
    unfold L
    rw [← Line.pull_comp, incl, ← change_comp_mul, Line.pull_comp,
      pull_line_incl_alg E hf false J ho]
    rfl
  have iff' (t : MarkVal) : DefinedOrd E (k^2 • W) F t ↔ L.Represents hf t :=
    DefinedOrd.iff_represents_rel hs.raw hf hs.real_or hj (rel_mul E (iu F) J hw k)
  obtain ⟨x,hx,rfl⟩ := (iff' _).mp hs
  have hx' := hx.pull (incl E hf false J)
  refine (iff' _).mpr ⟨(shift E F J T).val x, ?_, ?_⟩
  · have h := hx.pull (shift E F J T)
    unfold L at h
    rwa [← Line.pull_comp, mul_comp_shift E F J ht] at h
  rw [eL] at hx' ⊢
  rw [deck_encode hw hj' hk ht hx', val_val, val_val, incl, inclusion_comp_shift hf hd]

end Defined

section Order

open AG.Curve

def complexAxis (E : Geo) (i : Axis) :
    Hom (Curve.over (i.color.geo E) (Spec ℂ)) (stage E Kalg false {i}) :=
  (stage.axis E Kalg i).comp (Jet.baseMap _ (algebraMap Kalg ℂ))

lemma pull_coord (E : Geo) (i : Axis) :
    ((θ _).pull (stage.coord E Kalg false {i} i)).pull (complexAxis E i) =
      θOver (i.color.geo E) (Spec ℂ) := by
  rw [← Line.pull_comp, complexAxis, ← Hom.comp_assoc, stage.coord_comp_axis]
  rfl

variable [PtAPI]

lemma shift_comp_axis (E : Geo) (i : Axis) (hk : k ≠ 0) (ht : k • T = 0) :
    (stage.shift E ShaFiniteness.alg {i} T).comp (complexAxis E i) =
      (complexAxis E i).comp (Curve.shift (test (ofPt _ (T i)))) := by
  have h : (Curve (i.color.geo E)).map (algebraMap Kalg ℂ) (ofPtAt _ ShaFiniteness.alg (T i)) =
      ofPt _ (T i) := test_ofPtAt (stage.defined_alg _ hk (congrFun ht i))
  refine Hom.ext _ _ fun {R} x => stage.ext_false rfl fun j hj => ?_
  have := Finset.mem_singleton.mp hj
  subst j
  rw [Hom.comp_apply, stage.coord_shift _ _ _ _ hj, complexAxis,
    Hom.comp_apply, stage.coord_axis, Hom.comp_apply, Hom.comp_apply, stage.coord_axis]
  change x.2 + (Curve (i.color.geo E)).map (R := .of Kalg) (S := R) (x.1.comp (algebraMap Kalg ℂ)) _ =
    x.2 + (Curve (i.color.geo E)).map x.1 (ofPt _ (T i))
  rw [← h, ← Space.map_comp]

omit [PtAPI] in
lemma order_shift [CoordAPI] [DivisorAPI] [RRAPI] [ToSFAPI] {n : ℕ}
    {x y u : Val (Curve.over E (Spec ℂ))}
    (hx : (n • θOver E (Spec ℂ)).Section x)
    (hy : (n • θOver E (Spec ℂ)).Section y)
    {t : Pt} (hu : IsUnit u) (he : y = u * (shift (test (ofPt E t))).val x) (P : Pt) :
    unaryOrder E n P (toSF E ℂ y) = unaryOrder E n (P + t) (toSF E ℂ x) := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro l
  rw [← Jet.vanishes_iff_le_unaryOrder hy, ← Jet.vanishes_iff_le_unaryOrder hx,
    he, Jet.vanishes_iff_dvd, map_mul, Jet.series_shift,
    (hu.map _).dvd_mul_left, Jet.vanishes_iff_dvd, map_add]

variable [CoordAPI] [DivisorAPI] [RRAPI] [ToSFAPI] [stage.GradeAPI] [DeckAPI]

lemma order_mark (E : Geo) (i : Axis) (n : ℕ)
    (hv : DeckWidth k (n • i.sq)) (ht : k • T = 0)
    (P : Pt) (s : MarkVal) :
    let G := i.color.geo E
    let L := n • (θ G).pull (stage.coord E Kalg false {i} i)
    let f := complexAxis E i
    unaryOrder G n P
        (toSF G ℂ (f.val (decode L (deck E (n • i.sq) T s)))) =
      unaryOrder G n (P + T i) (toSF G ℂ (f.val (decode L s))) := by
  intro G L f
  have hj : (n • i.sq).In {i} := (FMat.In.sq (Finset.mem_singleton_self i)).smul _
  have eL : stage.Rel L (stage.line E Kalg.I false {i} (n • i.sq)) :=
    .of_eq (stage.line_axis_nsmul ..).symm
  obtain ⟨e,he⟩ := exists_decode_deck hv ht hj eL
  have sec (t : MarkVal) : (n • θOver G (Spec ℂ)).Section (f.val (decode L t)) := by
    have h : L.pull f = n • θOver G (Spec ℂ) :=
      (Line.nsmul_pull _ _ _).trans (congrArg (n • ·) (pull_coord E i))
    rw [← h]
    exact (decode_section _ _).pull f
  refine order_shift (sec _) (sec _) (e.isUnit.map f.val) ?_ P
  rw [he, map_mul, val_val, val_val, shift_comp_axis E i hv.ne_zero ht]

end Order

public theorem witness [stage.GradeAPI] [DefinedOrdAPI] [Curve.PtAPI] [DeckAPI]
    [stage.MetricAPI] [SupOrdBridge] [Curve.CoordAPI] [Curve.DivisorAPI] [Curve.RRAPI]
    [Curve.ToSFAPI] : DeckArithmeticAPI where
  defined_deck := defined_deck
  supOrd_deck E {_ _ _} hv := sup_deck E hv
  unaryOrder_toS_deck E i n {_ _} hv ht P s := by
    rw [toS_eq, toS_eq, stage.toSF_eq, stage.toSF_eq]
    exact order_mark E i n hv ht P s

end DeckArithmeticImpl
end OAI.NumberTheory.BSD
