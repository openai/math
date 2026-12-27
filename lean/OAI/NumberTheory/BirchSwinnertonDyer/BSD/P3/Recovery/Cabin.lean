module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Tone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.SpineLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Dispatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Bounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc

/-!
# Frame arguments on regular values

Apply the spine argument in a cabin containing our axes;
`stitches` supplies the slot interface used for recovery.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open _root_.CategoryTheory CategoryTheory Limits SharedCat FM Raw Stars P2 P4

variable {C : Context} {S : Horizon} {D : Sheet C} {b : Cabin C} {M : FAb}
    {a a' : Wheel C (.glob S)}

open QSlot in
private lemma cabin_room (b : Cabin C) (M : FAb) : Room (b.X M) where
  inertia := (b.frame M).toInertia
  single _ := ((b.frame M).reg (b.isSheaf M) _).sections
  double h :=
    (((b.frame M).regular_contact (b.isSheaf M) h).subperm
      (List.Perm.swap ..).subperm).head.sections
  exact {p} _ d := by
    have gen {d e} (de : d ≤ e) (eq : d = e - p.val) :
        ExactPair ((Γ (b.X M)).map (homOfLE de)) ((projo (b.X M) p).app e) := by
      subst d
      exact ((b.frame M).reg (b.isSheaf M) p).exact_sections _
    exact gen _ (add_sub_cancel_right ..).symm
  mono _ h :=
    ((b.frame M).reg (b.isSheaf M) _).mono_sections
      ((Γzero _ _).isZero_iff.mp h.isZero_homology)
  epi _ h :=
    (((b.frame M).reg (b.isSheaf M) _).ses_sections_of_one h.isZero_homology).epi

open Common (Splaces)

private def post (x : Val D a M) :=
  pap ((D.wide a.val M).mero (Splaces ℚ S)).arrow x

private lemma post_inj : Function.Injective (post (D:=D) (a:=a) (M:=M)) :=
  injective_pap _

private lemma post_step (x : Val D a M) (h : a ≤ a') :
    post (step h x) = pap (D.shift D a.val a'.val M).mapTotal (post x) := by
  unfold post step
  rw [move_app, ← pap_comp, ← pap_comp]
  exact congrArg (fun f => pap f x) (Wide.Hom.mapM_arrow ..)

private lemma post_tap (x : Thread D M) :
    post (tap a x) = pap (D.trigger a.val M) x := by
  unfold post tap
  rw [← pap_comp]
  congr 1
  unfold Sheet.tap Sheet.supply Sheet.trigger
  erw [NatTrans.comp_app,Category.assoc]
  congr 2
  change Node.jump _ (Node.glob_empty_le (.glob S)) ≫ _ = _
  erw [Node.jump_glob, Wide.enlarge_arrow]

private lemma regular_iff (x : Val D a M) :
    Regular x ↔ post x ∈ asP ((D.wide a.val M).cap 0) := by
  classical
  rw [post, ← asP_pull, ← Wide.window_full_cap _ (show Wide.Supported _ _ from ?_)]
  · rw [Wide.window]
    have : Fintype (Splaces ℚ S) := Fintype.ofFinite _
    rw [← Finset.inf_univ_eq_iInf, asP_fin_inf]
    simp only [Finset.mem_univ, true_implies, Subtype.forall, Regular, send_eq,
      asP_pull, Wide.depths, Finsupp.zero_apply, neg_zero]
    simp_rw [Node.jump_laur]
    rfl
  · intro _ _; rfl

private structure Print (D : Sheet C) (b : Cabin C) (a : Wheel C (.glob S)) (f : Folio b.T) :
    Prop where
  cover : b.Covers D a.val
  eq : f = b.page D a.val

namespace Print

variable {f f' : Folio b.T} (P : Print D b a f) (P' : Print D b a' f') (M : FAb)

private def push : b.val M f ⟶ (D.wide a.val M).total :=
  b.res M P.eq.le ≫ P.cover.sendPage M

include P in
private lemma le : b.cover D ≤ f := (b.cover_le_page ..).trans P.eq.ge

private lemma push_mono : Mono (P.push M) := by
  have := P.cover.mono_sendPage M
  have : IsIso (b.res M P.eq.le) := Folio.Sends.res_iso _ (Folio.sends _ P.eq.ge)
  unfold push
  infer_instance

private lemma push_image :
    imageSubobject (P.push M) = (D.wide a.val M).cap 0 := by
  have : IsIso (b.res M P.eq.le) := Folio.Sends.res_iso _ (Folio.sends _ P.eq.ge)
  rw [push,imageSubobject_iso_comp,P.cover.sendPage_image]

private lemma push_step (h : a ≤ a') (e : f ≤ f') :
    P.push M ≫ (D.shift D a.val a'.val M).mapTotal = b.res M e ≫ P'.push M := by
  rw [push,push,Category.assoc,P.cover.sendPage_shift P'.cover M le_rfl h]
  simp_rw [Folio.Sends.res_comp_assoc]

private lemma push_wire :
    (P.cover.room.rectSec M).hom ≫ D.trigger a.val M = b.res M P.le ≫ P.push M := by
  rw [P.cover.seed,push]
  simp_rw [Folio.Sends.res_comp_assoc]

variable {M}

private lemma regular (x : Val D a M) :
    Regular x ↔ ∃ u, pap (P.push M) u = post x := by
  rw [regular_iff, ← P.push_image, asP_image]

private lemma in_wire (x : Val D a M) :
    x ∈ (tap a).range ↔ ∃ u, pap (P.push M) (pap (b.res M P.le) u) = post x := by
  rw [LinearMap.mem_range, (surjective_pap (P.cover.room.rectSec M).hom).exists]
  refine exists_congr fun u => ?_
  rw [← post_inj.eq_iff, post_tap, ← pap_comp, P.push_wire,pap_comp]

private lemma entirety (h : IsIso (b.res M P.le)) :
    Function.Injective (tap a (D:=D) (M:=M)) ∧
      ∀ x : Val D a M, Regular x ↔ x ∈ (tap a).range := by
  have := P.push_mono M
  have m : Mono (D.trigger a.val M) := by
    rw [← mono_comp_iff_of_isIso (P.cover.room.rectSec M).hom, P.push_wire]
    infer_instance
  constructor
  · intro x y e
    apply injective_pap (D.trigger a.val M)
    rw [← post_tap, ← post_tap, e]
  · intro x
    rw [P.in_wire,P.regular,(surjective_pap (b.res M P.le)).exists]

end Print

variable {B : Block C} {i j : B.J} {F : Level} {γ : F.G} {see : Sees (.glob S) F}

namespace Strip

variable (K : Strip (b.X M) (b.rect D) F γ (B.bound D)) {p q w : Window}

private def leaf (w : Window) : Folio b.T := ⟨[K.cut w],b.rect D⟩

private lemma leaf_le (h : p ≤ q) : K.leaf q ≤ K.leaf p :=
  Folio.le_of_part le_rfl (by simp [leaf,K.cut_mono h])

private lemma leaf_restrict (h : p ≤ q) :
    b.res M (K.leaf_le h) = (K.span h).app (b.rect D) :=
  Folio.Sends.res_of_nat _ _ (QSlot.π_res ..)

private lemma leaf_projection (e : b.cover D ≤ K.leaf p) :
    b.res M e = (projo (b.X M) (K.cut p)).app (b.rect D) :=
  Folio.Sends.res_of_proj _

private def Fits (i j : B.J) (see : Sees (.glob S) F) :=
  ∀ {w : Window} (s : Short (.glob S) w), Print D b (B.arc i j see γ s) (K.leaf w)

private lemma fits (ij : i ≠ j) (see : Sees (.glob S) F) (γ : F.G) (D : Sheet C) (M : FAb) :
    ∃ (b : Cabin C) (K : Strip (b.X M) (b.rect D) F γ (B.bound D)), b.Room D ∧ K.Fits i j see := by
  obtain ⟨b,r,m⟩ := ((Cabin.eventually_room D).and
    (Cabin.eventually_contains (C:=C) ⟨B.J.finite_toSet,B.live⟩)).exists
  have width (k : B.J) : (b.rect D).width (b.axis k) ≤ B.bound D := by
    simpa [Cabin.rect,Sheet.width,b.k_axis (m k.prop)] using B.le_bound D k
  let K : Strip (b.X M) (b.rect D) F γ (B.bound D) :=
    { i := b.axis j
      j := b.axis i
      ij := fun e => different ij (b.axis_inj (m i.prop) (m j.prop) e.symm)
      hi := width j
      hj := width i
      hd := rfl
      room := cabin_room _ _ }
  refine ⟨b,K,r,fun {w} s => ⟨⟨r,?_,Wheel.valid _⟩,?_⟩⟩
  · simpa [Block.arc,Block.path,Set.insert_subset_iff] using And.intro (m i.prop) (m j.prop)
  · unfold leaf Cabin.page
    rw [b.spokes_edge _ (i:=j.val) (different ij).symm (Finset.pair_comm ..)]
    rfl

private lemma spine (fits : K.Fits i j see)
    {L} {le : L ≤ Node.reach S} (z : Ray D M i j see γ le)
    (room : b.Room D) {δ : ℝ} (pos : 0 < δ) (d : δ ≤ L)
    (sw : Sweeps γ (B.bound D) L δ) :
    ∃ y : Thread D M, ∀ {w} (s : Span δ w), tap _ y = z.val (s.mono d) := by
  have short {p} (hp : ShortWind L (Spoke.single F γ p)) : Short (.glob S) p :=
    (span_single hp).mono le
  choose y hy using fun p hp =>
    ((fits (short hp)).regular _).mp (z.reg (span_single hp))
  let t : K.Trace L :=
    { val := y
      restriction := by
        intro p q h hp
        have hq := hp.of_le (Spoke.single_mono h)
        apply (mono_iff_pel _).mp ((fits (short hq)).push_mono M)
        rw [hy,← z.compat h (span_single hp),post_step,← hy _ hp, ← K.leaf_restrict,
          ← pap_comp,
          (fits (short hp)).push_step (fits (short hq)) M (trim h) (K.leaf_le h),pap_comp]
        rfl }
  obtain ⟨x,hx⟩ := t.realized_all pos d sw
  refine ⟨pap (room.rectSec M).hom x, fun {w} hw => ?_⟩
  let p := fits ((hw.mono d).reached le)
  have ex := hx w hw.single
  rw [← K.leaf_projection p.le] at ex
  apply post_inj
  rw [post_tap, ← pap_comp, p.push_wire, pap_comp]
  erw [ex]
  exact hy _ (hw.mono d).single

end Strip

public theorem HasSpines.tone {L} (h : HasSpines F L) (C : Context) : Tone C F L := by
  obtain ⟨δ,pos,d,sweep⟩ := h
  refine ⟨δ,pos,d, ?_⟩
  intro B S D M i j see γ le ij z
  obtain ⟨_,K,r,f⟩ := Strip.fits ij see γ D M
  exact K.spine f z r pos d (sweep _ _)

public theorem stitches (C : Context) : Stitches C where
  pixel {S B D M} i := by
    let a := B.vertex (n:=.glob S) i
    obtain ⟨b,h⟩ := (Cabin.eventually_covers D a.valid).exists
    have p : Print D b a (b.cover D) := ⟨h,(b.page_eq_cover D rfl).symm⟩
    exact p.entirety (Folio.Sends.res_iso _ (Folio.sends _ le_rfl))
  strong {S B D M i j F γ w} see s ij pow := by
    obtain ⟨b,K,-,f⟩ := Strip.fits ij see γ D M
    apply (f s).entirety
    rw [K.leaf_projection]
    exact K.room.seam_powerful K.ij K.hd K.hi K.hj pow

public lemma tap_injective (i : B.J) (v : Place ℚ) :
    Function.Injective (tap (B.vertex (n:=.laur v) i) (D:=D) (M:=M)) := by
  intro x y eq
  apply ((stitches C).pixel (S:=∅) i).1
  apply send_injective (Node.toLaur _ v)
  rw [send_tap,send_tap]
  exact eq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
