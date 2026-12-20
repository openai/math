module
public import OAI.NumberTheory.BSD.RADCOM.C02.Radio.OnAir
import OAI.NumberTheory.BSD.RADCOM.C02.Radio.Needle
import OAI.NumberTheory.BSD.RADCOM.C02.BoxSquare

/-!
# Radio proof

Supply right blend and pad the note to a spike; combine in an eligible
query, and apply OnAir.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.CT.Band

open Print Printer Stamp Enlarge C02 Spin
open OAI.NumberTheory.HeckeWeil G AR
open scoped Layout Mark Classical

variable {P τ : Type} {ν : P → ℝ} {R : Rhythm ν} {D : Decor τ}
    {w : ℕ → P → World Coord}
    {L : Layout τ} {A B : frame} {U : Band R w D}


/-! ## Right tests -/

/-- A right test point represented by a light blend, with common valuation. -/
structure Album (U : Band R w D) (A : frame) (L : Layout τ)
    (p : ∀ a, U.web a (A ⌢ₘ L)) : Prop where
  blend : ∃ y : Blend (A ▣ ports D L), y.Light ∧ ∀ a,
    (U a).Hot (A := input A) (L := L) (tracks (U a) y) ∧
    (U a).pt (input A) L (tracks (U a) y) = p a
  common (a b) : len (p a) = len (p b)

lemma Album.box [∀ a, (U a).Works]
    (laws : ∀ a, BoxLaws (U.paint a)) (com : Common U.web U.paint)
    (I : Slots) (x : QBox I (D.Let L)) (hx : x.Good) :
    Album U (frame.copy I) L (fun a => U.paint a L I x) where
  common a b := by
    have units := QBox.good_units I (D.Let L)
    have d₀ := com a b L I _ _ units hx
    have d := congrArg (· ^ 2) (com a b L I _ _ (units.shift 1) hx)
    rw [(laws _).shift _ _ _ _ units, (laws _).shift _ _ _ _ units,
      (laws _).units, (laws _).units,
      dist_sq_shift, dist_sq_shift, Lat.rate_one, Lat.rate_one, len_zero, len_zero] at d
    rw [(laws _).units, (laws _).units] at d₀
    rw [d₀] at d
    linarith
  blend := by
    obtain ⟨m, s, hdet, hxy, hyx⟩ := hx.square
    obtain ⟨n, hn⟩ : ∃ n, m * n = 1 :=
      ⟨_, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)⟩
    let : ∀ y, DecidableEq ((frame.copy I ▣ ports D L) y) :=
      fun _ => inferInstanceAs (DecidableEq (I × D.Let L))
    let y : Blend (frame.copy I ▣ ports D L) :=
      ⟨fun _ => m, fun _ => n, fun _ => s⟩
    refine ⟨y, ?_, fun a => ?_⟩
    · let f (m' : Matrix (I × D.Let L) (I × D.Let L) ℚ) :=
        Finset.image (Function.uncurry m') Finset.univ
      have mem (m') (i j : I × D.Let L) : m' i j ∈ f m' :=
        Finset.mem_image.mpr ⟨⟨i, j⟩, Finset.mem_univ _, rfl⟩
      refine ⟨.mk_mi _ ?_ ?_, f m ∪ f n, fun _ i j =>
        ⟨Finset.mem_union_left _ (mem m i j), Finset.mem_union_right _ (mem n i j)⟩⟩
      · exact fun _ => hn
      · obtain ⟨b, h⟩ := (Set.finite_range fun i => |s i|).bddAbove
        exact ⟨b, fun _ i => h (Set.mem_range_self i)⟩
    · have h := hx.mono hxy
      exact ⟨(U a).tint_hot L I _ h, le_antisymm
        ((laws a).mono L I _ _ h hx hyx)
        ((laws a).mono L I _ _ hx h hxy)⟩

variable [∀ a, (U a).Works]

lemma Album.paste
    {p : ∀ a, U.base a A} {q : ∀ a, U.web a (B ⌢ₘ L)}
    (hp : Album U A Layout.empty p) (hq : Album U B L q) :
    Album U (A ▣ B) L (fun a => Mark.paste (p a) (q a)) where
  common a b := by
    unfold Mark.paste
    rw [len_act, len_act, len_ten, len_ten]
    exact congrArg₂ _ (hp.common a b) (hq.common a b)
  blend := by
    obtain ⟨x, hx, k⟩ := hp.blend
    obtain ⟨y, hy, k'⟩ := hq.blend
    let LL := Layout.empty ++ₗ L
    let g : ((A ▣ ports D Layout.empty) ▣ (B ▣ ports D L)) ⟶ᵍ ((A ▣ B) ▣ ports D LL) :=
      zip D A.rows B.rows Layout.empty L
    let e : ((A ▣ B) ▣ ports D LL) ⟶ᵍ ((A ▣ B) ▣ ports D L) :=
      fun _ => (Equiv.refl _).prodCongr ((Layout.Hom.left L).relabel _)
    refine ⟨_, ((hx.tensor hy).perm g).perm e, fun a => ?_⟩
    obtain ⟨p1, p2⟩ := k a
    obtain ⟨q1, q2⟩ := k' a
    have hot := Core.hot_prod p1 q1
    rw [tracks_perm, tracks_perm, tracks_tensor]
    refine ⟨Core.hot_perm (.refl _) (.left L) hot,
      (Core.pt_perm (.refl _) (.left L) hot).trans ?_⟩
    rw [Core.pt_prod p1 q1, p2, q2]
    rfl

variable [DisplAPI.{1}] [ProductDisplAPI.{1}] [StrikeAPI]

lemma Album.cue (U : Band R w D) [∀ a, (U a).Works] [∀ a, (U a).Sane]
    (m : Cue A) {t : ℝ} (ht : 0 < t) :
    Album U A Layout.empty (fun a => m.run (U.base a) t) where
  common a b := by
    have h := ((m.tone U.base).accel ht.le).sound.len_eq a b
    rw [one_mul] at h
    exact h
  blend := by
    obtain ⟨_, y, _, hy, k⟩ := U.cue_tracks m
    refine ⟨_, (hy.dilate t).tensor (light_scalar _ 0), fun a => ?_⟩
    rw [tracks_tensor, tracks_scalar, Moment.Plate.lift_zero]
    exact ⟨(U a).hot_pad _ (k t a).lit, (k t a).eq⟩

/-! ## Padding preserves calibration -/

section
variable {F : Frame} {W : Web (Mark.frame F τ)} {C : F}

omit [DisplAPI.{1}] [ProductDisplAPI.{1}] [StrikeAPI] in
lemma pad_zero (L : Layout τ) : Mark.pad L (0 : Mark.base W C) = 0 := by
  unfold Mark.pad Mark.paste
  erw [Web.ten_zero, Web.act_zero, Web.act_zero]

omit [DisplAPI.{1}] [ProductDisplAPI.{1}] [StrikeAPI] in
lemma pad_ray {z : ℝ → Mark.base W C} (h : IsRay z) (L : Layout τ) :
    IsRay (fun t => Mark.pad L (z t)) := by
  intro s t hs ht
  unfold Mark.pad Mark.paste
  erw [Web.dist_act, Web.dist_act, Web.dist_ten_r, Web.dist_act, Web.dist_act, Web.dist_ten_r]
  exact h hs ht

lemma pad_displ [Lat W] [AllTight W] [TrivialCenter W] (z : Mark.base W C) (L : Layout τ) :
    displ (Mark.pad L z) 0 = displ z 0 := by
  nth_rw 1 [← pad_zero]
  unfold Mark.pad Mark.paste
  rw [act_displ, act_displ, displ_ten_pair, displ_self, Lat.rate_one,
    ENNReal.ofReal_one, one_smul, MeasureTheory.Measure.conv_dirac_zero]

end

lemma spike {K : Type} [Field K] [CharZero K] {S : Setup K Coord}
    {F : Printer S D} [F.Ink] [F.Core]
    {C : Rows Coord} {x : F.X C} {z : Mark.base F.W C}
    (h : Note F C x z) (L : Layout τ) : Spike F (A := C) (L := L) x (Mark.pad L z) where
  align := by
    obtain ⟨y, a, rfl⟩ := h.align
    exact ⟨F.pad L y, (F.align_pad L).mpr a, F.pt_pad _ (lit_align a)⟩
  mgf _ p := by
    rw [pad_displ, ← h.exact _ p]
    rw [Moment.Desk.R, Moment.Desk.R, ← F.pad_o, F.Q_pad]


/-! ## Query for qualified rays and right tests -/

lemma Album.comparison
    {Δ : (R.Beat → ℝ) →ₗ[ℝ] ℝ} {c f : ℝ} {G : Grammar w}
    (air : U.OnAir G Δ c)
    {p : ∀ a, U.web a (A ⌢ₘ L)} (album : Album U A L p)
    {z : U.Song A} {r} (surf : U.Surf G f z r) :
    Δ (fun a => rayPair (fun t => Mark.pad L (z a t)) (p a)) ≤ c * f := by
  obtain ⟨y, hy, repr⟩ := album.blend
  let q : Query G D := ⟨L, A, f, r, surf.ok, surf.valid, y, hy⟩
  let z' := fun a t => Mark.pad L (z a t)
  have eu (a : R.Beat) : (q.ride a.i a.v).target (U a) = p a := (repr a).2
  rw [← funext eu]
  refine air q z' ?_ ?_ ?_
  · intro a
    refine ⟨fun t ht => surf.near _ _ ht, ?_, pad_ray (surf.tone.ray a) L,
      fun _ ht => spike (surf.note a ht) L⟩
    show Mark.pad L (z a 0) = 0
    rw [surf.tone.zero, pad_zero]
  · intro a b
    exact (pad_displ ..).trans ((surf.tone.common a b).trans (pad_displ ..).symm)
  · intro a b
    rw [eu, eu]
    exact album.common a b

end OAI.NumberTheory.BSD.RADCOM.CT.Band

namespace OAI.NumberTheory.BSD.RADCOM.CT

open OAI.NumberTheory.HeckeWeil G AR

public theorem radio [DisplAPI.{1}] [ProductDisplAPI.{1}] [StrikeAPI] :
    Radio where
  compares U _ _ box common _ closed _ _ air := by
    intro A B z m t ht I g L x hx
    obtain ⟨_, s⟩ := U.sponsor closed z
    exact Band.Album.comparison air
      ((.cue U m ht : Band.Album ..).paste (.box box common I x hx)) (s.perm closed g)

end OAI.NumberTheory.BSD.RADCOM.CT
