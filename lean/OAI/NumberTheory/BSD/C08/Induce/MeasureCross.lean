module

public import OAI.NumberTheory.BSD.C08.Induce.Moment
public import OAI.NumberTheory.BSD.C04.BDiag.Tensor
public import OAI.NumberTheory.BSD.C07.Profile.Raw
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
public import OAI.NumberTheory.BSD.Cat.Neutral.Closure
import OAI.NumberTheory.BSD.C04.RF.Strong
import OAI.NumberTheory.BSD.C03.Place.Cylinder
import OAI.NumberTheory.BSD.C03.Place.Loss
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.BSD.Prob.Label.Basic
import OAI.NumberTheory.BSD.C08.Induce.Leak
import OAI.NumberTheory.BSD.Cat.Grid.RectStage

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Induce
open AC

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
  {x : RDiag A pr} {G : PhaseGroup} {R : Rot V G} {M : Masks x G}
  {B H : Box} {p : pr} {δ k d t q w : ℝ}

/-! ## Low: measuring cuts -/

def N (V : PlaceEnv A pr) (x : RDiag A pr) (p : pr) (d : ℝ) (B H : Box) (w : ℝ)
    (X : (x.slot B w).Cut) : ((V.place p).R d (x.slot H w)).Cut :=
  (x.cross (V.place p) d B H w).map ((V.place p).spec d (x.slot B w) X)

/-- Bound specialization loss even after mapping onward. -/
theorem mapped_loss (v : A.Place) (d : ℝ) {C D : A.Bundle}
    {S : A.C.Obj} (g : v.R d D ⟶ₒ S)
    (f : C ⟶ᵦ D) {U : C.Cut} {L : D.Cut} (hu : C.Good U) (hl : D.Good L) :
    A.dlen (g.map (v.spec d D (L ⊔ f.fiber.map U))) -
    A.dlen (g.map (v.spec d D L) ⊔ (g.comp (f.red v d)).map (v.spec d C U)) ≤
      f.regret U L := by
  rw [Obj.Hom.comp_map, ← Obj.Hom.map_sup]
  refine le_trans ?_ (v.altLoss_le f hu hl d)
  rw [BarePlace.altLoss, ← v.spec_eq_sp d hu, ← v.spec_eq_sp d hl,
    ← v.spec_eq_sp d (hl.sup (hu.map f)), A.dlen_map, A.dlen_map, sub_sub_sub_comm]
  refine sub_le_self _ (sub_nonneg.mpr ?_)
  exact A.dlen_mono (v.vol_R d D) (inf_le_inf_right _ (sup_le
    (v.spec_mono d D le_sup_left) (v.map_spec_le d f le_sup_right)))

theorem excess (V : PlaceEnv A pr) (p : pr) (d : ℝ) (H : Box) {U L : (x.slot B w).Cut}
    (hu : (x.slot B w).Good U) (hl : (x.slot B w).Good L) :
    A.dlen (N V x p d B H w (L ⊔ U)) -
    A.dlen (N V x p d B H w L ⊔ N V x p d B H w U) ≤
      (x.slot B w).id.regret U L := by
  simpa [N] using
    mapped_loss (V.place p) d (x.cross (V.place p) d B H w) (x.slot B w).id hu hl

structure Rider (x : RDiag A pr) (B : Box) (L : ∀ w, (x.slot B w).Cut) : Prop where
  good (w : ℝ) : (x.slot B w).Good (L w)
  follows (p : pr) : (x.slotRad B).Follows p L

namespace Launch

variable [SlotAPI] (l : Launch B δ k p H d t q) (g : x.Pre V)

include l g

omit [SlotAPI] in
theorem rank_high (w : ℝ) : (x.slot H w).rank = q * (x.slot B w).rank := by
  rw [g.slot_rank, g.slot_rank, l.mass, mul_left_comm]

theorem dlen_top (w : ℝ) : A.dlen (N V x p d B H w ⊤) = q * d * (x.slot B w).rank := by
  rw [N, Place.spec_top, Obj.Hom.map_top,
    Obj.Hom.range_eq_top.mpr (g.cross_surjective (g.hasCross p l.cross) w)]
  rw [A.dlen_top, BarePlace.degree_R, V.wt_one, max_eq_left l.duration.le, l.rank_high g]
  ring

theorem dead (w : ℝ) :
    (x.cross (V.place p) d B H w).comp
      ((x.srad B p (sub_le_self w l.exponent.le)).red (V.place p) d) = 0 := by
  have h := g.lower H p (sub_le_self w l.exponent.le)
  rw [sub_sub_cancel, l.depth] at h
  rw [(g.hasCross p l.cross).rad, h, Obj.Hom.zero_comp]

variable [SharpAPI] [A.TorsionComplete]
  {L U : ∀ w, (x.slot B w).Cut}

theorem interval (hl : Rider x B L) (hu : Rider x B U) (h : ∀ w, L w ≤ U w) (w : ℝ) :
    A.dlen (N V x p d B H w (U w)) - A.dlen (N V x p d B H w (L w)) ≤
      q * d * (k * (len (U w) - len (L w))) := by
  have a := sub_le_self w l.exponent.le
  have h1 : (x.srad B p a).fiber.map (U (w - t)) = U w := hu.follows p a
  have h2 : (x.srad B p a).fiber.comap (L w) = L (w - t) :=
    (hl.follows p a ▸ Obj.Hom.comap_map_of_injective (g.sharp B p a).bijective.1 _)
  have e := mapped_loss (V.place p) d (x.cross (V.place p) d B H w) (x.srad B p a)
    (hu.good (w - t)) (hl.good w)
  rw [Bundle.Hom.regret, h1, sup_eq_right.mpr (h w), h2, inf_eq_right.mpr (h _),
    l.dead g w, Obj.Hom.zero_map, sup_bot_eq] at e
  refine e.trans ?_
  obtain ⟨r, hr⟩ := V.exists_ne p
  have af {X} (hx : Rider x B X) :
      (x.slot B w).price (X w) - (x.slot B (w - t)).price (X (w - t)) =
        (w - (w - t)) * (x.slotRad B).rate X :=
    (g.isSharp B).price_affine hr hx.good (hx.follows r) (hx.follows p) _ w
  have bd := (g.rate_sub_rate_bounds hr hl.good hu.good (hl.follows r) (hl.follows p)
    (hu.follows r) (hu.follows p) w (h w)).2
  cash only [af hl, af hu, bd, l.exponent, l.cost, len_mono (h w)]

theorem length (hl : Rider x B L) (w : ℝ) :
    A.dlen (N V x p d B H w (L w)) ≤ q * d * (k * len (L w)) := by
  have hb : Rider x B (fun _ => ⊥) :=
    ⟨fun _ => Bundle.good_bot _, fun _ _ _ _ => Obj.Hom.map_bot _⟩
  simpa [N] using l.interval g hb hl (fun _ => bot_le) w

theorem colength (hl : Rider x B L) (w : ℝ) :
    q * d * (x.slot B w).rank - A.dlen (N V x p d B H w (L w)) ≤
      q * d * (k * ((x.slot B w).rank - len (L w))) := by
  have ht : Rider x B (fun _ => ⊤) :=
    ⟨fun _ => Bundle.good_top _, fun p _ _ h => by
      rw [Obj.Hom.map_top]; exact Obj.Hom.range_eq_top.mpr (g.sharp B p h).bijective.2⟩
  rw [← l.dlen_top g]
  exact l.interval g hl ht (fun _ => le_top) w

end Launch

/-! ## Splitting by high masks -/

namespace Split

omit [A.Tensor] in
theorem dadd {S : A.C.Obj} {u v : S.Cut} (hd : Disjoint u v) :
    A.dlen (u ⊔ v) = A.dlen u + A.dlen v := by
  simpa [hd.eq_bot] using A.dlen_mod u v

theorem separate (v : A.Place) (d : ℝ) (C : A.Bundle)
    (x y : C.Cut) (hd : Disjoint (v.spec d C x) (v.spec d C y))
    (h : Disjoint x y) :
    v.spec d C (x ⊔ y) = v.spec d C x ⊔ v.spec d C y := by
  symm
  apply v.red_eq_of_dlen
  · exact sup_le (v.spec_mono d C le_sup_left) (v.spec_mono d C le_sup_right)
  · have hv := len_val x y
    rw [h.eq_bot, len_bot, zero_add] at hv
    rw [dadd hd, Place.dlen_spec, Place.dlen_spec, Place.dlen_spec, hv, mul_add]

variable {F T : Set (Z G)}

omit [A.Tensor] in
theorem disj (M : Masks x G) (B : Box) (w : ℝ) (hf : MeasurableSet F) (hd : Disjoint F T) :
    Disjoint (M.part B w F) (M.part B w T) := by
  rw [disjoint_iff]
  unfold Masks.part
  rw [← Label.ev_inter_left _ hf, Set.disjoint_iff_inter_eq_empty.mp hd, Label.ev_empty]

theorem omask (M : Masks x G) (v : A.Place) (d : ℝ) (B : Box) (w : ℝ)
    (hf : MeasurableSet F) :
    M.specMask v d B w F = M.specPart v d B w Fᶜ :=
  congrArg _ ((M.label B w).no_cell hf)

theorem spec_mono (M : Masks x G) (v : A.Place) (d : ℝ) (B : Box) (w : ℝ)
    (h : F ⊆ T) :
    M.specPart v d B w F ≤ M.specPart v d B w T :=
  v.spec_mono _ _ ((M.label B w).ev_mono h)

variable (g : M.Raw R)
include g

theorem spec_disj (p : pr) (d : ℝ) (B : Box) (w : ℝ)
    (hf : MeasurableSet F) (hd : Disjoint F T) :
    Disjoint (M.specPart (V.place p) d B w F) (M.specPart (V.place p) d B w T) := by
  apply Disjoint.mono le_rfl (spec_mono M _ d B w hd.subset_compl_left)
  rw [← omask M _ _ _ _ hf]
  exact disjoint_iff.mpr (g.split_spec p B w d F hf)

theorem spec_add (p : pr) (d : ℝ) (B : Box) (w : ℝ)
    (hf : MeasurableSet F) (hd : Disjoint F T) :
    M.specPart (V.place p) d B w (F ∪ T) =
      M.specPart (V.place p) d B w F ⊔ M.specPart (V.place p) d B w T := by
  unfold Masks.specPart Masks.part
  rw [Label.ev_union]
  exact separate _ _ _ _ _ (spec_disj g p d B w hf hd) (disj M B w hf hd)

theorem source (p : pr) (d : ℝ) (H : Box) (hf : MeasurableSet F)
    {L : (x.slot B w).Cut} (hl : (M.label B w).Preserves L) :
    N V x p d B H w L =
      N V x p d B H w (L ⊓ M.part B w F) ⊔ N V x p d B H w (L ⊓ M.part B w Fᶜ) := by
  have s : (L ⊓ M.part B w F) ⊔ (L ⊓ M.part B w Fᶜ) = L := by
    rw [show M.part B w Fᶜ = M.mask B w F from ((M.label B w).no_cell hf).symm]
    exact hl F
  unfold N
  conv_lhs => rw [← s]
  rw [separate, Obj.Hom.map_sup]
  · exact Disjoint.mono ((V.place p).spec_mono _ _ inf_le_right)
      ((V.place p).spec_mono _ _ inf_le_right)
      (spec_disj g p d B w hf (disjoint_compl_right))
  · exact Disjoint.mono inf_le_right inf_le_right (disj M B w hf disjoint_compl_right)

theorem side {i : ℤ} (hc : CrossAt p i d B H) (e : (V.place p).Eval)
    (hf : MeasurableSet F) (L : (x.slot B w).Cut) :
    e.slice.gap
      (N V x p d B H w (L ⊓ M.part B w ((· * R.α p e ^ i) ⁻¹' F)))
      (N V x p d B H w L ⊓ M.specPart (V.place p) d H w F) ≤ 0 := by
  have ok := (V.place p).isLocal_R d (x.slot H w)
  have meas : MeasurableSet ((· * R.α p e ^ i) ⁻¹' Fᶜ) :=
    hf.compl.preimage (measurable_id'.mul_const _)
  have a := g.align p hc w e hf.compl
  rw [omask _ _ _ _ _ meas, omask _ _ _ _ _ hf.compl, Set.preimage_compl,
    compl_compl, compl_compl] at a
  have le :
      N V x p d B H w (L ⊓ M.part B w ((· * R.α p e ^ i) ⁻¹' F)) ≤ N V x p d B H w L :=
    Obj.Hom.map_mono _ ((V.place p).spec_mono d _ inf_le_left)
  refine (e.slice.gap_anti_right ok _ (inf_le_inf le le_rfl)).trans ?_
  rw [Slice.gap_inf, ← a]
  exact e.slice.gap_mono_left ok
    (Obj.Hom.map_mono _ ((V.place p).spec_mono d _ inf_le_right)) _

theorem target (hc : CrossSpec p d B H)
    {L : (x.slot B w).Cut} (hl : (M.label B w).Preserves L)
    (hf : MeasurableSet F) :
    N V x p d B H w L =
      N V x p d B H w L ⊓ M.specPart (V.place p) d H w F ⊔
      N V x p d B H w L ⊓ M.specPart (V.place p) d H w Fᶜ := by
  obtain ⟨i, hc⟩ := hc
  have ok := (V.place p).isLocal_R d (x.slot H w)
  refine le_antisymm (((V.place p).ord.gap_eq_zero ok).mp ?_) (sup_le inf_le_left inf_le_left)
  refine le_antisymm ?_ ((V.place p).ord.gap_nonneg ok ..)
  rw [← (V.place p).integral_gap]
  apply MeasureTheory.integral_nonpos
  intro e
  have hm : MeasurableSet ((· * R.α p e ^ i) ⁻¹' F) :=
    hf.preimage (measurable_id'.mul_const _)
  nth_rw 1 [source g p d H hm hl]
  exact (e.slice.gap_sup_le ok ..).trans
    (add_nonpos (side g hc e hf L) (side g hc e hf.compl L))

omit g in
theorem modular {S : Type*} [Lattice S] [OrderBot S] [IsModularLattice S] {a b c d : S}
    (h : a = a ⊓ b ⊔ a ⊓ d) (hd : Disjoint d b) (hc : c ≤ d) :
    a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c := by
  nth_rw 1 [h]
  rw [sup_inf_assoc_of_le _ (inf_le_right.trans le_sup_left), inf_assoc,
    ← inf_sup_assoc_of_le _ hc, hd.eq_bot, bot_sup_eq]

theorem masked_add (hc : CrossSpec p d B H)
    {L : (x.slot B w).Cut} (hl : (M.label B w).Preserves L)
    (hf : MeasurableSet F) (hd : Disjoint F T) :
    N V x p d B H w L ⊓ M.specPart (V.place p) d H w (F ∪ T) =
      N V x p d B H w L ⊓ M.specPart (V.place p) d H w F ⊔
      N V x p d B H w L ⊓ M.specPart (V.place p) d H w T := by
  rw [spec_add g p d H w hf hd]
  exact modular (target g hc hl hf)
    (spec_disj g p d H w hf disjoint_compl_right).symm
    (spec_mono M _ d H w hd.subset_compl_left)

end Split

/-! ## Piecewise lower bound -/

namespace Piece

def Bound (v : A.Place) (d : ℝ) (S C : A.Bundle)
    (R : (v.R d S).Cut) (X : (S ⊗ᵦ C).Cut) (h error : ℝ) : Prop :=
  h * A.dlen R ≤ A.dlen (v.cyl d S C R ⊓ v.spec d (S ⊗ᵦ C) X) + error

variable {v : A.Place} {S C : A.Bundle} {R₁ R₂ : (v.R d S).Cut}
    {X : (S ⊗ᵦ C).Cut} {h e f : ℝ}

theorem add (hd : Disjoint R₁ R₂)
    (he : Bound v d S C R₁ X h e) (hf : Bound v d S C R₂ X h f) :
    Bound v d S C (R₁ ⊔ R₂) X h (e + f) := by
  unfold Bound
  rw [Split.dadd hd, mul_add]
  refine (add_le_add he hf).trans ?_
  rw [add_add_add_comm]
  gcongr
  have hdc : Disjoint (v.cyl d S C R₁) (v.cyl d S C R₂) := by
    rw [disjoint_iff, ← v.cyl_inf, hd.eq_bot, BarePlace.cyl_bot]
  rw [← Split.dadd (hdc.mono inf_le_left inf_le_left)]
  exact A.dlen_mono (v.vol_R ..)
    (sup_le (inf_le_inf_right _ (v.cyl_mono d S C le_sup_left))
      (inf_le_inf_right _ (v.cyl_mono d S C le_sup_right)))

theorem small (hv : v.n = 1) {F : S.Cut} {Y : C.Cut} (hy : C.Good Y)
    (hr : R₁ ≤ v.spec d S F)
    (leak : gap (F ⊗ₛ Y) X ≤ e) :
    Bound v d S C R₁ X (len Y) (max d 0 * e) := by
  let rect := (F ⊗ₛ Y : (S ⊗ᵦ C).Cut)
  let cyl := v.cyl d S C R₁
  have ok := v.isLocal_R d (S ⊗ᵦ C)
  have b :
      v.ord.len (cyl ⊓ v.spec d (S ⊗ᵦ C) rect) -
      v.ord.len (cyl ⊓ v.spec d (S ⊗ᵦ C) X) ≤ max d 0 * e :=
    (v.ord.sub_le_gap ok ..).trans
      ((v.ord.gap_inf_left_le ok ..).trans ((v.ord_gap_spec_le ..).trans
        (mul_le_mul_of_nonneg_left leak (le_max_right ..))))
  have meet : cyl ⊓ v.spec d (S ⊗ᵦ C) rect =
      cyl ⊓ v.cyl' d S C (v.sp d C Y) := by
    unfold rect
    rw [Obj.Cut.tens_eq_inf, ← Obj.tensRight_cut, ← Obj.tensLeft_cut, Place.spec_rect,
      v.spec_cyl, v.spec_cyl', v.spec_eq_sp d hy, ← inf_assoc,
      inf_eq_left.mpr (v.cyl_mono d S C hr)]
  unfold Bound
  rw [meet, BarePlace.ord_len, BarePlace.ord_len, hv, div_one, div_one,
    v.dlen_cyl_inf_sp d S C R₁ hy, mul_comm _ (len Y)] at b
  exact sub_le_iff_le_add'.mp b

end Piece

theorem cover {P : Set (Z G) → Prop} (h : 0 < δ) (I : Band)
    (small : ∀ z : Z G, ∀ F ⊆ Metric.ball z δ, MeasurableSet F → P F)
    (add : ∀ F T, MeasurableSet F → MeasurableSet T → Disjoint F T → P F → P T → P (F ∪ T)) :
    P (I.zone G) := by
  obtain ⟨s, hs⟩ := (I.isBounded_zone G).isCompact_closure.elim_finite_subcover
    (fun z => Metric.ball z δ) (fun _ => Metric.isOpen_ball)
    (fun z _ => Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self h⟩)
  suffices step : ∀ t : Finset (Z G), ∀ F ⊆ ⋃ z ∈ t, Metric.ball z δ, MeasurableSet F → P F from
    step s _ (subset_closure.trans hs) (I.measurableSet_zone G)
  classical
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro F hF mf
    exact small 1 F (hF.trans (by simp)) mf
  | @insert z t _ ih =>
    intro F hF mf
    have mb := measurableSet_ball (x := z) (ε := δ)
    rw [Finset.set_biUnion_insert] at hF
    rw [← Set.inter_union_sdiff F (Metric.ball z δ)]
    refine add _ _ (mf.inter mb) (mf.diff mb) Set.disjoint_sdiff_inter.symm
      (small z _ Set.inter_subset_right (mf.inter mb))
      (ih _ (fun x hx => (hF hx.1).resolve_left hx.2) (mf.diff mb))

/-! ## Main estimate -/

@[expose] public def Narrow (M : Masks x G) (C : A.Bundle)
    (X : ∀ B w, (x.slot B w ⊗ᵦ C).Cut) (h ε δ : ℝ) : Prop :=
  ∀ (H : Box) (_ : H.h ≤ δ) (w : ℝ) (z : Z G) (F : Set (Z G)), F ⊆ Metric.ball z δ →
    MeasurableSet F → ∃ Y, C.Good Y ∧ len Y = h ∧
      gap (M.part H w F ⊗ₛ Y) (X H w) ≤ ε * len (M.part H w F)

/-- Hypotheses on `X` for the stable-intersection lower bound. -/
public structure Sound (M : Masks x G) (R : Rot V G) (C : A.Bundle)
    (X : ∀ B w, (x.slot B w ⊗ᵦ C).Cut) (h : ℝ) : Prop where
  raw : M.Raw R
  neutral : C.Neutral
  le : h ≤ C.rank
  length (B : Box) (w : ℝ) : len (X B w) = (x.slot B w).rank * h
  good (B : Box) (w : ℝ) : (x.slot B w ⊗ᵦ C).Good (X B w)
  follows (B : Box) (p : pr) : ((x.rten C).slotRad B).Follows p (X B)
  res {B D : Box} (h : D ≤ B) (w : ℝ) : ((x.rten C).res h w).fiber.map (X B w) = X D w
  cross (p : pr) {t : ℝ} {B H : Box}
      (hc : (x.rten C).HasCross (V.place p) t B H) (w : ℝ) :
    ((x.rten C).cross (V.place p) t B H w).map
      ((V.place p).spec t (x.slot B w ⊗ᵦ C) (X B w)) =
    (V.place p).spec t (x.slot H w ⊗ᵦ C) (X H w)
  narrow (ε : ℝ) (he : 0 < ε) : ∃ δ > 0, Narrow M C X h ε δ

namespace Sound

variable {C : A.Bundle} {X : ∀ B w, (x.slot B w ⊗ᵦ C).Cut} {h ε : ℝ}
    {L : ∀ w, (x.slot B w).Cut}
    (s : Sound M R C X h)
include s

theorem high [Masks.GenericAPI] (hn : Narrow M C X h ε δ)
    (l : Launch B δ k p H d t q) (hs : M.Stable B L) (w : ℝ) :
    Piece.Bound (V.place p) d _ C (N V x p d B H w (L w)) (X H w) h
      (d * (ε * (x.slot H w).rank)) := by
  let f := fun F => Piece.Bound (V.place p) d _ C
    (N V x p d B H w (L w) ⊓ M.specPart (V.place p) d H w F)
    (X H w) h (d * (ε * len (M.part H w F)))
  suffices hf : f (H.band.zone G) by
    unfold f Masks.specPart at hf
    rw [s.raw.toBase.slot.part_zone, Place.spec_top, inf_top_eq] at hf
    exact hf
  refine cover (H.pos.trans_le l.thin) H.band ?_ ?_
  · intro z F hz mf
    obtain ⟨Y, hy, ey, leak⟩ := hn H l.thin w z F hz mf
    unfold f
    rw [← ey]
    simpa only [max_eq_left l.duration.le] using
      Piece.small (V.wt_one p) (d := d) hy
        (inf_le_right (a := N V x p d B H w (L w))) leak
  · intro F T mf _ hd hf ht
    have a := len_val (M.part H w F) (M.part H w T)
    rw [(Split.disj M H w mf hd).eq_bot, len_bot, zero_add,
      ← Label.ev_union] at a
    unfold f
    rw [Split.masked_add s.raw l.cross (hs.preserves w) mf hd, a, mul_add, mul_add]
    exact Piece.add ((Split.spec_disj s.raw p d H w mf hd).mono inf_le_right inf_le_right) hf ht

omit s in
theorem map_cyl {S T C : A.Bundle} (f : S ⟶ᵦ T) (U : S.Cut) :
    (f ⊗ₕᵦ C.id).fiber.map (U ⊗ₛ ⊤) = f.fiber.map U ⊗ₛ ⊤ := by
  change (f.fiber ⊗ₕ C.fiber.id).map _ = _
  rw [Obj.Hom.map_tens, Obj.Hom.id_map]

omit s in
theorem good_cyl {S : A.Bundle} {U : S.Cut} (cu : S.Good U) (C : A.Bundle) :
    (S ⊗ᵦ C).Good (U ⊗ₛ ⊤) := by
  rw [← Obj.tensRight_cut]
  exact BarePlace.good_fiber_cyl S C cu

theorem join (hs : M.Stable B L) :
    Rider (x.rten C) B (fun w => X B w ⊔ (L w ⊗ₛ ⊤)) where
  good w := (s.good B w).sup (good_cyl (hs.good w) C)
  follows p a b h := by
    rw [Obj.Hom.map_sup, s.follows B p h]
    dsimp only
    rw [← hs.rad p h]
    exact congrArg (X B b ⊔ ·) (map_cyl _ _)

theorem restrict (C' : Box) (hc : C' ≤ B) (w : ℝ) (U : (x.slot B w).Cut) :
    ((x.rten C).res hc w).fiber.map (X B w ⊔ (U ⊗ₛ ⊤)) =
      X C' w ⊔ ((x.res hc w).fiber.map U ⊗ₛ ⊤) := by
  rw [Obj.Hom.map_sup, s.res]
  exact congrArg (X C' w ⊔ ·) (map_cyl _ _)

variable [A.Ntensor]

theorem pre : (x.rten C).Pre V := s.raw.pre.rten s.neutral

variable [SlotAPI]

theorem nc (hc : CrossSpec p d B H) (U : (x.slot B w).Cut) :
    N V (x.rten C) p d B H w (U ⊗ₛ ⊤) =
      (V.place p).cyl d (x.slot H w) C (N V x p d B H w U) := by
  unfold N
  change ((x.rten C).cross ..).map ((V.place p).spec d (x.slot B w ⊗ᵦ C) (U ⊗ₛ ⊤)) = _
  rw [← Obj.tensRight_cut, Place.spec_cyl]
  exact s.raw.pre.cross_rten_map_cyl (s.raw.pre.hasCross p hc) s.neutral w _

variable [Masks.GenericAPI] [SharpAPI] [A.TorsionComplete]

theorem join_high (hn : Narrow M C X h ε δ)
    (l : Launch B δ k p H d t q) (hs : M.Stable B L) (w : ℝ) :
    A.dlen (N V (x.rten C) p d B H w (X B w) ⊔ N V (x.rten C) p d B H w (L w ⊗ₛ ⊤))
      ≤ q * d * ((x.slot B w).rank * (h + ε) + k * (C.rank - h) * len (L w)) := by
  have cx : N V (x.rten C) p d B H w (X B w) =
      (V.place p).spec d (x.slot H w ⊗ᵦ C) (X H w) :=
    s.cross p (s.pre.hasCross p l.cross) w
  rw [sup_comm, s.nc l.cross, cx]
  rw [eq_sub_iff_add_eq.mpr (A.dlen_mod _ _), Place.dlen_spec,
    V.wt_one, max_eq_left l.duration.le, s.length, l.rank_high s.raw.pre, BarePlace.dlen_cyl]
  have hi := s.high hn l hs w
  unfold Piece.Bound at hi
  rw [l.rank_high s.raw.pre] at hi
  cash only [hi, s.le, l.length s.raw.pre ⟨hs.good, hs.follows⟩ w]

theorem bound (hk : 1 < k) (hd : 0 < δ) (hn : Narrow M C X h ε δ)
    (hs : M.Stable B L) (w : ℝ) :
    k * len (X B w ⊔ (L w ⊗ₛ ⊤)) ≤
      (x.slot B w).rank * (h + ε + (k - 1) * C.rank) + k * (C.rank - h) * len (L w) := by
  induction B using Box.induct_ratio hk with
  | small B hb =>
    refine le_via_launch V.infinite hd hb
      ((x.slot B w ⊗ᵦ C).id.regret (L w ⊗ₛ ⊤) (X B w))
      fun p H d t q l => ?_
    have lo := l.colength s.pre (s.join hs) w
    rw [show ((x.rten C).slot B w).rank = (x.slot B w).rank * C.rank from Bundle.rank_tens _ _] at lo
    have ex := excess (x := x.rten C) V p d H (good_cyl (hs.good w) C) (s.good B w)
    change _ ≤ (x.slot B w ⊗ᵦ C).id.regret _ _ at ex
    cash only [lo, s.join_high hn l hs w, ex]
  | step B E F c ih jh =>
    have lo := c.len_le s.pre (X B w ⊔ (L w ⊗ₛ ⊤))
    rw [s.restrict, s.restrict] at lo
    have rk : (x.slot B w).rank = (x.slot E w).rank + (x.slot F w).rank := by
      simp_rw [s.raw.pre.slot_rank, ← mul_add, c.m_add]
    rw [rk, s.raw.toBase.chop_length (hs.preserves w) c,
      add_mul, mul_add (k * (C.rank - h)), add_add_add_comm]
    refine le_trans (mul_le_mul_of_nonneg_left lo (zero_lt_one.trans hk).le) ?_
    rw [mul_add]
    have left := ih (s.raw.toBase.stable_res hs c.left)
    have right := jh (s.raw.toBase.stable_res hs c.right)
    exact add_le_add left right

public theorem lower (hs : M.Stable B L) (w : ℝ) :
    len (L w) * h ≤ len (X B w ⊓ (L w ⊗ₛ ⊤)) := by
  refine le_eps ((x.slot B w).rank * (1 + C.rank) + (C.rank - h) * len (L w))
    fun ε he => ?_
  obtain ⟨δ,hd,hn⟩ := s.narrow ε he
  have v := len_val (X B w) (L w ⊗ₛ ⊤)
  rw [s.length, Obj.Cut.len_tens, show len (⊤ : C.Cut) = C.rank from rfl] at v
  cash only [v, s.bound (lt_add_of_pos_right 1 he) hd hn hs w, he,
    len_nonneg (X B w ⊔ (L w ⊗ₛ ⊤))]

end Sound
end OAI.NumberTheory.BSD.Induce
