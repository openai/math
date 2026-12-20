module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Rooted
public import OAI.NumberTheory.BSD.C04.Packet.Point
public import OAI.NumberTheory.BSD.C04.Slot.Point
public import OAI.NumberTheory.BSD.C07.Payload.Settings
public import OAI.NumberTheory.BSD.C07.Pair.BoardAPI

import OAI.NumberTheory.BSD.C04.Packet.Slot
import OAI.NumberTheory.BSD.C14.Box.PointSpec
import OAI.NumberTheory.BSD.C07.Pair.Mass

/-!
# Rooted cuts: closure and ratio criterion

We work with the rooted cuts of `Pair.Plus.Rooted`: on one vertical axis,
these extend as the width varies, in a family coherent under markers,
with length proportional to width, stable under frequency and packet splits.

Given two coherent families, if the sum of their lengths is proportional
to width, so is each length (`Coherent.ratio`). In particular, rooted cuts
form a lattice. They include slot cuts, and specialize.

A root family has box mass proportional to width. Amplify horizontally
and meet with a paired cone; we compute the length by the stable diagonal
formula. We include an auxiliary lemma for the requisite affineness.

Work generically or more generally at any good point.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD

/-- Band stability is preserved under monotone length-preserving maps
that preserve slots. -/
theorem BandStable.transfer {L L' : Type*} [RankLat L] [RankLat L']
    {B : Box} {s : Box → L} {s' : Box → L'} {x : L}
    (hx : BandStable B s x)
    (hs : BoxLaw B s) (hs' : BoxLaw B s')
    {f : L → L'} (hm : Monotone f)
    (hn : ∀ x, len (f x) = len x) (hf : ∀ b ≤ B, f (s b) = s' b) :
    BandStable B s' (f x) := by
  intro l r h
  have hd := (hs.apart h.left_le h.right_le h.apart).mono
    (inf_le_right (a := x)) (inf_le_right (a := x))
  have hfl : f (x ⊓ s l) ≤ s' l := (hm inf_le_right).trans_eq (hf l h.left_le)
  have hfr : f (x ⊓ s r) ≤ s' r := (hm inf_le_right).trans_eq (hf r h.right_le)
  have hd' := (hs'.apart h.left_le h.right_le h.apart).mono hfl hfr
  have e : f (x ⊓ s l) ⊔ f (x ⊓ s r) = f x := by
    refine eq_of_len_eq (sup_le (hm inf_le_left) (hm inf_le_left)) ?_
    have h1 := len_val (x ⊓ s l) (x ⊓ s r)
    have h2 := len_val (f (x ⊓ s l)) (f (x ⊓ s r))
    rw [hd.eq_bot, len_bot, zero_add, hx _ _ h] at h1
    rw [hd'.eq_bot, len_bot, zero_add, hn, hn] at h2
    rw [hn, h2, h1]
  exact le_antisymm (sup_le inf_le_left inf_le_left) (e.ge.trans
    (sup_le_sup (le_inf (hm inf_le_left) hfl) (le_inf (hm inf_le_left) hfr)))

theorem BandStable.dspec {A : AC} [A.Tensor] {P : A.Point} {U : A.Bundle} {B : Box}
    {s : Box → U.DCut} {x : U.DCut} (hx : BandStable B s x)
    (hs : BoxLaw B s) (hs' : BoxLaw B (fun b => P.dspec U (s b))) :
    BandStable B (fun b => P.dspec U (s b)) (P.dspec U x) :=
  hx.transfer hs hs' (P.dspec_mono U) (P.len_dspec U) (fun _ _ => rfl)

theorem BDiag.Hom.dmap_slotCut_le {A : AC} {pr : Set Nat.Primes} {X Y : RDiag A pr}
    (f : X ⟶ᴰ Y) {B C : Box} (hc : C ≤ B) (w : ℝ) :
    (f.slot B w).fiber.dmap (Y.slotCut B w C) ≤ X.slotCut B w C := by
  rw [Y.slotCut_eq hc, X.slotCut_eq hc]
  change (f.slot B w).fiber.dmap ((Y.res hc w).fiber.dmap ⊤) ≤ (X.res hc w).fiber.dmap ⊤
  rw [← Obj.Hom.comp_dmap, ← AC.Bundle.Hom.comp_fiber, ← f.natural_res,
    AC.Bundle.Hom.comp_fiber, Obj.Hom.comp_dmap]
  exact Obj.Hom.dmap_mono _ le_top

namespace C07

section
variable {κ : Type} {a b c : κ → ℚ} {i : κ}

theorem RootLive.refl (ha : 0 < a i) : RootLive i a a := ⟨.refl, ha⟩

theorem RootLive.trans (hb : RootLive i a b) (hc : RootLive i b c) :
    RootLive i a c :=
  ⟨hb.1.trans hc.1, hc.2⟩

theorem RootLive.pos (hb : RootLive i a b) (ha : ∀ j, 0 < a j) (j : κ) : 0 < b j := by
  by_cases h : j = i
  · exact h.symm ▸ hb.2
  rw [← hb.1 j h]
  exact ha j

theorem RootLive.update [DecidableEq κ] (a : κ → ℚ) (i : κ) {q : ℚ} (h : 0 < q) :
    RootLive i a (Function.update a i q) :=
  ⟨AxisStep.update, by simpa⟩

variable [Finite κ]

omit [Finite κ] in
theorem pdDiag (m : PktMode) (ha : ∀ j, 0 < a j) : m.PD (Herm.diag a) :=
  m.pd (Herm.isDiag_diag a) (Herm.pd_diag_iff.mpr ha)

theorem spanDiag (ha : ∀ j, 0 < a j) (i : κ) :
    (Herm.diag a).span ((Col.axis i).vec ℚ) = a i := by
  classical
  rw [Herm.span, Herm.inv_diag (fun j => (ha j).ne'), Col.vec_axis,
    Herm.quad_single, Herm.diag_diag, inv_inv]

theorem deltaDiag (m : PktMode) (ha : ∀ j, 0 < a j) :
    (m.delta (Herm.diag a) : ℝ) = widthProd a := by
  rw [(pdDiag m ha).delta, cast_det_diag]

end

/-- Criterion to detect homogeneity of length for a coherent pair. -/
class RootRatioAPI [RFClosed] : Prop where
  ratio {S : ArithSys} {E G : Geo} {cv : Color} {κ : Type} [Finite κ]
    {pkt : PacketSys S G κ} {M : Marks pkt E cv} {P : S.A.Point}
    {B : Box} {w : ℝ} {i : κ} {a : κ → ℚ} {F F' : RootFamily pkt P B w}
    (h : M.Coherent P B w i a F) (h' : M.Coherent P B w i a F')
    {m : PktMode} {d : ℝ} (hp : pkt.Base m d) (hm : M.Valid)
    (ha : ∀ j, 0 < a j)
    (hsum : ∀ {b c}, RootLive i a b → RootLive i a c →
      (len (F b) + len (F' b)) / b i = (len (F c) + len (F' c)) / c i)
    {b c} (hb : RootLive i a b) (hc : RootLive i a c) :
    len (F b) / b i = len (F c) / c i

alias Marks.Coherent.ratio := RootRatioAPI.ratio

variable [RFClosed] {S : ArithSys} {E G : Geo} {cv : Color} {κ : Type} [Finite κ]
  {pkt : PacketSys S G κ} {M : Marks pkt E cv} {P : S.A.Point}
  {B : Box} {w : ℝ} {i : κ} {a b c : κ → ℚ}
  {m : PktMode} {d : ℝ}

theorem axisLaw (hp : pkt.Base m d) (ha : ∀ j, 0 < a j)
    (i : κ) (B : Box) (w : ℝ) :
    LocalPanel (S.goodEnv G) (pkt.slot (Herm.diag a) B w) (a i)
      (pkt.Y (Herm.diag a) B w (.axis i)) := by
  rw [← spanDiag ha i]
  exact hp.law (pdDiag m ha) (m.column_axis i) B w

theorem RootLive.rank (hb : RootLive i a b) (hp : pkt.Base m d) (ha : ∀ j, 0 < a j)
    (B : Box) (w : ℝ) :
    (pkt.slot (Herm.diag b) B w).rank = d * widthMinor a i * B.m * b i := by
  rw [hp.rank, deltaDiag m (hb.pos ha), ← widthMinor_mul _ i, widthMinor_congr hb.1]
  ring

namespace Marks

variable {F F' : RootFamily pkt P B w}

theorem Coherent.inf (h : M.Coherent P B w i a F) (h' : M.Coherent P B w i a F') :
    M.Coherent P B w i a (F ⊓ F') :=
  fun _ _ hb hc x => le_inf
    ((Obj.Hom.dmap_mono _ inf_le_left).trans (h hb hc x))
    ((Obj.Hom.dmap_mono _ inf_le_right).trans (h' hb hc x))

theorem Coherent.sup (h : M.Coherent P B w i a F) (h' : M.Coherent P B w i a F') :
    M.Coherent P B w i a (F ⊔ F') := by
  intro _ _ hb hc x
  rw [Pi.sup_apply, Obj.Hom.dmap_sup]
  exact sup_le_sup (h hb hc x) (h' hb hc x)

theorem Coherent.dspec {F : RootFamily pkt S.A.genPoint B w}
    (h : M.Coherent S.A.genPoint B w i a F) (P : S.A.Point) :
    M.Coherent P B w i a (fun b => P.dspec _ (F b)) :=
  fun _ _ hb hc x => P.drespect _ (h hb hc x)

variable {X Y : (P.obj (pkt.slot (Herm.diag a) B w)).DCut}

theorem Rooting.bot : M.Rooting P B w i a ⊥ where
  coherent := fun _ _ _ _ _ => (Obj.Hom.dmap_bot _).le
  ratio := by simp
  panel := by simp [PanelStable]
  band := fun _ => bandStable_bot

theorem Rooted.bot : M.Rooted P B w i a ⊥ :=
  ⟨⊥, rfl, Rooting.bot⟩

theorem Rooted.panel (hx : M.Rooted P B w i a X) (ha : 0 < a i) :
    PanelStable (a i)
      (fun g d => P.dspec _ (pkt.Y (Herm.diag a) B w (.axis i) g d)) X := by
  obtain ⟨_, rfl, h⟩ := hx
  exact h.panel (.refl ha)

theorem Rooted.band (hx : M.Rooted P B w i a X) (ha : 0 < a i) :
    BandStable B (fun t => P.dspec _ ((pkt.R (Herm.diag a)).slotCut B w t)) X := by
  obtain ⟨_, rfl, h⟩ := hx
  exact h.band (.refl ha)

variable [SlotAPI]

theorem Rooting.dspec {F : RootFamily pkt S.A.genPoint B w}
    (h : M.Rooting S.A.genPoint B w i a F)
    (hp : pkt.Base m d) (ha : ∀ j, 0 < a j) (hP : P.Good (S.goodEnv G).place) :
    M.Rooting P B w i a (fun b => P.dspec _ (F b)) where
  coherent := h.coherent.dspec P
  ratio hb hc := by rw [P.len_dspec, P.len_dspec]; exact h.ratio hb hc
  panel hb := (axisLaw hp (hb.pos ha) i B w).point_stable hP (h.panel hb)
  band hb := (h.band hb).dspec ((pkt.pre _).boxLaw B w) ((pkt.pre _).boxLaw_dspec hP B w)

theorem Rooted.dspec {X : (pkt.slot (Herm.diag a) B w).DCut}
    (hx : M.Rooted S.A.genPoint B w i a X)
    (hp : pkt.Base m d) (ha : ∀ j, 0 < a j) (hP : P.Good (S.goodEnv G).place) :
    M.Rooted P B w i a (P.dspec _ X) := by
  obtain ⟨F, rfl, h⟩ := hx
  exact ⟨_, rfl, h.dspec hp ha hP⟩

theorem Rooting.slot (hp : pkt.Base m d) (ha : ∀ j, 0 < a j)
    (hP : P.Good (S.goodEnv G).place) {C : Box} (hc : C ≤ B) :
    M.Rooting P B w i a
      (fun b => P.dspec _ ((pkt.R (Herm.diag b)).slotCut B w C)) where
  coherent := fun _ _ _ _ _ => P.drespect _ (BDiag.Hom.dmap_slotCut_le _ hc w)
  ratio hb hb' := by
    rw [((pkt.pre _).boxLaw_dspec hP B w).law hc,
      ((pkt.pre _).boxLaw_dspec hP B w).law hc,
      Obj.DCut.total_dcut, Obj.DCut.total_dcut, P.vol_obj, P.vol_obj,
      hb.rank hp ha B w, hb'.rank hp ha B w,
      mul_right_comm _ (Rat.cast _) _,
      mul_div_cancel_right₀ _ (Rat.cast_pos.mpr hb.2).ne',
      mul_right_comm _ (Rat.cast _) _,
      mul_div_cancel_right₀ _ (Rat.cast_pos.mpr hb'.2).ne']
  panel hb := by
    rw [← spanDiag (hb.pos ha) i]
    exact (hp.packets (.single (pdDiag m (hb.pos ha)) (m.column_axis i))).point_stable_slotCut
      hP B w () C
  band _ := ((pkt.pre _).boxLaw_dspec hP B w).bandStable_slot hc

theorem Rooted.slot (hp : pkt.Base m d) (ha : ∀ j, 0 < a j)
    (hP : P.Good (S.goodEnv G).place) {C : Box} (hc : C ≤ B) :
    M.Rooted P B w i a (P.dspec _ ((pkt.R (Herm.diag a)).slotCut B w C)) :=
  ⟨_, rfl, Rooting.slot hp ha hP hc⟩

theorem Rooted.top (hp : pkt.Base m d) (ha : ∀ j, 0 < a j)
    (hP : P.Good (S.goodEnv G).place) :
    M.Rooted P B w i a ⊤ :=
  ((pkt.pre (Herm.diag a)).boxLaw_dspec hP B w).self ▸ Rooted.slot hp ha hP le_rfl

omit [SlotAPI] in
private theorem valRatio (h : M.Rooting P B w i a F) (h' : M.Rooting P B w i a F')
    {b c} (hb : RootLive i a b) (hc : RootLive i a c) :
    (len ((F ⊓ F') b) + len ((F ⊔ F') b)) / b i =
      (len ((F ⊓ F') c) + len ((F ⊔ F') c)) / c i := by
  rw [Pi.inf_apply, Pi.sup_apply, Pi.inf_apply, Pi.sup_apply, len_val, len_val,
    add_div, add_div, h.ratio hb hc, h'.ratio hb hc]

variable [RootRatioAPI]

theorem Rooting.inf (h : M.Rooting P B w i a F) (h' : M.Rooting P B w i a F')
    (hp : pkt.Base m d) (hm : M.Valid) (ha : ∀ j, 0 < a j)
    (hP : P.Good (S.goodEnv G).place) :
    M.Rooting P B w i a (F ⊓ F') where
  coherent := h.coherent.inf h'.coherent
  ratio := (h.coherent.inf h'.coherent).ratio (h.coherent.sup h'.coherent) hp hm ha
    (valRatio h h')
  panel hb := Panel.Stable.inf (P := (axisLaw hp (hb.pos ha) i B w).point hP)
    (h.panel hb) (h'.panel hb)
  band hb := (h.band hb).inf ((pkt.pre _).boxLaw_dspec hP B w) (h'.band hb)

theorem Rooted.inf (hx : M.Rooted P B w i a X) (hy : M.Rooted P B w i a Y)
    (hp : pkt.Base m d) (hm : M.Valid) (ha : ∀ j, 0 < a j)
    (hP : P.Good (S.goodEnv G).place) :
    M.Rooted P B w i a (X ⊓ Y) := by
  obtain ⟨_, rfl, h⟩ := hx
  obtain ⟨_, rfl, h'⟩ := hy
  exact ⟨_, rfl, h.inf h' hp hm ha hP⟩

omit [SlotAPI]

theorem Rooting.sup (h : M.Rooting P B w i a F) (h' : M.Rooting P B w i a F')
    (hp : pkt.Base m d) (hm : M.Valid) (ha : ∀ j, 0 < a j)
    (hP : P.Good (S.goodEnv G).place) :
    M.Rooting P B w i a (F ⊔ F') where
  coherent := h.coherent.sup h'.coherent
  ratio := (h.coherent.sup h'.coherent).ratio (h.coherent.inf h'.coherent) hp hm ha
    (fun hb hc => by rw [add_comm, valRatio h h' hb hc, add_comm])
  panel hb := Panel.Stable.sup (P := (axisLaw hp (hb.pos ha) i B w).point hP)
    (h.panel hb) (h'.panel hb)
  band hb := (h.band hb).sup (h'.band hb)

theorem Rooted.sup (hx : M.Rooted P B w i a X) (hy : M.Rooted P B w i a Y)
    (hp : pkt.Base m d) (hm : M.Valid) (ha : ∀ j, 0 < a j)
    (hP : P.Good (S.goodEnv G).place) :
    M.Rooted P B w i a (X ⊔ Y) := by
  obtain ⟨_, rfl, h⟩ := hx
  obtain ⟨_, rfl, h'⟩ := hy
  exact ⟨_, rfl, h.sup h' hp hm ha hP⟩

end Marks

end C07
/-! ### Rooted cylinders and diagonal lengths -/

open MeasureTheory

theorem IsBoxMass.scale {L L' : Type*} [RankLat L] [RankLat L'] {B : Box}
    {s : Box → L} {s' : Box → L'} {x : L} {x' : L'} {μ}
    (h : IsBoxMass B s x μ) {c : ℝ} (hc : 0 ≤ c)
    (h' : ∀ b ≤ B, len (x' ⊓ s' b) = c * len (x ⊓ s b)) :
    IsBoxMass B s' x' (c.toNNReal • μ) := by
  refine ⟨?_, ?_, fun {b} hb => ?_⟩
  · have := h.finite
    infer_instance
  · rw [ae_iff, Measure.smul_apply, (ae_iff.mp h.ae), smul_zero]
  · rw [measureReal_nnreal_smul_apply, Real.coe_toNNReal _ hc, h.law hb, h' b hb]

namespace C07

theorem integrable_cont_box {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] {B : Box}
    (hμ : ∀ᵐ z ∂μ, z ∈ B.Ioc)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  have h' : ∀ᵐ z ∂μ, z ∈ Set.Icc B.band.lo B.band.hi ×ˢ Set.Icc 0 B.h :=
    hμ.mono fun _ hz => ⟨Set.Ioc_subset_Icc_self hz.1, Set.Ioc_subset_Icc_self hz.2⟩
  rw [← Measure.restrict_eq_self_of_ae_mem h']
  exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem mul_diagFrac {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (l e : ℝ) (z : ℝ × ℝ) :
    a * c * diagFrac a c l e z =
      a * max (e - l * z.2) 0 + c * (max (e - l * z.2) 0 / Real.exp z.1) := by
  rw [diagFrac, div_eq_mul_inv, inv_harm (mul_pos (Real.exp_pos _) ha) hc]
  field_simp
  ring

theorem biaffine_integral_diagFrac {μ : Measure (ℝ × ℝ)}
    (h : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → Integrable f μ)
    (l : ℝ) (e : Option ℝ) :
    ∃ k r s : ℝ, ∀ ⦃a c : ℝ⦄, 0 < a → 0 < c →
      a * c * ∫ z, e.elim (fun _ => 1) (diagFrac a c l) z ∂μ =
        a * c * k + a * r + c * s := by
  cases e with
  | none => exact ⟨μ.real Set.univ, 0, 0, fun _ _ => by simp⟩
  | some t =>
    let f (z : ℝ × ℝ) := max (t - l * z.2) 0
    let g (z : ℝ × ℝ) := f z / Real.exp z.1
    have hf : Continuous f := by unfold f; fun_prop
    have hg : Continuous g := hf.div (by fun_prop) (fun _ => Real.exp_ne_zero _)
    refine ⟨0, ∫ z, f z ∂μ, ∫ z, g z ∂μ, fun a c ha hc => ?_⟩
    rw [Option.elim_some, mul_zero, zero_add, ← integral_const_mul,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((h hf).const_mul _) ((h hg).const_mul _)]
    exact integral_congr_ae (.of_forall (mul_diagFrac ha hc l t))

variable [RFClosed] {S : ArithSys} {E G : Geo} {cv : Color}
  {κ η : Type} [Finite κ] [Finite η]
  {m : PktMode}

namespace Board
variable (T : Board S G κ η) (P : S.A.Point)

theorem slot_pt (b : Box) :
    T.slotAt P b = P.dbox T.vert T.horiz
      (P.dspec T.vert ((T.X.R T.a).slotCut T.B T.w b)) ⊤ := by
  rw [slotAt, slot, P.dspec_tens, P.dspec_top]

theorem v_pt (u : Col κ) (g : Dyad) (d : ℝ) :
    T.vAt P u g d = P.dbox T.vert T.horiz
      (P.dspec T.vert (T.X.Y T.a T.B T.w u g d)) ⊤ := by
  rw [vAt, v, P.dspec_tens, P.dspec_top]

theorem h_pt (i : η) (g : Dyad) (d : ℝ) :
    T.hAt P i g d = P.dbox T.vert T.horiz ⊤
      (P.dspec T.horiz (horizPkt S.coord G T.c i g d)) := by
  rw [hAt, h, P.dspec_tens, P.dspec_top]

abbrev vslotAt (b : Box) :=
  P.dspec T.vert ((T.X.R T.a).slotCut T.B T.w b)

variable {P} {X : (P.obj T.vert).DCut}

theorem band_dleft (hX : BandStable T.B (T.vslotAt P) X) :
    BandStable T.B (T.slotAt P) (P.dbox T.vert T.horiz X ⊤) := by
  intro l r h
  have e := congrArg (P.dleft T.vert T.horiz) (hX l r h)
  rw [map_sup, map_inf, map_inf] at e
  rw [slot_pt, slot_pt]
  exact e

theorem boxMass_dleft [SlotAPI] (hP : P.Good (S.goodEnv G).place)
    (hX : BandStable T.B (T.vslotAt P) X) :
    boxMass T.B (T.slotAt P) (P.dbox T.vert T.horiz X ⊤) =
      T.horiz.rank.toNNReal • boxMass T.B (T.vslotAt P) X := by
  have h := (T.X.pre T.a).boxLaw_dspec hP T.B T.w
  apply IsBoxMass.boxMass_eq
  refine (h.mass hX).scale T.horiz.rank_nonneg fun b _ => ?_
  rw [slot_pt, ← P.dbox_inf_left, P.len_dbox_top_right, mul_comm]

variable [BoardAPI] {T} (ht : T.Valid m) (hP : P.Good (S.goodEnv G).place)

theorem Valid.dleft_v {u : Col κ} (hu : m.Column u)
    (hX : ((ht.vertLocal hu).point hP).Stable X) :
    (ht.vPanel hP hu).Stable (P.dbox T.vert T.horiz X ⊤) := by
  intro s d hd
  have e := congrArg (P.dleft T.vert T.horiz) (hX s d hd)
  rw [map_finset_sup] at e
  simp_rw [Function.comp_def, map_inf] at e
  simp_rw [vPanel_pkt, T.v_pt]
  exact e

theorem Valid.dleft_h (i : η) :
    (ht.hPanel hP i).Stable (P.dbox T.vert T.horiz X ⊤) := by
  apply Panel.stable_of_le
  intro g d
  rw [hPanel_pkt, T.h_pt, ← P.dbox_eq_inf, P.len_dbox_dspec_right,
    P.len_dbox_top_right]
  rcases T.vert.rank_nonneg.eq_or_lt with hz | hp
  · have hx : len X = 0 := le_antisymm
      ((Obj.DCut.len_le_vol X).trans_eq ((P.vol_obj T.vert).trans hz.symm)) (len_nonneg X)
    rw [hx, zero_mul, zero_mul, zero_mul]
  · have h := (ht.hPanel hP i).len_pkt g d
    rw [hPanel_pkt, T.h_pt, P.len_dbox_top_left, P.len_dspec,
      Obj.DCut.len_top, P.vol_obj, AC.Bundle.rank_tens, mul_assoc] at h
    rw [mul_left_cancel₀ hp.ne' h, mul_assoc]

theorem Valid.len_dleft_diag [SlotAPI] {u : Col κ} (hu : m.Column u)
    (hX : BandStable T.B (T.vslotAt P) X)
    (hv : ((ht.vertLocal hu).point hP).Stable X)
    (j : η) (τ : Dyad) (l : ℝ) (e : Option ℝ)
    (h : ∀ t, e = some t → T.B.band.upper ≤ l ∧ t ≤ T.crit u j) :
    len (P.dbox T.vert T.horiz X ⊤ ⊓ e.elim ⊤ (T.diagAt P u j τ l)) =
      T.horiz.rank * ∫ z,
        e.elim (fun _ => 1) (diagFrac (T.span u) (T.c j) l) z ∂(boxMass T.B (T.vslotAt P) X) := by
  cases e with
  | none =>
    have hb : BoxLaw T.B (T.vslotAt P) := (T.X.pre T.a).boxLaw_dspec hP T.B T.w
    rw [Option.elim_none, Option.elim_none, inf_top_eq, P.len_dbox_top_right,
      integral_const, smul_eq_mul, mul_one, hb.boxMass_real_univ hX, mul_comm]
  | some t =>
    obtain ⟨hl, he⟩ := h t rfl
    rw [Option.elim_some, Option.elim_some, inf_comm,
      (ht.diag_len hP hu j τ hl he).len_inf (T.band_dleft hX)
        ⟨ht.dleft_v hP hu hv, ht.dleft_h hP j⟩,
      T.boxMass_dleft hP hX, integral_smul_nnreal_measure, NNReal.smul_def,
      smul_eq_mul, Real.coe_toNNReal _ T.horiz.rank_nonneg]

end Board

variable {P : S.A.Point} {pkt : PacketSys S G κ} {M : Marks pkt E cv}
  {B : Box} {w : ℝ} {F : RootFamily pkt P B w} {i : κ} {a b : κ → ℚ} {d K : ℝ}

/-- Vertical box mass at the given width. -/
abbrev rootMass (F : RootFamily pkt P B w) (a : κ → ℚ) :=
  boxMass B (fun D => P.dspec _ ((pkt.R (Herm.diag a)).slotCut B w D)) (F a)

section
variable [RootRatioAPI] [SlotAPI]

theorem Marks.Rooting.mass_scale (h : M.Rooting P B w i a F)
    (hp : pkt.Base m d) (hm : M.Valid) (ha : ∀ j, 0 < a j)
    (hP : P.Good (S.goodEnv G).place)
    (hb : RootLive i a b) :
    rootMass F b = ((b i : ℝ) / a i).toNNReal • rootMass F a := by
  apply IsBoxMass.boxMass_eq
  have hai := Rat.cast_pos (K := ℝ) |>.mpr (ha i)
  have hbi := Rat.cast_pos (K := ℝ) |>.mpr hb.2
  have hv := ((pkt.pre _).boxLaw_dspec hP B w).mass (h.band (.refl (ha i)))
  refine hv.scale (div_pos hbi hai).le fun D hd => ?_
  have eq := (h.inf (.slot hp ha hP hd) hp hm ha hP).ratio hb (.refl (ha i))
  rw [div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div]
  exact (div_eq_iff hbi.ne').mp eq

theorem Marks.Rooting.len_dleft_diag [BoardAPI] (h : M.Rooting P B w i a F)
    (hp : pkt.Valid m d K) (hm : M.Valid) (ha : ∀ j, 0 < a j)
    (hP : P.Good (S.goodEnv G).place)
    (hb : RootLive i a b) {c : Unit → ℚ} (hc : ∀ j, 0 < c j)
    (τ : Dyad) (l : ℝ) (e : Option ℝ)
    (he : ∀ t, e = some t → B.band.upper ≤ l ∧
      t ≤ harm (B.band.lower * (b i : ℝ)) (c ())) :
    let T := pkt.board B w (Herm.diag b) c
    len (P.dbox T.vert T.horiz (F b) ⊤ ⊓
      e.elim ⊤ (T.diagAt P (.axis i) () τ l)) =
      ((b i : ℝ) / a i * c ()) * ∫ z,
        e.elim (fun _ => 1) (diagFrac (b i) (c ()) l) z ∂(rootMass F a) := by
  intro T
  have ht : T.Valid m := ⟨⟨d, K, hp⟩, pdDiag m (hb.pos ha), hc⟩
  have hw : T.span (.axis i) = b i := congrArg _ (spanDiag (hb.pos ha) i)
  have hpnl := h.panel hb
  rw [← hw] at hpnl
  have hrow := ht.len_dleft_diag hP (m.column_axis i) (h.band hb) hpnl () τ l e
    (by rw [Board.crit, hw]; exact he)
  have hrk : T.horiz.rank = c () := by
    rw [Board.horiz, rank_horizObj S ht.pos, Fintype.prod_unique]
  have hpos := div_pos (Rat.cast_pos (K := ℝ) |>.mpr hb.2) (Rat.cast_pos.mpr (ha i))
  have hmss := h.mass_scale hp.toBase hm ha hP hb
  change boxMass T.B (T.vslotAt P) (F b) = _ at hmss
  rw [hrow, hw, hrk, hmss, integral_smul_nnreal_measure, NNReal.smul_def,
    smul_eq_mul, Real.coe_toNNReal _ hpos.le, ← mul_assoc, mul_comm (c () : ℝ)]

end

end C07
end OAI.NumberTheory.BSD
