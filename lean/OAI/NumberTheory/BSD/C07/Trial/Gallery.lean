module

public import OAI.NumberTheory.BSD.C07.Trial.Stamp
public import OAI.NumberTheory.BSD.C07.Trial.Exhibit
public import OAI.NumberTheory.BSD.C07.Trial.TrialInput
public import OAI.NumberTheory.BSD.C07.Payload.Settings
import OAI.NumberTheory.BSD.C07.Profile.Null
import OAI.NumberTheory.BSD.C14.Dual.Tensor

/-!
# Mask galleries

* Extension of phase systems over all widths
* `Cert` for a portrait: calibration, also giving phase unitarity on
  readings in this box when the threshold is deep
* Criterion via PSD fixed-diagonal form with temporary trial test
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial

open ShaFiniteness Stage OrderDual MeasureTheory
open RankCircuits.EC (Geo)
open scoped HeckeWeil.AR.DualLen
open HeckeWeil.AR
open scoped Quaternion RealInnerProductSpace

namespace Gallery

section
variable {ι : Type}

lemma dial {T : Portrait ι} (hT : T.Valid) :
    ∃ d : Dial, d.ell = T.l ∧ d.Good T.B T.e := by
  let x := 10^6 * (T.e + T.B.band.upper * T.B.h)
  obtain ⟨r,hr⟩ := exists_rat_gt (max 1 (max x (x / T.B.band.lower)))
  simp only [max_lt_iff] at hr
  have hsq : (r : ℝ) ≤ r^2 := by
    rw [sq]
    exact le_mul_of_one_le_right (zero_lt_one.trans hr.1).le hr.1.le
  have hr0 := Rat.cast_pos.mp (zero_lt_one.trans hr.1)
  refine ⟨⟨r,r,T.l,hr0,hr0⟩, rfl, hT.threshold, hT.slope, ?_, ?_⟩
  · rw [Dial.a_eq]
    exact (div_lt_iff₀' T.B.band.lower_pos).mp (hr.2.2.trans_le hsq)
  · rw [Dial.c_eq]; exact hr.2.1.trans_le hsq

/-- The phase is a.s. unit on any reading pooled into this law. -/
def Sealed (G : Stain → LayerLaw ⊤) (B : Box) : Prop :=
  ∀ {L : Type 1} [RankLat L] {C : Ctx B L} {O : Reading C} {ρ : ℝ},
    O.Pooling ρ G → O.IsUnit

structure Cert (G : Stain → LayerLaw ⊤) (T : Portrait ι)
    (H : Stain → Set (Z ⊤) → QPair) : Prop where
  seals : T.l * T.B.h < T.e → Sealed G T.B
  calibrated (h : Sealed G T.B) {F : Set (Z ⊤)} (hF : MeasurableSet F) :
    (H .finish F).entry (vAxis .E) (hAxis .E) =
      T.factor • ∫ z in F, z.mark ∂(G .finish).coneMoment T.B T.l T.e

lemma Cert.of_stamp [Probability] {T : Portrait ι}
    {L : Type 1} [RankLat L] {C : Ctx T.B L} {O : Reading C} {G : Stain → LayerLaw ⊤}
    {H : Stain → Set (Z ⊤) → QPair} {i : C.I} {d : Dial} (hd : d.ell = T.l)
    (h : O.Stamp G i d T.e T.factor (vAxis .E) (hAxis .E) H) :
    Cert G T H where
  seals hdeep _ _ _ _ _ h' := (h.pooling.transfer h').mp (h.unit (by rwa [hd]))
  calibrated hs _ hF := by rw [← hd]; exact h.result (hs h.pooling) hF

lemma Sealed.of_cert [Nonempty ι] {G : Stain → LayerLaw ⊤}
    {H : Portrait ι → Stain → Set (Z ⊤) → QPair}
    (h : ∀ T : Portrait ι, T.Valid → Cert G T (H T)) (B : Box) :
    Sealed G B := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨e,h0,he⟩ := (exists_gt (max 0 (B.band.upper * B.h))).imp fun _ => max_lt_iff.mp
  exact (h ⟨B,0,i,fun _ => 1,0,B.band.upper,e⟩ ⟨fun _ _ => one_pos, le_rfl, h0⟩).seals he

end

end Gallery

variable [RFClosed] {S : ArithSys} {E : Geo} {ι : Type} [Finite ι]

structure Gallery (U : Thermos S E ι) (K : ℝ) (R : (d : Dial) → Recipe S E d) where
  valid : U.Valid .axial 1 K
  input : TrialInput U R
  mask (A : Herm ι ℚ) (p : Stain) : Masks (U.pkt.R A) ⊤
  exhibit {a : ι → ℚ} (ha : ∀ i, 0 < a i) :
    (input.s a).Exhibit (S.goodEnv E) (mask (.diag a))

namespace Gallery

section

variable {X : PacketSys S E ι}
variable {K : ℝ} (h : X.Valid .axial 1 K)
include h

private lemma rho_diag {a : ι → ℚ} (ha : ∀ i, 0 < a i) :
    (X.R (.diag a)).rho = widthProd a := by
  have hp := PktMode.axial.pd (Herm.isDiag_diag a) (Herm.pd_diag_iff.mpr ha)
  rw [h.rho, hp.delta, cast_det_diag, one_mul]

private lemma cases_width (A : Herm ι ℚ) :
    (X.R A).rho = 0 ∨ ∃ a : ι → ℚ, (∀ i, 0 < a i) ∧ A = .diag a := by
  by_cases hp : PktMode.axial.PD A
  · obtain ⟨hd,hp⟩ := PktMode.pd_axial.mp hp
    exact .inr ⟨_, Herm.pd_diag_iff.mp (hd.diag.symm ▸ hp), hd.diag.symm⟩
  · left
    rw [h.rho, PktMode.delta_non_pd hp, Rat.cast_zero, mul_zero]

omit h [RFClosed] in
private lemma extend_dep {I J : Type*} {f : I → J} {M : J → Type*}
    (hf : Function.Injective f) (hm : ∀ j, Nonempty (M j))
    (g : ∀ i, M (f i)) :
    ∃ t : ∀ j, M j, ∀ i, t (f i) = g i := by
  have aux (j : J) : ∃ m : M j, ∀ i (e : f i = j), e ▸ g i = m := by
    by_cases h : j ∈ Set.range f
    · obtain ⟨i, rfl⟩ := h
      refine ⟨g i, fun i' e => ?_⟩
      cases hf e
      rfl
    · exact ⟨(hm j).some, fun i e => (h ⟨i,e⟩).elim⟩
  choose t ht using aux
  exact ⟨t, fun i => (ht _ i rfl).symm⟩

private theorem extend [Probability] (s : (a : ι → ℚ) → Samples (X.R (.diag a)))
    (hok : ∀ a, (∀ i, 0 < a i) → (s a).OK (S.goodEnv E)) :
    ∃ M : (A : Herm ι ℚ) → Stain → Masks (X.R A) ⊤,
      ∀ a, (∀ i, 0 < a i) → Nonempty ((s a).Exhibit (S.goodEnv E) (M (.diag a))) := by
  let I := {a : ι → ℚ // ∀ i, 0 < a i}
  let f : I → Herm ι ℚ := fun a => .diag a.1
  have hf : Function.Injective f := Herm.diag_injective.comp Subtype.val_injective
  choose g hg using fun a : I =>
    (hok a.1 a.2).exists_exhibit (X.pre _) (by rw [rho_diag h a.2]; exact widthProd_pos a.2)
  obtain ⟨M,hM⟩ := extend_dep (M := fun A => Stain → Masks (X.R A) ⊤) hf
    (fun _ => ⟨fun _ => ⟨default, fun _ _ => .const (Z.mk 0 1)⟩⟩) g
  refine ⟨M, fun a ha => ?_⟩
  change Nonempty ((s a).Exhibit _ (M (f ⟨a,ha⟩)))
  rw [hM]
  exact hg ⟨a,ha⟩

private theorem respects_diag (M : (A : Herm ι ℚ) → Masks (X.R A) ⊤)
    (f : (A C : Herm ι ℚ) → (X.R A ⟶ᴰ X.R C))
    (hf : ∀ a c, (∀ i, 0 < a i) → (∀ i, 0 < c i) →
      (M (.diag a)).Respects (M (.diag c)) (f (.diag a) (.diag c)))
    (A C : Herm ι ℚ) :
    (M A).Respects (M C) (f A C) := by
  rcases cases_width h A with hd | ⟨a,ha,rfl⟩
  · exact (M A).respects_of_zero (X.pre _) hd _ _
  rcases cases_width h C with hd | ⟨c,hc,rfl⟩
  · exact (M C).respects_of_target_zero (X.pre _) hd _ _
  exact hf a c ha hc

end

variable {U : Thermos S E ι} {K : ℝ} {R : (d : Dial) → Recipe S E d} (g : Gallery U K R)

section
variable [Probability] (p : Stain)

theorem exists_gallery (h : U.Valid .axial 1 K) (i : TrialInput U R) :
    Nonempty (Gallery U K R) := by
  obtain ⟨M, he⟩ := extend h.pkt i.s (fun _ => i.ok)
  exact ⟨⟨h, i, M, fun ha => (he _ ha).some⟩⟩

lemma special (A : Herm ι ℚ) :
    (g.mask A p).Special (S.goodEnv E) := by
  rcases cases_width g.valid.pkt A with hd | ⟨a,ha,rfl⟩
  · exact (g.mask A p).special_of_zero (U.pkt.pre _) hd
  exact (g.exhibit ha).special p

lemma pkt (A : Herm ι ℚ) (B w v s d) :
    ((g.mask A p).label B w).Preserves (ofDual (U.pkt.Y A B w v s d)) := by
  rcases cases_width g.valid.pkt A with hd | ⟨a,ha,rfl⟩
  · rw [(U.pkt.pre _).slot_eq_bot hd B w (ofDual (U.pkt.Y ..))]
    exact Label.preserves_bot _
  exact Label.preserves_of_meas (fun _ hF =>
    g.input.pkt ha B w ((g.exhibit ha).tailCell p B w hF) v s d)

lemma mark (i m) (A C : Herm ι ℚ) :
    (g.mask A p).Respects (g.mask C p) ((U.marks i m).run A C).rf :=
  respects_diag g.valid.pkt (g.mask · p) (fun _ _ => ((U.marks i m).run ..).rf)
    (fun _ _ ha hc =>
      (g.exhibit ha).respects (g.exhibit hc) (g.input.mark ha hc i m) p) A C

lemma wall (q) (A C : Herm ι ℚ) :
    (g.mask A p).Respects (g.mask C p) ((U.pkt.D q).run A C).rf := by
  by_cases h : PktMode.axial.Active q
  · exact respects_diag g.valid.pkt (g.mask · p) (fun _ _ => ((U.pkt.D q).run ..).rf)
      (fun _ _ ha hc =>
        (g.exhibit ha).respects (g.exhibit hc) (g.input.wall ha hc h) p) A C
  · rw [g.valid.pkt.wall.inactive h, Obj.Hom.rf_zero]
    intro B w s _
    simp

end

def law (p : Stain) := (g.mask 1 p).law

def Consistent : Prop :=
  ∀ (p : Stain) {a : ι → ℚ}, (∀ i, 0 < a i) →
    (g.mask (.diag a) p).law = g.law p

variable {g}

lemma Consistent.pool (hc : g.Consistent) {a : ι → ℚ} (ha : ∀ i, 0 < a i)
    (B : Box) (w : ℝ) :
    ((g.exhibit ha).read B w).Pooling (widthProd a) g.law where
  pos := widthProd_pos ha
  eqn p := by
    rw [← rho_diag g.valid.pkt ha, ← hc p ha, (g.exhibit ha).pool, LayerLaw.slice_box]

lemma Consistent.feeds [Probability] (hc : g.Consistent)
    (hs : ∀ B, Sealed g.law B) {a : ι → ℚ} (ha : ∀ i, 0 < a i) :
    (g.mask (.diag a) .finish).Feeds :=
  (g.exhibit ha).feeds (fun B => hs B (hc.pool ha B _))

open Obj

omit [RFClosed] in
private lemma scales {X Y : S.A.Bundle} :
    Scales (fun x : X.DCut => x ⊗ᵈ (⊤ : Y.DCut)) Y.rank where
  mono := fun x y h => inf_eq_left.mp (by dsimp only; rw [← DCut.inf_tens, inf_eq_left.mpr h])
  len_eq x := by rw [DCut.len_tens, DCut.len_top, mul_comm]; rfl
  bot := DCut.bot_tens _
  top := DCut.top_tens_top

/-- Criterion for calibrating a portrait via temporary trial. -/
lemma Consistent.cert [Probability] (hc : g.Consistent)
    {T : Portrait ι} (hT : T.Valid)
    {d : Dial} (he : d.ell = T.l) (hd : d.Good T.B T.e)
    {H : Stain → Set (Z ⊤) → QPair}
    (hf : (R d).fuel.rank = 64 * d.c)
    (psd : ∀ p {F}, MeasurableSet F → ∀ q : ℍ,
      0 ≤ (H p F).diag ((vAxis .E).qrow - q • (hAxis .E).qrow))
    (yy : ∀ p {F}, MeasurableSet F → (H p F).diag (vAxis .E).qrow =
      T.factor * ∫ z in F, z.freq ∂(g.law p).coneMoment T.B T.l T.e)
    (zz : ∀ p {F}, MeasurableSet F → (H p F).diag (hAxis .E).qrow =
      T.factor * ((g.law p).coneMoment T.B T.l T.e).real F)
    (mix : ∀ p {F}, MeasurableSet F → ∀ q,
      let a := T.fill d.aq
      let W := toDual ((g.mask (.diag a) p).mask T.B T.w F)
      ∑ σ, sign σ * len
          (W ⊗ᵈ ⊤ ⊓ (R d).hit U T.i T.τ a T.B T.w (some T.e) (q,σ)) =
        4 * (δ : ℝ)^2 * d.r * d.s * ⟪qb q, (H p F).entry (vAxis .E) (hAxis .E)⟫) :
    Cert g.law T H := by
  have ha := hT.fill_pos d.aq_pos
  have hr : 0 < (R d).fuel.rank := hf.symm ▸ mul_pos (by norm_num) d.c_pos
  obtain ⟨O⟩ := Probability.exists_reading (g.input.temp T.i T.τ ha d (T.fill_i _) T.B T.w)
  refine Cert.of_stamp (O := O) (i := none) he ⟨?_, rfl, hd, psd, ?_, ?_, ?_⟩
  · have e : (R d).fuel.rank * widthProd (T.fill d.aq) = 64 * d.a * d.c * T.factor := by
      rw [hf, T.widthProd_fill, Dial.a]
      ring
    rw [← e]
    exact (hc.pool ha T.B T.w).augment O hr scales (fun _ _ => DCut.inf_tens ..)
  · intro p F hF; rw [he]; exact yy p hF
  · intro p F hF; rw [he]; exact zz p hF
  · intro p F hF q
    have e := ((g.exhibit ha).read T.B T.w).pick_augment p O hr.le scales
      (fun _ _ => DCut.inf_tens ..) hF
    change O.pick p F = _ at e
    rw [e, (g.exhibit ha).shows p T.B T.w hF]
    exact mix p hF q

end Gallery
end OAI.NumberTheory.BSD.C07.Trial
