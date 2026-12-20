module

public import OAI.NumberTheory.BSD.RADCOM.C09.Base.Deletion
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Statement
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.PriceBridge
import OAI.NumberTheory.BSD.RADCOM.C09.Cloth.Recolor
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Price
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Cell
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Functorial

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Weaver.Formula
open Sheet OAI.NumberTheory.HeckeWeil.AR MeasureTheory

variable {G : QGroup} {W : Coh} [W.Core]

/-- Deletion with simultaneous shade and ordinary kernels. -/
@[expose] public def Mixed (L : Weaver W G) : Prop :=
  ∀ {ι : Type} [Finite ι] (c : L.Cloth ι)
      {E : Edges ι (Profile G)}, E.Lsc → ∀ (F H : ι → Profile G),
    len (c.sec E ⊓ c.kernels F ⊓ c.shades H) =
      raw L E (fun i => c.width i - (F i).mass - (H i).mass)

private def sky (L : Weaver W G) (R : Rotor W G) (a : ℕ) (C : ℝ) : Sky G a where
  vol := vol L
  regular := R.price.Regular
  price w P := (R.price.cost w P).toReal
  layer w P Q :=
    (W.slope (W.cell (L.tape 0 w).obj ((L.tape 0 w).ker Q) ((L.tape 0 w).ker P))).μ
  C := C

variable {L : Weaver W G} {R : Rotor W G} {a : ℕ} {C : ℝ}

private lemma sky_raw {ι : Type} [Finite ι] (E : Edges ι (Profile G)) (w) :
    (sky L R a C).raw E w = raw L E w := by
  change vol L _ _ = _
  rw [vol, sub_add_cancel]

variable [W.Scaled] [C08.PriceTheory] [R.Law] [R.HasTapes]

private lemma price (h : L.Normal R) (c w : ℝ) {P} (hP : R.price.Regular P) :
    (sky L R a C).price w P = -W.deg (L.tape c w).obj ((L.tape c w).ker P) := by
  have hi := (h.normal c w).toInput
  have hw : (L.tape c w).width = max w 0 := rfl
  change (R.price.cost w P).toReal = _
  rw [← hi.cost_eq_of_width hP.lsc hw, Kernel.cost_of_reg _ (hi.reg hP),
    show (L.tape c w).ρ = 1 from rfl, div_one, EReal.toReal_coe]

private lemma layer (h : L.Normal R) (c w : ℝ) {P Q}
    (hP : R.price.Regular P) (hQ : R.price.Regular Q) (hle : P ≤ Q) :
    (sky L R a C).layer w P Q =
      (W.slope (W.cell (L.tape c w).obj ((L.tape c w).ker Q) ((L.tape c w).ker P))).μ := by
  have hi := (h.normal 0 w).toInput
  have hl := hi.toBasic.ker_anti hle
  have hb := (h.normal c w).neutral.bundle
  have ret := L.retag_on 0 c w
  have iso := L.iso_retag 0 c w
  have hs : W.Saturated (L.tape c w).obj (L.retag 0 c w).im := by
    rw [iso.epi.im, ret.tgt]; exact W.saturated_full _
  obtain ⟨g, hg, hgi⟩ := (hi.reg hQ).cell_iso_mono (hi.reg hP) hl ret iso.mono hs hb
  rw [← retagG, retagG_ker, retagG_ker] at hg
  exact congrArg SLaw.μ (W.slope_iso ((hi.reg hQ).cell (hi.reg hP) hl) hg hgi)

private lemma layer_law (h : L.Normal R) {P Q}
    (hP : R.price.Regular P) (hQ : R.price.Regular Q) (hle : P ≤ Q)
    {w : ℝ} (hw : Q.mass < w) :
    let S := sky L R a C
    IsFiniteMeasure (S.layer w P Q) ∧
    (S.layer w P Q).real Set.univ = Q.mass - P.mass ∧
    Integrable id (S.layer w P Q) ∧
    (∫ x, x ∂S.layer w P Q) = S.price w Q - S.price w P := by
  have hi := (h.normal 0 w).toInput
  have hl := hi.toBasic.ker_anti hle
  have hb := (hi.reg hQ).cell (hi.reg hP) hl
  let T := L.tape 0 w
  have rk (X : Profile G) (hX : X ≤ Q) : len (T.ker X) = w - X.mass := by
    have hm := (Profile.mass_mono hX).trans hw.le
    have hw' := X.mass_nonneg.trans hm
    rw [hi.len_ker, show T.width = w from max_eq_left hw', show T.ρ = 1 from rfl,
      max_eq_left (sub_nonneg.mpr hm), one_mul]
  let ν := W.slope (W.cell T.obj (T.ker Q) (T.ker P))
  refine ⟨ν.finite, ?_, ν.integrable, ?_⟩
  · change ν.mass = _
    rw [hb.slope_mass, (hi.reg hQ).r_cell (hi.reg hP) hl, rk P hle, rk Q le_rfl]
    ring
  · change ν.moment = _
    rw [hb.slope_moment, (hi.reg hQ).d_cell (hi.reg hP) hl, price h 0 w hQ, price h 0 w hP]
    ring

variable [C08.StarTheory.{0}] [L.Ready]

private lemma link (h : L.Normal R) (hs : L.Shaded) (hm : Mixed L) :
    L.Link R (sky L R a C) where
  toNormal := h
  ready := ‹_›
  shaded := hs
  regular := rfl
  reg c w _ hP := (h.normal c w).toInput.reg hP
  price := price h
  layer := layer h
  len_sec c _ _ := by rw [len_sec, sky_raw]
  deletion c _ hE F H := by rw [hm c hE F H, sky_raw]
  tendsto_raw he hm hl _ _ hw := by simpa only [sky_raw] using tendsto_raw h he hm hl hw

/-- Given mixed deletion on a normalized family, there is a Sky
with the basic volume laws, linked to that family. -/
public theorem exists_sky (hG : G.Full) (ha : 0 < a) (hb : Energy.PacketBound a R.price.cost)
    (h : L.Normal R) (hs : L.Shaded) (hm : Mixed L) :
    ∃ S : Sky G a, L.Link R S ∧ S.Basic := by
  have hpkt := hb.regular_profile R.price hG
  obtain ⟨C, hC, henergy⟩ := hb
  refine ⟨sky L R a C, link h hs hm, {
    full' := hG
    pos' := ha
    C_nonneg' := hC
    nonneg := vol_nonneg L
    bound := vol_bound h
    zero := vol_zero L
    secant := vol_secant h
    convex := vol_convex h
    reindex := fun _ => vol_reindex L _
    block := fun _ _ => vol_block L _ _
    raw_le := fun _ _ hle w => by rw [sky_raw, sky_raw]; exact raw_anti L hle w
    scale := vol_scale hG h
    energy_est := fun p _ ht => (henergy p ht).2.2
    regular_lsc := KernelPrice.Regular.lsc
    regular_profile := hpkt
    chain := ?_
    layer_law := layer_law h
  }⟩
  intro P Q hP hQ hle ε hε
  obtain ⟨n, g, h0, hn, hmono, -, hreg, hthin⟩ := R.price.layerable.chain hP hQ hle hε
  refine ⟨n, g, h0, hn, fun i hi => ⟨hmono (Nat.le_succ i), hreg i, ?_⟩⟩
  obtain ⟨z, -, hz, -⟩ := hthin i hi
  exact ⟨z, hz⟩

end OAI.NumberTheory.BSD.RADCOM.C09.Weaver.Formula
