module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.AtlasAPI
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Subdivision
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Basic

/-!
# Observations at evaluations

Shared by atlas construction, discrepancy audit and cylinder passage.
-/

@[expose] public section
set_option maxHeartbeats 60000
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rotor
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {W : Coh} {G : QGroup} (R : Rotor W G)
variable {A : W.C.Ob} {X Y : W.G.Cut} {x y : ℝ → W.G.Cut}

/-- Scaled specialization gap. -/
def dropObs (s : R.base.Site) (b : ℝ) (A : W.C.Ob) (X Y : W.G.Cut) : ℝ :=
  (R.eval s.1 s.2).gap (R.spec s.1 b A X) (R.spec s.1 b A Y) / pWeight s.1

/-- Scaled discrepancy. -/
def discObs (s : R.base.Site) (b : ℝ) (A : W.C.Ob) (X Y : W.G.Cut) : ℝ :=
  b * gap X Y - R.dropObs s b A X Y

/-- Scaled gap for `Relay`. -/
def relayObs (s : R.base.Site) (L b : ℝ) (A : W.C.Ob) (X Y X' Y' : W.G.Cut) : ℝ :=
  (R.eval s.1 s.2).gap
    ((R.down s.1 L b A).map (R.spec s.1 L A X ⊓ R.spec s.1 L A Y))
    (R.spec s.1 b A X' ⊓ R.spec s.1 b A Y')
    / pWeight s.1

lemma relay_iff_obs (g : R.rotation.Germ) (L b : ℝ) (A : W.C.Ob) (x y x' y') :
    R.Relay g L b A x y x' y' ↔
    Tendsto (fun i => R.relayObs i.2 L b A (x i.1) (y i.1) (x' i.1) (y' i.1))
      g.u.toFilter (𝓝 0) := .rfl

abbrev strip (p : R.base.good) (b : ℝ) :=
  (R.v p).red (R.duration p b)

variable (p : R.base.good) {b : ℝ} (hb : 0 < b)

lemma duration_nonneg (hb : 0 < b) : 0 ≤ R.duration p b :=
  mul_nonneg hb.le (pWeight_pos _).le

lemma duration_mono : Monotone (R.duration p) :=
  fun _ _ h => mul_le_mul_of_nonneg_right h (pWeight_pos _).le

lemma down_on [W.Strict] (hb : 0 < b) {L : ℝ} (h : b ≤ L) (A : W.C.Ob) :
    R.down p L b A :ₒ R.strip p L A ⟶ R.strip p b A :=
  (R.v p).down_on (R.duration_nonneg p hb) (R.duration_mono p h) A

lemma spec_full [W.Strict] (hb : 0 < b) (a : W.Bundle A) :
    R.spec p b A (W.η.ob A).full = (R.strip p b A).full :=
  (R.v p).spec_full (R.duration_nonneg p hb) a

variable [R.Law]

lemma spec_dom (hx : W.Visible A X) : (R.v p).Dom A X :=
  (Law.extended p).dom hx.toHost

include hb

lemma scaled_spec (ω : R.base.Ω p) (hx : W.Visible A X) :
    R.eval p ω (R.spec p b A X) / pWeight p = b * len X := by
  rw [spec, Law.eval_spec p ω hx (R.duration_nonneg p hb), duration,
    div_eq_iff (pWeight_pos _).ne']
  ring

variable [W.Strict]

lemma strip_local (ω : R.base.Ω p) (A : W.C.Ob) :
    (R.eval p ω).Local (R.strip p b A).full :=
  Law.local_eval p ω ((R.v p).local_red (R.duration_nonneg p hb) A)

lemma scaled_strip (ω : R.base.Ω p) (a : W.Bundle A) :
    R.eval p ω (R.strip p b A).full / pWeight p = b * W.r A := by
  rw [← R.spec_full p hb a]
  exact R.scaled_spec p hb ω a.visible_full

lemma spec_le (hx : W.Visible A X) :
    R.spec p b A X ≤ (R.strip p b A).full :=
  (R.spec_dom p hx).spec_le (R.duration_nonneg p hb)

lemma spec_local (ω : R.base.Ω p) (hx : W.Visible A X) :
    (R.eval p ω).Local (R.spec p b A X) :=
  (R.strip_local p hb ω A).of_le (R.spec_le p hb hx)

lemma spec_mono (hx : W.Visible A X) (hy : W.Visible A Y) (h : X ≤ Y) :
    R.spec p b A X ≤ R.spec p b A Y :=
  (R.spec_dom p hx).mono (R.duration_nonneg p hb) (R.spec_dom p hy) h

lemma down_spec {L : ℝ} (h : b ≤ L) (hx : W.Visible A X) :
    (R.down p L b A).map (R.spec p L A X) = R.spec p b A X :=
  (R.spec_dom p hx).down_spec (R.duration_nonneg p hb) (R.duration_mono p h)

lemma dropObs_nonneg (s : R.base.Site) (hx : W.Visible A X) (Y : W.G.Cut) :
    0 ≤ R.dropObs s b A X Y :=
  div_nonneg ((R.eval s.1 s.2).gap_nonneg (R.spec_local s.1 hb s.2 hx) _) (pWeight_pos _).le

omit [W.Strict] in
lemma discObs_eq (s : R.base.Site) (hx : W.Visible A X) (hy : W.Visible A Y) :
    R.discObs s b A X Y = (R.eval s.1 s.2 (R.spec s.1 b A X ⊓ R.spec s.1 b A Y) -
      R.eval s.1 s.2 (R.spec s.1 b A (X ⊓ Y))) / pWeight s.1 := by
  rw [discObs, gap_eq, mul_sub, ← R.scaled_spec s.1 hb s.2 hx,
      ← R.scaled_spec s.1 hb s.2 (hx.inf hy), dropObs, LocLen.gap]
  ring

lemma discObs_nonneg (s : R.base.Site) (hx : W.Visible A X) (hy : W.Visible A Y) :
    0 ≤ R.discObs s b A X Y := by
  rw [R.discObs_eq hb s hx hy]
  refine div_nonneg (sub_nonneg.mpr ((R.eval s.1 s.2).mono
    (R.spec_local s.1 hb s.2 hx).inf_left ?_)) (pWeight_pos _).le
  exact le_inf (R.spec_mono s.1 hb (hx.inf hy) hx inf_le_left)
    (R.spec_mono s.1 hb (hx.inf hy) hy inf_le_right)

omit [W.Strict] in
private lemma scaled_gap_le (hx : W.Visible A X) (Y : W.G.Cut) :
    b * gap X Y ≤ b * W.r A :=
  mul_le_mul_of_nonneg_left (le_trans (sub_le_self _ (Cut.len_nonneg _)) (len_mono hx.le)) hb.le

lemma discObs_le (s : R.base.Site) (hx : W.Visible A X) (Y : W.G.Cut) :
    R.discObs s b A X Y ≤ b * W.r A :=
  (sub_le_self _ (R.dropObs_nonneg hb s hx Y)).trans (scaled_gap_le hb hx Y)

lemma dropObs_le (s : R.base.Site) (hx : W.Visible A X) (hy : W.Visible A Y) :
    R.dropObs s b A X Y ≤ b * W.r A :=
  (sub_nonneg.mp (R.discObs_nonneg hb s hx hy)).trans (scaled_gap_le hb hx Y)

lemma tendsto_dropObs (g : R.rotation.Germ) (hx : W.VisibleSeq A x) (hy : W.VisibleSeq A y) :
    Tendsto (fun i => R.dropObs i.2 b A (x i.1) (y i.1))
      g.u.toFilter (𝓝 (R.leak g b A x y)) := by
  have h : ∀ᶠ i in g.u.toFilter, R.dropObs i.2 b A (x i.1) (y i.1) ∈ Set.Icc 0 (b * W.r A) :=
    .of_forall fun _ => ⟨R.dropObs_nonneg hb _ (hx _) _, R.dropObs_le hb _ (hx _) (hy _)⟩
  obtain ⟨_, -, h'⟩ := isCompact_Icc.ultrafilter_le_nhds'
    (s := Set.Icc 0 (b * W.r A))
    (g.u.map fun i : ℝ × R.base.Site => R.dropObs i.2 b A (x i.1) (y i.1)) h
  have ht : Tendsto (fun i => R.dropObs i.2 b A (x i.1) (y i.1)) g.u.toFilter _ := h'
  rwa [(R.leak_def ..).trans ht.limUnder_eq]

lemma tendsto_discObs (g : R.rotation.Germ) (hx : W.VisibleSeq A x) (hy : W.VisibleSeq A y) :
    Tendsto (fun i => R.discObs i.2 b A (x i.1) (y i.1))
      g.u.toFilter (𝓝 (R.disc g b A x y)) :=
  (((hx.tendsto_ugap hy g.U).comp g.tendsto_U).const_mul b).sub (R.tendsto_dropObs hb g hx hy)

end OAI.NumberTheory.BSD.RADCOM.Rotor
