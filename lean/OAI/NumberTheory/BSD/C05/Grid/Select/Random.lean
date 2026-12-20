module

public import OAI.NumberTheory.BSD.C05.Grid.Select.Diagrams
public import OAI.NumberTheory.BSD.C05.Grid.Select.Shift.Limit
public import OAI.NumberTheory.BSD.C05.Grid.Select.Compare
public import OAI.NumberTheory.BSD.C05.Grid.Select.Capacity
public import OAI.NumberTheory.BSD.C05.Grid.Select.Loeb.Universal
public import OAI.NumberTheory.BSD.C05.Grid.Sect.DTest
public import OAI.NumberTheory.BSD.C05.Grid.Ultra.Const
import OAI.NumberTheory.BSD.C05.Grid.Sect.TestTransfer
import OAI.NumberTheory.BSD.C05.Grid.Raise.Ultra
import OAI.NumberTheory.BSD.C05.Grid.Raise.Transport
import OAI.NumberTheory.BSD.C05.Grid.Pad.Scale

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Topology
open scoped Matrix
namespace OAI.NumberTheory.BSD.C05.Select
open ShaFiniteness Stage

variable {M : MarkAlg}

section
variable {C : Stage} {ι : Bool → Type} [∀ c, Finite (ι c)]

/-- Calibration conditions on a pair of random grids and shifts. -/
structure Calibrated (k : C.Scalars Kalg) (m : ℝ)
    (P : Bool → OpenProb) (g : ∀ b, (P b).Ω → DWidth ι)
    (d : ∀ b, (P b).Ω → GDiag M ι C) : Prop where
  grid b x : (d b x).Grid k m
  lane x : ∃ a : FDiag M ι C, a.Grid k m ∧ a.tiny = d false x
  compare (t : DTest ι) W : Compare P (fun b x => t.vol (d b x) (W + g b x))
  continuous (t : DTest ι) W b : Continuous (fun x => t.vol (d b x) (W + g b x))

end

section
variable {a : Type}

/-- Interpret shifts as widths on level zero. -/
def toWidth : Sh a →ₗ[ℝ] DWidth (DPair a a) where
  toFun g := .pair (g false) (g true)
  map_add' _ _ := by funext c; cases c <;> rfl
  map_smul' _ _ := by funext c; cases c <;> rfl

variable [Finite a]

def embedLin (t : Tier) (b : Type) [Finite b] :
    Sh a →L[ℝ] DWidth (t.axes b a a) :=
  ((DWidth.padLin (t.left b a a)).comp toWidth).toContinuousLinearMap

variable (b : Type) [Finite b]

lemma embedLin_apply (t : Tier) (g : Sh a) :
    embedLin t b g = t.embed b g := rfl

lemma continuous_embed (t : Tier) : Continuous (t.embed b : Sh a → _) :=
  (embedLin t b).continuous

omit [Finite a] [Finite b] in
lemma embed_lo (g : Sh a) : Tier.lo.embed b g = toWidth g := by
  rw [Tier.embed, Tier.lo_left]; exact DWidth.pad_refl (toWidth g)

private lemma split_neg (g : Sh a) :
    WidthFam.Split (fun t => -t.embed b g) := by
  have he (t : Tier) : t.embed b g = (toWidth g).lift (t.left b a a).toEmb :=
    (DWidth.lift_pad ..).symm
  simp only [he, ← DWidth.lift_neg]
  exact WidthFam.split_lift _
end

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

private lemma affineBound (a : E →L[ℝ] F) (y : F) (k : ℕ) :
    ∃ C : ℝ, ∀ x, |(1 + ‖y + a x‖) ^ k| ≤ C * (1 + ‖x‖) ^ k := by
  refine ⟨(1 + ‖y‖ + ‖a‖) ^ k, fun x => ?_⟩
  rw [abs_of_nonneg (by positivity), ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith only [norm_add_le y (a x), a.le_opNorm x, norm_nonneg x,
    norm_nonneg y, norm_nonneg a]

lemma affinePow {P : OpenProb} {g : P.Ω → E} (hc : Continuous g) (h : P.AllPow g)
    (y : F) (a : E →L[ℝ] F) : P.AllPow (fun x => y + a (g x)) := by
  intro k
  obtain ⟨C,hC⟩ := affineBound a y k
  exact h.integrable (Continuous.aestronglyMeasurable (by fun_prop)) (fun x => hC (g x))

lemma linearPow {P : OpenProb} {g : P.Ω → E} (hc : Continuous g) (h : P.AllPow g)
    (a : E →L[ℝ] F) : P.AllPow (fun x => a (g x)) := by
  simpa using affinePow hc h 0 a

private lemma affineUIPow {S : Samples} {g : S.Space → E} (h : S.AllPow g)
    (y : F) (a : E →L[ℝ] F) : S.AllPow (fun w => y + a (g w)) := by
  intro k
  obtain ⟨C,hC⟩ := affineBound a y k
  exact h.ui (fun x => hC (g x))
end

variable {a : Type} [Finite a] {b : Type} [Finite b] {A B : Env} {Y : Pad b A.C}

private structure Observable (P : OpenProb) (F : P.Ω → ℝ) (s : ℕ → ℝ) : Prop where
  continuous : Continuous F
  integrable : Integrable F P.μ
  tendsto : Tendsto s sampleFilter (𝓝 (∫ x, F x ∂P.μ))

private lemma Observable.compare {P : Bool → OpenProb} {F : ∀ c, (P c).Ω → ℝ} {s t}
    (hl : Observable (P false) (F false) s) (hr : Observable (P true) (F true) t)
    (h : ∀ n, s n ≤ t n) :
    Compare P F where
  integrable
    | false => hl.integrable
    | true => hr.integrable
  le := le_of_tendsto_of_tendsto' hl.tendsto hr.tendsto h

section
variable (e : A.Ext B Loeb.ultra)
variable (rich : ∀ m : ℝ, 0 < m → ∃ X : A.C.Obj, X.vol = m)
variable {ok : TierPred b a a} (hk : ∀ t f, f.Tiny → ok t f)
variable {S : Samples} {P : OpenProb} {L : Loeb S P}

/-- One ultrafilter, one limiting family, all test volumes realized. -/
private lemma atPoint
    (D : Loeb.Index → Fam M a a ok Y)
    (reg : ∀ i t, ((D i).tier t).Reg A.scalars) (g : Sh a)
    (lim : ∀ t f W, Tendsto (fun i => (((D i).tier t).cell f W).vol)
      Loeb.ultra (𝓝 (f.val.cap (W + t.embed b g)))) :
    ∃ d : Fam M a a ok (Y.post e.F),
      (∀ t, (d.tier t).Grid B.scalars 1) ∧
      ∀ t (q : DTest (t.axes b a a)) W,
        Tendsto (fun i => q.vol (((D i).tier t).restrictFaces (hk t)) W) Loeb.ultra
          (𝓝 (q.vol ((d.tier t).restrictFaces (hk t)) (W + t.embed b g))) := by
  obtain ⟨d,⟨l⟩⟩ := Family.exists_link (Y.constLink e) (X := D) (fun t ⟨f, W⟩ =>
    e.ultra.adm ⟨_ + 1, by
      simp only [Pi.one_apply, one_mul]
      exact (lim t f W).eventually (ge_mem_nhds (lt_add_one _))⟩)
  refine ⟨d.shift _ (split_neg b g), fun t => ⟨?_, zero_le_one, ?_⟩, ?_⟩
  · exact ((l.tier t).reg e.rel_scalar (fun i => reg i t)).shift _
  · intro f W
    change ((d.tier t).cell f (W + -t.embed b g)).vol = _
    rw [tendsto_nhds_unique (e.tendsto_vol ((l.tier t).cell _ _)) (lim t f _),
      neg_add_cancel_right, one_mul]
  · intro t q W
    change Tendsto _ _ (𝓝 (q.vol ((d.tier t).restrictFaces (hk t))
      (W + t.embed b g + -t.embed b g)))
    rw [add_neg_cancel_right]
    exact e.tendsto_vol (q.link ((l.tier t).pre (FShape.incl M (hk t))) W)

variable {g : S.Space → Sh a} {G : P.Ω → Sh a}
variable (hg : L.Realizes g G) (hp : S.AllPow g)
include hg hp

private lemma realizesCell
    (t : Tier) (f : DFace (t.axes b a a)) (W : DWidth (t.axes b a a))
    (v : S.Space → ℝ)
    (err : Tendsto (S.expect (fun w => |v w - f.cap (W + t.embed b (g w))|))
      sampleFilter (𝓝 0)) :
    L.Realizes v (fun x => f.cap (W + t.embed b (G x))) ∧ S.UI v := by
  have hc := hg.comp (fun x => f.cap (W + t.embed b x))
    (f.continuous_capacity.comp (continuous_const.add (continuous_embed b t)))
  constructor
  · intro x
    simpa using (L.realizes_zero err x).add (hc x)
  · obtain ⟨C,hC⟩ := f.capacity_bound
    have hu : S.UI (fun w => f.cap (W + t.embed b (g w))) :=
      (affineUIPow hp W (embedLin t b)).ui fun _ => hC _
    simpa using (Samples.UI.of_tendsto err).add hu

private lemma normalized
    (D : S.Space → Fam M a a ok Y)
    (reg : ∀ w t, ((D w).tier t).Reg A.scalars)
    (err : ∀ t f W, Tendsto (S.expect (fun w =>
      |(((D w).tier t).cell f W).vol - f.val.cap (W + t.embed b (g w))|))
      sampleFilter (𝓝 0)) :
    ∃ d : P.Ω → Fam M a a ok (Y.post e.F),
      (∀ x t, ((d x).tier t).Grid B.scalars 1) ∧
      ∀ t (q : DTest (t.axes b a a)) W,
        Observable P
          (fun x => q.vol (((d x).tier t).restrictFaces (hk t)) (W + t.embed b (G x)))
          (S.expect (fun w => q.vol (((D w).tier t).restrictFaces (hk t)) W)) := by
  have hc t f W := realizesCell hg hp t _ W _ (err t f W)
  choose d grid ht using fun x => atPoint e hk (fun i => D (L.seq x i)) (fun i => reg _) (G x)
    (fun t f W => L.realizes_iff.mp (hc t f W).1 x)
  refine ⟨d, grid, fun t q W => ?_⟩
  have hr : L.Realizes (fun w => q.vol (((D w).tier t).restrictFaces (hk t)) W)
      (fun x => q.vol (((d x).tier t).restrictFaces (hk t)) (W + t.embed b (G x))) :=
    L.realizes_iff.mpr fun x => ht x t q W
  have hu : S.UI (fun w => q.vol (((D w).tier t).restrictFaces (hk t)) W) := by
    let := Fintype.ofFinite q.Col
    refine Samples.UI.mono' (g := fun w => ∑ c,
      ((((D w).tier t).restrictFaces (hk t)).cell (q.src c) W).vol)
      (.sum (fun c _ => (hc t ⟨_, hk t _ (q.src c).2⟩ W).2)) ?_
    intro w
    rw [abs_of_nonneg (q.vol_nonneg ..)]
    exact q.vol_le_sum ..
  exact ⟨hr.continuous, hr.integrable hu, hr.transfer hu⟩

include rich

/-- One side: normalize by inverse mass via tensor, then take ultraproducts. -/
private lemma oneSide
    (D : S.Space → Fam M a a ok Y)
    (reg : ∀ w t, ((D w).tier t).Reg A.scalars)
    (err : ∀ t f W, Tendsto (fun n => ∑ i,
      |(((D ⟨n,i⟩).tier t).cell f W).vol -
        (S.stage n).mass i * f.val.cap (W + t.embed b (g ⟨n,i⟩))|)
      atTop (𝓝 0)) :
    ∃ d : P.Ω → Fam M a a ok (Y.post e.F),
      (∀ x t, ((d x).tier t).Grid B.scalars 1) ∧
      ∀ t (q : DTest (t.axes b a a)) W,
        Observable P
          (fun x => q.vol (((d x).tier t).restrictFaces (hk t)) (W + t.embed b (G x)))
          (fun n => ∑ i, q.vol (((D ⟨n,i⟩).tier t).restrictFaces (hk t)) W) := by
  choose X hX using fun w : S.Space =>
    rich _ (inv_pos.mpr ((S.stage w.1).pos w.2))
  have undo (n) (i : (S.stage n).Ω) (x : ℝ) :
      (S.stage n).mass i * ((X ⟨n,i⟩).vol * x) = x := by
    rw [hX, mul_inv_cancel_left₀ ((S.stage n).pos i).ne']
  obtain ⟨d,grid,obs⟩ := normalized e hk hg hp (fun w => (D w).scale (X w))
    (fun w t => (reg w t).post _ (A.k.tensLeft_linear _)) (fun t f W => by
      refine ((err t f W).mono_left Nat.hyperfilter_le_atTop).congr (fun n =>
        Finset.sum_congr rfl fun i _ => ?_)
      beta_reduce
      have ha (x : ℝ) : (S.stage n).mass i * |x| = |(S.stage n).mass i * x| := by
        rw [abs_mul, abs_of_pos ((S.stage n).pos i)]
      rw [ha, mul_sub]
      congr 2
      change _ = _ * (X _ ⊗ₒ (((D ⟨n,i⟩).tier t).cell f W)).vol
      rw [TensorVol.vol_tens, undo])
  refine ⟨d,grid,fun t q W => ?_⟩
  refine ⟨(obs t q W).continuous, (obs t q W).integrable,
    (obs t q W).tendsto.congr (fun n => Finset.sum_congr rfl fun i _ => ?_)⟩
  change (S.stage n).mass i *
    q.vol ((((D ⟨n,i⟩).tier t).restrictFaces (hk t)).post (X ⟨n,i⟩).tensLeft) W = _
  rw [q.vol_post_of_scales _ _ _ (X _).scales_tensLeft, undo]

end

variable {i : Type} [Fintype i] [Nonempty i] {β C : ℝ}

/-- Coupled diagram limits for all tiers at once. -/
theorem random
    (e : A.Ext B Loeb.ultra)
    (rich : ∀ m : ℝ, 0 < m → ∃ X : A.C.Obj, X.vol = m)
    (hc : 0 < C) (hd : HasDiagrams M A Y β C i) :
    ∃ (P : Bool → OpenProb.{0}) (g : ∀ c, (P c).Ω → Sh i)
      (D : ∀ c, (P c).Ω → GFam M i i (Y.post e.F)),
      ExactLaw P g β C ∧
      (∀ (j : Type) [Fintype j] [Nonempty j] (σ : j ↪ i),
        ExactLaw P (fun c x => proj σ (g c x)) β C) ∧
      ∀ t, Calibrated B.scalars 1 P (fun c x => t.embed b (g c x))
        (fun c x => (D c x).tier t) := by
  obtain ⟨s,h,d,err⟩ := hd
  have hp := shifts_allPow h
  choose P L g hg using fun c => (hp c).exists_realizes
  obtain ⟨lane,lg,lo⟩ := oneSide e rich (ok := fun _ _ => True)
    (fun _ _ _ => trivial) (hg false) (hp false)
    (fun w => (d w.1).lane w.2) (fun w => (d w.1).lane_reg w.2) (fun t f W => by
      refine tendsto_const_nhds.congr fun n => Eq.symm (Finset.sum_eq_zero fun x _ => ?_)
      rw [(d n).lane_vol]
      exact abs_eq_zero.mpr (sub_self _))
  obtain ⟨step,sg,so⟩ := oneSide e rich (ok := fun _ => DFace.Tiny)
    (fun _ _ h => h) (hg true) (hp true)
    (fun w => (d w.1).step w.2) (fun w => (d w.1).step_reg w.2) err
  let D : ∀ c, (P c).Ω → GFam M i i (Y.post e.F)
    | false, x => (lane x).tiny
    | true, x => step x
  refine ⟨P, g, D, exactLaw hg hc h, fun _ _ _ σ => exactLaw_proj σ hg hc h, fun t => ?_⟩
  constructor
  · rintro (_|_) x
    · exact (lg x t).restrictFaces (fun _ _ => trivial)
    · exact sg x t
  · exact fun x => ⟨_,lg x t,rfl⟩
  · intro q W
    exact Observable.compare (lo t q W) (so t q W)
      (fun n => (d n).compare t (q.lexVal W))
  · rintro q W (_|_)
    · exact (lo t q W).continuous
    · exact (so t q W).continuous

end OAI.NumberTheory.BSD.C05.Select
