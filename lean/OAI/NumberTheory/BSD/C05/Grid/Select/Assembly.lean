module

public import OAI.NumberTheory.BSD.C05.Grid.Select.Volume
public import OAI.NumberTheory.BSD.C05.Grid.Select.Jet.Pick
public import OAI.NumberTheory.BSD.C05.Grid.Select.Seeds
public import OAI.NumberTheory.BSD.C05.Grid.Probe.Trial

/-!
# Selection by combined credit

Apply the numerical pick lemma simultaneously to score on two pairs
and high volume on one pair. Use `Calibrated` comparison after freezing
and `Bounds` for normalization estimates.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Topology
open scoped Matrix
namespace OAI.NumberTheory.BSD.C05.Select
open ShaFiniteness Stage

open Probe

variable {C : Stage} {M : MarkAlg} {k : C.Scalars Kalg}

variable (M k) in
/-- Deterministic inputs from grid theory (for this fixed coefficient stage). -/
structure Inputs : Prop where
  bounds (ι : Bool → Type) [∀ b, Finite (ι b)] : Bounds M k ι
  freeze {ι κ σ} [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] [∀ b, Finite (σ b)]
    (e : DEquiv (DSum ι κ) σ) {u : DFace κ} (hu : u.Point)
    {P : Bool → OpenProb.{0}} {m} {g} {d : ∀ b, (P b).Ω → GDiag M σ C}
    (hd : Calibrated k m P g d) :
    Calibrated k (m * e.toIso.factor u) P (fun b x => (g b x).res e.toInc.left)
      (fun b x => (d b x).freeze e.toIso hu 0)
  pos (u : DFace Line) : 0 < split.factor u
  unit (ι : Bool → Type) [∀ b, Finite (ι b)] : ∃ u : DFace ι, u.Point ∧ u.b = 1
  trial (L : ℝ) (h : 0 < L) : ∃ r : Trial, r.Spec L M k

namespace High

/-- High-volume credit on one pair; include the diagonal part of shift. -/
private def credit (p : Tune) (d : GDiag M Line C) (m : ℝ) (g : DWidth Ax) :=
  d.vol ⊥ (p.H • (1 : DWidth Line) + focus g) / m / p.H^2

private def fixed (p : Tune) (d : GDiag M Line C) (m : ℝ) :=
  d.rvol ⊥ (p.H • (1 : DWidth Line)) / m

variable (p : Tune) {m : ℝ} (hm : 0 < m) {d : GDiag M Line C}
include hm

private lemma lane (h : d.FullAt m ⊥) (g) :
    1 - p.drift g ≤ credit p d m g := by
  rw [credit, h, mul_div_cancel_left₀ _ hm.ne', cap_bot, Line.delta]
  simp only [Line.at_add, Line.at_smul, Line.at_one, mul_one, focus_at]
  exact p.lane_drift g

variable (B : Bounds M k Line) (hd : d.Grid k m)
include B hd

private lemma fixed_le : fixed p d m ≤ 1 := by
  rw [fixed, Rep.rvol, div_le_one hm, div_le_iff₀]
  · exact B.le hd _ _
  · rw [cap_bot, Line.delta_smul p.H_pos.le]
    exact pow_pos p.H_pos _

private lemma step (g : DWidth Ax) :
    credit p d m g ≤ fixed p d m + p.drift g := by
  let W := p.H • (1 : DWidth Line)
  let W' := (p.H + ‖g‖) • (1 : DWidth Line)
  have h₁ : W ≤ W' := by
    refine Line.le fun b => ?_
    simp [W, W', Line.at_smul, Line.at_one]
  have h₂ : W + focus g ≤ W' := by
    refine Line.le fun b => ?_
    simp only [W,W',Line.at_add, Line.at_smul, Line.at_one, mul_one,
      add_le_add_iff_left, focus_at]
    exact ((le_abs_self _).trans (Jet.coord_le g _ _ _))
  have hv := B.mono hd h₂
  have hd' := B.deficit hd h₁
  have hp := p.H_pos
  have hW : (⊥ : DFace Line).cap W = p.H^2 :=
    (cap_bot W).trans (Line.delta_smul hp.le)
  have hW' : (⊥ : DFace Line).cap W' = (p.H + ‖g‖)^2 :=
    (cap_bot W').trans (Line.delta_smul (by positivity))
  rw [Rep.deficit, Rep.deficit, hW, hW'] at hd'
  rw [credit, fixed, Rep.rvol, Tune.drift, hW]
  field_simp
  linear_combination hv + hd'

end High

private theorem extract {P : Bool → OpenProb.{0}}
    (I : Inputs M k) (p : Tune) {β K} (enough : p.Enough β K)
    {g : ∀ b, (P b).Ω → DWidth Ax} {d : ∀ b, (P b).Ω → GDiag M Ax C}
    (law : ExactLaw P g β K) (hd : Calibrated k 1 P g d)
    {Q : (P true).Ω → Prop} (hq : ∀ᵐ x ∂(P true).μ, Q x) :
    ∃ x, Q x ∧ ∃ q : Probe, q.OK M k ∧
      1 - q.freq (d true x) 1 (p.H • (1 : DWidth Line)) + p.eps < q.score (d true x) 1 := by
  obtain ⟨r,hr⟩ := I.trial _ p.L_pos
  let s b x := r.test.vol (d b x) (p.L • p.X (g b x)) / p.L^4
  let m := 1 * split.factor r.point
  let line b x := (d b x).freeze split r.isPoint 0
  let v b x := High.credit p (line b x) m (g b x)
  let f x := High.fixed p (line true x) m
  have hl : Calibrated k m P (fun b x => focus (g b x)) line :=
    I.freeze combine r.isPoint hd
  have hm : 0 < m := mul_pos zero_lt_one (I.pos _)
  have hp := pow_pos p.L_pos 4
  have cs : Compare P s := by
    apply Compare.div _ hp.le
    simp_rw [p.eff]
    exact hd.compare ..
  have cv : Compare P v :=
    ((hl.volume (I.bounds _)
      (fun b => focus.continuous_of_finiteDimensional.comp (law.continuous b))
      (fun b => linearPow (law.continuous b) (law.allPow b) focus.toContinuousLinearMap)
      ⊥ _).div hm.le).div (sq_nonneg _)
  have lane x : p.Lane (g false x) (s false x) (v false x) :=
    ⟨div_nonneg (r.test.vol_nonneg ..) hp.le,
      fun h => (le_div_iff₀' hp).mpr (hr.ample _ h.box _ (hd.grid ..)
        (hd.full (I.bounds _) x)),
      High.lane p hm (hl.full (I.bounds _) x ⊥) _⟩
  have step x : p.Step (g true x) (s true x) (v true x) (f x) :=
    ⟨(div_le_iff₀' hp).mpr (hr.bound _ (by simp) (p.X_diag _) _ (hd.grid ..)),
      High.step p hm (I.bounds _) (hl.grid ..) _,
      High.fixed_le p hm (I.bounds _) (hl.grid ..)⟩
  obtain ⟨x,hx,hsmall,hgap⟩ := p.pick law enough cs cv lane f hq (fun x _ => step x)
  let X := p.X (g true x)
  refine ⟨x,hx,r.probe p.L X,hr.ok _ hsmall.box (fun b => hsmall.thick b _), ?_⟩
  refine hgap.trans_eq ?_
  change _ = (r.test.vol _ _ - 1 * (p.L^4 * Jet.charge X)) / 1 * (p.L^4)⁻¹
  rw [div_one, one_mul, ← div_eq_mul_inv, sub_div, mul_div_cancel_left₀ _ hp.ne']
  rfl

private def probeEquiv (n : ℕ) :
    DEquiv (DSum Ax (Vol.Ax (Fin n))) (Vol.Ax (SeedAxes n)) :=
  dpair (.refl _) (.refl _)

private lemma probeIso (n) : (probeEquiv n).toIso = Vol.probe (Fin n) :=
  dpair_ext rfl rfl

private lemma probe_res (n) (b : Type) (g : Sh (SeedAxes n)) :
    (Tier.lo.embed b g).res (probeEquiv n).toInc.left = proj .inl g := by
  rw [embed_lo]
  exact dpair_ext rfl rfl

theorem select {A B : Env} (I : Inputs M B.scalars)
    {b : Type} [Finite b] {Y : Pad b A.C}
    (e : A.Ext B Loeb.ultra)
    (rich : ∀ m : ℝ, 0 < m → ∃ X : A.C.Obj, X.vol = m)
    {β K : ℝ} (hβ : 0 < β) (hK : 0 < K)
    (input : ∀ (a : Type) [Fintype a] [Nonempty a], HasDiagrams M A Y β K a) :
    Seeds M B.scalars (Y.post e.F) := by
  obtain ⟨p,hp⟩ := Tune.exists_enough β K hβ
  refine ⟨p.T,p.high,p.eps,p.eps_pos,fun n => ?_⟩
  obtain ⟨P,g,D,law,projectedLaw,cal⟩ := random e rich hK (input (SeedAxes n))
  obtain ⟨u,hu,hb⟩ := I.unit (Vol.Ax (Fin n))
  have factor : (Vol.probe (Fin n)).factor u = 1 := by
    rw [DIso.factor, hb, mul_one, ← probeIso, DEquiv.toIso_scale]
  have h2 := I.freeze (probeEquiv n) hu (cal .lo)
  simp only [probe_res, probeIso, factor, mul_one] at h2
  have good : ∀ᵐ x ∂(P true).μ, ∀ t, ((D true x).tier t).Good B.scalars 1
      (DPairing.pad (DPairing.std (SeedAxes n)) (t.left b _ _)) := by
    have ht t := (cal t).ae_good (t.left b _ _) law (I.bounds _)
    filter_upwards [ht .lo, ht .mid, ht .hi] with x hx hy hz
    rintro (_|_|_) <;> assumption
  obtain ⟨x,hx,q,hq,hgap⟩ := extract I p hp (projectedLaw (Fin 2) .inl) h2 good
  exact ⟨D true x,u,hu,q,hx,factor,hq,hgap⟩

end OAI.NumberTheory.BSD.C05.Select
