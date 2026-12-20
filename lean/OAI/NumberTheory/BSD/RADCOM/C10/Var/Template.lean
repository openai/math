module

public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Sigma
public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Secant
import OAI.NumberTheory.BSD.RADCOM.C10.Var.Slice
import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Base
import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Basic
import OAI.NumberTheory.BSD.RADCOM.HMat.Positive

/-!
# Template-path inequality

Apply the secant estimate at joint differentiability points on the
template path. Slice to give the dual inequality with limiting-slope
cost and ambient vertical pressure.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Walk
open Filter Topology DualVar Drift OAI.NumberTheory.HeckeWeil.AR
open scoped RealInnerProductSpace

variable {s : Kit} {Ω : Samples} {D C : Type} {a : D → C}
  [Finite D] {G : Sheet} [G.Length]
  {N I J : Type} [Fintype N] [Fintype I] [Fintype J]

/-- The final divergence bound for a path, with specified costs
and correction. -/
def Bound {L : Type*} [Lattice L] [Len L] (a t : ℝ) (Y : HMat D)
    (H : QCol D → Deg L ℝ)
    (m : I → Move N) (B : N → L) (o : I → Offer D L J)
    (fees : I → ℝ) (e : QCol D → ℝ) : Prop :=
  DivBound (region a t)
    (fun p => ∑ i, delta H B (m i) p • dir a Y (o i).twist)
    (fun p => (∑ i, (fees i - gain H B (m i) (o i) p)) - e p.1)


namespace World

variable (w : World s Ω a G)
  {k : w.r.Idx} {U : Ultrafilter (HMat D)}

local notation "𝕌" => (U : Filter (HMat D))

def fee (m : Move N) (B : N → G.Cut) (o : Offer D G.Cut J) (slope : ℝ) : ℝ :=
  m.mass * (w.pay (B m.lo) o - (o.rate - w.c) * len (B m.lo) - slope)

def earnings (F : w.frame k) (m : Move N) (B : N → (w.r.stage k).Tpl)
    (o : Offer D (w.r.stage k).Tpl J) (q : Space D) : ℝ :=
  o.rate * F.diff m B q -
    ∑ j, o.pen.w j * (F.diff m B q - F.diffAt m B (m.clamp B (o.pen.tgt j)) q)

def charge (F : w.frame k) (m : Move N) (B : N → (w.r.stage k).Tpl)
    (o : Offer D (w.r.stage k).Tpl J) (q : Space D) : ℝ :=
  m.mass * (w.pay (w.r.eval k (B m.lo)) (w.submit o) -
    (o.rate - w.c) * (w.r.stage k).ρ q.1 (B m.lo) - w.slopeAt (B m.lo) q.1) -
  w.earnings F m B o q


variable [s.Law] [s.FirstVar]
variable {F : w.frame k} {B : N → (w.r.stage k).Tpl}

section

variable [LE N] {m : Move N} (hm : m.Ok) {o : Offer D (w.r.stage k).Tpl J}
include hm

lemma earnings_zero (p : Pair D) :
    w.earnings F m B o (0,p) =
      gain (w.H F) (w.r.eval k ∘ B) m (w.submit o) p := by
  simp only [earnings, w.diff F hm, w.diffAt F hm, Move.clamp, w.law.sup, w.law.inf]
  rfl

variable [Finite C] [Nonempty D] [s.PosReturn]

lemma inequality (hle : B m.lo ≤ B m.hi) (ho : o.pen.Nonneg)
    (q : Space D) (hz : q.1.PosDef) (hr : DifferentiableAt ℝ ((w.r.stage k).ρ · (B m.lo)) q.1)
    (hc : ∀ A, B m.lo ≤ A → A ≤ B m.hi → ContinuousAt (F.diffAt m B A) q)
    (hd : DifferentiableAt ℝ (F.diff m B) q) :
    fderiv ℝ (F.diff m B) q (w.Y, wind s.a w.g w.Y q.2 + dir s.a w.Y o.twist) -
      w.c * F.diff m B q ≤ w.charge F m B o q := by
  let p : Pens N (w.r.stage k).Tpl := ⟨m.rest, B⟩
  let x := (s.a : ℝ)⁻¹ • (w.g.mat * q.2.1) + o.twist
  let line (t : ℝ) := centered w.g (raw w.g q + t • (w.Y, dir s.a w.Y x))
  let d := (w.Y, wind s.a w.g w.Y q.2 + dir s.a w.Y o.twist)
  have ha : 0 < (s.a : ℝ) := by exact_mod_cast s.pos
  have hl : HasDerivAt line d 0 := hasDerivAt_ray ha.ne' _ _ _ _
  have he : q = line 0 := by simp only [line, zero_smul, add_zero, centered_raw]
  have hj : HasDerivAt
      (fun t => F.jump p m.mass (B m.lo) (B m.hi) (line t))
      (fderiv ℝ (F.diff m B) q d + m.mass * w.slopeAt (B m.lo) q.1) 0 :=
    (hd.hasFDerivAt.comp_hasDerivAt_of_eq _ hl he).add
      ((hr.hasFDerivAt.comp_hasDerivAt_of_eq _ hl.fst (congrArg Prod.fst he)).const_mul _)
  have hc' (A) (h) (h') : ContinuousAt (F.jump p m.mass (B m.lo) A) q :=
    (hc A h h').add (continuousAt_const.mul (hr.continuousAt.comp continuousAt_fst))
  have h := w.derivative F (p := p) hm.nonneg hm.pos hle ho q hz x hc' hj
  simp only [p, F.jump_eq, add_sub_add_right_eq_sub] at h
  unfold charge earnings Move.clamp
  unfold d Frame.diff at *
  linear_combination h

end


variable [Finite C] [Nonempty D] [s.EndpointLaw]
  [LinearOrder N] [OrderBot N] [OrderTop N]
  {m : I → Move N} {t : ℝ} (hm : DualVar.Path m t) (hB : Nodes F B)
include hm hB

lemma continuousAt_earnings (i : I) (o : Offer D (w.r.stage k).Tpl J) :
    ∀ᶠ Z in 𝓝 0, ∀ p ∈ region s.a t, ContinuousAt (w.earnings F (m i) B o) (Z,p) := by
  filter_upwards [hB.lipAt_diff hm i, hB.lipAt_diffAt hm] with Z h h' p hp
  have hd := (h p hp).continuousAt
  exact (continuousAt_const.mul hd).sub (tendsto_finsetSum _ fun j _ =>
    continuousAt_const.mul (hd.sub ((h' p hp i ((m i).clamp B (o.pen.tgt j))
      le_sup_left (sup_le (hB.mono (hm.ok i).le) inf_le_left)).continuousAt)))

variable (hU : Hess.Generic U)
include hU

lemma continuous_charge (i : I) (o : Offer D (w.r.stage k).Tpl J) :
    ∀ᶠ Z in 𝕌, ContinuousOn (fun p => w.charge F (m i) B o (Z,p)) (region s.a t) := by
  filter_upwards [(w.continuousAt_earnings hm hB i o).filter_mono hU.near] with Z h
  exact fun p hp => (continuousAt_const.sub
    ((h p hp).comp (continuousAt_const.prodMk continuousAt_id))).continuousWithinAt

lemma tendsto_charge (i : I) (o : Offer D (w.r.stage k).Tpl J)
    (p : Pair D) (hp : p ∈ region s.a t) :
    Tendsto (w.charge F (m i) B o) (𝕌 ×ˢ 𝓝 p)
      (𝓝 (w.fee (m i) (w.r.eval k ∘ B) (w.submit o) (w.sigma U (B (m i).lo)) -
        gain (w.H F) (w.r.eval k ∘ B) (m i) (w.submit o) p)) := by
  have h := (w.continuousAt_earnings hm hB i o).self_of_nhds p hp
  have hρ := (lipAt_rank (w.r.stage k).zero_mem_dom (B (m i).lo)).continuousAt.tendsto
  unfold fee
  rw [← w.earnings_zero (hm.ok i), Function.comp_apply, w.law.rank]
  have hn : 𝕌 ×ˢ 𝓝 p ≤ 𝓝 ((0 : HMat D), p) := by
    conv_rhs => rw [nhds_prod_eq]
    exact prod_mono hU.near le_rfl
  exact (tendsto_const_nhds.mul ((tendsto_const_nhds.sub
    (tendsto_const_nhds.mul ((hρ.mono_left hU.near).comp tendsto_fst))).sub
    ((w.tendsto_sigma hU _).comp tendsto_fst))).sub (h.tendsto.mono_left hn)


/-- Template-path dual inequality. -/
lemma template [s.PosReturn] {o : I → Offer D (w.r.stage k).Tpl J}
    (ho : ∀ i, (o i).pen.Nonneg) :
    Bound s.a t w.Y (w.H F) m (w.r.eval k ∘ B) (w.submit ∘ o)
      (fun i => w.fee (m i) (w.r.eval k ∘ B) (w.submit (o i)) (w.sigma U (B (m i).lo)))
      (fun x => correction F.mfun s.a w.g U x.cov w.Y) := by
  unfold Bound
  simp_rw [← fun i => w.diff F (hm.ok i) B]
  refine Slice.bound hU (v := fun i => dir s.a w.Y (o i).twist)
    (Y := w.Y) (wind := wind s.a w.g w.Y) (c := w.c)
    (ψ := psi F.mfun s.a w.g w.Y)
    (g := fun i => w.charge F (m i) B (o i))
    (hB.lipAt_diff hm) ((hB.telescope hm).filter_mono hU.near)
    ?_ ?_ (Eventually.of_forall fun _ => (continuous_psi ..).continuousOn)
    (fun i => w.continuous_charge hm hB hU i _)
    (fun p _ => tendsto_psi hU F.reg s.a w.g w.Y F.grad p)
    (fun i => w.tendsto_charge hm hB hU i _)
  · exact (phi_drift hU F.reg s.a w.g w.Y).mono fun _ h p _ => h p
  · intro i
    filter_upwards [hU.pd, w.diff_rank hU (B (m i).lo),
      (hB.lipAt_diffAt hm).filter_mono hU.near] with Z hz hr hl p hp
    exact w.inequality (hm.ok i) (hB.mono (hm.ok i).le) (ho i) (Z,p) hz hr
      (fun A ha hb => (hl p hp i A ha hb).continuousAt)

end World
end OAI.NumberTheory.BSD.RADCOM.C10.Walk
