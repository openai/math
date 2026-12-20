module

public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Clamp
public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Drift
import OAI.NumberTheory.BSD.RADCOM.C10.Var.Jump
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Rank
import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Basic
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic
import OAI.NumberTheory.BSD.RADCOM.Pressure.Pens

/-!
# Template paths

On a template path, pressure differences sum to the explicit phi,
which is locally Lipschitz by endpoint regularity. Each individual
jump (pressure difference plus a Lipschitz rank term) is antitone in
a spanning set of directions. It is thus locally Lipschitz too.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Walk
open Filter Topology DualVar Drift
open scoped RealInnerProductSpace

variable {s : Kit} {Ω : Samples} {D C N I : Type} {a : D → C}
  [Finite D] {S : Stage s Ω a} {g : HMat D}

structure Frame (S : Stage s Ω a) (g : HMat D) where
  K : S.Tpl
  T : S.Tpl
  M : HMat D → HMat D
  input : EndpointIn S K T M
  center : M 0 = S.mass K T 0 • g
  nonneg : 0 ≤ g
  bound : g ≤ (s.a : ℝ) • 1

namespace Frame

variable (F : Frame S g)

def mfun : HMat D → ℝ := S.mass F.K F.T

variable [Fintype N]

def pressure (p : Pens N S.Tpl) (q : Space D) : ℝ :=
  S.clamp F.K F.T q.1 q.2.1 p (q.2.2 - g.quad q.2.1)

def jump (p : Pens N S.Tpl) (l : ℝ) (A U : S.Tpl) (q : Space D) : ℝ :=
  S.jumpLim F.K F.T p l A U q.1 q.2.1 (q.2.2 - g.quad q.2.1)

def diffAt (m : Move N) (B : N → S.Tpl) (U : S.Tpl) (q : Space D) : ℝ :=
  F.pressure (m.pen B U) q - F.pressure (m.pen B (B m.lo)) q

def diff (m : Move N) (B : N → S.Tpl) : Space D → ℝ :=
  F.diffAt m B (B m.hi)

lemma jump_eq (m : Move N) (B : N → S.Tpl) (U : S.Tpl) (q : Space D) :
    F.jump ⟨m.rest, B⟩ m.mass (B m.lo) U q =
    F.diffAt m B U q + m.mass * S.ρ q.1 (B m.lo) := rfl


lemma jump_centered (p : Pens N S.Tpl) (l : ℝ) (A U : S.Tpl) (q : Space D) :
    F.jump p l A U (centered g q) =
      S.jumpLim F.K F.T p l A U q.1 q.2.1 q.2.2 := by
  simp [jump, centered]

end Frame


structure Nodes [LinearOrder N] [OrderBot N] [OrderTop N]
    (F : Frame S g) (B : N → S.Tpl) : Prop where
  mono : Monotone B
  bot : B ⊥ = F.K
  top : B ⊤ = F.T


lemma pen_nonneg {L : Type*} [LE N] {m : Move N} (hm : m.Ok) (B : N → L) (U) :
    (m.pen B U).Nonneg :=
  Pens.Nonneg.push (p := ⟨m.rest, B⟩) hm.nonneg hm.pos.le U

omit [Finite D] in
lemma lipAt_rank [s.Law] {Z} (h : Z ∈ S.dom) (A : S.Tpl) :
    LipAt (fun Y => S.ρ Y A) Z :=
  (S.locallyLipschitzOn_ρ A).lipAt (S.isOpen_dom.mem_nhds h)

omit [Finite D] in
lemma dom_nhds (S : Stage s Ω a) : ∀ᶠ Z in 𝓝 0, Z ∈ S.dom :=
  S.isOpen_dom.mem_nhds S.zero_mem_dom


namespace Frame

variable (F : Frame S g)

lemma output [Finite C] [s.EndpointLaw] : EndpointOut S F.K F.T F.M :=
  Kit.EndpointLaw.out F.input

lemma reg [Finite C] [s.EndpointLaw] : Hess.Reg F.mfun :=
  F.output.reg

lemma grad [Finite C] [s.EndpointLaw] (X : HMat D) :
    fderiv ℝ F.mfun 0 X = F.mfun 0 * ⟪g, X⟫ := by
  unfold mfun
  rw [F.output.grad.self_of_nhds, F.center, real_inner_smul_left]

lemma lipAt [s.Law] : LipAt F.mfun 0 :=
  (lipAt_rank S.zero_mem_dom _).sub (lipAt_rank S.zero_mem_dom _)

variable [Fintype N] [s.Law] [s.CostLimit]

lemma pressure_state [LinearOrder N] {m : Move N} (hm : m.Ok)
    (B : N → S.Tpl) (n : N) {q : Space D} (hq : q.1 ∈ S.dom) :
    F.pressure (m.pen B (B n)) q = F.pressure ⟨m.state n, B⟩ q := by
  refine S.clamp_eq hq _ (pen_nonneg hm B _) _ F.input.le ?_ ?_
  · intro i
    simp only [Move.state, Pi.add_apply, Pi.single_apply]
    exact add_nonneg (hm.nonneg i) (by split <;> [exact hm.pos.le; exact le_rfl])
  · intro h t
    rw [Move.pen, Stage.payoff_push]
    simp [GapProfile.payoff, Move.state, Pi.single_apply, add_mul, Finset.sum_add_distrib]
    ring

lemma pressure_single [DecidableEq N] {t : ℝ} (ht : 0 ≤ t) (B : N → S.Tpl)
    (n : N) {q : Space D} (hq : q.1 ∈ S.dom) :
    F.pressure ⟨Pi.single n t, B⟩ q = F.pressure (.single t (B n)) q := by
  refine S.clamp_eq hq _ ?_ _ F.input.le ((Pens.single_nonneg t _).mpr ht) ?_
  · intro i
    simp only [Pi.single_apply]
    split <;> [exact ht; exact le_rfl]
  · intro h u
    simp [GapProfile.payoff, Pens.single, Pi.single_apply]

end Frame


/-- Antitone along rays in raw coordinates. -/
def Falls (S : Stage s Ω a) (g : HMat D) (f : Space D → ℝ) : Prop :=
  ∀ y : Space D, y.1 ∈ S.dom → ∀ z, z - y ∈ rays s.a →
    f (centered g z) ≤ f (centered g y)

variable {F : Frame S g}

lemma Frame.falls [Fintype N] [s.Law] [s.CostLimit] [Nonempty D] (F : Frame S g)
    {p : Pens N S.Tpl} (hp : p.Nonneg)
    {l : ℝ} (hl : 0 < l) {A U : S.Tpl} (hle : A ≤ U) :
    Falls S g (F.jump p l A U) := by
  rintro y hy z ⟨hd, w, hw⟩
  rw [F.jump_centered, F.jump_centered]
  have he : z = y + ((z-y).1, dir s.a (z-y).1 w) := by rw [← hw]; exact (add_sub_cancel y z).symm
  rw [he]
  simpa only [dir, Prod.fst_add, Prod.snd_add, neg_mul, ← sub_eq_add_neg] using
    S.jumpLim_anti hp hl hy F.input.le hle y.2.1 y.2.2 w hd

lemma Falls.lipAt [Nonempty D] {f h : Space D → ℝ} (hf : Falls S g f)
    (hd : ∀ y : Space D, y.1 ∈ S.dom → ∀ z, z-y ∈ rays s.a →
      f (centered g y) - f (centered g z) ≤ h (centered g y) - h (centered g z))
    {q : Space D} (hq : q.1 ∈ S.dom) (hl : LipAt h q) : LipAt f q := by
  suffices hr : LipAt (fun z => f (centered g z)) (raw g q) by
    simpa only [centered_raw] using hr.comp (lipAt_raw g q)
  have hs : {z : Space D | z.1 ∈ S.dom} ∈ 𝓝 (raw g q) :=
    continuous_fst.continuousAt.preimage_mem_nhds (S.isOpen_dom.mem_nhds hq)
  have ha : 0 < (s.a : ℝ) := by exact_mod_cast s.pos
  refine (spans_rays ha.ne').lipAt_of_drop hs
    (hl.comp_of_eq (lipAt_centered g _) (centered_raw _ _)) ?_
  intro y hy z _ he
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hf y hy z he))]
  exact hd y hy z he

lemma Falls.of_add [Nonempty D] {f h : Space D → ℝ} (hf : Falls S g f) (hh : Falls S g h)
    {q : Space D} (hq : q.1 ∈ S.dom) (hl : LipAt (fun z => f z + h z) q) : LipAt f q := by
  refine hf.lipAt ?_ hq hl
  intro y hy z he
  linarith only [hh y hy z he]

lemma Falls.of_sum [Nonempty D] [Fintype I] {f : I → Space D → ℝ}
    (hf : ∀ i, Falls S g (f i)) {q : Space D} (hq : q.1 ∈ S.dom)
    (hl : LipAt (fun z => ∑ i, f i z) q) (i) : LipAt (f i) q := by
  refine (hf i).lipAt ?_ hq hl
  intro y hy z he
  rw [← Finset.sum_sub_distrib]
  exact Finset.single_le_sum (f := fun j => f j (centered g y) - f j (centered g z))
    (fun j _ => sub_nonneg.mpr (hf j y hy z he)) (Finset.mem_univ i)

omit [Finite D] in
lemma open_region (c t : ℝ) : IsOpen (region (D := D) c t) :=
  (isOpen_lt (by fun_prop) continuous_snd).inter (isOpen_lt continuous_snd (by fun_prop))


variable [s.Law] [s.CostLimit] [Finite C] [s.EndpointLaw]
  [Fintype N] [Fintype I] [LinearOrder N] [OrderBot N] [OrderTop N]
  {m : I → Move N} {B : N → S.Tpl} {t : ℝ}

namespace Nodes
variable (hB : Nodes F B) (hm : DualVar.Path m t)
include hB hm

lemma telescope_point :
    ∀ᶠ Z in 𝓝 (0 : HMat D), ∀ p ∈ region s.a t,
      ∑ i, F.diff (m i) B (Z,p) = phi F.mfun g (Z,p) := by
  filter_upwards [dom_nhds S, F.input.near, F.output.grad] with Z hz h hgrad
  rintro p ⟨hp, hp'⟩
  have hlo : 0 ≤ p.2 - g.quad p.1 := by
    refine sub_nonneg.mpr ((HMat.quad_le F.bound p.1).trans ?_)
    simpa using hp.le
  have hhi : p.2 - g.quad p.1 + s.a * ‖p.1‖ ^ 2 ≤ t := by
    linarith only [hp', HMat.quad_nonneg F.nonneg p.1]
  let f (w) := F.pressure ⟨w, B⟩ (Z,p)
  have he (i) : F.diff (m i) B (Z,p) =
      f ((m i).state (m i).hi) - f ((m i).state (m i).lo) := by
    unfold Frame.diff Frame.diffAt
    rw [F.pressure_state (hm.ok i) B _ (q := (Z,p)) hz,
      F.pressure_state (hm.ok i) B _ (q := (Z,p)) hz]
  simp_rw [he]
  rw [hm.telescope]
  unfold f
  rw [F.pressure_single hm.pos.le B _ (q := (Z,p)) hz,
    F.pressure_single hm.pos.le B _ (q := (Z,p)) hz,
    hB.top, hB.bot]
  simp only [Frame.pressure, phi, Frame.mfun]
  rw [S.clamp_diff hz _ F.input.le h hlo hhi, hgrad, HMat.inner_cov, HMat.inner_cov,
    mul_comm]

lemma telescope :
    ∀ᶠ Z in 𝓝 (0 : HMat D), ∀ p ∈ region s.a t,
      (fun q => ∑ i, F.diff (m i) B q) =ᶠ[𝓝 (Z,p)] phi F.mfun g := by
  filter_upwards [eventually_eventually_nhds.mpr (hB.telescope_point hm)] with Z hz p hp
  rw [nhds_prod_eq]
  filter_upwards [tendsto_fst.eventually hz,
    tendsto_snd.eventually ((open_region _ _).eventually_mem hp)] with q h h' using h q.2 h'

variable [Nonempty D]

lemma lipAt_diffAt :
    ∀ᶠ Z in 𝓝 (0 : HMat D), ∀ p ∈ region s.a t,
      ∀ i U, B (m i).lo ≤ U → U ≤ B (m i).hi → LipAt (F.diffAt (m i) B U) (Z,p) := by
  filter_upwards [dom_nhds S, hB.telescope hm, lipAt_phi F.lipAt F.reg g]
    with Z hz hsum hphi p hp
  let j (i) := F.jump ⟨(m i).rest, B⟩ (m i).mass
  have hd (i) {A U} (hle : A ≤ U) : Falls S g (j i A U) :=
    F.falls (p := ⟨_, B⟩) (hm.ok i).nonneg (hm.ok i).pos hle
  have hr (i) (U) : LipAt (fun q : Space D => (m i).mass * S.ρ q.1 U) (Z,p) :=
    (LipAt.const _).mul ((lipAt_rank hz U).comp_of_eq LipAt.id.fst rfl)
  intro i U hU hV
  have hj : LipAt (j i (B (m i).lo) (B (m i).hi)) (Z,p) := by
    refine Falls.of_sum (fun k => hd k (hB.mono (hm.ok k).le)) (q := (Z,p)) hz ?_ i
    simp only [j, F.jump_eq, Finset.sum_add_distrib]
    exact ((hphi p).congr (hsum p hp).symm).add (.sum fun k _ => hr k _)
  have hju : LipAt (j i (B (m i).lo) U) (Z,p) := by
    refine (hd i hU).of_add (hd i hV) (q := (Z,p)) hz ((hj.add (hr i U)).congr ?_)
    filter_upwards with q
    unfold j Frame.jump Stage.jumpLim
    ring
  simpa only [j, F.jump_eq, add_sub_cancel_right] using hju.sub (hr i (B (m i).lo))

lemma lipAt_diff (i) :
    ∀ᶠ Z in 𝓝 (0 : HMat D), ∀ p ∈ region s.a t, LipAt (F.diff (m i) B) (Z,p) :=
  (hB.lipAt_diffAt hm).mono fun _ h p hp => h p hp i _ (hB.mono (hm.ok i).le) le_rfl

end Nodes
end OAI.NumberTheory.BSD.RADCOM.C10.Walk
