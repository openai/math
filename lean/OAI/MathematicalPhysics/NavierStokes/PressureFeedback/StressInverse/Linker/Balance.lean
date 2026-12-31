module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.RIEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Linker.Moment
public import OAI.Analysis.AsymptoticField.SkewCorrection


open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.StressInverse.Linker

open Analysis.AsymptoticField MovingDomain Set ProbeBudget
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
variable [Scale]

/-!
## Stages of the linker

Internal checkpoints between independent calculations. The checkpoints concern
fields on the active yard (and their spatial means and moments).
-/

section
variable [Params]

open Moments

/-- Affordable skew correction via Bonus. -/
structure Voucher (d : ProbeBudget) (K : Stress) : Prop where
  loan : MovingDomain.LineExtensionBound d.journal K d.tier.issue
  inside : MovingDomain.Inside d.yard d.floor K
  skew : ∀ p ∈ d.yard, (K p)ᵀ = -K p

/-- Local solve against a P-body stress. Produces a skew voucher (by
integrating `J`), leaving only a slowly varying surcharge stress
and a refund force (at controlled price, avoiding spatial differentiation loss). -/
structure Patch (d : ProbeBudget) (T J : Stress) (f : Vec) : Prop where
  loan : MovingDomain.LineExtensionBound d.magazine J (d.tier.rate 25)
  inside : MovingDomain.Inside d.yard d.floor J
  skew : ∀ p ∈ d.yard, (J p)ᵀ = -J p
  loanF : MovingDomain.LineExtensionBound d.magazine f (d.tier.rate 25)
  insideF : MovingDomain.Inside d.yard d.floor f
  eq : ∃ π : ST → 𝓡, RegularOn π d.yard ∧
    EqOn (-MovingDomain.sdivY d.Y (T + J)) (f + MovingDomain.gradY d.Y π) d.yard

/-- Late letter corrected by a skew voucher to also have zero torque. -/
structure Balance (d : ProbeBudget) (core : Set AsymptoticVector3)
    (m : Vec) (K : Stress) (g : Vec) : Prop where
  voucher : Voucher d K
  eq : EqOn g (m + MovingDomain.sdivY d.Y (MovingDomain.recoilStress d.Y K)) d.yard
  letter : d.Letter core g (d.tier.rate 25 * d.tier.closing)
  mean : ∀ t ∈ d.days, d.total g t = 0
  torque : ∀ t ∈ d.days, ZeroTorque (send d g t)

structure Inverts (d : ProbeBudget) (m : Vec) (U : Stress) : Prop where
  symm : ∀ p ∈ d.yard, (U p).IsSymm
  eq : EqOn (-MovingDomain.sdivY d.Y U) m d.yard
  inside : MovingDomain.Inside d.yard d.floor U

/-- Symmetric antidivergence for a balanced force. Paid through one
dot and one vertical anchored derivative (separately). -/
structure Prize (d : ProbeBudget) (g : Vec) (U : Stress) : Prop extends Inverts d g U where
  post : Post d.journal (1, 0) d.tier.flick U d.tier.issue
  anchor : MovingDomain.LineExtensionBound d.journal (d.anchored 2 U) (d.tier.H * d.tier.issue)

end

/-!
## Time primitives

A supplement to bank primitives for the P-body step, and sundial integration
for torque. Bills include the dot. Support and skew symmetry propagate.
-/

lemma post_primitive {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y] {f : 𝓡 → Y} {C : ℝ} {a}
    {c : MovingDomain.Clock} (hc : c.OK) (ho : c.dom.OrdConnected) (size : ∀ t ∈ c.dom, ‖t‖ ≤ 1)
    (ha : a ∈ c.dom) (h : MovingDomain.LineExtensionBound c f C) :
    Post c 1 1 (fun t => intervalIntegral a t f) C ∧
    EqOn (dirDerivWithin univ 1 (fun t => intervalIntegral a t f)) f c.dom := by
  have der : EqOn (deriv (fun t => intervalIntegral a t f)) f c.dom :=
    fun _ ht => ((hasDerivWithinAt_intervalIntegral ho h.ni ha ht).hasDerivAt
      (hc.openRep.isOpen.mem_nhds ht)).deriv
  refine ⟨.of_deriv hc ?_
    ((one_mul C).symm ▸ h.congr der), by rwa [MovingDomain.dirDerivWithin_deriv]⟩
  exact (h.intervalIntegral_clock hc ho ha
    (fun t ht => by trop [size t ht, size a ha])).mono (one_mul _).le

section
variable [Params] {d : ProbeBudget} (c : d.Climate) {t : 𝓡}

private lemma late_up [HarmonicTransfer.FarApart] {s : 𝓡} (hs : s ∈ uIcc d.act t)
    (hl : s ∈ d.late) : t ∈ d.late := by
  rcases mem_uIcc.mp hs with hs | hs
  · exact late_upper hs.2 hl
  · exact (Climate.before_act hs.2 hl).elim

include c

private lemma path (ht : t ∈ d.days) : uIcc d.act t ⊆ d.days :=
  c.timing.days_ord.uIcc_subset c.timing.act_days ht

variable {f : 𝓡 → AsymptoticMatrix3}

private lemma intervalIntegral_skew (hf : NearlyInternalOn f d.days)
    (hs : ∀ t ∈ d.days, (f t)ᵀ = -f t)
    (ht : t ∈ d.days) : (intervalIntegral d.act t f)ᵀ = -intervalIntegral d.act t f := by
  let L : AsymptoticMatrix3 →ₗ[𝓡] AsymptoticMatrix3 := (Matrix.transposeLinearEquiv ..).toLinearMap
  have a := hf.mono (path c ht)
  exact (intervalIntegral_lm a L).symm.trans
    ((intervalIntegral_congr (fun _ hx => hs _ (path c ht hx))).trans (intervalIntegral_neg a))

lemma bank_skew {f : Stress} (hf : NearlyInternalOn f d.yard)
    (hs : ∀ p ∈ d.yard, (f p)ᵀ = -f p) (p : ST)
    (hp : p ∈ d.yard) :
    (d.bank f p)ᵀ = -d.bank f p :=
  intervalIntegral_skew c (hf.holdRight hp.2) (fun _ ht => hs _ ⟨ht, hp.2⟩) hp.1

end

/-!
## Stamped skew stress

Realize the required skew rebate by integrating in time and modulating
the stamp. The divergence of the result is itself paid through one dot
without loss, thanks to the paid stamp gradient.
-/

section
variable [Params]

/-- The properties needed of the stamped stress. -/
private structure Bond (d : ProbeBudget) (core : Set AsymptoticVector3)
    (m : Vec) (K : Stress) (C : ℝ) : Prop where
  post : Post d.journal (1, 0) 1 K C
  dot : Post d.journal (1, 0) d.tier.flick (MovingDomain.dot K) C
  div : Post d.journal (1, 0) 1 (MovingDomain.sdivY d.Y K) C
  skew : ∀ p ∈ d.yard, (K p)ᵀ = -K p
  inside : MovingDomain.Inside d.yard (d.late ×ˢ core) K
  pay : EqOn (d.total (MovingDomain.dot K)) (due d m) d.days

variable {d : ProbeBudget} {m : Vec}

variable [HarmonicTransfer.Return.Baseline] [HarmonicTransfer.FarApart]
  (h : d.World) {core : Set AsymptoticVector3}
include h

private lemma post_due (hm : d.Letter core m d.tier.closing) (hc : core ⊆ d.body) :
    Post d.sundial 1 d.tier.flick (due d m) (d.tier.rate 5 * d.tier.closing) := by
  have c := h.toClimate
  obtain ⟨n, r, he, hn, hr, hi, hj⟩ := hm.weak
  have pn := pack_parcel c hc hn.loan hi
  have pr := pack_parcel c hc hr.loan hj
  have rib := c.edition_ribbon .journal
  have y : Post d.journal (1, 0) d.tier.flick d.Y d.tier.G :=
    Post.make c.journal_ok.sheet rib.position (rib.velocity.mono (by ratify d.tier []))
  have paid : 0 ≤ d.tier.rate 5 * d.tier.closing := by ratify d.tier []
  have M i j : Post d.sundial.sheet 1 d.tier.flick (fun t => moment d m t i j)
      (d.tier.rate 5 * d.tier.closing) := by
    have u := h.post_total ((hn.apply j).mul (y.apply i)) ((pn.coord j).inside.of_imp
      fun _ _ h => by rw [h, zero_mul])
    have v := (h.post_total hr pr.inside).entry j i
    apply ((u.sub v).congr c.open_days.isOpen _).mono (by ratify d.tier [])
    intro t ht
    dsimp only
    rw [effect_moment c ht pn pr he, moment_total c ht pn]
  refine (Post.pi paid (fun i => Post.pi paid (fun j => ?_))).matrix_of
  exact ((Post.const ((2 : 𝓡)⁻¹)).mul ((M j i).sub (M i j))).mono (by simp)

variable {f : ST → 𝓡} (s : d.Stamp core f) (hc : core ⊆ d.body)
include s hc

private lemma pay {k : 𝓡 → AsymptoticMatrix3} {t : 𝓡} {D : AsymptoticMatrix3}
    (pk : Parcel d (fun p => f p • k p.1)) (ht : t ∈ d.days) (hd : HasRegularDerivAlongAt t 1 k D) :
    d.total (MovingDomain.dot (fun q => f q • k q.1)) t = D := by
  have c := h.toClimate
  have pf := pack_parcel c hc s.post.loan s.inside
  rw [← h.total_dot pk.reg pk.inside ht]
  refine (congrFun (MovingDomain.dirDerivWithin_deriv _).symm t).trans (Eq.trans ?_ hd.eqn)
  refine MovingDomain.dirDerivWithin_congr
    ((c.open_days.isOpen.eventually_mem ht).mono fun u hu => ?_) 1
  let L : 𝓡 →ₗ[𝓡] AsymptoticMatrix3 := LinearMap.toSpanSingleton _ _ (k u)
  rw [← pk.total c hu]
  exact (pf.view c hu L).trans (by rw [s.total u hu]; exact one_smul _ _)

private lemma bond (hm : d.Letter core m d.tier.closing) :
    ∃ K, Bond d core m K (d.tier.rate 15 * d.tier.closing) := by
  let k t := intervalIntegral d.act t (due d m)
  let K p := f p • k p.1
  have c := h.toClimate
  have hd := post_due h hm hc
  have h1 : 1 ≤ d.tier.flick := by ratify d.tier []
  obtain ⟨t, dt⟩ := post_primitive c.day_clock c.timing.days_ord
    (fun _ ht => c.timing.norm ht.1) c.timing.act_days hd.loan
  have dx u (hu : u ∈ d.days) : HasRegularDerivAlongAt u 1 k (due d m u) :=
    ⟨t.germ hu, dt hu⟩
  have a := t.from_clock c.journal_ok
  have post := s.post.smul a
  have hi : MovingDomain.Inside d.yard (d.late ×ˢ core) K := by
    intro p hp hn
    have hu : k p.1 ≠ 0 := fun he => hn (by unfold K; rw [he, smul_zero])
    have hx : f p ≠ 0 := fun he => hn (by unfold K; rw [he, zero_smul])
    refine ⟨?_, (s.inside hp hx).2⟩
    by_contra hl
    refine hu (intervalIntegral_eq_zero_of_uIcc fun _ hs => due_zero ?_)
    have hs' := path c hp.1 hs
    exact send_early c hs' hm.inside (fun h => hl (late_up hs h))
  have pk := pack_parcel c hc post.loan hi
  refine ⟨K, post.mono (by ratify d.tier []), ?_, ?_, ?_, hi,
    fun {u} hu => pay h s hc pk hu (dx u hu)⟩
  · have df : Post d.journal (1, 0) 1 (MovingDomain.dot f) (d.tier.rate 10) :=
      Post.make c.journal_ok.sheet s.post.one_dot (by rw [one_mul]; exact s.ddot)
    have p := ((df.smul a).rate h1).add_same
      ((s.post.rate h1).smul (hd.from_clock c.journal_ok))
    apply (p.congr c.open_yard.isOpen _).mono (by ratify d.tier [])
    exact fun p hp => ((s.post.cdAt hp).smul
      ((dx _ hp.1).comp (f := Prod.fst) HasRegularDerivAlongAt.id.fst)).eqn
  · apply ((a.mulVec s.grad).congr c.open_yard.isOpen _).mono (by ratify d.tier [])
    exact fun _ hp => MovingDomain.sdivY_smul_clock (s.post.germ hp)
  · intro p hp
    unfold K k
    rw [Matrix.transpose_smul, intervalIntegral_skew c hd.loan.ni (fun _ _ => due_skew) hp.1,
      smul_neg]

end

/-!
## Balancing the torque

Account for recoil on stamped skew stress: divergence of recoil
equals recoil on divergence, avoiding a derivative loss. Adjust the
force by this divergence: the new force has zero torque and remains
a letter.
-/

section
variable [Params]

/-- The symmetric adjustment. Adding this to the recoil gives back
the skew time derivative. -/
def surcharge (d : ProbeBudget) (K : Stress) (p : ST) :=
  K p * (MovingDomain.strainY d.Y p)ᵀ - MovingDomain.strainY d.Y p * K p

variable {d : ProbeBudget} {K : Stress}

section
omit [Params]

lemma recoil_eq : MovingDomain.recoilStress d.Y K = MovingDomain.dot K - surcharge d K := by
  funext p
  rw [MovingDomain.recoilStress, Pi.sub_apply, surcharge]
  abel

lemma surcharge_symm {p} (hs : (K p)ᵀ = -K p) : (surcharge d K p).IsSymm := by
  simp [surcharge, Matrix.IsSymm, hs]
  abel

lemma surcharge_inside {S I} (hi : MovingDomain.Inside S I K) :
    MovingDomain.Inside S I (surcharge d K) :=
  hi.of_imp fun _ _ h => by rw [surcharge, h, mul_zero, zero_mul, sub_self]

end

variable [HarmonicTransfer.FarApart]
  (c : d.Climate) {A : ℝ}
include c

lemma post_surcharge {k} (e : d.Edition k)
    (hk : Post (d.press k) (1, 0) 1 K A) :
    Post (d.press k) (1, 0) 1 (surcharge d K) (d.tier.G * A) := by
  have r := c.edition_ribbon e
  have s : Post (d.press k).sheet (1, 0) 1 (MovingDomain.strainY d.Y) d.tier.G :=
    Post.make (c.edition_ok e).sheet r.grad (by rw [one_mul]; exact r.dotGrad)
  exact ((hk.matMul s.transpose).sub (s.matMul hk)).mono (max_le (mul_comm ..).le le_rfl)

variable {core : Set AsymptoticVector3} {m : Vec}

private lemma post_recoil (b : Bond d core m K A) :
    Post d.journal (1, 0) d.tier.flick (MovingDomain.recoilStress d.Y K) (d.tier.G * A) := by
  rw [recoil_eq]
  exact (b.dot.sub ((post_surcharge c .journal b.post).rate (by ratify d.tier []))).mono
    (by ratify d.tier [b.post.nonneg])

private lemma div_recoil (b : Bond d core m K A) :
    MovingDomain.LineExtensionBound d.journal
      (MovingDomain.sdivY d.Y (MovingDomain.recoilStress d.Y K)) (d.tier.G * A) := by
  have k := b.post.loan.reg c.journal_ok.sheet
  have h : MovingDomain.LineExtensionBound d.journal
    (MovingDomain.recoil d.Y (MovingDomain.sdivY d.Y K)) (d.tier.G * A) :=
    (b.div.one_dot.mono (by ratify d.tier [b.post.nonneg])).add_same
      ((c.edition_ribbon .journal).grad.mulVec b.div.loan)
  exact h.congr fun _ hp => (c.yard_move.recoil_sdivY hp k (b.skew _ hp)).symm

private lemma adjust {B C : ℝ} {R : Stress} (h : d.Letter core m A)
    (hr : Post d.journal (1, 0) d.tier.flick R B)
    (hi : MovingDomain.Inside d.yard (d.late ×ˢ core) R)
    (hd : MovingDomain.LineExtensionBound d.journal (MovingDomain.sdivY d.Y R) B)
    (hc : IsClosed core) (ha : A ≤ C) (hb : B ≤ C) :
    d.Letter core (m + MovingDomain.sdivY d.Y R) C := by
  obtain ⟨n, V, he, hn, hv, nin, vin⟩ := h.weak
  have o := c.open_yard.isOpen.sdiff (closed_county (d := d) hc)
  exact {
    loan := (h.loan.add hd).mono (by ratify d.tier [hn.nonneg, hd.nonneg, ha, hb])
    inside := h.inside.add (hi.sdivY o)
    weak := ⟨n, V + R, fun p hp => by
      change m p + _ = n p + MovingDomain.sdivY _ (fun x => V x + R x) p
      rw [he hp, MovingDomain.sdivY_add (hv.germ hp) (hr.germ hp), Pi.add_apply, add_assoc],
      hn.mono ha, (hv.mono ha).add_same (hr.mono hb), nin, vin.add hi⟩ }

omit c

lemma balance [HarmonicTransfer.Return.Baseline]
    (h : d.World) (hc : core ⊆ d.body) (cc : IsClosed core)
    {f} (s : d.Stamp core f)
    (hm : d.Letter core m d.tier.closing)
    (hmean : ∀ t ∈ d.days, d.total m t = 0) :
    ∃ K g, Balance d core m K g := by
  obtain ⟨K, b⟩ := bond h s hc hm
  have c := h.toClimate
  have p := post_recoil c b
  have o := c.open_yard.isOpen.sdiff (closed_county (d := d) cc)
  have di := b.inside.cd o (1, 0)
  have ri : MovingDomain.Inside d.yard (d.late ×ˢ core) (MovingDomain.recoilStress d.Y K) := by
    rw [recoil_eq]
    exact di.sub (surcharge_inside b.inside)
  have r := pack_parcel c hc p.loan ri
  have dt := pack_parcel c hc b.dot.loan di
  have a := adjust (C := d.tier.rate 25 * d.tier.closing) c hm p ri (div_recoil c b) cc
    (by ratify d.tier []) (by ratify d.tier [])
  have m' := parcel_letter c hm hc
  have g := parcel_letter c a hc
  exact ⟨K, _, {
    voucher := ⟨b.post.loan.mono (by ratify d.tier []), b.inside.weaken (prod_mono_right hc), b.skew⟩
    eq := eqOn_refl _ _
    letter := a
    mean := fun t ht => (effect_mean c ht m' r (eqOn_refl _ _) g).trans (hmean t ht)
    torque := fun t ht => balanced_torque c ht g m' r dt (eqOn_refl _ _) (fun p hp => by
      rw [recoil_eq, Pi.sub_apply, sub_right_comm, sub_self, zero_sub]
      exact (surcharge_symm (b.skew p hp)).neg) (b.pay ht) }⟩

end

end PressureFeedback.StressInverse.Linker

end

end OAI.MathematicalPhysics.NavierStokes
