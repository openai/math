module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ClockAgreement.Comparisons
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill.Semiplay
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Reference
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CadenceSchedule
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ClockAgreement.ClockProbe
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Stitch
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Pushforward
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DeepLedger
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization


open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.ClockAgreement

open Analysis.AsymptoticField SupplementaryPaths MovingDomain WaveMatch LayerMatching Filter
open Topology Set Real Matrix
open scoped FastCol Matrix.Norms.Elementwise
set_option autoImplicit false

section
variable [Scale]

/-! ## Ingredients -/

/-- Interpolation width and budgets to use on one band. -/
def season {E : Estate} (ok : E.OK) : Season E.U where
  width := cpowN (-E.bt)
  depth := E.d
  fee := E.fee
  wide := by
    refine ⟨ok.open_U.isOpen, (cpowN_pos _).ne', JetThick.step ?_⟩
    rintro x hx _ rfl t ht
    refine ok.stable_U hx ?_
    change ‖t • cpowN _‖ ≤ _
    rw [norm_smul, norm_cpowN]
    exact mul_le_of_le_one_left (exp_pos _).le ht.le
  fee_pos := exp_pos _
  pays := by
    apply lt_of_le_of_lt _ ok.depth
    change (exp _) ^ 5 ≤ _
    rw [← exp_nat_mul, exp_le_exp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) ok.p.le
  span hs ht := um_trans' (ok.span _ ht) (ok.span _ hs)

lemma path_ok {U Ω K t₀ g P Y H f x} (h : LaunchedMotion U Ω K t₀ g P Y H f)
    (hx : x ∈ Ω) : PathOK U (fun t => MovingDomain.frame Y (t, x)) where
  reg := h.euler.move.reg_frame.comp (RegularOn.id.prod (RegularOn.const x)) (fun _ ht => ⟨ht, hx⟩)
  det _ ht := h.euler.move.vol _ ⟨ht, hx⟩

lemma frame_eq {Y Y' : SupplementaryPaths.Motion} {Ω : Set AsymptoticVector3} {T : Set 𝓡}
    (h : EqOn Y Y' (T ×ˢ Ω)) (o : OpenRep Ω) {x} (hx : x ∈ Ω) :
    EqOn (fun t => MovingDomain.frame Y (t, x)) (fun t => MovingDomain.frame Y' (t, x)) T :=
  fun _ ht => jacobianWithin_congr (mem_of_superset (o.isOpen.mem_nhds hx)
    (fun _ hy => h ⟨ht, hy⟩))

lemma cauchy {U Ω K t₀ g P Y H}
    (h : SupplementaryPaths.LaunchedMotion U Ω K t₀ g P Y H 0) (o : U.OrdConnected) {x} (hx : x ∈ Ω) :
    HasSpin U (WaveMatch.spin P x) (fun t => MovingDomain.frame Y (t, x))
      (dotT (fun t => MovingDomain.frame Y (t, x))) := by
  constructor
  intro t ht v
  have p : (t, x) ∈ U ×ˢ Ω := ⟨ht, hx⟩
  have y := h.euler.move.regAt p
  have eq := h.seed_eq o p
  have d : dotT (fun t => MovingDomain.frame Y (t, x)) t =
    MovingDomain.frame (MovingDomain.dot Y) (t, x) :=
    ((HasRegularDerivAlongAt.id.prod (HasRegularDerivAlongAt.const x)).after _ y.frame).eqn.trans
      (MovingDomain.dot_frame y)
  rw [d]
  rw [show WaveMatch.spin P x = _ from eq.symm, cross_axial, transpose_mul, transpose_transpose]
  rfl

/-! ## The wavelength improvement kills tangential jumps -/
variable [Params]
namespace Probe
variable (e : Probe)

/-- We use angle offset zero throughout. -/
def sample (n) (Y : SymbolAlgebra.Pt Slot → AsymptoticVector3) :=
    NonlinearStack.sample (e.b n).theta 0 Y

abbrev field (n) (Y : SymbolAlgebra.Pt Slot → AsymptoticVector3) t :=
    MovingDomain.frame (e.sample n Y) (t, e.x)

/-- Incidence tangent through angle j (and no later angles). -/
def dir (n : ℕ) (j : Slot) (u : AsymptoticVector3) : SymbolAlgebra.Pt Slot :=
  (0, u, fun k => if k ≤ j then e.wave n k ⬝ᵥ u else 0)

variable {e} {E : Estate} {j : Slot}
variable (ok : E.OK) (hx : e.x ∈ E.Ω)
variable (stage : ∀ n, Pass (e.b n) E)

include ok hx stage in
/-- Differentiate through incidence; for a row of the play using
at most j+1 angles, we can ignore later angles. -/
lemma via_dir {n l} {Y : SymbolAlgebra.Pt Slot → AsymptoticVector3}
    (h : LayerMatching.Played E (e.b n) l Y) (hj : l ≤ j.succ) {t} (ht : t ∈ E.U) (u) :
    e.field n Y t *ᵥ u = dirDerivWithin univ (e.dir n j u) Y (t, e.x, 0) := by
  let enter (x : AsymptoticVector3) : SymbolAlgebra.Pt Slot :=
    (t, x, fun k => if k ≤ j then e.phase n k x else 0)
  have d : HasRegularDerivAlongAt e.x u enter (e.dir n j u) := by
    refine (HasRegularDerivAlongAt.const _).prod
      (HasRegularDerivAlongAt.id.prod (HasRegularDerivAlongAt.pi fun k => ?_))
    by_cases a : k ≤ j
    · simp only [ite_eq_left a]
      exact e.phase_cd n k _ _
    · simp only [ite_eq_right a]; exact HasRegularDerivAlongAt.const 0
  have mem : enter e.x ∈ (E.stage (e.b n)).S := ⟨ht, hx, mem_univ _⟩
  have cdY := (d.after _ (h.reg.regAt ((ok.stage (stage n)).open_S.mem_nhds mem))).eqn
  have a : enter e.x = (t, e.x, 0) := Prod.ext rfl (Prod.ext rfl (by
    ext; simp [enter, e.center]))
  rw [field, MovingDomain.frame, jacobianWithin_mulVec, ← a, ← cdY]
  apply MovingDomain.dirDerivWithin_congr
  filter_upwards [ok.open_Ω.isOpen.mem_nhds hx] with x hxx
  refine h.early _ ht _ hxx _ _ (fun k hk => ?_)
  rw [add_zero]
  exact (ite_eq_left (Fin.castSucc_lt_succ_iff.mp (hk.trans_le hj))).symm

variable {u : AsymptoticVector3} (hu : (e.prog j).k ⬝ᵥ u = 0)
include hu

/-- u tangent to wave j. Thus the scaled incidence tangent
(wavelength of j times dir) fits the service widths eventually,
even after multiplying by an arbitrary fixed scalar:
the x velocity and earlier angle velocities are cheap due to the
wavelength gaps; j itself contributes zero. -/
lemma enters (E : Estate) (s : 𝓡) :
    ∀ᶠ n in atTop, (s * e.ell n j.castSucc) • e.dir n j u ∈
      (E.stage (e.b n)).dirs := by
  have fit (B : ℝ) : ∀ᶠ n : ℕ in atTop, ‖s‖ * (exp (-(n : ℝ)) * B) ≤ 1 := by
    have lim := tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    have a := (lim.mul_const B).const_mul ‖s‖
    rw [zero_mul, mul_zero] at a
    exact a.eventually (ge_mem_nhds zero_lt_one)
  filter_upwards [fit ‖E.dx * u‖, fit ‖u‖] with n f g
  let α := s * e.ell n j.castSucc
  constructor
  · change ‖α • (0 : 𝓡)‖ ≤ exp _
    rw [smul_zero, norm_zero]
    exact (exp_pos _).le
  change max ‖E.dx * (α • u)‖ ‖1 * (α • (e.dir n j u).2.2)‖ ≤ 1
  rw [one_mul]
  apply max_le
  · rw [mul_smul_comm, norm_smul]
    dsimp only [α]
    rw [norm_mul, mul_assoc]
    exact le_trans (by gcongr; exact (e.small n _).trans (e.faint_n n _)) f
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun k => ?_)
  change ‖α • (if k ≤ j then _ else (0 : 𝓡))‖ ≤ 1
  rcases lt_trichotomy k j with h | rfl | h
  · rw [ite_eq_left h.le, norm_smul]
    apply (mul_le_mul_of_nonneg_left (norm_dotProduct_le _ _) (norm_nonneg _)).trans
    dsimp only [α]
    rw [norm_mul, mul_assoc, ← mul_assoc _ _ ‖u‖]
    refine le_trans ?_ g
    gcongr
    exact (e.earlier n h).trans (e.faint_n n _)
  · rw [ite_eq_left le_rfl, wave, smul_dotProduct, (e.prog _).orth hu]
    simp
  · simp [ite_eq_right h.not_ge]

include ok hx stage

/-- Compare adjacent cuts a and b (before and after wave j).
Lifted position difference is wavelength-small, also in jets by
re-binding the price. Thus sampled gradients agree asymptotically
on u, uniformly over the whole piece: just differentiate this
difference along dir and test via `enters`. -/
lemma tangential {a b : ℕ → Player Slot}
    (l : ∀ n, LayerMatching.Played E (e.b n) j.castSucc (a n).Y)
    (r : ∀ n, LayerMatching.Played E (e.b n) j.succ (b n).Y)
    (up : ∀ n, Upgrade E (e.b n) j.castSucc (a n) (b n)) :
    Tendsto (fun i => e.field i.1 (b i.1).Y i.2 *ᵥ u - e.field i.1 (a i.1).Y i.2 *ᵥ u)
      (through E.U) (𝓝 0) := by
  apply tends_iff.mpr
  intro δ d
  let c := E.fee / E.d ^ 2
  let s := Geo.rod (c / δ)
  have pos := div_pos (show 0 < c from div_pos (exp_pos _) (pow_pos ok.d _)) d
  apply through_iff.mpr
  filter_upwards [enters hu E s] with n ds
  intro t ht
  have op := (ok.stage (stage n)).open_S
  have p : (t, e.x, 0) ∈ (E.stage (e.b n)).S := ⟨ht, hx, mem_univ _⟩
  have sub := ((r n).reg.regAt (op.mem_nhds p)).cdr.dirDerivWithin_sub
    ((l n).reg.regAt (op.mem_nhds p)).cdr
  rw [via_dir ok hx stage (r n) le_rfl ht u,
      via_dir ok hx stage (l n) Fin.castSucc_lt_succ.le ht u, ← sub]
  have jet := ((r n).toNice.sub (l n).toNice).rebind (ok.stage (stage n)) (up n).position p
  have h := (jet.cd ds).norm
  rw [dirDerivWithin_smul_dir, norm_smul, norm_mul, Geo.norm_rod pos] at h
  apply le_of_mul_le_mul_left _ (mul_pos pos (norm_pos_iff.mpr (e.ne n j.castSucc)))
  refine h.trans ?_
  rw [mul_comm _ (‖e.ell n j.castSucc‖), mul_assoc, div_mul_cancel₀ _ d.ne', mul_div_assoc]

end Probe

/-! ## Playing the probe -/

namespace Probe
variable (e : Probe)

def leg (i) := e.r.s.make e.z.K e.z.H e.z.p i (e.r.pair.band i)

variable {i : ℕ}

lemma band (hi : i ≤ e.r.pair.shallow) : e.r.s.Band i (e.r.pair.band i) := by
  have m := e.ready.layout.roll.le
  rcases hi.lt_or_eq with a | rfl
  · rw [PathPair.pair a]
    exact .pair (a.trans_le m)
  · rw [PathPair.short]
    exact .short m

lemma blueprint (hi : i ≤ e.r.pair.shallow) :
    (e.leg i).Blue e.r.s.c i e.r.s.G e.z.H (e.r.s.j i) ∧ e.z.Leg (e.leg i) :=
  e.backed.band e.ready.verify (e.band hi) (e.ready.depth hi)

lemma leg_ok (hi : i ≤ e.r.pair.shallow) : (e.leg i).OK :=
  (e.blueprint hi).1.ok

lemma pass (hi : i ≤ e.r.pair.shallow) (n) : Pass (e.b n) (e.leg i) :=
  (e.certified n).pass (e.blueprint hi).2

/-- At each band i and sample n, the players provided by deep
service for this launch (through any prefix j). -/
structure Session where
  play : ℕ → ℕ → Node → Player Slot
  earned {i : ℕ} : i ≤ e.r.pair.shallow → ∀ n j,
    Earned (e.leg i) (e.b n) j e.cast (play i n j)
  upgrade {i : ℕ} : i ≤ e.r.pair.shallow → ∀ n (j : Slot),
    Upgrade (e.leg i) (e.b n) j.castSucc (play i n j.castSucc) (play i n j.succ)

lemma solve [ServiceTheory] : Nonempty e.Session := by
  have valid (i) (hi : i ≤ e.r.pair.shallow) (n j) : LayerMatching.Valid (e.leg i) (e.b n) j e.cast :=
    e.costs.valid (e.blueprint hi).2 (e.issue n j)
  have all (i n) : ∃ f, i ≤ e.r.pair.shallow → Service (e.leg i) (e.b n) f := by
    have k := min_le_right i e.r.pair.shallow
    obtain ⟨f, h⟩ := ServiceTheory.offer (e.leg_ok k) (e.pass k n)
    exact ⟨f, fun hi => min_eq_left hi ▸ h⟩
  choose f h using all
  exact ⟨fun i n j => f i n j e.cast, fun hi n j => (h _ _ hi).play (valid _ hi n j),
    fun hi n _ => (h _ _ hi).upgrade Fin.castSucc_lt_succ.le (valid _ hi n _) (valid _ hi n _)
      ⟨rfl, fun _ _ => rfl⟩⟩

namespace Session
variable {e} (r : e.Session)

def Y (i n j) := e.sample n (r.play i n j).Y

/-- Samples for the record: deformation gradients at our label. -/
def A (j : Node) (i : ℕ) : Sample := fun n t => MovingDomain.frame (r.Y i n j) (t, e.x)

lemma hop (hi : i ≤ e.r.pair.shallow) (n j) :
    Hop e.r.s.c i (e.r.pair.band i) e.r.s.Ω e.z.K e.r.s.G (e.launch n j) (r.Y i n j) :=
  (e.blueprint hi).1.hop ((r.earned hi n j).pose 0)

lemma anchor (hi : i ≤ e.r.pair.shallow) (n j) :
    r.A j i n (e.r.s.c.start i) = jacobianWithin univ (e.r.s.G i) e.x :=
  jacobianWithin_congr ((r.hop hi n j).anchor.eventuallyEq_of_mem
    (e.ready.verify.op.isOpen.mem_nhds e.mem))

lemma played (hi : i ≤ e.r.pair.shallow) (j) :
    ClockAgreement.Played (season (e.leg_ok hi)) (e.charge j) (r.A j i) where
  path n := path_ok (r.hop hi n j) e.mem
  spin n := e.charged n j ▸ cauchy (r.hop hi n j) (e.leg_ok hi).ord e.mem
  bar n t ht := by
    have ok := e.leg_ok hi
    have h := r.earned hi n j
    have m : (t, e.x) ∈ (e.leg i).dom := ⟨ht, e.mem⟩
    have jet := ok.sample_time 0 (h.frame 0) m (fun _ => h.f_jet ok (e.pass hi n))
    refine (jet.mono_set (singleton_subset_iff.mpr (norm_cpowN _).le)).mono ?_
    change _ ≤ exp (10 ^ 70 * (e.leg i).p)
    exact exp_le_exp.mpr (by linarith only [ok.g, ok.room])
  size := by
    have ok := e.leg_ok hi
    refine Geo.box_scaled ok.d ⟨((e.clear 0 j).cost e.x).trans ?_, ?_⟩
    · change _ ≤ exp (10 ^ 70 * e.z.p)
      rw [← exp_nat_mul]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num) e.costs.p.le)
    · have zero : e.charge j 2 = 0 := spin_up _ e.x
      rw [zero, norm_zero]
      exact div_nonneg (exp_pos _).le (pow_nonneg ok.d.le _)

/-- Hence the layers needed for a record. -/
lemma layer (hi : i ≤ e.r.pair.shallow) (j : Slot) :
    LayerOn (e.r.pair.band i) (e.charge j.castSucc) (e.prog j).k (e.prog j).g
      (r.A j.castSucc i) (r.A j.succ i) :=
  ⟨season (e.leg_ok hi), (e.prog j).ok.nonzero, r.played hi _,
    e.advance j ▸ r.played hi j.succ, fun hu => tangential (j := j) (e := e)
      (a := fun n => r.play i n j.castSucc) (b := fun n => r.play i n j.succ)
      (e.leg_ok hi) e.mem (e.pass hi) hu
      (fun n => (r.earned hi n _).playedY) (fun n => (r.earned hi n _).playedY)
      (fun n => r.upgrade hi n j)⟩

/-- Matching across the gates by Reach's neighbor rule. -/
lemma relay (hi : i < e.r.pair.shallow) {t}
    (ht : ‖t - e.r.s.c.gate (i + 1)‖ < Cadence.collar) (j n) :
    r.A j i n t = r.A j (i + 1) n t := by
  have a := r.hop hi.le n j
  rw [PathPair.pair hi] at a
  have d := Nat.succ_le_of_lt hi
  have p := (e.clear n j).pattern.mono (e.ready.depth d)
  have b := e.ready.layout.roll.short_hop d (r.hop d n j)
  have meet := (a.neighbor b e.ready.matchUp
    (hi.trans_le e.ready.layout.roll.le) p p.holds p.holds ht).2
  apply jacobianWithin_congr
  filter_upwards [a.op.isOpen.mem_nhds e.mem] with y hy
  exact meet y hy hy hy

end Session

/-- For the empty prefix replay the journey at x. Its spin and
both paths are thus the initial sync data. -/
theorem realizes [Repinning.Base] [ServiceTheory] {Ω K Y b f}
    (a : Journey e.r.pair.roll Ω K e.r.s.G e.seed Y b f) (hx : e.x ∈ Ω) :
    ∃ R : Record e.prog, R.Synced 0 (WaveMatch.spin e.seed e.x)
      (fun t => MovingDomain.frame (Y e.r.deep) (t, e.x))
        (fun t => MovingDomain.frame (Y e.r.shallow) (t, e.x)) := by
  obtain ⟨r⟩ := e.solve
  have h := e.ready.layout
  have replay {i : ℕ} (hi : i ≤ e.r.pair.shallow) (n) :
      EqOn (r.A 0 i n) (fun t => MovingDomain.frame (Y i) (t, e.x)) (e.r.pair.band i) := by
    have tour : Hop e.r.s.c i (e.r.pair.band i) Ω K e.r.s.G e.seed (Y i) := by
      rcases hi.lt_or_eq with h' | rfl
      · rw [PathPair.pair h']
        exact (a.cast h.roll).leg h'
      · rw [PathPair.short]
        exact a.short h.roll le_rfl
    have l : Local e.r.s.c i (e.r.pair.band i) :=
      (e.band hi).imp (fun w => ⟨w.1, w.2.subset⟩) (fun w => ⟨w.1, w.2.subset⟩)
    have ours := r.hop hi n 0
    rw [e.zero] at ours
    have p := (e.costs.pattern e.ground).mono (e.ready.depth hi)
    have eq := (ours.replay e.ready.matchUp l (e.leg_ok hi).ord tour p p.holds a.holds).2
    exact frame_eq eq (ours.op.inter tour.op) ⟨e.mem, hx⟩
  refine ⟨⟨e.charge, r.A, e.advance, r.layer, fun hi j n =>
    (r.anchor hi n _).trans (r.anchor hi n _).symm, fun hi ht => r.relay hi ht⟩, ?_, ?_, ?_⟩
  · change e.charge _ = _
    rw [charge, e.zero]
  · intro i di hi
    have link := h.longLink di hi
    have seam := frame_eq (h.roll.patch_eq a.sync di hi.le) (a.tour hi.le).op hx
    exact (r.layer hi.le 0).init link fun n =>
      ((replay hi.le n).mono link.sub).trans seam.symm
  · exact (r.layer le_rfl 0).init h.shortLink (replay le_rfl)

end Probe

/-- Central production. Given the journey and slow launch potential,
we have clock agreement at every label seen also by the match. -/
theorem Room.Ready.agreement [Repinning.Base] [ServiceTheory]
    {r : Room} {w ε} (h : r.Ready w ε)
    {seed Ω K Y b f} (a : Journey r.pair.roll Ω K r.s.G seed Y b f)
    {L} (ins : MovingDomain.Inset r.s.Ω L) (g : Ground L r.d r.H (exp r.P) seed)
    {x} (hx : x ∈ Ω) (mem : x ∈ r.s.Ω) :
    Agreement r.pair.comparison 128 (WaveMatch.spin seed x)
      (fun t => MovingDomain.frame (Y r.deep) (t, x))
        (fun t => MovingDomain.frame (Y r.shallow) (t, x)) := by
  have d := h.layout.jumps.le
  apply recorded h.layout ⟨h.layout.ok, path_ok (a.tour d) hx, path_ok (a.tour le_rfl) hx,
    frame_eq (a.sync _ _ d le_rfl) (a.tour d).op hx⟩
  intro prog
  exact Probe.realizes ⟨r, x, seed, prog, w, ε, h, mem, L, ins, g⟩ a hx

end

/-! ## The three applications -/

open Cadence BufferedCylinder
open HarmonicTransfer (FarApart)

public theorem gates : WStep (FarApart PrimeDay GridOK) (: ShortGates) := by
  filter_upwards with p
  intros
  have E := nearNode (p.B 403) (by tfast) (by tfast)
  have P := nearNode (p.B 437) (by tfast) (by tfast)
  exact ⟨E, P, GridOK.n.lt_marker E (by tfast), E.lt_marker GridOK.j (by tfast),
    GridOK.star.lt_marker P (by tfast), P.lt_marker GridOK.n (by tfast)⟩

variable [ServiceTheory]

section
open ReferenceMotion PortEnvironment Reference

public theorem reference :
    WStep (FarApart PrimeDay GridOK Calendar Routes ShortGates Studio.Issued Warranty
      Plate.OnScreen LaunchLabels.AddressOK Laws) (: ThruAgreement) := by
  filter_upwards with p
  intros
  let r : Room := ⟨Studio.one, nodeN, shortE, exp (p.B 403), exp (p.B 303), p.B 402⟩
  have ready : r.Ready aperture scoreErr := {
    layout := layoutE
    depth hi := ShortGates.nearE.lo.trans (R₁_anti hi)
    expanse _ hx :=
      ⟨hx.1.trans (by simp [r, Studio.cushion, exp_neg]), hx.2.trans (by dsimp [r]; tfast)⟩
    verify := Studio.Issued.one
    matchUp := Warranty.one
    lower := le_rfl
    upper := by dsimp [r]; tfast
    pays := by dsimp [r, Studio.Pays]; tfast
    margin := by dsimp [r]; tfast }
  have play := Laws.journey.thru Laws.ok ShortGates.nearE.lt.le
  refine ⟨fun x hx => ?_⟩
  rw [← Laws.vertical]
  apply ready.agreement play Shelf.inset _ hx (Shelf.sub (Shelf.yard8 hx))
  exact Laws.ground.mono (exp_pos _) (exp_pos _) Subset.rfl le_rfl le_rfl (by dsimp [r]; tfast)

open Playbill

public theorem ghost :
    WStep (FarApart PrimeDay GridOK Calendar Routes ShortGates Studio.Issued Warranty
      Plate.OnScreen LaunchLabels.AddressOK Semiplay) (: GhostAgreement) := by
  filter_upwards with p
  intros
  let r : Room := ⟨Studio.one, nodeStar, shortP, exp (p.B 437), exp (p.B 435), p.B 435⟩
  have ready : r.Ready aperture scoreErr := {
    layout := layoutP
    depth hi := ShortGates.nearP.lo.trans (R₁_anti hi)
    expanse _ hx := ⟨hx.1.trans (by dsimp [r]; tfast), hx.2.trans (by dsimp [r]; tfast)⟩
    verify := Studio.Issued.one
    matchUp := Warranty.one
    lower := by dsimp [r]; tfast
    upper := le_rfl
    pays := by dsimp [r, Studio.Pays]; tfast
    margin := by dsimp [r]; tfast }
  refine ⟨fun {s} hs ξ x hx => ?_⟩
  have play := (hs.journey ξ).thru (Roll.ok₁ GridOK.n.lt.le) ShortGates.p_n.le
  exact ready.agreement play Shelf.inset ((Semiplay.ghost hs).ground ξ) hx
    (Shelf.sub (Shelf.yard8 hx))

end

open VorticityClearance Cleared

public theorem cleared :
    WStep (FarApart GridOK Calendar Routes Studio.Issued Warranty
      VorticityClearance.Booth Bonded Clearances) (: ClearAgreement) := by
  filter_upwards with p
  intros
  let r : Room := ⟨Studio.focus, nodeV, t2.m, exp rNeck, exp (p.B 491), p.B 799⟩
  have ready : r.Ready encoreW 1 := {
    layout := layoutK
    depth _ := deep₂ _
    expanse _ hx := ⟨hx.1.trans (by dsimp [r]; tfast), hx.2.trans (by dsimp [r]; tfast)⟩
    verify := Studio.Issued.focus
    matchUp := Warranty.two
    lower := by dsimp [r]; tfast
    upper := by dsimp [r]; tfast
    pays := by dsimp [r, Studio.Pays]; tfast
    margin := by dsimp [r]; tfast }
  refine ⟨fun σ {x} hx => ready.agreement (Clearances.journey σ)
    Booth.wax ?_ hx ⟨Booth.disk hx.1, hx.2⟩⟩
  have g := (Bonded.valid σ).seal
  have u : widths r.d r.H ⊆ waxDirs :=
    fun _ dv => ⟨dv.1.trans (by dsimp [r]; tfast), dv.2.trans (by dsimp [r]; tfast)⟩
  have v : waxCash ≤ exp r.P := by dsimp [r]; tfast
  exact ⟨g.reg, g.inside, fun z => ((g.jet z).mono_set u).mono v⟩

end PressureFeedback.ClockAgreement

end

end OAI.MathematicalPhysics.NavierStokes
