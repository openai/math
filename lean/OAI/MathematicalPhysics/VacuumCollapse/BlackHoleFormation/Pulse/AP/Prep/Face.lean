module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveReduced
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep.PrepAxis
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep.Normal
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolvePrincipal
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemRadialLemmas
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSolveSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveLawCalc

/-! # Normal jets on characteristic faces

We put each characteristic AP face (axis and scri) in the model of `Normal`:
the reduced system is rewritten as N times the normal derivative
plus a regular-singular system. For data with suitable trace and initial
values, this generates the normal jets. With sufficient regularity,
solutions must realize these; realizing them guarantees residual
flatness through corresponding orders.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

public lemma cd_apRes (e : ℝ) {l : Pt → ℝ} {u : Pt → State} {p : Pt} {n : ℕ}
    (hg : (u p).Good p.w (l p)) (hl : CD n l p) (hu : CD (n+1) u p) :
    CD n (apRes e l u) p :=
  apLaw_sound.cd_resid (a := apParam e l)
    (contDiffAt_const.prodMk (contDiffAt_fst.snd.prodMk hl))
    hu le_rfl (castBelow n) hg

public inductive Side where | axis | scri

namespace Side

/-! ## Coordinates and data

The corner is at v = a and w = b (b = 0 for the scri construction).
On the axis the trace is computed by transport; on scri it is given.
For the normal jet recursion we also need initial data at the corner:
we take normal derivatives of the trace for the *other* face.
For example, for the axis these are v derivatives of `Problem.bot`
(which we use also if there is no scri face). -/

variable (s : Side)

@[expose] public section

/-- We specify the two cases as pairs in the order (axis, scri). -/
def pick {A : Type*} : Side → A → A → A
  | axis, a, _ => a
  | scri, _, b => b

def normal : Coord Pt := s.pick cv cw
def tangent : Coord Pt := s.pick cw cv
def height (a : ℝ) := s.pick a 0
def start (a b : ℝ) := s.pick b a
def other := s.pick scri axis

lemma orth : s.normal.get s.tangent.v = 0 := by cases s <;> rfl

abbrev Slab (a b : ℝ) (S : Set Pt) :=
  s.normal.Slab s.tangent (s.height a) (s.start a b) S

def trace (b : ℝ) : Problem → Pt → State := s.pick (Axis.tr b) Problem.bot
def intrinsic (P : Problem) : (Pt → State) → Pt → Prop :=
  s.pick (AxisAt P.e P.l) (ScriAt P.e P.l)

/-- Validity on one characteristic face. -/
structure Valid (a b : ℝ) (P : Problem) (S : Set Pt) (n : ℕ) : Prop where
  slab : s.Slab a b S
  det : s.normal.Determines S
  l (p : Pt) : p ∈ S → CD (Normal.need n) P.l p
  tr (p : Pt) : p ∈ S → CD (Normal.need n) (s.trace b P) p
  ic (p : Pt) : p ∈ S → s.tangent.get p = s.start a b →
    CD (Normal.need n) (s.other.trace b P) p
  face (p : Pt) : p ∈ S → s.intrinsic P (s.trace b P) p

/-- Data not requiring constraints or tangential determination; used to control jet
regularity and convergence also past the initial corner in the other direction. -/
structure ReadyAt (a b : ℝ) (T : Test Problem) (S : Set Pt) (cap : ℕ) : Prop where
  slab : s.Slab a b S
  good (p : Pt) : p ∈ S → (s.trace b T.base p).Good p.w (T.base.l p)
  e (p : Pt) : p ∈ S → T.At cap (fun P _ => P.e) p
  l (p : Pt) : p ∈ S → T.At cap Problem.l p
  tr (p : Pt) : p ∈ S → T.At cap (s.trace b) p
  ic (p : Pt) : p ∈ S → s.tangent.get p = s.start a b →
    T.At cap (s.other.trace b) p

end

/-! ## Algebra of the characteristic matrices

For both types of face, we give a decomposition into complementary
projections N and K, with the following properties (after normalization):

* The coefficient of the normal derivative is N plus a smooth remainder times
  signed normal coordinate from the face.
* From K into K, the symbol on the face is pure transport (depth derivative
  on the axis; v derivative on scri).
* K selects a subset of the intrinsic constraints. -/

section

def ni : Fin 4 := s.pick 0 3
def ti : Fin 4 := s.pick 3 0

lemma leg_ni (p) : leg p s.ni = s.normal.v := by cases s <;> rfl
lemma leg_ti (p) : leg p s.ti = s.tangent.v := by cases s <;> rfl

lemma normal_leg (p) (i) :
    s.normal.get (leg p i) = if i = s.ni then 1 else 0 := by
  cases s <;> fin_cases i <;> rfl

def N : State →L[ℝ] State := s.pick (State.symBlock 0 1 0) (State.symBlock 1 0 0)
def K : State →L[ℝ] State := ContinuousLinearMap.id ℝ State - s.N

-- N is the diagonal projector onto:
-- * on axis: ψ indices 1–4;
-- * on scri: connection, ψ indices 0–3.
-- K thus retains one endpoint index (and maybe connection).

def edge : ℕ := s.pick 0 4

lemma edge_lt : s.edge < 5 := by cases s <;> decide

section

variable (u : State) {j : ℕ}

lemma K_apply : s.K u = u - s.N u := rfl

lemma N_conn : (s.N u).conn = s.pick 0 u.conn := by
  cases s <;> simp [N, pick, State.symBlock_conn]

set_option backward.isDefEq.respectTransparency.types false in
lemma N_ψ (hj : j < 5) :
    (s.N u).ψ j = if j = s.edge then 0 else u.ψ j := by
  cases s
  · simp [N, pick, State.symBlock_ψ _ _ _ _ hj, edge, Nat.pos_iff_ne_zero]
  · simp [N, pick, State.symBlock_ψ _ _ _ _ hj, edge, show j < 4 ↔ j ≠ 4 by omega]

lemma NN : s.N (s.N u) = s.N u := by
  apply State.ext_ψ
  · rw [N_conn, N_conn]; cases s <;> rfl
  · intro i hi; rw [N_ψ _ _ hi, N_ψ _ _ hi]; split <;> rfl

lemma NK : s.N (s.K u) = 0 := by rw [K_apply, map_sub, NN, sub_self]
lemma KN : s.K (s.N u) = 0 := by rw [K_apply, NN, sub_self]
lemma KK : s.K (s.K u) = s.K u := by rw [K_apply, NK, sub_zero]

end

variable {u v : State}

lemma K_congr (hc : s = axis → u.conn = v.conn) (hp : u.ψ s.edge = v.ψ s.edge) :
    s.K u = s.K v := by
  rw [K_apply, K_apply]
  apply State.ext_ψ
  · rw [State.sub_conn, State.sub_conn, N_conn, N_conn]
    cases s
    · rw [hc rfl]
    · simp only [pick, sub_self]
  · intro j hj
    rw [State.sub_ψ, State.sub_ψ, N_ψ _ _ hj, N_ψ _ _ hj]
    split
    next e => rw [e, hp]
    next => rw [sub_self, sub_self]

lemma K_symBlock (x y z) (hu : s.K u = u) :
    s.K (State.symBlock x y z u) = s.pick x y • u := by
  refine (s.K_congr (v := s.pick x y • u) ?_ ?_).trans (by rw [map_smul, hu])
  · rintro rfl; rw [State.symBlock_conn, State.smul_conn]; rfl
  · have he j (hj : j < 5) (ne : j ≠ s.edge) : u.ψ j = 0 := by
      rw [← hu, K_apply, State.sub_ψ, N_ψ _ _ hj, ite_eq_right ne, sub_self]
    rw [State.symBlock_ψ _ _ _ _ s.edge_lt, State.smul_ψ, Complex.real_smul]
    cases s
    · simp [edge, pick, he 1 (by decide) (by decide)]
    · simp [edge, pick, he 3 (by decide) (by decide)]

/-- The face constraints imply the K equation. -/
lemma intrinsic_K {P : Problem} {f : Pt → State} {p : Pt} (h : s.intrinsic P f p)
    (hf : DifferentiableAt ℝ f p) :
    s.K (apRes P.e P.l f p) = 0 := by
  rw [← map_zero s.K]
  apply s.K_congr
  · rintro rfl
    rw [apRes_conn, radial_of_F hf (AxisAt.curv h), sub_self]
    rfl
  · rw [apRes_ψ hf s.edge_lt, State.zero_ψ]
    cases s
    · rw [ite_eq_left (by decide), ite_eq_right (by decide), AxisAt.a h _ (by decide), add_zero]
    · rw [ite_eq_right (by decide), ite_eq_left (by decide), ScriAt.b h _ (by decide), zero_add]

-- Normalize by multiplying the N equations (axis) or K equations (scri)
-- by the lapse.

def scale (l : ℝ) : State →L[ℝ] State :=
  s.pick l 1 • s.N + s.pick 1 l • s.K

lemma scale_apply (l u) : s.scale l u = s.pick l 1 • s.N u + s.pick 1 l • s.K u := rfl
lemma K_scale (l u) : s.K (s.scale l u) = s.pick 1 l • s.K u := by
  rw [scale_apply, map_add, map_smul, map_smul, KN, KK, smul_zero, zero_add]
lemma N_scale (l u) : s.N (s.scale l u) = s.pick l 1 • s.N u := by
  rw [scale_apply, map_add, map_smul, map_smul, NN, NK, smul_zero, add_zero]
lemma scale_N (l u) : s.scale l (s.N u) = s.pick l 1 • s.N u := by
  rw [scale_apply, KN, NN, smul_zero, add_zero]

lemma scale_inverse {l : ℝ} (hl : l ≠ 0) (u) :
    s.scale l⁻¹ (s.scale l u) = u := by
  rw [scale_apply, N_scale, K_scale, ← mul_smul, ← mul_smul]
  cases s <;> simp [pick, inv_mul_cancel₀ hl, K_apply]

def rem (v : State) (w l : ℝ) : State →L[ℝ] State := s.pick 0 (v.conRad w l)

lemma normal_split (p : Pt) (a e : ℝ) {l : ℝ} (hl : l ≠ 0) (v u : State) :
    s.scale l (apLaw.A s.ni ((e, p.w, l), v) u) =
      s.N u + (s.normal.get p - s.height a) • s.scale l (s.rem v p.w l u) := by
  cases s with
  | axis =>
    have h : State.symBlock 0 l⁻¹ 0 = l⁻¹ • axis.N := by
      rw [N, pick, ← State.symBlock_smul]; simp
    rw [ni, pick, apLaw_A0, h, smul_apply, map_smul, scale_N, pick,
      ← mul_smul, inv_mul_cancel₀ hl, one_smul]
    simp only [rem, pick, zero_apply, map_zero, smul_zero, add_zero]
  | scri =>
    rw [ni, pick, apLaw_A3, ← show scri.N = State.symBlock 1 0 0 from rfl,
      add_apply, smul_apply,
      map_add, map_smul, scale_N, pick, one_smul, height, pick, sub_zero]
    rfl

lemma coLeg_vslot (e i) : coLeg e i 0 = if i = 0 then 1 else 0 := by
  simp [coLeg, covector, apply_ite Complex.ofReal]

set_option backward.isDefEq.respectTransparency.types false in
/-- The K-to-K symbol, using the gauge on scri. -/
lemma sandwich (e w) {l : ℝ} (hl : l ≠ 0) (v : State)
    (hz : s = scri → w = 0 ∧ v.z w 0 = 0)
    (hu : s.K u = u) (i : Fin 4) :
    s.K (s.scale l (apLaw.A i ((e, w, l), v) u)) = if i = s.ti then u else 0 := by
  rw [K_scale, apLaw_A, State.symbol, K_symBlock _ _ _ _ hu, ti]
  cases s with
  | axis =>
    simp only [pick]
    rw [one_smul, coLeg_depth]
    split <;> simp
  | scri =>
    obtain ⟨rfl, hz⟩ := hz rfl
    have hy : v.Y 0 l = (l : ℂ)⁻¹ • basis 0 := by
      funext j; simp [State.Y, hz, div_eq_mul_inv, mul_comm]
    simp only [pick]
    rw [← mul_smul, hy, pair_smul_right, pair_basis_right,
      coLeg_vslot]
    split
    · rw [mul_one, ← Complex.ofReal_inv, Complex.ofReal_re, mul_inv_cancel₀ hl, one_smul]
    · simp

end

/-! ## Model

`pri` and `low`: principal and zeroth-order parts of the reduced system.
After scaling above, the principal normal term is N plus a regular term,
absorbed using the x ∂x slot in G. Thus `R_eq`; and on the face
`sandwich` gives the transport symbol required by `Normal`.
-/

section
open AP.Extensions SmoothBranching
open scoped AP.Reg

abbrev Bg := Pt × ℝ × ℝ

def pri (p : Pt) (e l : ℝ) (u : State) (d : Pt →L[ℝ] State) :=
  ∑ i, apLaw.A i ((e, p.w, l), u) (d (leg p i))

def low (p : Pt) (e l : ℝ) (u : State) :=
  apLaw.F ((e, p.w, l), u)

def G (arg : Bg × State × (Pt →L[ℝ] State) × State) : State :=
  let p := arg.1.1
  let e := arg.1.2.1
  let l := arg.1.2.2
  let u := arg.2.1
  s.scale l ((pri p e l u arg.2.2.1 + low p e l u) + s.rem u p.w l arg.2.2.2)

def model (a b : ℝ) : Normal Pt State Bg where
  c := s.normal
  t := s.tangent
  tan := s.orth
  a := s.height a
  b := s.start a b
  N := s.N
  idempotent u := NN s u
  G := s.G

def seed (b : ℝ) (P : Problem) : Seed Pt State Bg where
  z p := (p, P.e, P.l p)
  tr := s.trace b P
  ic := s.other.trace b P

/-- The recursively prepared normal jet. -/
public def jet (a b : ℝ) (P : Problem) : ℕ → Pt → State :=
  (s.model a b).jet (s.seed b P)

lemma cd_scale {n : ℕ∞ω} {l : ℝ} : ContDiffAt ℝ n s.scale l := by
  unfold scale
  cases s <;> simp only [pick] <;> ap_reg

variable {p : Pt} {l a b : ℝ} {u : State}

lemma cd_G (e) (hg : u.Good p.w l) (d y) :
    ContDiffAt ℝ ∞ s.G ((p, e, l), u, d, y) := by
  let x := ((p, e, l), u, d, y)
  have cp : ContDiffAt ℝ ∞ (fun z => z.1.1) x := contDiffAt_fst.fst
  have cl : ContDiffAt ℝ ∞ (fun z => z.1.2.2) x := contDiffAt_fst.snd.snd
  have cu : ContDiffAt ℝ ∞ (fun z => z.2.1) x := contDiffAt_snd.fst
  have cz : ContDiffAt ℝ ∞ (fun z => ((z.1.2.1, z.1.1.w, z.1.2.2), z.2.1)) x :=
    (contDiffAt_fst.snd.fst.prodMk (cp.fst.snd.prodMk cl)).prodMk cu
  have hd : ((e, p.w, l), u) ∈ apLaw.dom := hg
  unfold G pri low
  refine (s.cd_scale.comp _ cl).clm_apply
    ((ContDiffAt.add ?_ ((apLaw_sound.cdF hd).comp x cz)).add ?_)
  · exact .sum fun i _ => ((apLaw_sound.cdA i hd).comp x cz).clm_apply
      (contDiffAt_snd.snd.fst.clm_apply ((contDiffAt_leg i).comp _ cp))
  · apply ContDiffAt.clm_apply _ contDiffAt_snd.snd.snd
    cases s
    · exact contDiffAt_const
    · exact cu.ap_conRad cp.fst.snd cl hg

lemma symbol (e) (hg : u.Good p.w l)
    (hz : s = scri → p.w = 0 ∧ u.z p.w 0 = 0)
    (d y) (H : Pt →L[ℝ] State) (hh : ∀ w, s.K (H w) = H w) :
    s.K (fderiv ℝ s.G ((p, e, l), u, d, y) (0, 0, H, 0)) = H s.tangent.v := by
  have dg : fderiv ℝ s.G ((p, e, l), u, d, y) (0, 0, H, 0) = s.scale l (pri p e l u H) := by
    apply fd_of_affine_line ((s.cd_G e hg d y).differentiableAt (by simp))
    intro t
    have h : pri p e l u (d + t • H) = pri p e l u d + t • pri p e l u H := by
      simp only [pri, add_apply, smul_apply, map_add, map_smul,
        Finset.sum_add_distrib, Finset.smul_sum]
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, G, h]
    rw [← map_smul, ← map_add, add_right_comm (pri p e l u d), add_right_comm]
  rw [dg, pri, map_sum, map_sum]
  simp only [s.sandwich e p.w hg.1.ne' u hz (hh _)]
  simp [leg_ti]

lemma pri_split (p e l u) (f : Pt → State) :
    pri p e l u (fderiv ℝ f p) =
      pri p e l u (s.normal.tang f p) + apLaw.A s.ni ((e, p.w, l), u) (dir s.normal.v f p) := by
  have h (i) :
      apLaw.A i ((e, p.w, l), u) (fderiv ℝ f p (leg p i)) =
      apLaw.A i ((e, p.w, l), u) (s.normal.tang f p (leg p i)) +
        if i = s.ni then apLaw.A i ((e, p.w, l), u) (dir s.normal.v f p) else 0 := by
    rw [Coord.tang, ContinuousLinearMap.comp_apply, Coord.tan_apply, normal_leg]
    split
    next he =>
      rw [one_smul, he, leg_ni, sub_self, map_zero, map_zero, zero_add]
      rfl
    next => rw [zero_smul, sub_zero, add_zero]
  unfold pri
  simp only [h, Finset.sum_add_distrib]
  simp

variable {P : Problem} {n : ℕ}

lemma R_eq (hl : P.l p ≠ 0) (f : Pt → State) :
    (s.model a b).R (s.seed b P) f p = s.scale (P.l p) (apRes P.e P.l f p) := by
  have h : apRes P.e P.l f p = pri p P.e (P.l p) (f p) (fderiv ℝ f p) +
      low p P.e (P.l p) (f p) := by
    simp only [apRes, Law.resid, pri, low, apParam]
  symm
  rw [h, s.pri_split, add_right_comm, map_add, normal_split s p a P.e hl]
  simp only [Normal.R, Normal.reg, Normal.arg, model, seed, G]
  rw [map_smul (s.rem ..), map_add (s.scale _) (_ + low ..) (_ • _), map_smul]
  exact add_left_comm ..

lemma flat_scale {L : Pt → ℝ} {f g : Pt → State}
    (hl : CD n L p) (h : Flat n f p)
    (he : g =ᶠ[𝓝 p] fun q => s.scale (L q) (f q)) :
    Flat n g p :=
  ((EqJet.refl (s.cd_scale.comp _ hl)).clm_apply h).congr he
    (.of_forall fun _ => (map_zero _).symm)

end

/-! ## Jet specification -/

public section

variable {p : Pt} {a b : ℝ} {P : Problem} {n : ℕ}

/-- Matching normal jets through order n. -/
@[expose] def Matches (a b : ℝ) (P : Problem) (S : Set Pt) (n : ℕ)
    (f : Pt → State) : Prop :=
  ∀ i ≤ n, EqOn (dn s.normal.v i f) (s.jet a b P i) S

variable {s}
variable {S : Set Pt} {f : Pt → State} {k : ℕ}

lemma Matches.trace (h : s.Matches a b P S n f) : EqOn f (s.trace b P) S :=
  h 0 (Nat.zero_le n)

namespace Valid

variable (h : s.Valid a b P S n)
include h

lemma good (hp : p ∈ S) : (s.trace b P p).Good p.w (P.l p) := by
  cases s
  · exact AxisAt.good (h.face p hp)
  · exact ScriAt.good (h.face p hp)

lemma good_match (he : EqOn f (s.trace b P) S) (hp : p ∈ S) :
    (f p).Good p.w (P.l p) :=
  (he hp).symm ▸ h.good hp

private lemma gauge (hp : p ∈ S) (he : s = scri) :
    p.w = 0 ∧ (s.trace b P p).z p.w 0 = 0 := by
  subst s
  exact ⟨h.slab.face p hp, ScriAt.gauge (h.face p hp)⟩

omit h in
private lemma model_K : (s.model a b).K = s.K := rfl

private lemma valid : (s.model a b).Valid (s.seed b P) S n where
  data :=
    { slab := h.slab
      guard := fun p hp d y => s.cd_G P.e (h.good hp) d y
      z := fun p hp => .fixed (contDiffAt_id.prodMk (contDiffAt_const.prodMk (h.l p hp)))
      tr := fun p hp => .fixed (h.tr p hp)
      ic := fun p hp he => .fixed (h.ic p hp he) }
  det := h.det
  trace p hp := by
    have le : 1 ≤ Normal.need n := by have := Normal.le_need n; omega
    rw [model_K, s.R_eq (h.good hp).1.ne', K_scale,
      show (s.seed b P).tr = s.trace b P from rfl,
      s.intrinsic_K (h.face p hp) ((h.tr p hp).da le), smul_zero]
  symbol p hp d y H hh := by
    rw [model_K] at hh ⊢
    simp only [model, seed]
    exact s.symbol P.e (h.good hp) (h.gauge hp) d y H hh

/-- Normalization preserves flatness. -/
private lemma transfer (hk : k ≤ n) (hp : p ∈ S) :
    Flat k ((s.model a b).R (s.seed b P) f) p ↔ Flat k (apRes P.e P.l f) p := by
  have cl : CD k P.l p := (h.l p hp).lower (by have := Normal.le_need n; omega)
  have ne := (h.good hp).1.ne'
  have he := cl.continuousAt.eventually_ne ne
  constructor
  · intro hr
    refine s.flat_scale (cl.inv ne) hr (he.mono ?_)
    intro q hq
    beta_reduce
    rw [s.R_eq hq]
    exact (s.scale_inverse hq _).symm
  · intro hr
    exact s.flat_scale cl hr (he.mono fun _ hq => s.R_eq hq f)

/-- The generated jets kill the residual. -/
lemma flat (hf : ∀ p ∈ S, CD (n+1) f p) (he : s.Matches a b P S n f)
    (hk : k < n) (hp : p ∈ S) :
    Flat k (apRes P.e P.l f) p :=
  (h.transfer hk.le hp).mp (h.valid.kills hf he hk hp)

/-- Conversely, flat residual with correct trace and corner data determines the jets. -/
lemma matches_of_flat (hf : ∀ p ∈ S, CD (n+1) f p)
    (he : EqOn f (s.trace b P) S)
    (hr : ∀ p ∈ S, Flat n (apRes P.e P.l f) p)
    (hic : ∀ i ≤ n, ∀ p ∈ S, s.tangent.get p = s.start a b →
      dn s.normal.v i f p = dn s.normal.v i (s.other.trace b P) p) :
    s.Matches a b P S n f :=
  h.valid.realizes hf he hic (fun p hp => (h.transfer le_rfl hp).mpr (hr p hp))

end Valid

lemma ReadyAt.jet {T : Test Problem} {cap : ℕ} (r : s.ReadyAt a b T S cap)
    (hc : k + Normal.need n ≤ cap) (hp : p ∈ S) :
    T.At k (fun P => s.jet a b P n) p := by
  have h : (s.model a b).InputAt S T (s.seed b) cap :=
    { slab := r.slab
      guard := fun p hp d y => s.cd_G _ (r.good p hp) d y
      z := fun p hp => Test.At.id.prod ((r.e p hp).prod (r.l p hp))
      tr := r.tr
      ic := r.ic }
  exact h.jet hc hp

end

end Side

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep
