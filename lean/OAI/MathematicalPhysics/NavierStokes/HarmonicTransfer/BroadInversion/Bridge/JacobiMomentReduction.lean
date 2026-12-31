module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Bridge.JacobiAdjoint
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.KernelAndPeriodicPrimitive
import OAI.Analysis.AsymptoticField.Glue

/-! # Jacobi moment reduction -/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BroadInversion.Bridge
open Analysis.AsymptoticField Set Filter Ray
open scoped FastPack

variable [Scale]

/-! ## Lag identity

On a sampled path with nonzero mass, differentiate the
pairing with the adjoint. This reduces moment expressions
to integrals in lag against the force. -/

section Duhamel

open scoped Topology

/-- Larger domain for retarded fields. -/
def earlier : Set PhysPt := {x |
  (x.t ∈ timeTile.dom ∨ x.t < Time.start) ∧
  x.y ∈ yBand.dom ∧ x.q ∈ qBand.dom}

theorem isOpen_earlier : IsOpen earlier :=
  ((timeTile.isOpen.union isOpen_Iio).preimage continuous_fst.fst.fst.fst.fst).inter
    ((yBand.isOpen_dom.preimage continuous_fst.snd).inter
      (qBand.isOpen_dom.preimage continuous_snd))

variable {f : Raw} {x : PhysPt}

open Classical in
def extended (f : Raw) : Raw := fun x => if x ∈ physQ.dom then f x else 0

theorem extended_eq (hx : x ∈ physQ.dom) : extended f x = f x := ite_eq_left hx

theorem Wake.ext_zero (hf : Wake f) (h : x.t ≤ Time.start ∨ x.z ≤ Bs) :
    extended f x = 0 := by
  unfold extended
  split
  · exact hf.silent _ (by assumption) h
  · rfl

theorem Wake.ext_reg (hf : Wake f) : RegularOn (extended f) earlier := by
  obtain ⟨a, ha, ha'⟩ : ∃ a ∈ timeTile.dom, a < Time.start := by
    refine ⟨Time.start - 1, Time.shift Time.start_mem ?_, sub_lt_self _ zero_lt_one⟩
    rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_one, Time.radius]
    tfast
  have j : NearlyInternalOn PhysPt.t earlier := RegularOn.id.fst.fst.fst.fst.fst.ni
  refine regularOn_split isOpen_earlier.uniqueDiffOn j j.continuousOn ha' ?_ ?_
  · exact (RegularOn.const 0).congr fun _ hx => hf.ext_zero (.inl hx.2.le)
  · have h : {x ∈ earlier | a < x.t} ⊆ physQ.dom := by
      rintro x ⟨⟨ht, hy, hq⟩, ha''⟩
      refine ⟨surf_mem.mp ⟨⟨?_, trivial⟩, hy⟩, hq⟩
      exact ht.elim id fun ht => Time.ordConnected.out ha Time.start_mem ⟨ha''.le, ht.le⟩
    exact (hf.reg.mono h).congr fun _ hx => extended_eq (h hx)

namespace Chart
variable {c : Chart} {p : Pt} {θ ψ : 𝓡}

theorem Good.regTau (hc : c.Good) : RegularOn c.tau domain :=
  (hc.regular 0 1 (.inl rfl)).regTau

theorem Good.regTime (hc : c.Good) : RegularOn c.time domain :=
  RegularOn.id.fst.fst.fst.fst.fst.sub (RegularOn.id.snd.mul hc.regTau)

theorem Good.regFoot (hc : c.Good) (θ ψ) : RegularOn (c.foot θ ψ) domain :=
  ((((hc.regTime.prod (RegularOn.id.fst.fst.fst.fst.snd.sub RegularOn.id.snd)).prod
    ((RegularOn.const θ).sub (RegularOn.id.snd.mul hc.regGamma))).prod (.const ψ)).prod
      RegularOn.id.fst.fst.fst.snd).prod hc.regQ

theorem Good.vel (hc : c.Good) (hp : p ∈ domain) : c.tau p ∈ Icc (1 / 5) 3 :=
  (hc.regular 0 1 (.inl rfl)).vel hp

theorem Good.ok (hc : c.Good) (hp : p ∈ domain) :
    c.time p ∈ timeTile.dom ∨ c.time p < Time.start :=
  (le_or_gt Time.start (c.time p)).imp
    (retarded_ok hp.1 hp.2.2.2.2.2 (hc.vel hp)) id

def along (c : Chart) (θ ψ : 𝓡) (f : Raw) (p : Pt) := extended f (c.foot θ ψ p)

def track (c : Chart) (θ ψ : 𝓡) := {p | c.Sampled θ ψ p}

theorem regAlong (hc : c.Good) (hf : Wake f) :
    RegularOn (c.along θ ψ f) (c.track θ ψ) :=
  hf.ext_reg.comp ((hc.regFoot _ _).mono (fun _ hp => hp.active.1)) (fun _ hp =>
    ⟨hc.ok hp.active.1, hp.active.1.2.1, hc.foot_q _ _ _ hp⟩)

theorem along_eq (hc : c.Good) (hp : c.Sampled θ ψ p) (ht : c.time p ∈ timeTile.dom) :
    c.along θ ψ f p = f (c.foot θ ψ p) :=
  extended_eq (hc.seen_sub (hp.seen ht))

theorem along_deriv (hc : c.Good) (hf : Wake f) (hp : c.Sampled θ ψ p)
    (ht : c.time p ∈ timeTile.dom) :
    LagDeriv (c.along θ ψ f) p (-c.w p • c.material f (c.foot θ ψ p)) := by
  have hn := physQ.isOpen.mem_nhds (hc.seen_sub (hp.seen ht))
  have hd := hc.deriv _ _ _ hp ht
  have h := ((hf.reg.regAt hn).diff.hasFDerivAt).comp_hasDerivAt p.d hd
  rw [map_smul] at h
  rw [material, dirDerivWithin, fderivWithin_univ]
  exact h.congr_of_eventuallyEq
    (eventually_of_mem (hd.continuousAt hn) (fun _ hx => extended_eq hx))

/-- Initial sample. -/
structure Start (c : Chart) (θ ψ : 𝓡) (p : Pt) : Prop extends c.Sampled θ ψ p where
  d : p.d = 0

theorem Start.time (h : c.Start θ ψ p) : c.time p ∈ timeTile.dom := by
  rw [Chart.time, h.d, zero_mul, sub_zero]; exact h.active.1.1

theorem Start.foot (hc : c.Good) (h : c.Start θ ψ p) :
    c.foot θ ψ p = here θ ψ p :=
  hc.foot_zero _ _ _ h.toSampled h.d

theorem Start.seen (hc : c.Good) (h : c.Start θ ψ p) :
    here θ ψ p ∈ c.seen :=
  (h.foot hc) ▸ h.toSampled.seen h.time

theorem RepCost.at_start {F R} (hc : c.Good) (h : c.Start θ ψ p)
    (hf : c.RepCost f F R) :
    F (clear p) = f (here θ ψ p) := by
  rw [show clear p = p from Prod.ext rfl h.d.symm,
    ← h.foot hc, hf.eq _ _ _ h.toSampled h.time]

theorem Start.along (hc : c.Good) (h : c.Start θ ψ p) :
    c.along θ ψ f p = f (here θ ψ p) := by
  rw [along_eq hc h.toSampled h.time, h.foot hc]

/-- Validity of a lag kernel as the contribution to the
pairing derivative. -/
structure Feeds (c : Chart) (θ ψ : 𝓡) (y : Lift) (f : Raw) (k : Lift) : Prop where
  vanish : ∀ p ∈ rect, p.z - p.d ≤ Bs → k p = 0
  eq : ∀ p, c.Sampled θ ψ p → c.time p ∈ timeTile.dom →
    k p = (c.w p • y p) * f (c.foot θ ψ p)
  early : ∀ p, c.Sampled θ ψ p → c.time p < Time.start → k p = 0

/-- Data for differentiation. -/
structure Script (a : ℤ) (b : ℚ) (l : System) (g : Raw) (j : ℕ) (A M : ℝ) (c : Chart) where
  good : c.Good
  jacobi : c.Jacobi a b l A
  (m n : Bool → Row)
  (r s x y : Row)
  (R S : Bool → Raw)
  m_rep : ∀ i j, c.RepCost (l.m i j) (m i j) (fun _ => mRate)
  n_rep : ∀ i j, c.RepCost (l.n i j) (n i j) (fun _ => nRate)
  r_rep : ∀ i, c.RepCost (R i) (r i) (fun p => M * c.rRate a j p)
  s_rep : ∀ i, c.RepCost (S i) (s i) (fun p => M * c.sRate a j p)
  eq : EqOn g (fun x => dot R l.w x + dot S l.v x) c.seen
  adj : c.Adjoint a j M m n r s x y

variable {a : ℤ} {b : ℚ} {l : System} {g : Raw} {j : ℕ} {A M : ℝ}

theorem script (hc : c.Good) (hj : c.Jacobi a b l A) (ht : c.Test a l g j M) :
    Nonempty (Script a b l g j A M c) := by
  obtain ⟨R, S, hR, hS, eq⟩ := ht.rows
  choose m hm using hj.m
  choose n hn using hj.n
  choose r hr using hR
  choose s hs using hS
  obtain ⟨x, y, e⟩ := adjoint hc ht.pos.le hm hn hr hs
  exact ⟨hc, hj, m, n, r, s, x, y, R, S, hm, hn, hr, hs, eq, e⟩

private theorem LagAdd {f g : Lift} {z w} (hf : LagDeriv f p z) (hg : LagDeriv g p w) :
    LagDeriv (fun p => f p + g p) p (z + w) :=
  hf.add hg

private theorem LagMul {f g : Lift} {z w} (hf : LagDeriv f p z) (hg : LagDeriv g p w) :
    LagDeriv (fun p => f p * g p) p (z * g p + f p * w) :=
  hf.mul hg

namespace Script

variable (s : Script a b l g j A M c)

def component (θ ψ : 𝓡) (i : Bool) (p : Pt) :=
  s.x i p * c.along θ ψ (l.w i) p + s.y i p * c.along θ ψ (l.v i) p

def test (θ ψ : 𝓡) (p : Pt) :=
  s.component θ ψ false p + s.component θ ψ true p

theorem reg : RegularOn (s.test θ ψ) (c.track θ ψ) := by
  have h : c.track θ ψ ⊆ domain := fun _ hp => hp.active.1
  have hr i : RegularOn (s.component θ ψ i) (c.track θ ψ) :=
    (((s.adj.reg i).mono h).mul (regAlong s.good (s.jacobi.w i))).add
      (((s.adj.cost i).reg.mono h).mul (regAlong s.good (s.jacobi.v i)))
  exact (hr false).add (hr true)

theorem init (hp : c.Start θ ψ p) :
    s.test θ ψ p = c.m p.1 * g (here θ ψ p) := by
  rw [s.eq (hp.seen s.good)]
  simp only [dot, test, component, hp.along s.good,
    fun i => s.adj.x0 i p hp.active.1 hp.d, fun i => s.adj.y0 i p hp.active.1 hp.d,
    launch, fun i => (s.r_rep i).at_start s.good hp, fun i => (s.s_rep i).at_start s.good hp,
    mul_assoc, mul_add]
  exact add_add_add_comm ..

theorem vanish (h : c.time p ≤ Time.start ∨ p.z - p.d ≤ Bs) :
    s.test θ ψ p = 0 := by
  have hw : (c.foot θ ψ p).t ≤ Time.start ∨ (c.foot θ ψ p).z ≤ Bs := h
  simp only [test, component, along,
    fun i => (s.jacobi.w i).ext_zero hw, fun i => (s.jacobi.v i).ext_zero hw,
    mul_zero, add_zero]

theorem deriv_early (hp : p ∈ domain) (h : c.time p < Time.start) :
    LagDeriv (s.test θ ψ) p 0 := by
  apply (hasDerivAt_const p.d (0 : 𝓒)).congr_of_eventuallyEq
  have he := s.good.regTime.ni.continuousOn.continuousAt (isOpen_domain.mem_nhds hp)
  exact ((tendsto_fiber p).eventually (he.eventually (gt_mem_nhds h))).mono
    fun _ hd => s.vanish (.inl hd.le)

variable {k : Row}

theorem deriv (hp : c.Sampled θ ψ p) (hk : ∀ i, c.Feeds θ ψ (s.y i) (l.f i) (k i)) :
    LagDeriv (s.test θ ψ) p (-(k false p + k true p)) := by
  rcases s.good.ok hp.active.1 with ht | ht
  · have hc i := LagAdd
      (LagMul (s.adj.dx i p hp.active.1) (along_deriv s.good (s.jacobi.w i) hp ht))
      (LagMul (s.adj.dy i p hp.active.1) (along_deriv s.good (s.jacobi.v i) hp ht))
    refine Eq.mpr (congrArg (LagDeriv (s.test θ ψ) p) ?_) (LagAdd (hc false) (hc true))
    have hz := hp.seen ht
    simp only [fun i => (hk i).eq p hp ht, along_eq s.good hp ht,
      fun i => s.jacobi.dw i _ hz, fun i => s.jacobi.dv i _ hz,
      dot, act, Pi.add_apply, Pi.mul_apply, fun i j => (s.m_rep i j).eq _ _ _ hp ht,
      fun i j => (s.n_rep i j).eq _ _ _ hp ht,
      Algebra.smul_def, map_neg]
    ring
  · rw [(hk _).early p hp ht, (hk _).early p hp ht, add_zero, neg_zero]
    exact s.deriv_early hp.active.1 ht

theorem duhamel (hp : c.Start θ ψ p) (hz : Bs < p.z)
    (reg : RegularOn (k false + k true) rect)
    (hk : ∀ i, c.Feeds θ ψ (s.y i) (l.f i) (k i)) :
    c.m p.1 * g (here θ ψ p) =
      intervalIntegral 0 dMax (fun d => k false (p.1, d) + k true (p.1, d)) := by
  let D := min dMax (p.z - Bs)
  have hd0 : 0 ≤ D := le_min dMax_pos.le (sub_pos.mpr hz).le
  have hd : D ≤ dMax := min_le_left ..
  obtain ⟨ht, hy, hq, hz', -⟩ := hp.active.1
  have hs d (h : d ∈ uIcc 0 D) : c.Sampled θ ψ (p.1, d) := by
    rw [uIcc_of_le hd0] at h
    have hl := show d ∈ Icc 0 dMax from ⟨h.1, h.2.trans hd⟩
    refine ⟨⟨⟨ht, hy, hq, hz', ?_, Icc_lag hl⟩, hp.active.2⟩, hl, hp.sample⟩
    exact (half_lt_self (by tfast : 0 < Bs)).trans_le
      (le_sub_comm.mp (h.2.trans (min_le_right ..)))
  have hlast : s.test θ ψ (p.1, D) = 0 := by
    apply s.vanish
    rcases le_total dMax (p.z - Bs) with h | h
    · exact .inl (retarded_start ht ((half_le_self dMax_pos.le).trans (le_min le_rfl h))
        (s.good.vel (hs D right_mem_uIcc).active.1).1).le
    · exact .inr (sub_le_comm.mp (le_min h le_rfl))
  let f d := k false (p.1, d) + k true (p.1, d)
  have short : intervalIntegral 0 D f = c.m p.1 * g (here θ ψ p) := by
    have ni : NearlyInternalOn (fun d => -s.test θ ψ (p.1, d)) (uIcc 0 D) :=
      (s.reg.comp (.prod (.const _) .id) (fun d h => hs d h)).neg.ni
    refine (intervalIntegral_eq_sub ni ?_).trans ?_
    · intro d h
      rw [← neg_neg (f d)]
      exact (s.deriv (hs d h) hk).neg.hasDerivWithinAt
    · rw [hlast, show (p.1, 0) = p from Prod.ext rfl hp.d.symm, s.init hp, neg_zero,
        zero_sub, neg_neg]
  change _ = intervalIntegral 0 dMax f
  rw [← short]
  rcases le_total dMax (p.z - Bs) with h | h
  · rw [show D = dMax from min_eq_left h]
  have hr d (hs : d ∈ uIcc 0 dMax) : (p.1, d) ∈ rect := ⟨ht, hy, hq, uIcc_lag hs⟩
  have ni : NearlyInternalOn f (uIcc 0 dMax) :=
    (reg.comp (.prod (.const _) .id) (fun d h => hr d h)).ni
  have hD : D ∈ uIcc 0 dMax := mem_uIcc.mpr (.inl ⟨hd0, hd⟩)
  apply ni.intervalIntegral_extend ordConnected_uIcc left_mem_uIcc hD right_mem_uIcc
  intro d hd'
  have hm := hr d (uIcc_subset_uIcc hD right_mem_uIcc hd')
  rw [uIcc_of_le hd] at hd'
  have hz : p.z - d ≤ Bs := sub_le_comm.mp ((le_min h le_rfl).trans hd'.1)
  dsimp only [f]
  rw [(hk _).vanish _ hm hz, (hk _).vanish _ hm hz, add_zero]

end Script

end Chart

end Duhamel

/-! ## Phase lift and endpoint averaging

Represent density-weighted expressions on each contributing
phase by a periodic kernel in an independent phase variable.
If the *total* physical expression is regular, one can
replace physical phases by phase averages under speed integration.
Individual physical terms need not be regular. -/

section Phase

abbrev Slice := 𝓡 × 𝓡 → 𝓒
abbrev stripe := qBand.dom ×ˢ (univ : Set 𝓡)
abbrev qI := uIcc qBand.lo qBand.hi
abbrev phiI := uIcc 0 (2 * cpi)

def circle (F : Slice) (q : 𝓡) := intervalIntegral 0 (2 * cpi) (fun φ => F (q, φ))

/-- Speed integral with independent phase average. -/
def mean (F : Slice) :=
  (2 * cpi)⁻¹ • intervalIntegral qBand.lo qBand.hi (circle F)

variable {F G : Slice}

theorem mean_nil (h : ∀ p ∈ stripe, F p = 0) : mean F = 0 := by
  rw [mean, intervalIntegral_eq_zero_of_uIcc, smul_zero]
  exact fun _ hq => intervalIntegral_eq_zero_of_uIcc (fun _ _ => h _ ⟨qBand.uIcc_dom hq, trivial⟩)

theorem rowNI (hf : NearlyInternalOn F stripe) {q} (hq : q ∈ qI) :
    NearlyInternalOn (fun φ => F (q, φ)) phiI :=
  hf.comp (.prod (.const _) .id) (fun _ _ => ⟨qBand.uIcc_dom hq, trivial⟩)

theorem circleNI (hf : NearlyInternalOn F stripe) : NearlyInternalOn (circle F) qI :=
  NearlyInternalOn.intervalIntegral_const (hf.mono (fun _ hp => ⟨qBand.uIcc_dom hp.1, trivial⟩))

theorem mean_add (hf : NearlyInternalOn F stripe) (hg : NearlyInternalOn G stripe) :
    mean (F + G) = mean F + mean G := by
  have h : EqOn (circle (F + G)) (fun q => circle F q + circle G q) qI :=
    fun _ hq => intervalIntegral_add (rowNI hf hq) (rowNI hg hq)
  unfold mean
  rw [intervalIntegral_congr h, intervalIntegral_add (circleNI hf) (circleNI hg), smul_add]

theorem mean_mul (hf : NearlyInternalOn F stripe) (z : 𝓒) :
    mean (fun p => z * F p) = z * mean F := by
  have h : EqOn (circle (fun p => z * F p)) (fun q => z * circle F q) qI :=
    fun _ hq => intervalIntegral_const_mul (rowNI hf hq) z
  unfold mean
  rw [intervalIntegral_congr h, intervalIntegral_const_mul (circleNI hf), mul_smul_comm]

/-! ### Slices at fixed spacetime-radius point -/

abbrev stem (s : Surf) (p : 𝓡 × 𝓡) : Base := ((s, p.1), p.2)
abbrev head (s : Surf) (p : 𝓡 × 𝓡) : Pt := (stem s p, 0)
def qCap (z : 𝓡) := {v : 𝓡 × 𝓡 | ‖v.1‖ ≤ ‖z‖⁻¹ ∧ v.2 = 0}

theorem isOpen_stripe : IsOpen stripe := qBand.isOpen_dom.prod isOpen_univ

theorem head_half {s p} (hs : s ∈ ySlab.dom) (hp : p ∈ stripe) (hz : Bs / 2 < s.1.2) :
    head s p ∈ domain :=
  ⟨hs.1.1, hs.2, hp.1, hz, hz.trans_le (sub_zero _).symm.le, zero_lag⟩

theorem head_mem {s p} (hs : s ∈ ySlab.dom) (hz : Bs < s.1.2) (hp : p ∈ stripe) :
    head s p ∈ domain :=
  head_half hs hp ((half_lt_self (by tfast)).trans hz)

theorem close {q} (hq : q ∈ qBand.dom) {v} (hv : ‖v‖ = 1) :
    ‖q - v‖ = ‖q⁻¹ - v⁻¹‖ := by
  have ne := norm_pos_iff.mp (hv.symm ▸ zero_lt_one : 0 < ‖v‖)
  rw [norm_sub_rev q⁻¹, inv_sub_inv ne (qBand.ne hq), norm_div, norm_mul, hv,
    norm_of_mem_qBand hq, one_mul, div_one]

theorem close_one {q} (hq : q ∈ qBand.dom) :
    ‖q - 1‖ = ‖q⁻¹ - 1‖ := by rw [close hq norm_one, inv_one]

theorem close_two {q} (hq : q ∈ qBand.dom) :
    ‖q - 2‖ = ‖q⁻¹ - 1 / 2‖ := by rw [close hq (norm_ofNat_col 2), one_div]

abbrev Plume := YPt → Slice

def center (F : Plume) (y : YPt) := mean (F y)

namespace Chart

variable {c : Chart} {s : Surf}

theorem Good.band (hc : c.Good) {p} (hp : p ∈ c.active) :
    ‖p.q - 1‖ ≤ slack / ‖B‖ ∨ ‖p.q - 2‖ ≤ slack / ‖B‖ := by
  have hq := hp.1.2.2.1
  rw [close_one hq, close_two hq]
  obtain ⟨_, rfl | rfl, h⟩ := hc.model 0 p hp
  · exact .inl h.band
  · exact .inr h.band

structure Mist (c : Chart) (s : Surf) (F : Slice) : Prop where
  reg : RegularOn F stripe
  per : ∀ q ∈ qBand.dom, Function.Periodic (fun φ => F (q, φ)) (2 * cpi)
  off : ∀ p ∈ stripe, c.m (stem s p) = 0 → F p = 0
  jet : Bs < s.1.2 → ∃ M, ∀ p ∈ stripe, JetBound (qCap s.1.2) F p M

theorem Mist.add (hf : c.Mist s F) (hg : c.Mist s G) : c.Mist s (F + G) where
  reg := hf.reg.add hg.reg
  per q hq φ := congrArg₂ (· + ·) (hf.per q hq φ) (hg.per q hq φ)
  off p hp hm := by rw [Pi.add_apply, hf.off p hp hm, hg.off p hp hm, add_zero]
  jet hz := by
    obtain ⟨_, hf'⟩ := hf.jet hz
    obtain ⟨_, hg'⟩ := hg.jet hz
    exact ⟨_, fun _ hp => (hf' _ hp).add (hg' _ hp)⟩

theorem Mist.mul (hf : c.Mist s F) (z : 𝓒) : c.Mist s (fun p => z * F p) where
  reg := (RegularOn.const z).mul hf.reg
  per q hq φ := congrArg (z * ·) (hf.per q hq φ)
  off p hp hm := by rw [hf.off p hp hm, mul_zero]
  jet hz := by
    obtain ⟨_, hf'⟩ := hf.jet hz
    exact ⟨_, fun _ hp => (JetBound.const z).mul (hf' _ hp)⟩

theorem Mist.transfer (hc : c.Good) (hF : c.Mist s F)
    (θ ψ : 𝓡) (hs : s ∈ ySlab.dom) (hz : Bs < s.1.2)
    {f : 𝓡 → 𝓒} (hf : NearlyInternalOn f qBand.dom)
    (he : ∀ q ∈ qBand.dom, ∀ φ, c.sample (place s θ ψ q) φ → f q = F (q, φ)) :
    intervalIntegral qBand.lo qBand.hi f = mean F := by
  obtain ⟨_, hj⟩ := hF.jet hz
  have hz' := (half_lt_self (by tfast : 0 < Bs)).trans hz
  have hn : 1 < ‖s.1.2‖ := lt_of_lt_of_le (by tfast) (Bs_le hz')
  rw [mean, ← intervalIntegral_smul (circleNI hF.reg.ni)]
  refine local_phase_average (inv_pos.mpr (zero_lt_one.trans hn))
    (inv_lt_one_of_one_lt₀ hn) hf hF.reg hF.per
    (fun _ hq _ => hj _ ⟨hq, trivial⟩) ?_ ?_
  · intro q hq φ hne
    have hp : (q, φ) ∈ stripe := ⟨hq, trivial⟩
    have ha : head s (q, φ) ∈ c.active :=
      ⟨head_mem hs hz hp, fun hm => hne (hF.off _ hp hm)⟩
    have hlt : slack / ‖B‖ < 1 := by tfast
    exact (hc.band ha).imp (·.trans_lt hlt) (·.trans_lt hlt)
  · intro q hq
    obtain ⟨a, b, hb, he'⟩ := hc.slope s hs.1.1 hz' hs.2 θ ψ q hq
    exact ⟨a, b, by simpa using hb, fun _ hq' h => he _ hq' _ (he' _ hq' h)⟩

end Chart

end Phase

/-! ## Energy bookkeeping for phase averages -/

section Ticket

/-- Energy bound after a fixed number of derivatives.
We use plus with zero derivatives for the direct term,
and minus for the retarded kernel. -/
def Ticket (q : HalfOrder) (j : ℕ) (f : Surf → 𝓒) (M : ℝ) : Prop :=
  FieldOn f ∧ ∀ vs : List Surf, vs.length = j → (∀ v ∈ vs, v ∈ bandCap) →
    BandEnergy q (cds univ vs f) M

variable {q : HalfOrder} {j : ℕ} {M N : ℝ}

namespace Ticket

variable {f g : Surf → 𝓒}

theorem base (hf : BandEnergy q f M) : Ticket q j f M :=
  ⟨hf.toFieldOn, fun _ _ hv => hf.cds hv⟩

theorem mono (hf : Ticket q j f M) (h : M ≤ N) : Ticket q j f N :=
  ⟨hf.1, fun vs hl hv => (hf.2 vs hl hv).mono h⟩

theorem congr (hf : Ticket q j f M) (he : EqOn f g ySlab.dom) : Ticket q j g M :=
  ⟨hf.1.congr he, fun vs hl hv => (hf.2 vs hl hv).congr (fun _ hs =>
      cds_congr_nhds (he.eventuallyEq_of_mem (ySlab.isOpen.mem_nhds hs)) vs)⟩

theorem add (hf : Ticket q j f M) (hg : Ticket q j g M) :
    Ticket q j (fun s => f s + g s) M :=
  ⟨hf.1.add hg.1, fun vs hl hv => ((hf.2 vs hl hv).add (hg.2 vs hl hv)).congr
      (fun _ hs => ((hf.1.localReg hs).cdr.cds_add (hg.1.localReg hs).cdr vs).symm)⟩

end Ticket

structure Bound (a : ℤ) (b : ℚ) (q : HalfOrder) (j : ℕ) (f : YPt → 𝓒) (M : ℝ) : Prop where
  pair : Pair a b f
  ticket : ∀ e, Ticket q j (extract a b f e) M

variable {a : ℤ} {b : ℚ} {c : Chart} {P Q : Plume}

namespace Bound

variable {f g : YPt → 𝓒}

theorem congr (hf : Bound a b q j f M) (he : EqOn f g physY.dom) :
    Bound a b q j g M :=
  ⟨hf.pair.congr he, fun e => (hf.ticket e).congr (extract_congr a b e he)⟩

theorem add (hf : Bound a b q j f M) (hg : Bound a b q j g M) :
    Bound a b q j (fun y => f y + g y) M where
  pair := hf.pair.add hg.pair
  ticket e := by
    rw [extract_add]
    exact (hf.ticket e).add (hg.ticket e)

theorem single (a b e) {u} (hu : Ticket q j u M) (h : 0 ≤ M) :
    Bound a b q j (fun y => signed a b e y.θ y.ψ * u y.surf) M := by
  have hp := HasPair.single a b e hu.1
  refine ⟨hp.pair, fun e => Ticket.congr ?_ (hp.eq_extract e)⟩
  split
  · exact hu
  · exact Ticket.base (BandEnergy.zero.mono h)

end Bound

namespace Chart

/-! ### Plumes

Combining averaging, pairing, and energy bookkeeping.
-/

structure Cloud (c : Chart) (a : ℤ) (b : ℚ) (q : HalfOrder) (j : ℕ) (P : Plume) (M : ℝ) : Prop where
  mist : ∀ y : YPt, y ∈ physY.dom → c.Mist y.surf (P y)
  vanish : ∀ y : YPt, y ∈ physY.dom → y.surf.1.2 ≤ Bs → ∀ p ∈ stripe, P y p = 0
  bound : Bound a b q j (center P) M

theorem Cloud.add (hf : c.Cloud a b q j P M) (hg : c.Cloud a b q j Q M) :
    c.Cloud a b q j (P + Q) M where
  mist _ hy := (hf.mist _ hy).add (hg.mist _ hy)
  vanish y hy hz p hp := by
    rw [Pi.add_apply, Pi.add_apply, hf.vanish y hy hz p hp, hg.vanish y hy hz p hp, add_zero]
  bound := (hf.bound.add hg.bound).congr fun _ hy =>
    (mean_add (hf.mist _ hy).reg.ni (hg.mist _ hy).reg.ni).symm

def Award (c : Chart) (a : ℤ) (b : ℚ) (q : HalfOrder) (j : ℕ) (f : Raw) (M : ℝ) : Prop :=
  ∃ P, c.Cloud a b q j P M ∧ ∀ y : YPt, y ∈ physY.dom → Bs < y.surf.1.2 → ∀ p ∈ stripe,
    c.Start y.θ y.ψ (head y.surf p) →
    c.m (stem y.surf p) * f (y, p.1) = P y p

namespace Award
variable {f g : Raw}

theorem congr (hc : c.Good) (hf : c.Award a b q j f M) (he : EqOn f g c.seen) :
    c.Award a b q j g M := by
  obtain ⟨_, hp, eq⟩ := hf
  refine ⟨_, hp, fun y hy hz p hq h => ?_⟩
  have hs : (y, p.1) ∈ c.seen := h.seen hc
  rw [← he hs, eq y hy hz p hq h]

theorem add (hf : c.Award a b q j f M) (hg : c.Award a b q j g M) :
    c.Award a b q j (fun x => f x + g x) M := by
  obtain ⟨_, hu, eu⟩ := hf
  obtain ⟨_, hv, ev⟩ := hg
  refine ⟨_, hu.add hv, fun y hy hz p hp h => ?_⟩
  rw [mul_add, eu y hy hz p hp h, ev y hy hz p hp h]
  rfl

theorem moment (hc : c.Good) (hw : c.Award a b q j f M) (hf : Wake f) :
    Bound a b q j (c.moment f) M := by
  obtain ⟨_, h, eq⟩ := hw
  apply h.bound.congr; symm
  intro y hy
  have hs := surf_mem.mpr hy
  rcases le_or_gt y.surf.1.2 Bs with hz | hz
  · rw [center, mean_nil (h.vanish _ hy hz), Chart.moment]
    apply intervalIntegral_eq_zero_of_uIcc; intro q hq
    rw [hf.silent _ ⟨hy, qBand.uIcc_dom hq⟩ (.inr hz), mul_zero]
  refine (h.mist y hy).transfer hc y.θ y.ψ hs hz
    (((hc.regDens.mul hf.reg).comp (.prod (.const y) .id) (fun _ hq => ⟨hy, hq⟩)).ni) ?_
  intro q hq φ hsam
  have hp : (q, φ) ∈ stripe := ⟨hq, trivial⟩
  have hd := head_mem hs hz hp
  have hm : c.dens (y, q) = c.m (stem y.surf (q, φ)) := hc.dens_eq y.θ y.ψ _ hd hsam
  rw [hm]
  by_cases h0 : c.m (stem y.surf (q, φ)) = 0
  · rw [h0, zero_mul, (h.mist y hy).off _ hp h0]
  exact eq y hy hz _ hp ⟨⟨⟨hd, h0⟩, ⟨le_refl 0, dMax_pos.le⟩, hsam⟩, rfl⟩

end Award
end Chart
end Ticket

end HarmonicTransfer.BroadInversion.Bridge

end

end OAI.MathematicalPhysics.NavierStokes
