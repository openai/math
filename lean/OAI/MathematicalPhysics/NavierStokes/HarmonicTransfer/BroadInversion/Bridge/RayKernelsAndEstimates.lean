module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Bridge.Definition
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Bridge.JacobiMomentReduction
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Ray.ClosingRayEstimate
import OAI.Analysis.AsymptoticField.Glue

/-! # Ray kernels and estimates for Jacobi moments -/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.BroadInversion.Bridge
open Analysis.AsymptoticField Set Filter Ray
open scoped FastPack

variable [Scale]

/-! ## Lag kernels with phase average estimates

Linearity lets us build both kernels and estimates from
single-mode ray terms. We also need regularity and coarse
speed derivative bounds, to justify the phase average. -/

section Kernel

abbrev Kernel := 𝓡 → 𝓡 → Lift

abbrev dI := uIcc 0 dMax

abbrev run (s : Surf) (p : 𝓡 × 𝓡) (d : 𝓡) : Pt :=
  (stem s p, d)

theorem run_mem {s p d} (hs : s ∈ ySlab.dom) (hp : p ∈ stripe) (hd : d ∈ dI) :
    run s p d ∈ rect :=
  ⟨hs.1.1, hs.2, hp.1, uIcc_lag hd⟩

/-- Lag integral as phase slice. -/
def sampleCI (f : Lift) (s : Surf) : Slice :=
  fun p => intervalIntegral 0 dMax (fun d => f (run s p d))

variable {f : Lift} {s : Surf}

theorem runNI (hf : RegularOn f rect) (hs : s ∈ ySlab.dom) {p} (hp : p ∈ stripe) :
    NearlyInternalOn (fun d => f (run s p d)) dI :=
  (hf.comp (.prod (.const _) .id) (fun _ hd => run_mem hs hp hd)).ni

theorem runReg (hf : RegularOn f rect) (hs : s ∈ ySlab.dom) :
    RegularOn (fun z => f (run s z.1 z.2)) (stripe ×ˢ dI) :=
  hf.comp ((((RegularOn.const s).prod RegularOn.id.fst.fst).prod RegularOn.id.fst.snd).prod
    RegularOn.id.snd) (fun _ hz => run_mem hs hz.1 hz.2)

theorem runJet {p d Q A} (hf : JetBound Q f (run s p d) A) :
    JetBound {v | run v.1 v.2 0 ∈ Q} (fun v => f (run v.1 v.2 d)) (s, p) A := by
  let L : Surf × (𝓡 × 𝓡) →L[𝓡] Base :=
    (ContinuousLinearEquiv.prodAssoc ..).symm.toContinuousLinearMap
  have h : JetBound {v | (v, 0) ∈ Q} (fun v => f (v, d)) (L (s, p)) A :=
    hf.left (fun _ hv => hv)
  exact h.comp_linear L (fun _ hv => hv)

namespace Chart

/-- A ray kernel with phase estimates. -/
def Wash (c : Chart) (a : ℤ) (b : ℚ) (j : ℕ) (k : Kernel) (M : ℝ) : Prop :=
  (∀ θ ψ, RegularOn (k θ ψ) rect) ∧
  ∃ P, c.Cloud a b .minus j P M ∧
    ∀ y : YPt, y ∈ physY.dom → EqOn (sampleCI (k y.θ y.ψ) y.surf) (P y) stripe

variable {c : Chart} {a : ℤ} {b : ℚ} {j : ℕ} {M : ℝ} {k l : Kernel}

theorem Wash.add (hk : c.Wash a b j k M) (hl : c.Wash a b j l M) :
    c.Wash a b j (k + l) M := by
  obtain ⟨rk, P, hp, ep⟩ := hk
  obtain ⟨rl, Q, hq, eq⟩ := hl
  refine ⟨fun θ ψ => (rk θ ψ).add (rl θ ψ), _, hp.add hq, ?_⟩
  intro y hy p h
  have hs := surf_mem.mpr hy
  change _ = P y p + Q y p
  rw [← ep y hy h, ← eq y hy h]
  exact intervalIntegral_add (runNI (rk _ _) hs h) (runNI (rl _ _) hs h)

/-- Lifted ray kernel with lag moment estimate for a fixed sign. -/
structure Drop (c : Chart) (j : ℕ) (f : Lift) (M : ℝ) : Prop where
  reg : RegularOn f rect
  per : ∀ p ∈ rect, f (rotate p) = f p
  off : ∀ p ∈ rect, c.m p.1 = 0 → f p = 0
  vanish : ∀ p ∈ rect, p.z - p.d ≤ Bs → f p = 0
  jet : ∃ A, ∀ p ∈ rect, JetBound (rawCap p.z) f p A
  ticket : Ticket .minus j (fun s => mean (sampleCI f s)) M

theorem Drop.mist (hf : c.Drop j f M) (hs : s ∈ ySlab.dom) :
    c.Mist s (sampleCI f s) where
  reg := RegularOn.intervalIntegral_const_open (runReg hf.reg hs) isOpen_stripe
  per q hq φ := intervalIntegral_congr
    (fun d hd => hf.per (run s (q, φ) d) (run_mem hs ⟨hq, trivial⟩ hd))
  off _ hp hm := intervalIntegral_eq_zero_of_uIcc (fun _ hd => hf.off _ (run_mem hs hp hd) hm)
  jet _ := by
    obtain ⟨A, h⟩ := hf.jet
    refine ⟨_, fun p hp => JetBound.ci (runReg hf.reg hs) isOpen_stripe hp (fun d hd =>
      (runJet (A := A) (h _ (run_mem hs hp hd))).right ?_)⟩
    intro v hv
    have hz : ‖(0 : 𝓡)‖ ≤ 1 := by simp
    exact ⟨hz, hz, rfl, hv.1, hv.2, rfl⟩

theorem Drop.wash (a b e) (hf : c.Drop j f M) (hM : 0 ≤ M) :
    c.Wash a b j (fun θ ψ p => signed a b e θ ψ * f p) M := by
  refine ⟨fun _ _ => (RegularOn.const _).mul hf.reg,
    (fun y p => signed a b e y.θ y.ψ * sampleCI f y.surf p),
    ⟨fun _ hy => (hf.mist (surf_mem.mpr hy)).mul _, ?_,
      (Bound.single a b e hf.ticket hM).congr (fun _ hy =>
        (mean_mul (hf.mist (surf_mem.mpr hy)).reg.ni _).symm)⟩,
    fun _ hy _ hp => intervalIntegral_const_mul (runNI hf.reg (surf_mem.mpr hy) hp) _⟩
  intro y hy hz p hp
  have he : sampleCI f y.surf p = 0 := by
    refine intervalIntegral_eq_zero_of_uIcc (fun d hd =>
      hf.vanish _ (run_mem (surf_mem.mpr hy) hp hd) ?_)
    have hd' : 0 ≤ d := ((uIcc_of_le dMax_pos.le) ▸ hd : d ∈ Icc 0 dMax).1
    exact (sub_le_self _ hd').trans hz
  rw [he, mul_zero]

/-! ### Load: kernel for a forcing term -/

def Load (c : Chart) (a : ℤ) (b : ℚ) (j : ℕ) (y : Lift) (u : Raw) (M : ℝ) : Prop :=
  ∃ k, c.Wash a b j k M ∧ ∀ θ ψ, c.Feeds θ ψ y u (k θ ψ)

variable {u v : Raw} {y : Lift}

theorem Load.add (hu : c.Load a b j y u M) (hv : c.Load a b j y v M) :
    c.Load a b j y (fun x => u x + v x) M := by
  obtain ⟨k, hk, hu⟩ := hu
  obtain ⟨l, hl, hv⟩ := hv
  refine ⟨_, hk.add hl, fun θ ψ => ?_⟩
  specialize hu θ ψ
  specialize hv θ ψ
  have addz {x y : 𝓒} (hx : x = 0) (hy : y = 0) : x + y = 0 := by rw [hx, hy, add_zero]
  exact {
    vanish := fun p hp hz => addz (hu.vanish p hp hz) (hv.vanish p hp hz)
    eq := fun p hp ht => (congrArg₂ (· + ·) (hu.eq p hp ht) (hv.eq p hp ht)).trans (mul_add ..).symm
    early := fun p hp ht => addz (hu.early p hp ht) (hv.early p hp ht)
  }

theorem Load.congr (hu : c.Load a b j y u M) (he : EqOn u v c.seen) :
    c.Load a b j y v M :=
  let ⟨_, hk, h⟩ := hu
  ⟨_, hk, fun θ ψ => { h θ ψ with
    eq := fun p hp ht => by rw [← he (hp.seen ht), (h θ ψ).eq p hp ht] }⟩

theorem Script.award {l : System} {g A N} (s : Script a b l g j A N c)
    (h : ∀ i, c.Load a b j (s.y i) (l.f i) M) :
    c.Award a b .minus j g M := by
  choose k w h using h
  obtain ⟨reg, P, hp, he⟩ := (w false).add (w true)
  refine ⟨P, hp, ?_⟩
  intro y hy hz p hp' hs
  rw [← he y hy hp']
  exact s.duhamel hs hz (k := fun i => k i y.θ y.ψ) (reg y.θ y.ψ) (fun i => h i _ _)

end Chart

end Kernel

/-! ## Retarded Jacobi estimate from the ray estimate

In each kernel we split between the two speed bands,
as the ray estimate takes an individual reference speed.
For a single forcing atom use the plus input (scaled),
extended by zero.  Lag-dependent amplitude consists of the
adjoint times the force coefficient and reciprocal velocity.
Mode oscillations along the backward ray are exactly the
ray kernel wave factor times the endpoint mode. -/

section Retarded

namespace Chart

variable {c : Chart} {a : ℤ} {j : ℕ} {p : Pt}

/-! ### Band split -/

def speed (i : Bool) : 𝓡 := if i then 1 / 2 else 1

def mask (i : Bool) (p : Pt) : 𝓡 :=
  let v := cstep (-4 + 3 * p.q)
  if i then v else 1 - v

theorem mask_add (p : Pt) : mask false p + mask true p = 1 :=
  sub_add_cancel _ _

theorem mask_regular (i) : Regular (mask i) := by
  have h := ((RegularOn.const (-4 : 𝓡)).add
    ((RegularOn.const 3).mul (RegularOn.id (S := (univ : Set Pt))).fst.fst.snd)).cstep
  cases i
  · exact (RegularOn.const 1).sub h
  · exact h

theorem mask_jet (i p) : JetBound (cap p) (mask i) p 1 := by
  let L : Pt →L[𝓡] 𝓡 := (3 : 𝓡) • ((ContinuousLinearMap.snd ..).comp
    ((ContinuousLinearMap.fst ..).comp (.fst ..)))
  have m : MapsTo L (cap p) {z | ‖z‖ ≤ 1} := by
    intro v hv
    change ‖3 * v.q‖ ≤ 1
    rw [norm_mul, norm_ofNat_col, one_mul]
    exact hv.2.2.2.1.trans (by tfast)
  have h := JetBound.comp_affine (x := p) (-4) L (cjet_cstep _) m
  cases i
  · exact ((JetBound.const 1).sub h).mono (by simp)
  · exact h

theorem speed_model (hc : c.Good) (a) (hp : p ∈ c.active) {i}
    (hm : mask i p ≠ 0) :
    (c.geom a (speed i)).Local p (c.eff a p) := by
  have hq := hp.1.2.2.1
  have ht : slack / ‖B‖ < ‖(1 / 3 : 𝓡)‖ := by tfast
  obtain ⟨_, rfl | rfl, h⟩ := hc.model a p hp
  · cases i
    · exact h
    · have hn := ((close_one hq).le.trans h.band).trans_lt ht
      have hz := col_lt (by norm_num) hn
      exact (hm (cstep_zero_of_nonpos (by linarith only [hz]))).elim
  · cases i
    · have hn := ((close_two hq).le.trans h.band).trans_lt ht
      rw [norm_sub_rev] at hn
      have hz := col_lt (by norm_num) hn
      exact (hm (sub_eq_zero.mpr (cstep_one_of_one_le (by linarith only [hz])).symm)).elim
    · exact h

def freight (c : Chart) (a : ℤ) (j : ℕ) (p : Pt) :=
  size j p.d (c.eff a p)

/-- Kernel with phase/spin alteration from moving the endpoints by lag. -/
def song (c : Chart) (a : ℤ) (α : Lift) (f : Surf → 𝓒) (p : Pt) :=
  α p * wave (p.d * (-(a : 𝓡) * c.gamma p)) *
    f ((c.time p, p.z - p.d), p.y)

variable {α : Lift} {f : Surf → 𝓒}

theorem song_vanish (hv : Vanishes f) (hp : p ∈ rect) (hz : p.z - p.d ≤ Bs) :
    c.song a α f p = 0 := by
  rw [song, hv ((c.time p, p.z - p.d), p.y) hp.2.1 (.inr hz), mul_zero]

theorem song_per (hc : c.Good) (ha : Periodic α) (hp : p ∈ domain) :
    c.song a α f (rotate p) = c.song a α f p := by
  rw [song, song, ha p hp, hc.perGamma p hp, time, time, hc.perTau p hp]

theorem drop_mask (hc : c.Good) (hj : j ≤ 2)
    (ha : c.Cost α (c.freight a j)) {C D} (hf : Plus f C) (hv : Vanishes f)
    (hd : Real.exp (-0.02) * C ≤ D) (i) :
    c.Drop j (c.song a (fun p => mask i p • α p) f) D := by
  let β p := mask i p • α p
  let k : Data := ⟨c.geom a (speed i), β⟩
  have per : Periodic β := fun p hp => congrArg (mask i p • ·) (ha.per p hp)
  have off p (hp : p ∈ domain) (hm : c.m p.1 = 0) : β p = 0 :=
    by unfold β; rw [ha.off p hp hm, smul_zero]
  have hk : k.Good j := by
    have hs : speed i = 1 ∨ speed i = 1 / 2 := by cases i <;> simp [speed]
    refine ⟨hj, hc.regular _ _ hs, ((mask_regular i).mono (subset_univ _)).smul ha.reg, ?_⟩
    intro p hp hn
    change β p ≠ 0 at hn
    have hp' : p ∈ c.active := ⟨hp, fun hm => hn (off p hp hm)⟩
    have hm : mask i p ≠ 0 := fun he => hn (by unfold β; rw [he, zero_smul])
    have h := (mask_jet i p).smul_one_left (ha.jet p hp')
    exact ⟨_, speed_model hc a hp' hm, h.mono_set (ray_cap_sub hp)⟩
  have pe (p) (hp : p ∈ rect) : c.song a β f (rotate p) = c.song a β f p := by
    rcases le_or_gt (p.z - p.d) Bs with hz | hz
    · have hp' : rotate p ∈ rect := hp
      rw [song_vanish hv hp' hz, song_vanish hv hp hz]
    · exact song_per hc per (domain_of_past_z hp (Bs_gap.trans hz))
  have hp : k.periodic f := fun s q d h φ => pe (((s, q), φ), d) h
  have ht : Ticket .minus j (k.moment f) (Real.exp (-0.02) * C) :=
    hk.estimate hf hv hp
  refine ⟨Data.reg_integrand hk.geom hk.reg hf.toFieldOn hv, pe, ?_,
    fun _ hp => song_vanish hv hp, hk.jet_raw hf.toFieldOn hv, ht.mono hd⟩
  intro p hp hm
  change k.integrand f p = 0
  by_contra h
  obtain ⟨h, ne, -⟩ := Data.support_integrand hv hp h
  exact ne (off p h hm)

variable {b : ℚ} {e : Bool}

theorem song_wash (hc : c.Good) (hj : j ≤ 2)
    (ha : c.Cost α (c.freight (sign e a) j)) {C D} (hf : Plus f C) (hv : Vanishes f)
    (hd : Real.exp (-0.02) * C ≤ D) (hd' : 0 ≤ D) :
    c.Wash a b j (fun θ ψ p => signed a b e θ ψ * c.song (sign e a) α f p) D := by
  let k (i : Bool) : Kernel := fun θ ψ p =>
    signed a b e θ ψ * c.song (sign e a) (fun p => mask i p • α p) f p
  have he : (fun θ ψ p => signed a b e θ ψ * c.song (sign e a) α f p) = k false + k true := by
    funext θ ψ p
    simp only [k, song, Pi.add_apply, ← mul_add, ← add_mul, ← add_smul, mask_add, one_smul]
  rw [he]
  have h i : c.Wash a b j (k i) D := (drop_mask hc hj ha hf hv hd i).wash a b e hd'
  exact (h false).add (h true)

variable {A M : ℝ}

theorem wash_adj (hc : c.Good) (hj : j ≤ 2) (hM : 0 < M) (hA : 0 < A)
    (ha : c.Cost α (fun p => c.bill a j M p * A)) (hf : Plus f 1) (hv : Vanishes f) :
    c.Wash a b j (fun θ ψ p => signed a b e θ ψ * c.song (sign e a) α f p) (gain * A * M) := by
  obtain ⟨z, hz, hz'⟩ := exists_unit (mul_pos hA hM)
  let β p := z⁻¹ * α p
  have hb : c.Cost β (c.freight (sign e a) j) := by
    refine (ha.cmul z⁻¹).mono (fun p hp => ?_)
    have he : c.eff (sign e a) p = c.eff a p := by cases e <;> simp [eff, sign]
    rw [norm_inv, hz', freight, he, inv_mul_le_iff₀ (mul_pos hA hM), mul_assoc, mul_comm _ A]
    exact mul_le_mul_of_nonneg_left (bill_size hc hM.le hp) hA.le
  have he : c.song (sign e a) α f = c.song (sign e a) β (fun s => z * f s) := by
    funext p
    unfold song β
    field_simp
  rw [he]
  refine song_wash hc hj hb (hf.const_mul z) ?_ ?_ ?_
  · intro s hs h; dsimp only; rw [hv s hs h, mul_zero]
  · rw [mul_one, hz', mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold gain; tfast) (mul_pos hA hM).le
  · unfold gain; positivity

/-! ### Kernel for each source -/

theorem mode_path (c : Chart) (a b e θ ψ) (p : Pt) :
    signed a b e (c.foot θ ψ p).θ (c.foot θ ψ p).ψ =
      signed a b e θ ψ * wave (p.d * (-((sign e a : ℤ) : 𝓡) * c.gamma p)) := by
  change signed a b e (θ - p.d * c.gamma p) ψ = _
  rw [signed, mode, mode, ← wave_add]
  congr 1; ring

theorem load_atom (hc : c.Good) (hj : j ≤ 2) (hM : 0 < M) (hA : 0 < A)
    (e : Bool) {y k} (hy : c.Cost y (c.bill a j M))
    (hk : c.Modest k (fun _ => A)) (hf : Plus f 1) (hs : Silent f) :
    c.Load a b j y (fun x => k x * signed a b e x.θ x.ψ * f x.surf) (gain * A * M) := by
  classical
  obtain ⟨K, hK⟩ := hk
  let g s := if s ∈ ySlab.dom then f s else 0
  have hg : Plus g 1 := hf.congr (fun _ hx => (ite_eq_left hx).symm)
  have hv : Vanishes g := by
    intro s _ h
    unfold g
    split
    · exact hs s (by assumption) h
    · rfl
  have hw := wash_adj (b := b) (e := e) hc hj hM hA ((hy.weight hc).mul_rep hK) hg hv
  refine ⟨_, hw, fun θ ψ => ⟨?_, ?_, ?_⟩⟩
  · intro p hp hz; rw [song_vanish hv hp hz, mul_zero]
  · intro p hp ht
    have he : g ((c.time p, p.z - p.d), p.y) = f (c.foot θ ψ p).surf :=
      ite_eq_left (show ((c.time p, p.z - p.d), p.y) ∈ ySlab.dom from
        ⟨⟨ht, trivial⟩, hp.active.1.2.1⟩)
    rw [song, Pi.mul_apply, weight, hK.eq _ _ _ hp ht, mode_path, he]
    ac_rfl
  · intro p hp ht
    rw [song, hv ((c.time p, p.z - p.d), p.y) hp.active.1.2.1 (.inl ht.le), mul_zero, mul_zero]

theorem load (hc : c.Good) (hj : j ≤ 2) (hM : 0 < M) (hA : 0 < A)
    {y f} (hy : c.Cost y (c.bill a j M)) (hf : c.Span a b (fun _ => A) f) :
    c.Load a b j y f (gain * A * M) := by
  induction hf with
  | atom e hk hf hs =>
    exact load_atom hc hj hM hA e hy hk hf hs
  | add _ _ ih ij => exact ih.add ij
  | congr _ e ih => exact ih.congr e

theorem retarded (hc : c.Good) {l g} (hj : c.Jacobi a b l A) (ht : c.Test a l g j M) :
    c.Award a b .minus j g (gain * A * M) :=
  let ⟨s⟩ := script hc hj ht
  s.award (fun i => load hc ht.le ht.pos hj.pos (s.adj.cost i) (hj.force i))

end Chart

end Retarded

/-! ## Ribbon mean estimate

Bounds on speed integrals. The support in two narrow
speed bands refunds the speed localization cost B
in the lifted mass. -/

section Ribbon

def transCap : Set Surf :=
  baseCap ×ˢ {v | ‖v‖ ≤ slack⁻¹}

theorem band_sub : bandCap ⊆ transCap := by
  intro v hv
  exact ⟨hv.1, by rw [show v.2 = 0 from hv.2]; exact (show ‖(0 : 𝓡)‖ ≤ slack⁻¹ by tfast)⟩

theorem toFactor {f} {M} (hm : 0 ≤ M) (hf : RegularOn f ySlab.dom)
    (hj : ∀ s ∈ ySlab.dom, JetBound transCap f s M) :
    Factor f (slack * M) where
  reg := hf
  jet := ⟨_, fun _ hs => (hj _ hs).mono_set band_sub⟩
  value _ hs := (hj _ hs).norm.trans (le_mul_of_one_le_left hm (by tfast))
  dy s hs := by
    rw [mul_comm]
    exact ((hj s hs).dirDerivWithin_of_cost _ (by tfast)
      (fun _ hn => by simp [transCap, baseCap, hn])).norm

abbrev nearBand (q : 𝓡) :=
  ‖q - 1‖ ≤ slack / ‖B‖ ∨ ‖q - 2‖ ≤ slack / ‖B‖

theorem narrow {f : Surf → 𝓡 → 𝓒} {M} (hm : 0 ≤ M)
    (hf : RegularOn (fun p => f p.1 p.2) (ySlab.dom ×ˢ qBand.dom))
    (ho : ∀ s ∈ ySlab.dom, ∀ q ∈ qI, ¬nearBand q → f s q = 0)
    {s} (hs : s ∈ ySlab.dom)
    (hj : ∀ q ∈ qI, JetBound transCap (fun s => f s q) s M) :
    JetBound transCap (fun s => intervalIntegral qBand.lo qBand.hi (f s)) s (slack / ‖B‖ * M) := by
  have H : RegularOn (fun p => f p.1 p.2) (ySlab.dom ×ˢ qI) :=
    hf.mono fun _ h => ⟨h.1, qBand.uIcc_dom h.2⟩
  have hs' := ySlab.isOpen.mem_nhds hs
  refine ⟨(H.intervalIntegral_const_open ySlab.isOpen).regAt hs', fun vs hv => ?_⟩
  rw [H.cds_intervalIntegral_const_open ySlab.isOpen hs]
  apply norm_intervalIntegral_le_of_centers _ {1, 2}
  · intro q hq
    have hpow : 0 ≤ slack / ‖B‖ := by tfast
    by_cases h : nearBand q
    · rcases h with h | h
      · exact ⟨1, by simp, mul_le_mul h ((hj q hq).bound vs hv) (norm_nonneg _) hpow⟩
      · exact ⟨2, by simp, mul_le_mul h ((hj q hq).bound vs hv) (norm_nonneg _) hpow⟩
    · refine ⟨1, by simp, ?_⟩
      rw [cds_zero_near (eventually_of_mem hs' (fun _ hs => ho _ hs q hq h)), norm_zero, mul_zero]
      exact mul_nonneg hpow hm
  · have hOpen := ySlab.isOpen.prod qBand.isOpen_dom
    have hreg := hf.cds_univ hOpen (vs.map fun v => (v, 0))
    have hm q (hq : q ∈ qI) : (s, q) ∈ ySlab.dom ×ˢ qBand.dom :=
      ⟨hs, qBand.uIcc_dom hq⟩
    exact ((hreg.comp (.prod (.const _) .id) (fun _ hq => hm _ hq)).congr
      (fun _ hq => (hf.regAt (hOpen.mem_nhds (hm _ hq))).cds_left vs)).ni

structure Ribbon (F : Surf → Slice) (M : ℝ) : Prop where
  reg : RegularOn (fun p => F p.1 p.2) (ySlab.dom ×ˢ stripe)
  band : ∀ s ∈ ySlab.dom, ∀ p ∈ stripe, F s p ≠ 0 → nearBand p.1
  jet : ∀ s ∈ ySlab.dom, ∀ p ∈ stripe, JetBound transCap (fun s => F s p) s M

namespace Ribbon
variable {F : Surf → Slice} {M : ℝ}

theorem reg_circle (hf : Ribbon F M) :
    RegularOn (fun p => circle (F p.1) p.2) (ySlab.dom ×ˢ qBand.dom) :=
  RegularOn.intervalIntegral_const_open
    (hf.reg.comp (RegularOn.id.fst.fst.prod (RegularOn.id.fst.snd.prod RegularOn.id.snd))
      (fun _ hp => ⟨hp.1.1, hp.1.2, trivial⟩))
    (ySlab.isOpen.prod qBand.isOpen_dom)

theorem factor (hf : Ribbon F M) (hm : 0 ≤ M) :
    Factor (fun s => mean (F s)) (slack * (slack / ‖B‖ * M)) := by
  refine toFactor (mul_nonneg (by tfast) hm) ?_ (fun s hs => ?_)
  · exact (RegularOn.const _).smul (RegularOn.intervalIntegral_const_open (hf.reg_circle.mono
      (fun _ h => ⟨h.1, qBand.uIcc_dom h.2⟩)) ySlab.isOpen)
  · refine ((JetBound.const _).smul (narrow hm hf.reg_circle ?_ hs ?_)).mono
      (by rw [norm_inv, norm_two_mul_cpi, inv_one, one_mul])
    · intro t ht q hq h
      exact intervalIntegral_eq_zero_of_uIcc (fun φ _ => of_not_not fun he => h
        (hf.band t ht (q, φ) ⟨qBand.uIcc_dom hq, trivial⟩ he))
    · intro q hq
      have h φ : (q, φ) ∈ stripe := ⟨qBand.uIcc_dom hq, trivial⟩
      exact (JetBound.ci (f := fun t φ => F t (q, φ))
        (hf.reg.comp (RegularOn.id.fst.prod ((RegularOn.const q).prod RegularOn.id.snd))
          (fun _ hp => ⟨hp.1, h _⟩))
        ySlab.isOpen hs (fun _ _ => hf.jet s hs _ (h _))).mono
          (by rw [sub_zero, norm_two_mul_cpi, one_mul])

end Ribbon

end Ribbon

/-! ## Direct term estimate

An atom evaluated directly, without Duhamel. The input field
itself factors out of both integrals, so we only need to
check a multiplier estimate for a mass-weighted coefficient. -/

section Direct

namespace Chart

def clip (s : Surf) : 𝓡 := cstep (1 - Bs + s.1.2)

/-- Coefficient evaluated at the endpoint (mass already included).
The clip lets us extend across the axial edge of the chart. -/
def stripeCoeff (α : Lift) (s : Surf) : Slice := fun p =>
  clip s • α (head s p)

variable {s : Surf} {p : 𝓡 × 𝓡} {α : Lift}

theorem half_lt_sub : Bs / 2 < Bs - 1 := by
  exact lt_sub_iff_add_lt.mpr Bs_gap

theorem stripeCoeff_zero (hz : s.1.2 < Bs - 1) : stripeCoeff α s p = 0 := by
  rw [stripeCoeff, clip, cstep_zero_of_nonpos (by linarith only [hz]), zero_smul]

theorem stripeCoeff_eq (hz : Bs < s.1.2) : stripeCoeff α s p = α (head s p) := by
  rw [stripeCoeff, clip, cstep_one_of_one_le (by linarith only [hz]), one_smul]

theorem clip_regular : Regular clip :=
  ((RegularOn.const _).add RegularOn.id.fst.snd).cstep

theorem clip_jet (s) : JetBound transCap clip s 1 := by
  refine JetBound.comp_affine (x := s) (g := cstep) (1 - Bs)
    ((ContinuousLinearMap.snd ..).comp (.fst ..)) (cjet_cstep _) ?_
  intro v hv
  exact (le_max_right ..).trans (show ‖v.1‖ ≤ 1 from hv.1)

variable {c : Chart} {M : ℝ}

namespace Cost

theorem active_endpoint (h : c.Cost α (fun _ => M))
    (hs : s ∈ ySlab.dom) (hp : p ∈ stripe) (hn : stripeCoeff α s p ≠ 0) :
    head s p ∈ c.active := by
  have hz : Bs - 1 ≤ s.1.2 := le_of_not_gt fun hz => hn (stripeCoeff_zero hz)
  have hd := head_half hs hp (half_lt_sub.trans_le hz)
  exact ⟨hd, fun hm => hn (by rw [stripeCoeff, h.off _ hd hm, smul_zero])⟩

theorem reg_endpoint (h : c.Cost α (fun _ => M)) :
    RegularOn (fun p => stripeCoeff α p.1 p.2) (ySlab.dom ×ˢ stripe) := by
  have j : NearlyInternalOn (fun p => p.1.1.2)
    (ySlab.dom ×ˢ stripe) := NearlyInternalOn.id.fst.fst.snd
  refine regularOn_split
    (ySlab.isOpen.prod isOpen_stripe).uniqueDiffOn j j.continuousOn half_lt_sub ?_ ?_
  · exact (RegularOn.const 0).congr fun _ hp => stripeCoeff_zero hp.2
  · exact (clip_regular.after RegularOn.id.fst).smul
      (h.reg.comp
        (((RegularOn.id.fst.prod RegularOn.id.snd.fst).prod RegularOn.id.snd.snd).prod (.const 0))
        (fun _ hp => head_half hp.1.1 hp.1.2 hp.2))

theorem jet_s (h : c.Cost α (fun _ => M)) (ha : head s p ∈ c.active) :
    JetBound transCap (fun s => stripeCoeff α s p) s M := by
  refine (clip_jet s).smul_one_left ((runJet (h.jet _ ha)).left ?_)
  have h1 : 1 ≤ zWidth (head s p).z / slack :=
    (one_le_div (by tfast)).mpr (le_trans (by tfast) (zWidth_large ha.1))
  have h0 := zero_cap ha.1
  intro v hv
  exact ⟨(le_max_left ..).trans ((show ‖v.1‖ ≤ 1 from hv.1).trans h1),
    (le_max_right ..).trans ((show ‖v.1‖ ≤ 1 from hv.1).trans h1),
    hv.2, h0.2.2.2⟩

theorem ribbon (hc : c.Good) (h : c.Cost α (fun _ => M)) (hm : 0 ≤ M) :
    Ribbon (stripeCoeff α) M where
  reg := h.reg_endpoint
  band _ hs _ hp hn := hc.band (h.active_endpoint hs hp hn)
  jet _ hs p hp := by
    have hn := ySlab.isOpen.mem_nhds hs
    have hr := h.reg_endpoint.comp (.prod .id (.const p))
      (fun _ (hx : _ ∈ ySlab.dom) => ⟨hx, hp⟩)
    exact (hr.regAt hn).cjet_of_nonzero hm (eventually_of_mem hn fun _ hx hne =>
      h.jet_s (h.active_endpoint hx hp hne))

theorem jet_q (h : c.Cost α (fun _ => M)) (ha : head s p ∈ c.active)
    (hz : Bs < s.1.2) :
    JetBound (qCap s.1.2) (stripeCoeff α s) p M := by
  rw [show stripeCoeff α s = fun p => α (run s p 0)
    from funext (fun _ => stripeCoeff_eq hz)]
  refine (runJet (h.jet _ ha)).right ?_
  intro v hv
  obtain ⟨z1, z2, z3, -, z5, z6⟩ := zero_cap ha.1
  refine ⟨z1, z2, z3, hv.1.trans (inv_anti₀ ?_ ?_), ?_, z6⟩
  · tfast
  · exact le_trans (by tfast) (Bs_le ((half_lt_self (by tfast)).trans hz))
  · change ‖v.2‖ ≤ _
    rw [hv.2]; exact z5

theorem mist (h : c.Cost α (fun _ => M)) (hm : 0 ≤ M) (hs : s ∈ ySlab.dom) :
    c.Mist s (stripeCoeff α s) := by
  have hr :=
    h.reg_endpoint.comp (.prod (.const s) .id) (fun _ (hp : _ ∈ stripe) => ⟨hs, hp⟩)
  refine ⟨hr, ?_, fun _ hp hz => of_not_not fun he =>
    (h.active_endpoint hs hp he).2 hz, fun hz => ⟨M, fun p hp => ?_⟩⟩
  · intro q hq φ
    rcases lt_or_ge s.1.2 (Bs - 1) with hz | hz
    · dsimp only; rw [stripeCoeff_zero hz, stripeCoeff_zero hz]
    · have hp := head_half hs (p := (q, φ)) ⟨hq, trivial⟩ (half_lt_sub.trans_le hz)
      exact congrArg (clip s • ·) (h.per _ hp)
  · have hn := isOpen_stripe.mem_nhds hp
    exact (hr.regAt hn).cjet_of_nonzero hm (eventually_of_mem hn fun _ hx hne =>
      h.jet_q (h.active_endpoint hs hx hne) hz)

end Cost

variable {a : ℤ} {b : ℚ} {k : Raw} {f : Surf → 𝓒}

theorem direct_atom (hc : c.Good) (hm : 0 ≤ M)
    (e : Bool) (hk : c.Modest k (fun _ => M)) (hf : Plus f 1) (hs : Silent f) :
    c.Award a b .plus 0 (fun x => k x * signed a b e x.θ x.ψ * f x.surf) (directRate * M) := by
  obtain ⟨K, hK⟩ := hk
  let α : Lift := fun p => c.m p.1 * K p
  have h : c.Cost α (fun _ => mass * M) := hc.cost.mul_rep hK
  have h0 := mul_nonneg mass_nn hm
  let g s := mean (stripeCoeff α s) * f s
  have hg : Ticket .plus 0 g (directRate * M) := by
    apply Ticket.base
    apply (((h.ribbon hc h0).factor h0).timesPlus hf).mono
    rw [mul_one, ← mul_assoc _ mass, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold mass directRate; tfast) hm
  have hb := Bound.single a b e hg (mul_nonneg (by unfold directRate; tfast) hm)
  refine ⟨fun y p => signed a b e y.θ y.ψ * f y.surf * stripeCoeff α y.surf p,
    ⟨fun _ hy => (h.mist h0 (surf_mem.mpr hy)).mul _, ?_, hb.congr ?_⟩,
    ?_⟩
  · intro y hy hz p _
    rw [hs _ (surf_mem.mpr hy) (.inr hz), mul_zero, zero_mul]
  · intro y hy
    rw [center, mean_mul (h.mist h0 (surf_mem.mpr hy)).reg.ni]
    unfold g
    ac_rfl
  · intro y hy hz p hp head
    have he : K (Bridge.head y.surf p) = k (y, p.1) := hK.at_start hc head
    dsimp only
    rw [stripeCoeff_eq hz]
    change c.m _ * (k _ * signed a b e y.θ y.ψ * f y.surf) =
      _ * (c.m (stem y.surf p) * K (Bridge.head _ _))
    rw [he]
    ac_rfl

theorem direct (hc : c.Good) (hm : 0 ≤ M) (hk : c.Span a b (fun _ => M) k) :
    c.Award a b .plus 0 k (directRate * M) := by
  induction hk with
  | atom e hk hf hs => exact direct_atom hc hm e hk hf hs
  | add _ _ ih ij => exact ih.add ij
  | congr _ e ih => exact ih.congr hc e

end Chart

end Direct

/-! ## Conclusion -/

variable {c : Chart} {a : ℤ} {b : ℚ} {f : Raw} {M : ℝ}

/-- Direct moment of a force-type expression (no retarded response). -/
public theorem direct (hc : c.Good) (hm : 0 ≤ M) (hw : Wake f)
    (hf : c.Span a b (fun _ => M) f) :
    Pair a b (c.moment f) ∧
    ∀ e, Plus (extract a b (c.moment f) e) (directRate * M) :=
  let h := (Chart.direct hc hm hf).moment hc hw
  ⟨h.pair, fun e => (h.ticket e).2 [] rfl (by simp)⟩

/-- Moments of the Jacobi response. -/
public theorem estimate {l : Chart.System} {A : ℝ} {j : ℕ}
    (hc : c.Good) (hj : c.Jacobi a b l A) (hw : Wake f) (ht : c.Test a l f j M) :
    Pair a b (c.moment f) ∧
    ∀ e (vs : List Surf), vs.length = j → (∀ v ∈ vs, v ∈ bandCap) →
      Minus (cds univ vs (extract a b (c.moment f) e)) (gain * A * M) :=
  let h := (Chart.retarded hc hj ht).moment hc hw
  ⟨h.pair, fun e => (h.ticket e).2⟩

end HarmonicTransfer.BroadInversion.Bridge

end

end OAI.MathematicalPhysics.NavierStokes
