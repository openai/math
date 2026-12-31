module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Charge transport: uniqueness, locality, equivariance and Weyl cascade -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ComplexConjugate ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open Filter
open scoped Topology

namespace Trace

variable {L L' : Tilt} {S S' : Beam} {p : Sky} {a e : ℝ}

/-! ### Locality, including dependence on a single cut -/

lemma dot_congrEventually (hL : L =ᶠ[𝓝 p.1] L') (hS : S =ᶠ[𝓝 p] S') :
    dot L S =ᶠ[𝓝 p] dot L' S' := by
  filter_upwards [continuousAt_fst.eventually hL, hS.eventuallyEq_nhds] with q h₁ h₂
  exact dot_congr h₁ h₂

lemma weyl0_congr (hL : L =ᶠ[𝓝 p.1] L') (hS : S =ᶠ[𝓝 p] S') :
    weyl0 L S p = weyl0 L' S' p := by
  rw [weyl0, weyl0, dot_congr hL.eq_of_nhds (dot_congrEventually hL hS)]

lemma weyl1_congr (hL : L =ᶠ[𝓝 p.1] L') (hS : S =ᶠ[𝓝 p] S') :
    weyl1 e L S p = weyl1 e L' S' p := by
  rw [weyl1, weyl1, dz_congr (dot_congrEventually hL hS)]

lemma weyl2_congr (hL : L p.1 = L' p.1) (hS : S =ᶠ[𝓝 p] S') {m m' : ℝ} (h : m = m') :
    weyl2 e L S p m = weyl2 e L' S' p m' := by
  have hz : dz S =ᶠ[𝓝 p] dz S' := hS.eventuallyEq_nhds.mono fun _ => dz_congr
  rw [weyl2, weyl2, h, dot_congr hL hS, dz_congr hz, hS.eq_of_nhds]

lemma emit_congr (e) (hL : L =ᶠ[𝓝 p.1] L') (hS : S =ᶠ[𝓝 p] S') :
    emit e L S p = emit e L' S' p := by
  funext b
  rw [emit, emit, weyl0_congr hL hS, weyl1_congr hL hS,
    weyl2_congr hL.eq_of_nhds hS rfl, tilt_congr hL.eq_of_nhds, hL.eq_of_nhds, hS.eq_of_nhds,
    dot_congr hL.eq_of_nhds hS, dz_congr hS]

lemma flux_congr (hL : L p.1 = L' p.1) (hS : S =ᶠ[𝓝 p] S') : flux L S p = flux L' S' p := by
  rw [flux, flux, tilt_congr hL, dot_congr hL hS]

lemma source_congr {j : ℕ} {a a' b b' : Beam}
    {U : Set Q} (hp : U ∈ 𝓝 p.2) (hL : L p.1 = L' p.1) (hS : S p = S' p)
    (ha : a p = a' p) (hb : ∀ u, u ∈ U → b (p.1,u) = b' (p.1,u)) :
    source e L S j a b p = source e L' S' j a' b' p := by
  have hd : dzBar b p = dzBar b' p := dzBar_congr_angle (eventually_of_mem hp hb)
  have he : b p = b' p := hb _ (mem_of_mem_nhds hp)
  rw [source, source, hd, he, ha, hS, kick, kick, hL, tilt_congr hL]

section Haul
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f₀ g₀ : Q → F} {f g : Sky → F}

lemma haul_congr (h₀ : f₀ p.2 = g₀ p.2) (h : ∀ v ∈ uIcc a p.1, f (v,p.2) = g (v,p.2)) :
    haul a f₀ f p = haul a g₀ g p := by
  rw [haul, haul, h₀, intervalIntegral.integral_congr h]

lemma eq_haul [CompleteSpace F] (h₀ : f₀ p.2 = g (a,p.2))
    (hg : ∀ v ∈ uIcc a p.1, ContDiffAt ℝ 1 g (v,p.2) ∧ dvS g (v,p.2) = f (v,p.2)) :
    g p = haul a f₀ f p := by
  have hd (v) (hv : v ∈ uIcc a p.1) :
      HasDerivAt (fun t => g (t,p.2)) (dvS g (v,p.2)) v :=
    hd_dvS ((hg v hv).1.differentiableAt one_ne_zero)
  have hc : ContinuousOn (fun v => dvS g (v,p.2)) (uIcc a p.1) := by
    intro v hv
    have := (cd_dvS (k := 0) (hg v hv).1).continuousAt
    exact (this.comp (f := fun t => (t,p.2)) (continuousAt_id.prodMk continuousAt_const)
      ).continuousWithinAt
  rw [← haul_congr (f := dvS g) rfl (fun v hv => (hg v hv).2), haul, h₀,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, add_sub_cancel]

lemma dvS_haul [CompleteSpace F] {k : ℕ∞ω} (f₀ : Q → F)
    (hf : ∀ v ∈ uIcc a p.1, ContDiffAt ℝ k f (v,p.2)) :
    dvS (haul a f₀ f) p = f p := by
  have hc (v) (hv : v ∈ uIcc a p.1) : ContDiffAt ℝ 0 (fun t => f (t,p.2)) v :=
    ((hf v hv).of_le bot_le).comp v (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨U,hsub,hU,hp⟩ := mem_nhds_iff.mp
    ((hc _ right_mem_uIcc).eventually (by decide))
  have hi : ContinuousOn (fun t => f (t,p.2)) (uIcc a p.1) :=
    fun v hv => (hc v hv).continuousAt.continuousWithinAt
  have hd := intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    (ContinuousAt.stronglyMeasurableAtFilter hU
      (fun v hv => (show ContDiffAt ℝ 0 _ v from hsub hv).continuousAt) _ hp)
    (hc _ right_mem_uIcc).continuousAt
  exact (hd.const_add (f₀ p.2)).deriv

end Haul

/-! ### Volterra formulation of the laws

This has no differentiability hypotheses and is useful for rescaling
or changing representatives.
-/

def two (e : ℝ) (L : Tilt) (S : Beam) (c : Sky → Bill) (p : Sky) : ℂ :=
  weyl2 e L S p (c p).mass

def fee3 (e : ℝ) (L : Tilt) (S : Beam) (c : Sky → Bill) : Beam :=
  source e L S 2 (weyl1 e L S) (two e L S c)

def fee4 (e : ℝ) (L : Tilt) (S : Beam) (c : Sky → Bill) : Beam :=
  source e L S 3 (two e L S c) (fun q => (c q).third)

structure Funded (e : ℝ) (L : Tilt) (S : Beam) (a : ℝ) (b : Q → Bill) (c : Sky → Bill)
    (p : Sky) : Prop where
  mass : (c p).mass = haul a (fun u => (b u).mass) (flux L S) p
  third : (c p).third = haul a (fun u => (b u).third) (fee3 e L S c) p
  fourth : (c p).fourth = haul a (fun u => (b u).fourth) (fee4 e L S c) p

lemma funded_pay (e L S a b p) : Funded e L S a b (pay e L S a b) p :=
  ⟨rfl,rfl,rfl⟩

variable {b b' : Q → Bill} {c c' : Sky → Bill}

lemma funded_of_laws (hb : b p.2 = c (a,p.2))
    (hc : ∀ v ∈ uIcc a p.1, ContDiffAt ℝ 1 c (v,p.2) ∧ Laws e L S c (v,p.2)) :
    Funded e L S a b c p := by
  constructor
  · exact eq_haul (g := fun q => (c q).mass) (congrArg Bill.mass hb)
      fun v h => ⟨(hc v h).1.fst, (hc v h).2.mass⟩
  · exact eq_haul (g := fun q => (c q).third) (congrArg Bill.third hb)
      fun v h => ⟨(hc v h).1.snd.fst, (hc v h).2.third⟩
  · exact eq_haul (g := fun q => (c q).fourth) (congrArg Bill.fourth hb)
      fun v h => ⟨(hc v h).1.snd.snd, (hc v h).2.fourth⟩

lemma funded_congr {U : Set Q} (hU : IsOpen U) (hp : p.2 ∈ U)
    (hLS : ∀ q : Sky, q.1 ∈ uIcc a p.1 → q.2 ∈ U → L =ᶠ[𝓝 q.1] L' ∧ S =ᶠ[𝓝 q] S')
    (hb : ∀ u ∈ U, b u = b' u)
    (hc : ∀ q, q.1 ∈ uIcc a p.1 → q.2 ∈ U → Funded e L S a b c q)
    (hc' : ∀ q, q.1 ∈ uIcc a p.1 → q.2 ∈ U → Funded e L' S' a b' c' q) : c p = c' p := by
  have hm (q : Sky) (hv : q.1 ∈ uIcc a p.1) (hu : q.2 ∈ U) : (c q).mass = (c' q).mass := by
    rw [(hc q hv hu).mass, (hc' q hv hu).mass]
    refine haul_congr (congrArg Bill.mass (hb _ hu)) fun v h => ?_
    obtain ⟨hl,hs⟩ := hLS (v,q.2) (uIcc_subset_uIcc_left hv h) hu
    exact flux_congr hl.eq_of_nhds hs
  have h2 (q : Sky) (hv : q.1 ∈ uIcc a p.1) (hu : q.2 ∈ U) :
      two e L S c q = two e L' S' c' q :=
    weyl2_congr (hLS q hv hu).1.eq_of_nhds (hLS q hv hu).2 (hm q hv hu)
  have h3 (q : Sky) (hv : q.1 ∈ uIcc a p.1) (hu : q.2 ∈ U) : (c q).third = (c' q).third := by
    rw [(hc q hv hu).third, (hc' q hv hu).third]
    refine haul_congr (congrArg Bill.third (hb _ hu)) fun v h => ?_
    have hx := uIcc_subset_uIcc_left hv h
    obtain ⟨hl,hs⟩ := hLS (v,q.2) hx hu
    unfold fee3
    exact source_congr (hU.mem_nhds hu) hl.eq_of_nhds hs.eq_of_nhds (weyl1_congr hl hs)
      fun u => h2 (v,u) hx
  refine Bill.ext (hm p right_mem_uIcc hp) (h3 p right_mem_uIcc hp) ?_
  rw [(hc p right_mem_uIcc hp).fourth, (hc' p right_mem_uIcc hp).fourth]
  refine haul_congr (congrArg Bill.fourth (hb _ hp)) fun v h => ?_
  obtain ⟨hl,hs⟩ := hLS (v,p.2) h hp
  unfold fee4
  exact source_congr (hU.mem_nhds hp) hl.eq_of_nhds hs.eq_of_nhds (h2 (v,p.2) h hp)
    fun u => h3 (v,u) h

lemma eq_pay_of_funded {U : Set Q} (hU : IsOpen U) (hp : p.2 ∈ U)
    (hc : ∀ q, q.1 ∈ uIcc a p.1 → q.2 ∈ U → Funded e L S a b c q) :
    c p = pay e L S a b p :=
  funded_congr hU hp (fun _ _ _ => ⟨.rfl,.rfl⟩) (fun _ _ => rfl) hc (fun _ _ _ => funded_pay ..)

lemma pay_congr (e) (hp : p.2 ≠ 0)
    (h : ∀ q : Sky, q.1 ∈ uIcc a p.1 → q.2 ≠ 0 → L =ᶠ[𝓝 q.1] L' ∧ S =ᶠ[𝓝 q] S')
    (hb : ∀ u, u ≠ 0 → b u = b' u) :
    pay e L S a b p = pay e L' S' a b' p :=
  funded_congr (isOpen_ne (x := 0)) hp h hb
    (fun _ _ _ => funded_pay ..) (fun _ _ _ => funded_pay ..)

/-- Uniqueness for the laws. -/
lemma recover_pay (hp : p.2 ≠ 0)
    (hc : ∀ q, q.1 ∈ uIcc a p.1 → q.2 ≠ 0 → ContDiffAt ℝ 1 c q ∧ Laws e L S c q)
    (hb : ∀ u, u ≠ 0 → b u = c (a,u)) : c p = pay e L S a b p :=
  eq_pay_of_funded (isOpen_ne (x := 0)) hp fun q hv hu =>
    funded_of_laws (hb _ hu) fun v h => hc (v,q.2) (uIcc_subset_uIcc_left hv h) hu

/-! ### Spin of charges and fields -/

structure Turns (b : Q → Bill) : Prop where
  mass : SpinZero (fun u => (b u).mass)
  third : Spin 1 (fun u => (b u).third)
  fourth : Spin 2 (fun u => (b u).fourth)

lemma Turns.cash (h : Turns b) (hc : ∀ u, u ≠ 0 → ContDiffAt ℝ ∞ b u) : Cash b :=
  ⟨fun {u} => hc u, h.mass, h.third, h.fourth⟩

lemma weight_weyl0 (L : Tilt) (h : Weight 2 S) : Weight (-2) (weyl0 L S) :=
  ((h.dot L).dot L).conj

lemma weight_weyl1 (e L) (h : Weight 2 S) : Weight (-1) (weyl1 e L S) :=
  (h.dot L).dz.conj.const_mul e

lemma weight_weyl2 (e L) (h : Weight 2 S) {m : Sky → ℝ}
    (hm : ∀ v, SpinZero fun u => m (v,u)) :
    Weight 0 (fun p => weyl2 e L S p (m p)) :=
  Weight.add (j := 0)
    (Weight.sub (j := 0) (h.dz.dz.conj.const_mul _) (h.mul (h.dot L).conj))
    (fun v => (hm v).ofReal)

lemma inv_flux (L) (h : Weight 2 S) (v) : SpinZero fun u => flux L S (v,u) := by
  intro d u hd hu
  have ht : tilt L (v,d • u) = tilt L (v,u) := spinZero_tilt L v d u hd hu
  dsimp only [flux]
  rw [ht, (h.dot L).eq v hd hu, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    norm_mul, norm_zpow, norm_rot hd, one_zpow, one_mul]

lemma weight_haul (a) {f₀ : Q → ℂ} {f : Beam} {j : ℤ} (h₀ : Spin j f₀)
    (h : Weight j f) : Weight j (haul a f₀ f) := by
  intro v d u hd hu
  dsimp only [haul]
  simp only [h₀ d u hd hu, h.eq _ hd hu, intervalIntegral.integral_const_mul, mul_add]

lemma weight_source (e L) (h : Weight 2 S) (j : ℕ) {k : ℤ} {a b : Beam}
    (ha : Weight (k-1) a) (hb : Weight k b) : Weight (k+1) (source e L S j a b) := by
  have hw := ((weight_kick e L).const_mul ((j:ℂ)+1)).mul hb
  rw [add_comm] at hw
  have hs := (h.const_mul j).mul ha
  rw [show 2+(k-1) = k+1 by omega] at hs
  have := (weight_tilt L).mul (((hb.dzBar.const_mul e).add hw).sub hs)
  rw [zero_add] at this
  exact this

lemma turns_pay (e L) (h : Weight 2 S) (a) (hb : Cash b) (v) :
    Turns (fun u => pay e L S a b (v,u)) := by
  let c := pay e L S a b
  have hm (v) : SpinZero (fun u => (c (v,u)).mass) := by
    intro d u hd hu
    have h0 : (b (d • u)).mass = (b u).mass := hb.mass d u hd hu
    have hf (v) : flux L S (v,d • u) = flux L S (v,u) := inv_flux L h v d u hd hu
    simp only [c, pay_mass, haul, h0, hf]
  have h2 : Weight 0 (two e L S c) := weight_weyl2 e L h hm
  have h3 : Weight 1 (fun p => (c p).third) :=
    weight_haul a hb.third (weight_source e L h 2 (k := 0) (weight_weyl1 e L h) h2)
  have h4 : Weight 2 (fun p => (c p).fourth) :=
    weight_haul a hb.fourth (weight_source e L h 3 (k := 1) h2 h3)
  exact ⟨hm v, h3 v, h4 v⟩

private lemma spin_ψ {s : Pt → State} (hs : IsEquiv s) (v) (j : ℕ) (hj : j < 5) :
    Spin ((j:ℤ)-2) (fun u => (s (here (v,u))).ψ j) := by
  intro d u hd hu
  have ht : s (here (v,d • u)) = (s (here (v,u))).turn d := hs (here (v,u)) hu d hd
  simp only [ht, State.ψ, dite_eq_left hj]
  rfl

lemma turns_unemit (e L) (h : Weight 2 S) {s : Pt → State} (hs : IsEquiv s) (v) :
    Turns (fun u => unemit e L S (v,u) (s (here (v,u)))) := by
  refine ⟨?_, spin_ψ hs v 3 (by decide), spin_ψ hs v 4 (by decide)⟩
  have h2 := weight_weyl2 e L h (m := fun _ => 0) (fun _ _ _ _ _ => rfl)
  exact (spin_zero_iff.mp (Spin.sub (k := 0) (spin_ψ hs v 2 (by decide)) (h2 v))).comp Complex.re

/-! ### Frame action on the prescribed trace -/

private def join (C H U S : ℂ) (q : ℝ) (r : ℂ) : Conn :=
  ((0, trip 0 (-1) 0), (trip 0 C H, trip U 0 S), q, r)

private lemma join_turn (C H U S : ℂ) (q : ℝ) (r d : ℂ) :
    (join C H U S q r).turn d =
      join (rot d ^ (-2:ℤ) * C) H (rot d ^ (1:ℤ) * U)
        (rot d ^ (2:ℤ) * S) q (rot d ^ (-1:ℤ) * r) := by
  have hz (z : ℂ) : rot d ^ (0:ℤ) * z = z := by rw [zpow_zero, one_mul]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ rfl))
  · funext i
    fin_cases i <;> exact mul_zero _
  · funext i
    fin_cases i
    · exact mul_zero _
    · exact hz _
    · exact mul_zero _
  · funext i
    fin_cases i
    · exact mul_zero _
    · rfl
    · exact hz _
  · funext i
    fin_cases i
    · rfl
    · exact mul_zero _
    · rfl
  · exact congrArg Complex.re (hz q)

private lemma join_spin (v) {C U S r : Beam} {q : Q → ℝ} (H : ℂ)
    (hC : Weight (-2) C) (hU : Weight 1 U) (hS : Weight 2 S)
    (hq : SpinZero q) (hr : Weight (-1) r) {d : ℂ} {u : Q} (hd : d ≠ 0) (hu : u ≠ 0) :
    join (C (v,d • u)) H (U (v,d • u)) (S (v,d • u)) (q (d • u)) (r (v,d • u)) =
      (join (C (v,u)) H (U (v,u)) (S (v,u)) (q u) (r (v,u))).turn d := by
  rw [join_turn, hC.eq _ hd hu, hU.eq _ hd hu, hS.eq _ hd hu, hq d u hd hu, hr.eq _ hd hu]

lemma equiv_emit (e L) (h : Weight 2 S) {c : Sky → Bill} (hc : ∀ v, Turns (fun u => c (v,u))) :
    IsEquiv (fill (fun p => emit e L S p (c p))) := by
  intro p hu d hd
  have hm := weight_weyl2 e L h (m := fun q => (c q).mass) (fun v => (hc v).mass)
  apply Prod.ext
  · exact join_spin p.v ((e:ℂ)^2 / 2) (h.dot L).conj ((weight_tiltray L).const_mul e) h
      ((spinZero_tilt L p.v).comp (fun t => e^2 * ((L p.v).1 - t / 2)))
      (h.dz.conj.const_mul e) hd hu
  · funext i
    fin_cases i
    · exact (weight_weyl0 L h).eq p.v hd hu
    · exact (weight_weyl1 e L h).eq p.v hd hu
    · exact hm.eq p.v hd hu
    · exact (hc p.v).third d p.u hd hu
    · exact (hc p.v).fourth d p.u hd hu

lemma equiv_broadcast (e L a) (h : Weight 2 S) (hb : Cash b) :
    IsEquiv (fill (broadcast e L S a b)) :=
  equiv_emit e L h (turns_pay e L h a hb)

end Trace

/-! ### Weyl cascade

The general source law for the v-derivative specializes, for components one
and two, to calculus identities provided the mass derivative is correct.
For the latter the key fact is the vanishing of the double angular derivative
of the translation lapse.
-/

namespace Trace

def lam (L : Tilt) (p : Sky) : ℂ := tilt L p
def dip (L : Tilt) (p : Sky) : ℂ := dyad p.2 (L p.1).2

/-- The three derivatives needed to check the Bianchi and F equations.
Finite order so we can pass to a neighborhood. -/
structure Ready (L : Tilt) (S : Beam) (p : Sky) : Prop where
  u : p.2 ≠ 0
  pos : 0 < tilt L p
  cdL : ContDiffAt ℝ 3 L p.1
  cdS : ContDiffAt ℝ 3 S p

variable {L : Tilt} {S : Beam} {p : Sky}

lemma ready_of_live {I : Set ℝ} (h : Live L S I) (hv : p.1 ∈ I) (hu : p.2 ≠ 0) :
    Ready L S p :=
  ⟨hu, h.pos hv _ hu, (h.cdL hv).of_le (by decide), (h.cd_S hv hu).of_le (by decide)⟩

lemma dz_lam (L) (hu : p.2 ≠ 0) : dz (lam L) p = conj (dip L p) :=
  dz_tilt L hu

lemma dzBar_lam (L) (hu : p.2 ≠ 0) : dzBar (lam L) p = dip L p :=
  dzBar_tilt L hu

lemma conj_lam (L : Tilt) (p : Sky) : conj (lam L p) = lam L p :=
  Complex.conj_ofReal _

lemma dz_dip (L : Tilt) (hu : p.2 ≠ 0) : dz (dip L) p = (L p.1).1 - lam L p := by
  have h := eth_dyad hu (L p.1).2
  rw [lam, tilt, aim, Complex.ofReal_add, sub_add_eq_sub_sub, sub_self, zero_sub]
  exact h

lemma dzBar_dip (L : Tilt) (hu : p.2 ≠ 0) : dzBar (dip L) p = 0 :=
  ethBar_dyad hu (L p.1).2

/-- Form of the source without division. -/
lemma source_eq (e) (h : tilt L p ≠ 0) (S j a b) :
    source e L S j a b p =
      e * (lam L p * dzBar b p + (j+1:ℂ) * dip L p * b p) -
      lam L p * (j * S p * a p) := by
  have he : lam L p * kick e L p = e * dip L p := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h)
  rw [source, mul_sub, mul_add]
  change lam L p * (e * dzBar b p) + lam L p * ((j+1:ℂ) * kick e L p * b p) - _ = _
  rw [← mul_assoc (lam L p) (_ * kick ..), mul_left_comm (lam L p) (_ + 1), he]
  rw [mul_left_comm (lam L p) (e:ℂ), mul_left_comm (_ + 1) (e:ℂ), mul_assoc, ← mul_add]
  rfl

namespace Ready

variable (h : Ready L S p)
include h

lemma ne : tilt L p ≠ 0 := h.pos.ne'
lemma nz : lam L p ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne
lemma cdt : ContDiffAt ℝ 3 (tilt L) p := contDiffAt_tilt h.cdL h.u

lemma ev : ∀ᶠ q in 𝓝 p, Ready L S q := by
  filter_upwards [continuousAt_snd.eventually_ne h.u,
      h.cdt.continuousAt.eventually (Ioi_mem_nhds h.pos),
      continuousAt_fst.eventually (h.cdL.eventually (by decide)),
      h.cdS.eventually (by decide)] with q u pos c d
  exact ⟨u,pos,c,d⟩

lemma cdLam : ContDiffAt ℝ 3 (lam L) p := cd_ofReal h.cdt
lemma cdDip : ContDiffAt ℝ 3 (dip L) p := cd_tiltray h.cdL h.u

lemma cdDot : ContDiffAt ℝ 2 (dot L S) p :=
  cd_dot h.cdS (h.cdt.of_le (by decide)) h.ne

lemma cdAcc : ContDiffAt ℝ 1 (dot L (dot L S)) p :=
  cd_dot h.cdDot (h.cdt.of_le (by decide)) h.ne

lemma cdDz : ContDiffAt ℝ 2 (dz S) p := cd_dz h.cdS
lemma cdDzDz : ContDiffAt ℝ 1 (dz (dz S)) p := cd_dz h.cdDz
lemma cdDzDot : ContDiffAt ℝ 1 (dz (dot L S)) p := cd_dz h.cdDot

lemma dv (f : Beam) : dvS f p = lam L p * dot L f p := (tilt_mul_dot f h.ne).symm

lemma dLam : DifferentiableAt ℝ (lam L) p := h.cdLam.differentiableAt (by decide)
lemma dDot : DifferentiableAt ℝ (dot L S) p := h.cdDot.differentiableAt (by decide)

lemma dvz_aux {f : Beam} (hf : ContDiffAt ℝ 2 f p) (hd : DifferentiableAt ℝ (dot L f) p) :
    dvS (dz f) p = conj (dip L p) * dot L f p + lam L p * dz (dot L f) p := by
  have he : dvS f =ᶠ[𝓝 p] (fun q => lam L q * dot L f q) := h.ev.mono fun _ h => h.dv f
  rw [dvS_dz hf, dz_congr he, dz_mul h.dLam hd, dz_lam L h.u]

lemma dvz : dvS (dz S) p = conj (dip L p) * dot L S p + lam L p * dz (dot L S) p :=
  h.dvz_aux (h.cdS.of_le (by decide)) h.dDot

lemma dvzz :
    dvS (dz (dz S)) p =
      2 * conj (dip L p) * dz (dot L S) p + lam L p * dz (dz (dot L S)) p := by
  have he : dvS (dz S) =ᶠ[𝓝 p]
      (fun q => conj (dip L q) * dot L S q + lam L q * dz (dot L S) q) :=
    h.ev.mono fun _ h => h.dvz
  have d := (cd_conj h.cdDip).differentiableAt (by decide)
  have z := h.cdDzDot.differentiableAt one_ne_zero
  rw [dvS_dz h.cdDz, dz_congr he,
    dz_add (d.fun_mul h.dDot) (h.dLam.fun_mul z), dz_mul d h.dDot,
    dz_conj, dzBar_dip L h.u, map_zero, zero_mul, zero_add, dz_mul h.dLam z, dz_lam L h.u]
  rw [← add_assoc, ← add_mul, ← two_mul]

lemma first (e) (a : Beam) :
    dvS (weyl1 e L S) p = source e L S 0 a (weyl0 L S) p := by
  rw [source_eq e h.ne]
  unfold weyl0 weyl1
  rw [dvS_const_mul, dvS_conj,
    h.dvz_aux h.cdDot (h.cdAcc.differentiableAt one_ne_zero), dzBar_conj]
  simp only [map_add, map_mul, starRingEnd_self_apply, conj_lam, Nat.cast_zero, zero_add,
    zero_mul, mul_zero, one_mul, sub_zero]
  rw [add_comm]

lemma second_defect (e) {m : Sky → ℝ} (hm : DifferentiableAt ℝ m p) :
    dvS (fun q => weyl2 e L S q (m q)) p =
      source e L S 1 (weyl0 L S) (weyl1 e L S) p + Complex.ofReal (dvS m p) - flux L S p := by
  have d1 : DifferentiableAt ℝ (fun q => (e:ℂ)^2 * conj (dz (dz S) q)) p :=
    ((cd_conj h.cdDzDz).differentiableAt one_ne_zero).const_mul _
  have d := h.cdS.differentiableAt (by decide)
  have d' := (cd_conj h.cdDot).differentiableAt (by decide)
  have dm : DifferentiableAt ℝ (fun q => (m q : ℂ)) p :=
    Complex.ofRealCLM.differentiableAt.comp p hm
  rw [source_eq e h.ne]
  unfold weyl2 weyl1 weyl0
  rw [dvS_add (d1.fun_sub (d.fun_mul d')) dm, dvS_ofReal hm, dvS_sub d1 (d.fun_mul d'),
    dvS_mul d d', dvS_const_mul, dvS_conj, h.dvzz, h.dv S, dvS_conj, h.dv (dot L S),
    dzBar_const_mul, dzBar_conj]
  have hf : (flux L S p : ℂ) = lam L p * (dot L S p * conj (dot L S p)) := by
    rw [Complex.mul_conj, flux, Complex.ofReal_mul]
    rfl
  simp only [hf, map_add, map_mul, map_ofNat, starRingEnd_self_apply, conj_lam, Nat.cast_one]
  ring

lemma second_iff (e) {m : Sky → ℝ} (hm : DifferentiableAt ℝ m p) :
    dvS (fun q => weyl2 e L S q (m q)) p =
      source e L S 1 (weyl0 L S) (weyl1 e L S) p ↔ dvS m p = flux L S p := by
  rw [h.second_defect e hm, sub_eq_iff_eq_add, add_right_inj, Complex.ofReal_inj]

end Ready

def Cascade (e : ℝ) (L : Tilt) (S : Beam) (s : Sky → State) (p : Sky) : Prop :=
  ∀ j, j < 4 → dvS (fun q => (s q).ψ (j+1)) p =
    source e L S j (fun q => (s q).ψ (j-1)) (fun q => (s q).ψ j) p

theorem Ready.cascade_iff (h : Ready L S p) (e) {c : Sky → Bill}
    (hc : DifferentiableAt ℝ c p) :
    Cascade e L S (fun q => emit e L S q (c q)) p ↔ Laws e L S c p := by
  have hm : DifferentiableAt ℝ (fun q => (c q).mass) p := hc.fst
  constructor
  · intro hw
    exact ⟨(h.second_iff e hm).mp (hw 1 (by decide)), hw 2 (by decide), hw 3 (by decide)⟩
  · intro hw j hj
    interval_cases j
    · exact h.first e (weyl0 L S)
    · exact (h.second_iff e hm).mpr hw.mass
    · exact hw.third
    · exact hw.fourth

end Trace

lemma Sound.second {L : Tilt} {S : Beam} {a e : ℝ} {b : Q → Bill} {p : Sky}
    (h : Sound e L S a b p) (hl : Live L S {p.1}) (hu : p.2 ≠ 0) :
    dvS (fun q => (broadcast e L S a b q).ψ 2) p =
      source e L S 1 (weyl0 L S) (weyl1 e L S) p := by
  have hm : DifferentiableAt ℝ (fun q => (pay e L S a b q).mass) p :=
    (h.cdPay.differentiableAt (by decide)).fst
  exact ((Trace.ready_of_live hl rfl hu).second_iff e hm).mpr h.laws.mass

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri
