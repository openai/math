module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj.Tail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMSpacesCylAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj

open scoped Names

open_stabilization_methods

/-!
# Cabins: cylinder reduction and graph reassembly
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Adj

open SmoothBranching.Ultra Filter Set
open Complex (I)
open scoped Topology ContDiff RealInnerProductSpace
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances.Elementwise SmoothBranching.Rig.Adj.Speed

sb_fix_matrix

open SmoothBranching.Rig.Zoom SmoothBranching.Rig.Spaces SmoothBranching.Cyl SmoothBranching.Render SmoothBranching.Micro SmoothBranching.Gauge MeasureTheory

/-- Both atlases. -/
structure Cabin extends Setup where
  softA : Hy (X4 → ℝ)
  softF : Hy Exit.Symbol
  hardA : Hy (X4 → ℝ)
  hardF : Hy Exit.Symbol
  hardW : Hy (X4 → ℝ)

namespace Cabin

def mild (d : Cabin) : Atlas := ⟨d.toSetup, .mild, 1, d.softA, d.softF⟩
def wild (d : Cabin) : Atlas := ⟨d.toSetup, .wild, d.hardW, d.hardA, d.hardF⟩

def metField (d : Cabin) : Hy Coeff := met d.ref

def G (d : Cabin) : Hy (ℤ → Coeff) := torMet d.metField
def W (d : Cabin) : Hy (ℤ → Weight) := fun i => (d.wild.atIndex i).W
def M (d : Cabin) : Hy (ℤ → Adj.Op) := fun i => (d.mild.atIndex i).P
def P (d : Cabin) : Hy (ℤ → Adj.Op) := fun i => (d.wild.atIndex i).P

def D (d : Cabin) : Hy (ℤ → Adj.Op) := fun i => gap (d.P i) (d.M i)

abbrev χ (d : Cabin) (w : Hy (ℝ → ℝ)) : Hy (Gauge Vec) := Spaces.X d.metField w

end Cabin

section
variable [Zoom] [Depth]

structure Secure (d : Cabin) : Prop where
  mildOK : Valid d.mild
  wildOK : Valid d.wild
  change : Changes d.toSetup

structure Sail (d : Cabin) (z : Hy Sheets) : Prop extends Secure d, Weak d.toSetup z

variable {d : Cabin}

lemma World.sails {d : Setup} (h : World d) (hc : Changes d) {z : Hy Sheets} (hz : Weak d z) :
    ∃ c : Cabin, c.toSetup = d ∧ Sail c z := by
  obtain ⟨a, f, ha⟩ := h.mild
  obtain ⟨w, a', f', ha', ht⟩ := h.wild
  exact ⟨⟨d, a, f, a', f', w⟩, rfl, ⟨⟨h, ha, fun _ => .of_forall rfl, fun e => by cases e⟩,
    ⟨h, ha', fun e => (by cases e), fun _ => ht⟩, hc⟩, hz⟩

namespace Secure

variable (h : Secure d)
include h

lemma world : World d.toSetup := h.mildOK.toWorld

lemma base : GoodMetric d.metField := h.world.base
lemma pos : Ev (0 < d.p) := h.world.pos
lemma cycle : Ev (Echo d.p d.metField) :=
  h.world.echo.mono fun e => fun x => congrArg EAlg.mat (e.1 x)

variable (i : Hy ℤ)
lemma mild : Sound .mild (d.mild.atIndex i) := h.mildOK.sound i
lemma wild : Sound .wild (d.wild.atIndex i) := h.wildOK.sound i

variable [Early]
lemma good : GoodTor (d.G i) := h.base.torMet_good i
lemma inv : Macro (d.G i)⁻¹ := h.base.macroInv i
lemma hull : Hull (d.M i) :=
  ⟨fun l => ⟨.of_forall (tPer_wrapFun (raw _ _ _)), fun x n => ((h.mild i).base_c l x n).mono_budget mac_subp⟩⟩

variable [Slow] [Gravity.API]

lemma chart : Chart (d.mild.atIndex i) (d.G i) :=
  ⟨h.mild i, h.mildOK.gravity i, h.hull i, h.good i, h.inv i, .of_forall fun _ hx =>
    torMet_eq d.metField i (ring_mono (by norm_num) (by norm_num) hx)⟩

lemma safe : SafeGap d.toSetup (d.G i) (d.D i) := by
  have g := h.wildOK.gravity i
  refine ⟨h.change.charged g (h.mildOK.gravity i), h.inv i, ?_⟩
  filter_upwards [g, (h.wild i).P_cd, (h.hull i).mobile] with _ g q a
  exact (g.toSolid.mobile (fun l => (q l).of_le (by decide))).gap a

end Secure

end

lemma testPair_smul (p : ℕ) (a : ℝ) (z u : Sheets) :
    testPair p (a • z) u = a * testPair p z u := by
  rw [testPair, testPair, ← smul_eq_mul, ← pInt_smul]
  congr 1
  ext x
  simp only [Pi.smul_apply, smul_dotProduct, Finset.smul_sum]

lemma mix_smul (a : ℝ) (z : Sheets) : mix (a • z) = a • mix z := by
  funext x
  rw [Pi.smul_apply, mix, mix, smul_add, smul_comm a]
  simp

lemma Z_smul (a : ℝ) (z : Sheets) (i : ℤ) : Z (a • z) i = a • Z z i := by
  rw [Z, Z, mix_smul, map_smul]

lemma NiceTest.mem {z p a} (h : NiceTest p a z) (hp : 0 < p) (n : ℕ) :
    (cdGauge n).mem (mix z) := by
  have g := h.twist.cd_mem hp (k := n) (fun i => (h.cd i).of_le (by exact_mod_cast le_top (α := ℕ∞)))
  obtain ⟨_, b⟩ := g 0
  obtain ⟨_, c⟩ := g 1
  exact ⟨_, (cdGauge_valid n).add (CdBall.clm_comp b inc) (CdBall.clm_comp c (I • inc))⟩

variable {d : Cabin} {z : Hy Sheets}

namespace Sail

variable [Zoom] [Depth] (h : Sail d z)
include h

lemma scale {a : Hy ℝ} (ha : a ≲[poly] 1) : Sail d (a • z) where
  toSecure := h.toSecure
  cd := h.cd.mono fun g i => (g i).const_smul _
  twist := h.twist.mono fun g => g.smul _
  bound i := (x_ok.smul ha (h.bound i)).trans (by ugrow [])
  low v hv hc := by simp only [testPair_smul]; ugrow [ha, h.low v hv hc]
  lin v hv hx hh := by simp only [testPair_smul]; ugrow [ha, h.lin v hv hx hh]

lemma nice : Ev (NiceTest d.p d.twist z) :=
  (h.cd.and h.twist).mono fun e => ⟨e.1, e.2⟩

lemma fine : Fine (mix z) :=
  fun n => (h.nice.and h.pos).mono fun e => e.1.mem e.2 n

lemma firm (i : Hy ℤ) : Ev (Firm (Z z i)) := h.nice.mono fun g => g.firm i

lemma ok (i : Hy ℤ) : Ev (FieldOK (Z z i)) := (h.firm i).mono Firm.ok

lemma polyX : mix z ≲g[poly, d.χ (d.w 6)⁻¹] 1 :=
  x_ok.add ((h.bound 0).xClm inc) ((h.bound 1).xClm (I • inc))

end Sail

lemma ring_zero : 0 ∉ ringSet := fun h => ring_ne h rfl

lemma tuck_support {η} (h : TestMask η) (v : Hy Vec) (i : Hy ℤ) :
    Ev (∀ j, Function.support (recenter i (tuck i η v j)) ⊆ ringSet) := by
  apply Eventually.of_forall
  intro _ j
  rw [tuck, recenter_patch, sub_self]
  intro x hx
  refine interior_subset (h.supp (subset_tsupport _ ?_))
  exact left_ne_zero_of_smul (show η x • sheet j v x ≠ 0 from by
    simpa [Function.mem_support, patch_apply] using hx)

variable {i : Hy ℤ} {v : Hy Vec} {k A : Hy ℝ} {w : Hy (ℝ → ℝ)}

section
variable [Zoom] [Depth]

namespace Secure

variable (h : Secure d) {η : X4 → ℝ}
include h

lemma offerTest (hm : TestMask η) (hv : Ev (ContDiff ℝ ∞ v)) :
    Test d.toSetup (offer d.p d.twist i η v) := by
  have g : Ev (NiceTest d.p d.twist (offer d.p d.twist i η v)) :=
    (h.pos.and hv).mono fun e => offer_test e.1 hm e.2
  exact ⟨g.mono NiceTest.cd, g.mono NiceTest.twist⟩

lemma N1 : Ev (1 ≤ d.N) := h.world.hw

variable [Early] [Slow]
omit [Slow] in
lemma moderate (c : ℝ) : Moderate (d.w c) :=
  Moderate.wt (r_pos.mono le_of_lt) (h.N1.mono (le_trans zero_le_one)) _ _ _

variable [CylAPI]

lemma offerH (hm : TestMask η) (mw : Moderate w) {s : ℝ}
    (hv : v ≲g[poly, Ht s w] 1) (j : Fin 2) :
    offer d.p d.twist i η v j ≲g[poly, H s w] 1 :=
  h_twist Spaces.ring_compact ring_zero i (tuck_support hm v i) h.pos _ (fun j =>
    ((spaces subp_poly).h_bridge mw).patch hm (hv.htClm (partMap j))) j

lemma offerX (hm : TestMask η) (mw : Moderate w)
    (hv : v ≲g[poly, Xt (d.G i)⁻¹ w] 1) (j : Fin 2) :
    offer d.p d.twist i η v j ≲g[poly, Spaces.X d.metField w] 1 :=
  x_twist Spaces.ring_compact ring_zero i (tuck_support hm v i) h.pos _ h.cycle (fun j =>
    ((spaces subp_poly).x_bridge h.base mw).patch hm (hv.xtClm (partMap j))) j

end Secure

variable [TorAPI]

omit [Depth] in
lemma band_ht {C : ℝ} (hc : 1 ≤ C) (hk : Ev (1 ≤ k)) (hv : Ev (Band C k v))
    (mw : Moderate w) (s : ℝ) :
    v ≲g[subp, Ht s w] k^s * w k * mass 1 v := by
  apply (tor.ht_band_iff hk hc hv mw).mpr
  apply (Mass.plain (hv.mono Spaces.Band.ok)).mpr
  have hp : Ev (0 < k^s) := hk.mono fun h => Real.rpow_pos_of_pos (by positivity) _
  ugrow [hp, mw.pos hk]

namespace Sail

variable [Early] [Slow] [CylAPI] (h : Sail d z)
include h

lemma main_test [Gravity.API] (hk : Ev (1 ≤ k))
    (hv : Packet (d.G i) 64 k A v)
    (hx : d.w 0 k * A ≲[poly] 1)
    (hh : √k * d.w 4 k * mass 1 v ≲[poly] 1) :
    tp v ((d.P i).run (Z z i)) ≺[poly] 1 := by
  have xx : v ≲g[subp, Xt (d.G i)⁻¹ (d.w 0)] d.w 0 k * A :=
    (tor.xt_band_iff (h.inv i) hk (by norm_num) hv.band (h.moderate _)).mpr
      (hv.graph.trans (by ugrow [(h.moderate 0).pos hk]))
  simp only [Real.sqrt_eq_rpow] at hh
  have ht := band_ht (by norm_num) hk hv.band (h.moderate 4) (1/2)
  have m := inner_cut.testMask
  have g := h.lin _ (h.offerTest (i:=i) m (hv.band.mono Band.smooth))
    (h.offerX m (h.moderate 0) ((xx.mono subp_poly).trans hx))
    (h.offerH m (h.moderate 4) ((ht.mono subp_poly).trans hh))
  obtain ⟨_, hb, _⟩ := h.world.block.bound 2
  have e : Ev (tp v ((d.P i).run (Z z i)) =
      testPair d.p z (fun j => lin d.g d.B (offer d.p d.twist i innerMask v j))) := by
    filter_upwards [h.pos, h.nice, hv.firm, h.wildOK.good, h.world.metricCd, hb, h.world.echo,
      h.wildOK.gravity i] with _ p z v g m b e h
    exact pair_lin p z v g m b.isCd e.2.1 e.2.2 h
  ugrow [e, g]

lemma low_test (i : Hy ℤ) (hk : Ev (1 ≤ k)) (lo : k ≲[poly] 1)
    (hv : Ev (Band 3 k v)) (hm : mass 1 v ≲[poly] 1) :
    tp (Z z i) v ≺[poly] 1 := by
  have m := outerOpp_test
  have g := h.low _ (h.offerTest (i:=i) m (hv.mono Band.smooth)) (fun n j => by
    apply (spaces subp_poly).h_cd (s:=((n+3 : ℕ) : ℝ)) _ (by push_cast; linarith)
    apply h.offerH m Moderate.one _ j
    apply ((band_ht (by norm_num) hk hv Moderate.one _).mono subp_poly).trans
    have t := lo.pow (n+3)
    simp only [one_pow] at t
    simp only [Pi.one_apply, Real.rpow_natCast]
    ugrow [t, hm])
  have e : Ev (tp (Z z i) v = testPair d.p z (offer d.p d.twist i outerOpp v)) := by
    filter_upwards [h.pos, h.nice, hv] with _ p z v
    exact pair_low p z v.firm
  ugrow [e, g]

end Sail
end

section
variable [Zoom] [Depth] [Early]

abbrev T : Hy (ℝ → ℝ) := tau r

lemma T_one (hk : Ev (1 ≤ k)) : Ev (1 ≤ T k) := by
  unfold T tau; ugrow [hk, r_pos]

namespace Secure

variable (h : Secure d) (hk : Ev (1 ≤ k))
include h hk

lemma wp (a : ℝ) : Ev (0 < d.w a k) := (h.moderate a).pos hk

omit h hk in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj.split_w (d : Cabin) (hk : Ev (1 ≤ k)) (a : ℝ) :
    Ev (d.w a k = d.w 0 k * T k ^ a) := by
  filter_upwards [T_one hk] with i p
  unfold Setup.w wt tw T
  rw [add_zero, Real.rpow_add (by exact one_pos.trans_le p), mul_right_comm]

lemma w_pair : Ev (1 ≤ d.w 0 k ∧ d.w 0 k ≤ T k ^ (d.J+d.m)) := by
  filter_upwards [h.N1, r_pos, hk] with i n hr hk
  unfold Setup.w wt tw T
  rw [add_zero, Real.rpow_natCast, Real.rpow_natCast, pow_add]
  have p : 1 ≤ tau (r/d.N) k := by unfold tau; exact le_add_of_nonneg_right (by positivity)
  have q : tau (r/d.N) k ≤ tau r k :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (div_le_self hr.le n) (by positivity))
  have f := one_le_pow₀ (p.trans q) (n:=d.J)
  exact ⟨one_le_mul_of_one_le_of_one_le f (one_le_pow₀ p),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) q _) (by positivity)⟩

lemma w_mono {l : Hy ℝ} (e : Ev (k ≤ l)) : Ev (d.w 0 k ≤ d.w 0 l) := by
  filter_upwards [e, h.N1, r_pos, hk] with i e n hr hk
  unfold Setup.w wt tw
  rw [add_zero, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
  unfold tau
  have := hk.trans e
  gcongr

lemma w_slow (lo : T k ≲[poly] 1) : d.w 0 k ≐[poly] 1 := by
  have e := lo.pow (d.J+d.m)
  simp only [one_pow] at e
  ugrow [e, h.w_pair hk]

end Secure

variable [Slow]
namespace Secure

variable (h : Secure d)
include h

lemma w_growth : ∃ n : ℕ, ∀ k : Hy ℝ, Ev (1 ≤ k) → d.w 6 k ≲[poly] k^n := by
  obtain ⟨n, p⟩ := (h.moderate 6).polynomial
  have t : T 1 ≲[poly] 1 := by unfold T tau; tempoR []
  have e : Ev ((1:ℝ) ≤ 1) := .of_forall le_rfl
  refine ⟨n, fun k hk => ?_⟩
  have pk := p _ hk
  simp only [Real.rpow_natCast] at pk
  ugrow [pk, t, T_one e, h.w_slow e t, split_w d e 6, subp_poly]

end Secure

variable [TorAPI] [CylAPI]

namespace Sail

variable (h : Sail d z)
include h

lemma ψ (hk : Ev (1 ≤ k)) (mw : Moderate w) (hx : mix z ≲g[subp, d.χ w] A)
    (i : Hy ℤ) :
    Packet (d.G i) 3 k (A / w k) (psi k (Z z i)) :=
  ⟨hk.mono (fun e => bands.psi_band e _),
   tor.psi_xt (((spaces le_rfl).x_bridge h.base mw).look outerDen_test hx i)
    (h.inv i) mw hk⟩

lemma δ (hk : Ev (1 ≤ k)) (mw : Moderate w) (hx : mix z ≲g[subp, d.χ w] A)
    (i : Hy ℤ) :
    Packet (d.G i) 3 k (A / w k) (dyad k (Z z i)) :=
  ⟨hk.mono (fun e => bands.dyad_band e _),
   dyad_xt (((spaces le_rfl).x_bridge h.base mw).look outerDen_test hx i)
    (h.inv i) mw hk⟩

lemma coarse (hk : Ev (1 ≤ k)) (i : Hy ℤ) :
    ∃ a : Hy ℝ, a ≲[poly] d.w 6 k ∧ Packet (d.G i) 3 k a (dyad k (Z z i)) := by
  obtain ⟨c, t, hx⟩ := h.polyX.spend subp
  refine ⟨_, ?_, h.δ hk (h.moderate 6).inv hx i⟩
  simp only [Pi.inv_apply]; ugrow [t]

lemma growth (i : Hy ℤ) : Growth (Z z i) := by
  obtain ⟨n, t⟩ := h.w_growth
  refine ⟨h.firm i, n, fun k hk => ?_⟩
  obtain ⟨a, e, u⟩ := h.coarse hk i
  ugrow [e, t k hk, hk, u.mass1 hk (by norm_num), subp_poly]

variable (hk : Ev (1 ≤ k)) (lo : k ≲[poly] 1) (i : Hy ℤ)
include hk lo

lemma low_psi : mass 1 (psi k (Z z i)) ≺[poly] 1 := by
  obtain ⟨n, t⟩ := (h.growth i).some
  have f := h.low_test i hk lo (hk.mono fun p => bands.dyad_band p (Z z i))
    ((t k hk).trans (by simpa only [one_pow] using lo.pow n))
  have e : Ev (mass 1 (psi k (Z z i)) ^ 2 = tp (Z z i) (dyad k (Z z i))) := by
    filter_upwards [hk, h.ok i] with _ p g
    have s := (bands.psi_band p (Z z i)).ok
    rw [← bands.psi_sq p, psi_filter s p, (psi_nice p).adj g s, ← psi_filter g p]
    simpa using mass_sq_tp (W:=1) (.const _) (fun _ => zero_le_one) s
  ugrow [e, f]

lemma low_dya : mass 1 (dyad k (Z z i)) ≺[poly] 1 := by
  ugrow [h.low_psi hk lo i, dya_mass hk (Temper.one poly (by ugrow [hk])) (Z z i)]

lemma low_packet : ∃ a : Hy ℝ, a ≺[poly] 1 ∧ Packet (d.G i) 3 k a (dyad k (Z z i)) := by
  have v := hk.mono fun p => bands.dyad_band p (Z z i)
  refine ⟨_, ?_, v, (spaces le_rfl).ht_xt (h.inv i) Moderate.one
    (band_ht (by norm_num) hk v Moderate.one 1) (v.mono fun g => g.firm.cd)⟩
  simp only [Pi.one_apply]
  ugrow [hk, lo, h.low_dya hk lo i]

lemma low_echo {P : Hy Adj.Op} (g : Hull P)
    (hv : Ev (Band 64 k v)) (mv : mass 1 v ≲[poly] 1) :
    tp ((P).run v) (Z z i) ≺[poly] 1 := by
  have ok := (g.solid.and hv).mono fun e => e.1.run e.2.firm
  obtain ⟨j, hj, c⟩ := full_select (h.firm i) (ok.mono Heard.tp)
  have dv : Ev (Band 64 j (dyad j (Z z i))) := widen64 (by norm_num) (by norm_num) hj
    (hj.mono fun p => bands.dyad_band p _)
  have l := log_cost hj
  by_cases tl : j ≲[poly] 1
  · have f := g.mass hk (Temper.one subp (by ugrow [hk])) (by norm_num) hv
    ugrow [h.low_dya hj tl i, tp_plain ok (dv.mono Spaces.Band.ok), c, mv, l, f, lo, tl, subp_poly]
  · obtain ⟨n, t⟩ := (h.growth i).some
    have s : Split 64 j k := Or.inl (by ugrow [tl, lo, hj, hk])
    have t' : mass 1 (dyad j (Z z i)) ≲[poly] (j+k)^n := (t _ hj).trans
      ((show j ≲[poly] j+k by ugrow [hk, hj]).pow _)
    have e := g.rapid hj hk s dv hv (n+3)
    have vp : Ev (0 < (j+k)^n) := by filter_upwards [hj, hk] with _ j k; positivity
    have eq : Ev (tp (P.run v) (dyad j (Z z i)) = tp (dyad j (Z z i)) (P.run v)) :=
      .of_forall (tp_comm ..)
    simp only [pow_add] at e
    ugrow [tl, hk, hj, t', e, eq, c, mv, l, vp, subp_poly]

lemma low_wave (hv : Packet (d.G i) 4 k A v) (small : A ≲[poly] 1) :
    tp v (wave (d.G i)⁻¹ (spot i (mix z))) ≺[poly] 1 := by
  have vu : Ev (Firm (veil shade (Z z i))) :=
    (h.firm i).mono fun t => ⟨(t.ok.veil shade_ok).per,
      (shade_cd.of_le (by decide)).smul t.cd⟩
  have e : Ev (tp v (wave (d.G i)⁻¹ (spot i (mix z))) =
      tp ((sun (d.G i)⁻¹).run v) (Z z i)) := by
    filter_upwards [wave_tp (h.inv i) hv.firm vu] with _ y
    rw [shade_spot, ← y, sun_eq]
    exact tp_rmul ..
  have f := h.low_echo hk lo i (hull_sun (h.inv i).toMacField)
    (widen64 (by norm_num) (by norm_num) hk hv.band)
    (by ugrow [hv.mass1 hk (by norm_num), small, hk, subp_poly])
  ugrow [e, f]

end Sail
end

lemma patched (z : Sheets) (i : ℤ) :
    spot i (patch i outerOpp (Z z i)) = spot i (mix z) := by
  funext x
  rw [spot, look_apply, look_apply, patch_apply]
  simp only [dy_neg_dy]
  by_cases h : spotMask (wrap x) = 0
  · simp [spotIn, h]
  have hx : wrap x ∈ heart := mem_spotBand.mp (support_spotMask h)
  have a := heart_ann hx
  rw [Z_eq a, smul_smul (outerOpp _), outerOpp, outerDen,
    (outer_cut.on_ (heart_inside hx)).eq_of_nhds, one_mul, one_mul, den,
    inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (rad_pos (ann_ne a)).ne'), one_smul]

def Fleck (B : Budget) (w : Hy (ℝ → ℝ)) (u : Hy Vec) : Prop :=
  ∀ ⦃k : Hy ℝ⦄, Ev (1 ≤ k) → mass 1 (psi k u) ≺[B] target w k

def Blip (B : Budget) (d : Cabin) (z : Hy Sheets) (w : Hy (ℝ → ℝ)) (k : Hy ℝ) : Prop :=
  ∀ (i : Hy ℤ) {m : Hy ℝ} {u : Hy Weight}, Ev (Atom (d.G i)⁻¹ 4 k m u) →
    w k * ‖test u (wave (d.G i)⁻¹ (spot i (mix z)))‖ ≺[B] 1

lemma Blip.direct {B : Budget} {v : Hy (ℝ → ℝ)} (bx : mix z ≲g[B, d.χ v] A)
    (g : w k * A ≺[B] v k) : Blip B d z w k := by
  intro i m u t
  have h := ((bx.xSpot i).xtYt).ytTest t
  change v k * ‖test u (wave (d.G i)⁻¹ (spot i (mix z)))‖ ≲[B] A at h
  ugrow [g, h]

section
variable [Zoom] [TorAPI] {B : Budget}

lemma Fleck.ht (sb : subp ≤ B) (h : Fleck B w v) (hv : Ev (FieldOK v)) (mw : Moderate w) :
    v ≺₀g[B, Ht (1/2) w] 1 := by
  refine (tor.ht_iff sb mw).mpr ⟨hv.mono FieldOK.per, hv.mono FieldOK.cont, fun k hk => ?_⟩
  have p := hk.mono Dyadic.one_le
  apply (Mass.plain (p.mono fun e => (bands.dyad_band e _).ok)).mpr
  have g := h p
  unfold target at g
  ugrow [p, g, dya_mass p (Temper.one B (by ugrow [p])) v]

lemma Fleck.wide (sb : subp ≤ B) (h : Fleck B w v) (hv : Ev (FieldOK v)) (mw : Moderate w)
    (hk : Ev (1 ≤ k)) (hi : 1 ≺[poly] k) :
    mass 1 (Q k v) ≺[B] target w k := by
  obtain ⟨j, hj, e, g⟩ := Q_mass (k:=k) (by ugrow [hk, hi]) (Temper.one B (by ugrow [hk])) hv
  have f := h hj
  unfold target at *
  ugrow [mw.same hj hk (by ugrow [e]), sb, hk, hj, e, f, g]

namespace Sail

variable [Depth] (h : Sail d z)
include h

omit [TorAPI] in
lemma spot_firm (i : Hy ℤ) : Ev (Firm (spot i (mix z))) := by
  simp only [shade_spot]
  exact (h.firm i).mono fun t => ⟨(t.ok.veil shade_ok).per,
    (shade_cd.of_le (by decide)).smul t.cd⟩

variable [Early]

omit [TorAPI] in
lemma spot_ok (i : Hy ℤ) : Ev (FieldOK (wave (d.G i)⁻¹ (spot i (mix z)))) :=
  wave_ok (h.inv i).toMacField (h.spot_firm i)

lemma blip (sb : subp ≤ B) (g : ∀ (i : Hy ℤ) (v : Hy Vec),
    Packet (d.G i) 4 k (w k) v →
    tp v (wave (d.G i)⁻¹ (spot i (mix z))) ≺[B] 1) :
    Blip B d z w k := by
  intro i m u t
  obtain ⟨v, hv, c⟩ := test_select t (h.spot_ok i)
  have p := (Packet.of_atom (h.inv i) (by norm_num) hv).smul (w k)
  simp only [mul_one] at p
  have s := g i _ p
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at s
  ugrow [s, c, sb]

variable [Slow] [CylAPI]
    (sb : subp ≤ B) (mw : Moderate w) (en : ∀ i : Hy ℤ, Fleck B w (Z z i))
include sb mw en

lemma deliver_h : mix z ≺₀g[B, H (1/2) w] 1 := by
  refine h_iff.mpr ⟨(x_iff.mp h.polyX).1, fun i => ?_⟩
  apply ((en i).ht sb (h.ok i) mw).via_same sb
  intro t g
  exact ((((spaces le_rfl).h_bridge mw).patch (j:=i) outerOpp_test g).hSpot i).congr
    (.of_forall (patched ..))

lemma deliver_x (p : ∀ k : Hy ℝ, Ev (1 ≤ k) → Blip B d z w k) :
    mix z ≺₀g[B, d.χ w] 1 := by
  obtain ⟨a, f⟩ := h_iff.mp (h.deliver_h sb mw en)
  refine x_iff.mpr ⟨a, fun i => xt_iff.mpr ⟨f i, (h.spot_firm i).mono Firm.cd,
    yt_iff.mpr ⟨(h.spot_ok i).mono FieldOK.per, (h.spot_ok i).mono FieldOK.cont,
     fun _ _ _ t => (p _ (t.mono Atom.k1) i t).little⟩⟩⟩

lemma recover [Gravity.API] [WaveAPI] (bp : B ≤ poly) (hk : Ev (1 ≤ k))
    (small : w k ≲[poly] 1)
    (test : 1 ≺[poly] k → ∀ (i : Hy ℤ) (v : Hy Vec),
      Packet (d.G i) 64 k (logFee k*w k) v →
        tp v ((d.M i).run (Q k (Z z i))) ≺[B] 1) :
    Blip B d z w k := by
  refine h.blip sb (fun i v hv => ?_)
  by_cases hi : 1 ≺[poly] k
  · simp only [shade_spot]
    exact (h.chart i).recover sb bp (by ugrow [hk]) hi (h.growth i) (mw.pos hk) small
      ((en i).wide sb (h.ok i) mw hk hi) (test hi i) hv
  · ugrow [h.low_wave hk (by ugrow [hi]) i hv small, bp]

end Sail

/-! ## Weighted tests -/

variable [Depth] [Early] [Slow]

namespace Secure

variable (h : Secure d)
include h

omit [TorAPI] in
lemma Wt (i : Hy ℤ) : Temper subp r⁻¹ (d.W i) := (h.wild i).temp

omit [TorAPI] [Early] [Slow] in
lemma W_one (i : Hy ℤ) (x : Hy X4) : Ev (1 ≤ d.W i x) := (h.wild i).W_one x

omit [TorAPI] in
lemma plain (i : Hy ℤ) (hv : Ev (FieldOK v)) : mass 1 v ≲[subp] mass (d.W i) v := by
  suffices mass 1 v ≲[subp] 1 * mass (d.W i) v by simpa
  refine Mass.scale (h.Wt i).ok hv (fun x => ?_)
  simp only [Pi.one_apply]
  ugrow [h.W_one i x]

lemma trace [WaveAPI] {C : ℝ} (hc : 1 ≤ C) (hk : Ev (1 ≤ k))
    (hv : Packet (d.G i) C k A v) :
    mass (d.W i) v ≲[subp] A * logFee k / √k :=
  slice_mass hv.ok (h.Wt i).toPositiveWeight (h.wild i).W_slice
    (packet_slice (h.good i) (h.inv i) hk hc hv.band hv.graph)

variable [Gravity.API] (hk : Ev (1 ≤ k)) (high : r⁻¹ ≲[subp] k)
include hk high

omit [TorAPI] in
lemma load (i : Hy ℤ) : Load poly k (d.W i) (T k*k) (d.D i) where
  cost w x := by
    have m : ‖(d.D i).c w x‖ ≲[subp] Mode.wild.eps (d.W i x) / r^w.co :=
      ((h.wild i).delta_c w x).val
    have a : (r^w.co)⁻¹ ≲[subp] k^2 / k^w.len := by
      rcases w with _ | (_|_) <;> norm_num [Wd.co, Wd.len, Wd.l] <;> ugrow [hk, high, r_pos]
    have e := Mode.wild_eps ((h.W_one i x).mono (lt_of_lt_of_le one_pos))
    simp only [Mode.E, Mode.δ] at e
    have p : Ev (0 < k^w.len) := hk.mono fun t => by positivity
    unfold T tau
    tempoR [m, a, e, p, hk]

lemma weight_change [WaveAPI] (hv : Packet (d.G i) 64 k A v)
    {u : Hy Vec} (hu : Ev (FieldOK u)) :
    tp v ((d.D i).run (Q k u)) ≲[poly]
      A * logFee k * T k * √k * mass (d.W i) (Q k u) := by
  have qv := (hu.and hk).mono fun e => Q_band e.1 e.2
  have s : Ev (Solid (d.D i)) :=
    ((h.wildOK.gravity i).and (h.hull i).solid).mono fun e => e.1.toSolid.gap e.2
  have t := ((h.Wt i).mono (by ugrow [hk]) high).mono_budget subp_poly
  ugrow [(h.load hk high i).down t (by norm_num [Qc]) qv s,
    t.cs poly hv.ok ((s.and qv).mono fun e => e.1.run e.2.firm),
    h.trace (by norm_num) hk hv, hk, subp_poly]

end Secure

end

/-! ## Ranges -/

variable [Zoom] [Early]

lemma bnat (n : ℕ) : Ev (0 < b^n ∧ b^n ≤ 1) ∧ b^n ≐[poly] 1 := by
  constructor
  · exact (b_pos.and b_lt).mono fun e => ⟨pow_pos e.1 _, pow_le_one₀ e.1.le e.2.le⟩
  · exact ⟨by simpa only [one_pow] using b_poly.1.pow n,
      by simpa only [one_pow] using b_poly.2.pow n⟩

lemma pick_power {x y : Hy ℝ} (h : x ≲[poly] y) :
    ∃ n : ℕ, Ev (b^n * |x| ≤ |y|) := by
  obtain ⟨t, ht, c⟩ := b_huge.bound_poly_iff.mp h
  obtain ⟨d, e⟩ := std_zero_iff.mp ht
  obtain ⟨n, p⟩ := exists_nat_gt d
  refine ⟨n, ?_⟩
  filter_upwards [c, e, b_pos, b_lt] with _ c e hb hb'
  rw [e] at c
  rw [← le_inv_mul_iff₀ (pow_pos hb n), ← inv_pow, ← Real.rpow_natCast]
  exact c.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by rw [one_le_inv₀ hb]; exact hb'.le) p.le) (abs_nonneg _))

lemma via_powers {x y : Hy ℝ} (hp : Ev (0 < y))
    (h : ∀ n : ℕ, x ≲[subp] b^n*y) : x ≺[poly] y := by
  intro t
  obtain ⟨n, e⟩ := pick_power t
  have g := h (n+1)
  simp only [pow_succ] at g
  show False; tempoB [e, g, hp, bnat n]

variable [Depth]

structure Hot (k : Hy ℝ) : Prop where
  k1 : Ev (1 ≤ k)
  lower : b ^ (-0.34:ℝ) ≲[subp] T k

def Cool (k : Hy ℝ) : Prop := T k ≲[subp] b ^ (-0.34:ℝ)
def Tepid (k : Hy ℝ) : Prop := T k ≲[subp] b ^ (-0.37:ℝ)

omit [Early] in
lemma temp_cases (hk : Ev (1 ≤ k)) : Cool k ∨ Hot k := by
  unfold Cool
  by_cases t : T k ≲[subp] b ^ (-0.34:ℝ)
  · exact .inl t
  · exact .inr ⟨hk, by ugrow [t]⟩

lemma Cool.tepid (h : Cool k) : Tepid k := by
  unfold Cool at h; unfold Tepid
  tempoB [h]

lemma Tepid.low (h : Tepid k) : T k ≲[poly] 1 := by
  unfold Tepid at h; tempoB [h]

lemma T_le {j : Hy ℝ} (e : Ev (k ≤ j)) : Ev (T k ≤ T j) := by
  filter_upwards [e, r_pos] with _ e p
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left e p.le)

lemma Cool.mono {j : Hy ℝ} (h : Cool k) (hj : Ev (1 ≤ j)) (e : Ev (j ≤ k)) : Cool j := by
  unfold Cool at *; ugrow [h, T_le e, T_one hj]

lemma Tepid.shift {j : Hy ℝ} (h : Tepid k) (hk : Ev (1 ≤ k)) (e : j ≐ k) : Tepid j := by
  unfold Tepid T tau at *
  ugrow [hk, h, e, r_pos]

namespace Hot

variable (h : Hot k)
include h

lemma mono {j : Hy ℝ} (e : Ev (k ≤ j)) : Hot j :=
  ⟨by ugrow [e, h.k1], by ugrow [h.lower, T_le e, T_one h.k1]⟩

lemma rate : b ^ (-0.34:ℝ) ≲[subp] r*k := by
  have t := h.lower
  unfold T tau at t
  tempoB [t]

lemma big : r⁻¹ ≲[subp] k := by tempoB [h.rate, r_pos]

lemma expo (n : ℕ) : (T k ^ (3*n))⁻¹ ≲[subp] b^n := by
  simp only [pow_mul, ← inv_pow]
  exact (show (T k)⁻¹ ^ 3 ≲[subp] b by tempoB [h.lower, T_one h.k1]).pow n

lemma high [Slow] [Deep] : 1 ≺[poly] k := by tempo [h.big]

end Hot

variable [Slow]
lemma fee_bound (hk : Ev (1 ≤ k)) : logFee k ≲[subp] T k ^ (0.01:ℝ) := logFee_tau hk (by norm_num)

variable [Deep]

lemma low_fee (hk : Ev (1 ≤ k)) (lo : T k ≲[poly] 1) : logFee k ≲[subp] 1 := by
  unfold T tau at lo
  exact logFee_poly hk (by ugrow [hk, r_pos, lo])

/-! ## Discarded tails -/

variable {j F : Hy ℝ}

lemma Charge.hot {d : Setup} {c : Hy ℝ} (h : Charge d k j c) (m : Hot (max k j))
    (sep : Ev (apart k j)) (hi : 1 ≺[poly] j) :
    d.w 100 (max k j) * c ≺[poly] 1 := by
  refine via_powers (.of_forall one_pos) fun n => ?_
  have p := h.separated sep hi (3*n)
  change _ ≲[subp] b ^ (0.39:ℝ) * (T (max k j) ^ (3*n))⁻¹ + r ^ (0.1:ℝ) at p
  tempo [p, m.expo n, bnat n]

def Coin (d : Cabin) (z : Hy Sheets) (i : Hy ℤ) (k A F j : Hy ℝ) : Prop :=
  ∀ ⦃B : Hy ℝ⦄, Packet (d.G i) 3 j B (dyad j (Z z i)) →
    ∃ c : Hy ℝ, Charge d.toSetup k j c ∧ F ≲[subp] c * (A*logFee k) * (B*logFee j^3)

namespace Sail

variable [TorAPI] [CylAPI] (h : Sail d z)
    (hk : Ev (1 ≤ k)) (small : A ≲[poly] 1)
include h hk small

section
variable (hj : Ev (1 ≤ j)) (q : Coin d z i k A F j) (sep : Ev (apart k j))
include hj q sep

omit [Deep] in
lemma coin_low (lo : j ≲[poly] 1) : F ≺[poly] 1 := by
  have x : Ev (k ≤ max k j) := .of_forall (le_max_left ..)
  have p := T_le x
  have m : Ev (1 ≤ max k j) := by ugrow [x, hk]
  obtain ⟨B, t, t'⟩ := h.low_packet hj lo i
  obtain ⟨c, g, e⟩ := q t'
  ugrow [g.far sep, e, fee_bound hk, p, T_one hk, log_cost hj, lo, t, small,
    h.w_pair m, split_w d m 100, subp_poly]

lemma coin_hot (hot : Hot (max k j)) : F ≺[poly] 1 := by
  by_cases hi : 1 ≺[poly] j
  swap
  · exact h.coin_low hk small hj q sep (by ugrow [hi])
  obtain ⟨B, t, t'⟩ := h.coarse hj i
  obtain ⟨c, g, e⟩ := q t'
  have x : Ev (k ≤ max k j) := .of_forall (le_max_left ..)
  have y : Ev (j ≤ max k j) := .of_forall (le_max_right ..)
  ugrow [small, g.hot hot sep hi, e, t, fee_bound hj, fee_bound hk,
    T_one hk, T_one hj, T_le x, T_le y, split_w d hj 6, split_w d hot.k1 100,
    h.w_pair hj, h.w_mono hj y, subp_poly]

end

variable (hi : 1 ≺[poly] k) (hv : Packet (d.G i) 64 k A v)
include hi hv

omit [Early] [Slow] [TorAPI] [CylAPI] hi hv [Deep] small in
lemma scraps_id (P : Hy Adj.Op) :
    Ev (tp v (P.run (scraps k (Z z i))) =
      tp v (P.run (Z z i)) - tp v (P.run (Q k (Z z i)))) := by
  filter_upwards [hk, h.firm i] with _ p t
  rw [scraps, P.run_cut t (Q_band t.ok p).firm, map_sub]

omit [Deep] in
lemma scraps_mac : tp v ((d.M i).run (scraps k (Z z i))) ≺[poly] 1 := by
  have g := (h.growth i).tail_src (h.hull i)
    (by unfold wideGate; ugrow [hk, hi]) hv.band
  ugrow [g, hv.mass1 hk (by norm_num), hk, hi, small, subp_poly]

variable [Gravity.API]

omit small hi hk in
theorem wild_Q (hot : Hot k) (hx : d.w 0 k * A ≲[poly] 1)
    (hh : √k * d.w 4 k * mass 1 v ≲[poly] 1) :
    tp v ((d.P i).run (Q k (Z z i))) ≺[poly] 1 := by
  have sm : A ≲[poly] 1 := by ugrow [h.w_pair hot.k1, hx]
  obtain ⟨j, p, t, e⟩ := (h.safe i).separated hot.k1 hot.high hv (h.firm i)
  have q : tp v ((d.D i).run (scraps k (Z z i))) ≺[poly] 1 :=
    h.coin_hot hot.k1 sm p (show Coin _ _ i _ _ _ _ from @e) t (hot.mono (.of_forall (le_max_left ..)))
  simp only [Cabin.D, gap_run, map_sub] at q
  ugrow [q, h.main_test hot.k1 hv hx hh, h.scraps_mac hot.k1 sm hot.high hv,
    h.scraps_id (i:=i) (v:=v) hot.k1 (d.P i)]

/- Moderate analogue. The weight is flat-sized at cool frequencies. -/

omit small in
theorem mild_Q (mw : Moderate w)
    (sw : ∀ j : Hy ℝ, Ev (1 ≤ j) → w j ≲[subp] 1)
    (flat : ∀ j : Hy ℝ, Ev (1 ≤ j) → Cool j → 1 ≲[subp] w j)
    (hx : mix z ≲g[subp, d.χ w] 1)
    (mid : Tepid k) (fee : A ≲[subp] b ^ (-0.01:ℝ) * w k) :
    tp v ((d.M i).run (Q k (Z z i))) ≲[subp] b ^ (0.01:ℝ) := by
  have sm : A ≲[poly] 1 := by tempoB [sw k hk, fee]
  have wx := h.w_slow hk mid.low
  have f := h.main_test hk hv (by ugrow [wx, sm])
    (by ugrow [split_w d hk 4, wx, hk, T_one hk, mid.low, hv.mass1 hk (by norm_num), sm, subp_poly])
  suffices q : tp v ((d.D i).run (Z z i)) ≲[subp] b ^ (0.01:ℝ) by
    simp only [Cabin.D, gap_run, map_sub] at q
    tempoB [q, f, h.scraps_mac hk sm hi hv, h.scraps_id (i:=i) (v:=v) hk (d.M i)]
  obtain ⟨j, p, e⟩ := (h.safe i).full hk hi hv (h.firm i)
  have cl : Coin d z i k A (tp v ((d.D i).run (Z z i))) j := @e
  obtain ⟨c, g, t⟩ := e (h.δ p mw hx i)
  have lk := low_fee hk mid.low
  by_cases comp : j ≐ k
  · have cj := low_fee p (mid.shift hk comp).low
    have ck := mid
    unfold Tepid T tau at ck
    have m := g.close comp (by tempoR [ck, hk])
    tempoB [m, t, lk, cj, fee, mw.pos p, mw.same p hk (by ugrow [comp])]
  have sep : Ev (apart k j) := by
    have t : Ev (max k j = k ∧ min k j = j ∧ j ≤ k ∨ max k j = j ∧ min k j = k ∧ k ≤ j) :=
      .of_forall (by
        intro; rcases le_total j k with a|a
        · exact .inl ⟨max_eq_left a, min_eq_right a, a⟩
        · exact .inr ⟨max_eq_right a, min_eq_left a, a⟩)
    unfold apart; ugrow [t, comp, hk, p]
  have y : Ev (j ≤ max k j) := .of_forall (le_max_right ..)
  have pm : Ev (1 ≤ max k j) := by ugrow [y, p]
  rcases temp_cases pm with cool | hot
  swap
  · tempoB [h.coin_hot hk sm p cl sep hot]
  by_cases jl : j ≲[poly] 1
  · tempoB [h.coin_low hk sm p cl sep jl]
  have co := cool.mono p y
  have m := g.separated sep (by ugrow [jl]) 0
  tempo [m, t, split_w d pm 100, h.w_pair pm, T_one pm, fee, sw k hk, lk, low_fee p co.tepid.low,
    flat j p co]

end Sail

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj
