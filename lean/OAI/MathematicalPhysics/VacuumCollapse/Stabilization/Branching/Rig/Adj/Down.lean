module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj.Cabin
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj

open scoped Names

open_stabilization_methods

/-!
# Decay of weak adjoint tests

Final part and provider of `Adj.API`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Adj

open SmoothBranching.Ultra Filter Set
open Complex (I)
open scoped Topology ContDiff RealInnerProductSpace
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances.Elementwise SmoothBranching.Rig.Adj.Speed

sb_fix_matrix

open SmoothBranching.Rig.Zoom SmoothBranching.Rig.Spaces SmoothBranching.Cyl SmoothBranching.Render SmoothBranching.Gauge SmoothBranching.Micro

variable {k : Hy ℝ} {z : Hy Sheets}

def score (σ : ℝ → ℝ) (W : Weight) (k : ℝ) (u : Vec) :=
  √k * σ k * mass W (psi k u)

lemma top_pick {B : Budget} {α : Type} [Nonempty α] {R : Hy ℝ} (p : Hy (α → Prop))
    (f : Hy (α → ℝ)) {x : Hy α} (hx : Ev (p x))
    (h : ∀ y : Hy α, Ev (p y) → f y ≲[B] R) :
    ∃ t : Hy α, Ev (p t) ∧ ∀ y : Hy α, Ev (p y) → f y ≲ f t := by
  obtain ⟨c, _, _, g⟩ := B.uniform p f (fun _ => R) h
  have e : Ev (∃ t, p t ∧ ∀ y, p y → |f y| ≤ 2 * |f t|) := by
    filter_upwards [g, hx] with _ g hx
    let S := (fun y => |f y|) '' {y | p y}
    have b : BddAbove S := ⟨_, by rintro _ ⟨y, hy, rfl⟩; exact g y hy⟩
    have m (y) (hy : p y) : |f y| ≤ sSup S := le_csSup b ⟨y, hy, rfl⟩
    by_cases t : 0 < sSup S
    · obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨_, x, hx, rfl⟩) (half_lt_self t)
      exact ⟨y, hy, fun z hz => (m z hz).trans (by linarith)⟩
    · exact ⟨x, hx, fun y hy => (m y hy).trans ((not_lt.mp t).trans (by positivity))⟩
  obtain ⟨t, h⟩ := ev_exists.mp e
  refine ⟨t, h.mono And.left, fun y hy => ?_⟩
  have e : Ev (|f y| ≤ 2* |f t|) := (h.and hy).mono fun z => z.1.2 _ z.2
  ugrow [e]

variable [Zoom] [Depth]

section
variable [Early] [Slow] [Deep]

omit [Slow] [Deep] in
lemma issue (c : Adj.Mode) (hk : Ev (1 ≤ k)) : 1 ≺[subp] c.E + c.L k := by
  cases c <;> simp only [Mode.E, Mode.L, Mode.q, Mode.δ] <;> tempoB [hk, r_pos]

theorem comm_boost [Gravity.API] [TorAPI] [WaveAPI] {a : Atlas} {w : Hy Window}
    (ha : Valid a) (hw : LiveRange a.c w) (hz : Ev (NiceTest a.p a.twist z))
    (all : ∀ (i : Hy ℤ) (k : Hy ℝ), Ev (1 ≤ k) →
      score w.σ (a.atIndex i).W k (Z z i) ≲[subp] 1)
    (edge : ∀ (i : Hy ℤ) (k : Hy ℝ), Ev (1 ≤ k) → ¬Bulk w k →
      (a.c.E+a.c.L k) * score w.σ (a.atIndex i).W k (Z z i) ≲[subp] 1)
    (pay : ∀ (i : Hy ℤ) (k : Hy ℝ), Active w k → ∃ (g : Hy Coeff) (A : Hy ℝ),
      GoodTor g ∧ Macro g⁻¹ ∧ Packet g 3 k A (dyad k (Z z i)) ∧
      ∀ v : Hy Vec, Packet g 64 k (w.σ k^2 * a.c.L k * a.c.tax k * logFee k * A) v →
        mass 1 v ≲[subp] a.c.L k * w.σ k / √k →
        tp v ((a.atIndex i).P.run (Q k (Z z i))) ≲[subp] (a.c.L k)⁻¹)
    (hk : Ev (1 ≤ k)) (i : Hy ℤ) :
    score w.σ (a.atIndex i).W k (Z z i) ≺[subp] 1 := by
  by_cases bk : Bulk w k
  swap
  · ugrow [edge i k hk bk, issue a.c hk]
  have amp (i : Hy ℤ) (j : Hy ℝ) (p : Ev (1 ≤ j)) :
      mass (a.atIndex i).W (psi j (Z z i)) ≲[subp] target w.σ j := by
    have t := all i j p
    unfold score at t; unfold target
    ugrow [t, hw.pos p, p]
  have h : Hall a w z := by
    refine ⟨ha, hw, hz, fun i => ?_⟩
    have s := ha.sound i
    refine ⟨s, hw, ha.gravity i, ⟨hz.mono (fun e => (e.firm i).ok), ?_, ?_⟩,
      fun g => amp i _ (hw.high_of g).one, ?_⟩
    · change Moderate (target w.σ)
      unfold target; simp only [Real.sqrt_eq_rpow]
      exact ((Moderate.id.rpow _).mul hw.toModerate).inv
    · intro j p
      have b : mass 1 (psi j (Z z i)) ≲[subp] 1 * mass (a.atIndex i).W (psi j (Z z i)) := by
        refine Mass.scale s.temp.ok (p.mono fun e => (bands.psi_band e _).ok) (fun x => ?_)
        simp only [Pi.one_apply]; ugrow [s.W_one x]
      simp only [one_mul] at b; exact b.trans (amp i j p)
    · intro j e
      change Border w j at e
      have p := (hw.high_of (hw.border_active e)).one
      have t := edge i j p (by intro g; rcases e.2 with f|f <;> ugrow [f, g.lo, g.hi])
      change mass (a.atIndex i).W (psi j (Z z i)) ≲[subp] target w.σ j / _
      unfold score at t; unfold target
      ugrow [t, p, issue a.c p, hw.pos p]
  have t := h.commutator (by
    intro i j g
    obtain ⟨_, _, hg, hb, b, f⟩ := pay i j g
    exact (h.session g i).pay hg hb b.graph f) bk i
  unfold target at t; unfold score
  ugrow [t, hk, hw.pos hk]

end

section
variable {d : Cabin} {s : Hy (ℝ → ℝ)}

def Beyond (k : Hy ℝ) := b ^ (-0.37:ℝ) ≲[subp] T k

structure Drift (s : Hy (ℝ → ℝ)) : Prop extends Lazy .mild s where
  small (k : Hy ℝ) (hk : Ev (1 ≤ k)) : s k ≲[subp] 1
  level (k : Hy ℝ) (hk : Ev (1 ≤ k)) (lo : Cool k) : 1 ≲[subp] s k

variable [Early]

namespace Drift

def onset : Hy ℝ := b ^ (0.355:ℝ)*r

def D : Hy (ℝ → ℝ) := tau onset

def glide (n : ℕ) : Hy (ℝ → ℝ) := taper onset (-(n:ℝ))

lemma p : Ev (0 < onset) := by unfold onset; ugrow [r_pos, b_pos]
lemma one (hk : Ev (1 ≤ k)) : Ev (1 ≤ D k) := by unfold D tau; ugrow [hk, p]

lemma rule (n : ℕ) (hk : Ev (1 ≤ k)) : glide n k ≐[subp] (D k ^ n)⁻¹ := by
  have t : glide n k ≐ D k ^ (-(n:ℝ)) := taper_same p _ (by ugrow [hk])
  have e : Ev (D k ^ (-(n:ℝ)) = (D k ^ n)⁻¹) := by
    filter_upwards [one hk] with _ h
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  ugrow [t, e]

lemma glide_ok (n : ℕ) : Drift (glide n) where
  toLazy := lazy_taper .mild p _ (fun e => by cases e)
  small k hk := by
    have y : Ev (1 ≤ D k ^ n) := (one hk).mono fun h => one_le_pow₀ h
    ugrow [rule n hk, y]
  level k hk lo := by
    have t : D k ≲[subp] 1 := by
      unfold D tau onset; unfold Cool T tau at lo
      tempoB [r_pos, hk, lo]
    have f := t.pow n
    simp only [one_pow] at f
    have y : Ev (1 ≤ D k ^ n) := (one hk).mono fun h => one_le_pow₀ h
    ugrow [rule n hk, y, f]

lemma save (hk : Ev (1 ≤ k)) (hi : Beyond k) :
    T k ≲[subp] D k ^ 32 ∧ (D k ^ 100)⁻¹ ≲[subp] b := by
  unfold Beyond T tau at hi
  unfold T D tau onset
  tempoB [r_pos, hk, hi]

lemma pick (h : Secure d) (n : ℕ) :
    ∃ s : Hy (ℝ → ℝ), Drift s ∧ ∀ k : Hy ℝ, Ev (1 ≤ k) → Beyond k →
      s k * d.w 6 k ≲[subp] b ^ n := by
  let m := d.J+d.m
  refine ⟨_, glide_ok (32*m+192+100*n), fun k hk hi => ?_⟩
  have t := rule (32*m+192+100*n) hk
  simp only [pow_add, pow_mul] at t
  obtain ⟨e, f⟩ := save hk hi
  have g := f.pow n
  simp only [inv_pow] at g
  have p : Ev (0 < (D k^32)^m ∧ 0 < (D k^100)^n) := by
    filter_upwards [one hk] with _ h
    exact ⟨by positivity, by positivity⟩
  ugrow [T_one hk, one hk, e, e.pow m, g, p, t, split_w d hk 6, h.w_pair hk]

end Drift

structure Float (d : Cabin) (z : Hy Sheets) (s : Hy (ℝ → ℝ)) : Prop
    extends Sail d z, Drift s where
  unit : mix z ≲g[subp, d.χ s] 1
  margin : ∃ a : Hy ℝ, (mix z ≲g[subp, d.χ (d.w 6)⁻¹] a) ∧ ∀ k : Hy ℝ,
    Ev (1 ≤ k) → Beyond k → a * s k * d.w 6 k ≲[subp] b

variable [Slow] [TorAPI] [CylAPI]

namespace Float

variable (h : Float d z s)
include h

lemma buoy (i : Hy ℤ) (k : Hy ℝ) (hk : Ev (1 ≤ k)) :
    score s 1 k (Z z i) ≲[subp] 1 := by
  unfold score
  ugrow [(h.ψ hk h.toModerate h.unit i).mass1 hk (by norm_num), hk, h.pos hk]

lemma over (hk : Ev (1 ≤ k)) (hi : Beyond k) (i : Hy ℤ) :
    score s 1 k (Z z i) ≲[subp] b ∧ Blip subp d z s k := by
  obtain ⟨a, hx, save⟩ := h.margin
  have g := (h.ψ hk (h.moderate 6).inv hx i).mass1 hk (by norm_num)
  refine ⟨?_, Blip.direct hx ?_⟩
  · unfold score
    simp only [Pi.inv_apply] at g
    ugrow [g, hk, save k hk hi]
  · simp only [Pi.inv_apply]
    tempoB [save k hk hi, h.wp hk 6]

lemma very_low (hk : Ev (1 ≤ k)) (lo : k ≲[poly] 1) (i : Hy ℤ) :
    score s 1 k (Z z i) ≺[poly] b := by
  unfold score
  tempoB [h.low_psi hk lo i, h.small _ hk, hk, lo]

variable [Deep]

lemma floor :
    ∃ l : Hy ℝ, Ev (0 < l) ∧ 1 ≺[poly] l ∧ l ≺ r⁻¹ ∧
      ∀ (i : Hy ℤ) (k : Hy ℝ), Ev (1 ≤ k) → k ≲ l → score s 1 k (Z z i) ≲ b := by
  obtain ⟨c, p, q, e⟩ := poly.uniform_little
    (fun t : ℤ × ℝ => 1 ≤ t.2 ∧ b ≤ |score s 1 t.2 (Z z t.1)|)
    (fun _ => 1) (fun t => t.2) (fun t ht => by
      right; by_contra m
      tempoB [ht, h.very_low (ht.mono And.left) (by ugrow [m]) t.1])
  refine ⟨(√(r+c))⁻¹, ?_, ?_, ?_, fun i k pk kl => ?_⟩
  · tempo [p, q]
  · tempo [p, q]
  · tempo [p, q]
  by_cases f : Ev (b ≤ |score s 1 k (Z z i)|)
  · have x : Ev (|1| ≤ c * |k|) :=
      (e.and (pk.and f)).mono fun t => t.1 (i, k) t.2
    tempo [x, p, q, kl]
  · tempoB [f]

variable [Gravity.API] [WaveAPI]

lemma down (k : Hy ℝ) (hk : Ev (1 ≤ k)) (i : Hy ℤ) :
    score s 1 k (Z z i) ≺[subp] 1 := by
  obtain ⟨l, p, q, n, f⟩ := h.floor
  let w : Hy Window := ⟨l, b ^ (-0.37:ℝ) / r, s⟩
  have hw : LiveRange .mild w :=
    ⟨h.toLazy, Mode.mild_high p q, by simp only [w]; tempoR [n], fun _ => by simp only [w]; tempoR []⟩
  have t (i : Hy ℤ) (j : Hy ℝ) :
      score w.σ (d.mild.atIndex i).W j (Z z i) ≐ score s 1 j (Z z i) := by
    have e : Ev (score w.σ (d.mild.atIndex i).W j (Z z i) = score s 1 j (Z z i)) :=
      ((h.mild i).mild_W rfl).mono fun g => by rw [g]; rfl
    ugrow [e]
  suffices score w.σ (d.mild.atIndex i).W k (Z z i) ≺[subp] 1 by ugrow [this, t i k]
  refine comm_boost h.mildOK hw h.nice
    (fun i j pj => by ugrow [t i j, h.buoy i j pj]) ?_ ?_ hk i
  · intro i j pj bad
    have u : score s 1 j (Z z i) ≲[subp] b := by
      by_cases jl : j ≲ l
      · ugrow [f i j pj jl]
      have e : ¬ j ≺ w.hi := fun g => bad ⟨by ugrow [pj], by simp only [w]; ugrow [jl], g⟩
      simp only [w] at e
      exact (h.over pj (by unfold Beyond T tau; tempoR [e, pj]) i).1
    change (1 + b ^ (-0.01:ℝ)) * _ ≲[subp] 1
    tempoB [u, t i j]
  · intro i j g
    have hi := hw.high_of g
    have pj := hi.one
    have mid : Tepid j := by
      have e := g.hi
      simp only [w] at e
      unfold Tepid T tau; tempoR [e]
    refine ⟨_, _, h.good i, h.inv i, h.δ pj h.toModerate h.unit i, fun v hv _ => ?_⟩
    change Packet (d.G i) 64 j
      (s j ^ 2 * b ^ (-0.01:ℝ) * (1 + 1/(1*j)) * logFee j * (1/s j)) v at hv
    have costs := h.mild_Q pj hi.huge hv h.toModerate h.small h.level h.unit mid
      (by ugrow [low_fee pj mid.low, pj])
    change tp v ((d.M i).run (Q j (Z z i))) ≲[subp] (b ^ (-0.01:ℝ))⁻¹
    tempoB [costs]

theorem sink : mix z ≺₀g[subp, d.χ s] 1 := by
  have en (i : Hy ℤ) : Fleck subp s (Z z i) := by
    intro k p
    have t := h.down k p i
    unfold target
    unfold score at t
    ugrow [t, h.pos p, p]
  apply h.deliver_x le_rfl h.toModerate en
  intro k p
  by_cases mid : Tepid k
  · refine h.recover le_rfl h.toModerate en subp_poly p ((h.small k p).mono subp_poly)
      (fun hi i v hv => ?_)
    have c := h.mild_Q p hi hv h.toModerate h.small h.level h.unit mid
      (by tempoB [low_fee p mid.low])
    tempoB [c]
  · unfold Tepid at mid
    exact (h.over p (by unfold Beyond; ugrow [mid]) 0).2

end Float

variable [Deep] [Gravity.API] [WaveAPI]

namespace Sail

variable (h : Sail d z)
include h

theorem drifts (n : ℕ) :
    ∃ s : Hy (ℝ → ℝ), Drift s ∧ mix z ≲g[subp, d.χ s] b ^ n := by
  obtain ⟨a, c, hx⟩ := h.polyX.spend subp
  simp only [mul_one] at hx
  obtain ⟨m, e⟩ := pick_power c
  obtain ⟨s, hs, g⟩ := Drift.pick h.toSecure (m+n+1)
  have v : EvValid (d.χ s) := x_ok
  have mem := h.fine.x_mem hs.toModerate h.base
  let C : Hy ℝ := (d.χ s).norm (mix z)
  refine ⟨s, hs, v.iff.mpr ⟨mem, ?_⟩⟩
  by_contra bad
  change ¬ C ≲[subp] b^n at bad
  have t : Float d (C⁻¹ • z) s := by
    refine ⟨h.scale (by ugrow [bad, bnat n, subp_poly]), hs, ?_, ?_⟩
    · have u : mix z ≲g[subp, d.χ s] C := v.iff.mpr ⟨mem, .refl _⟩
      simp only [mix_smul]
      exact (v.smul (.refl _) u).trans (by ugrow [])
    · simp only [mix_smul]
      refine ⟨_, x_ok.smul (.refl _) hx, fun k p hi => ?_⟩
      have gr := g k p hi
      simp only [pow_succ, pow_add] at gr
      ugrow [bad, gr, e, bnat n, bnat m]
  have y := v.smul (.refl C) t.sink
  have eq : Ev (C • mix (C⁻¹ • z) = mix z) := by
    filter_upwards [show Ev (C ≠ 0) by ugrow [bad, bnat n]] with _ p
    rw [mix_smul, smul_inv_smul₀ p]
  have e' := v.norm (y.congr eq)
  change C ≺₀[subp] C*1 at e'
  show False; ugrow [bad, e']

/-- Cool frequencies harmless, even with wild W. -/
theorem cool_score (hk : Ev (1 ≤ k)) (lo : Cool k) (i : Hy ℤ) :
    score 1 (d.W i) k (Z z i) ≺[poly] 1 := by
  refine via_powers (.of_forall one_pos) fun n => ?_
  obtain ⟨s, t, x⟩ := h.drifts n
  have f := h.trace (by norm_num) hk (h.ψ hk t.toModerate x i)
  simp only [score, Pi.one_apply]
  ugrow [hk, t.level k hk lo, f, low_fee hk lo.tepid.low]

theorem cool_graph (hk : Ev (1 ≤ k)) (lo : Cool k) :
    Blip poly d z (d.w 6)⁻¹ k := by
  intro i m v t
  refine via_powers (.of_forall one_pos) fun n => ?_
  obtain ⟨s, g, x⟩ := h.drifts n
  have y := (x.xSpot i).xtYt.ytTest t
  change s k * ‖test v (wave (d.G i)⁻¹ (spot i (mix z)))‖ ≲[subp] b^n at y
  simp only [Pi.inv_apply]
  ugrow [g.level k hk lo, y, h.w_pair hk, T_one hk, split_w d hk 6]

end Sail

end

/-! ## Ultra -/

def opened : Hy (ℝ → Prop) :=
  fun k => 1 ≤ k ∧ b ^ (-0.34:ℝ) ≤ (S:ℝ) * (r*k)

def sill : Hy ℝ := b ^ (-0.34:ℝ) / r

def cost (d : Cabin) : Hy (ℝ → ℝ → Vec → ℝ) :=
  fun k a v => (T k)⁻¹ + |d.w 0 k * a| + |√k * d.w 4 k * mass 1 v|

def toll (d : Cabin) (z : Hy Sheets) : Hy (ℤ → ℝ → Vec → ℝ) :=
  fun i k v => tp v ((d.P i).run (Q k (Z z i)))

def Relief (d : Cabin) (z : Hy Sheets) (ε : Hy ℝ) : Prop :=
  ∀ (i : Hy ℤ) (k a : Hy ℝ) (v : Hy Vec), Ev (opened k) → Packet (d.G i) 64 k a v →
    toll d z i k v ≲[poly] ε * cost d k a v

variable {d : Cabin}

omit [Zoom] [Depth] in
lemma toll_scale (c : Hy ℝ) (i : Hy ℤ) (k : Hy ℝ) (v : Hy Vec) :
    Ev (toll d (c • z) i k v = c * toll d z i k v) := by
  apply Eventually.of_forall
  intro
  have g (u : Vec) : (d.P i).run (c • u) = c • (d.P i).run u :=
    funext fun _ => Op.run_smul _ c
  have f (u : Vec) : Q k (c • u) = c • Q k u :=
    ((Q k).restrictScalars ℝ).map_smul _ _
  simp only [toll, Z_smul, f, g, map_smul, smul_eq_mul]

lemma Relief.scale {ε c : Hy ℝ} (h : Relief d z ε) (sm : c ≲[poly] 1) :
    Relief d (c • z) ε := by
  intro i k a v g t
  ugrow [toll_scale (d:=d) (z:=z) c i k v, h i k a v g t, sm]

variable [Early]

lemma hot_opened (h : Ev (opened k)) : Hot k := by
  unfold opened at h
  refine ⟨h.mono And.left, ?_⟩
  unfold T tau; tempoB [h, S_tick, r_pos]

lemma opens (hk : Ev (1 ≤ k)) (g : sill ≲ k) : Ev (opened k) := by
  unfold opened; unfold sill at g
  ugrow [hk, g, r_pos, S_tick]

section
variable [TorAPI] [CylAPI] [Gravity.API] [Slow] [Deep]

namespace Sail

variable (h : Sail d z)
include h

lemma taxed {i : Hy ℤ} {a : Hy ℝ} {v : Hy Vec} (hk : Ev (opened k))
    (hv : Packet (d.G i) 64 k a v) :
    toll d z i k v ≺[poly] cost d k a v := by
  let c : Hy ℝ := cost d k a v
  have hot := hot_opened hk
  have e : Ev (c = (T k)⁻¹ + |d.w 0 k*a| + |√k*d.w 4 k*mass 1 v|) := .of_forall rfl
  have m : Ev (mass 1 (c⁻¹ • v) = |c⁻¹| * mass 1 v) :=
    hv.ok.mono fun t => mass_smul (W:=1) (.const _) t _
  have t := T_one hot.k1
  have g := h.wild_Q (hv.smul c⁻¹) hot (by ugrow [e, t]) (by ugrow [e, m, t])
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at g
  change _ ≺[poly] c
  unfold toll
  ugrow [e, t, g]

lemma relief : ∃ ε : Hy ℝ, ε ≺[poly] 1 ∧ Ev (0 < ε) ∧ Relief d z ε := by
  obtain ⟨ε, t, p, g⟩ := poly.uniform_little
    (fun u : ℤ×ℝ×ℝ×Vec => opened u.2.1 ∧ Band 64 u.2.1 u.2.2.2 ∧
      Xt (d.G u.1)⁻¹ 1 u.2.2.2 u.2.2.1)
    (fun u => toll d z u.1 u.2.1 u.2.2.2)
    (fun u => cost d u.2.1 u.2.2.1 u.2.2.2)
    (fun _ g => (h.taxed (g.mono And.left)
      ⟨g.mono (·.2.1), _, g.mono (·.2.2), .refl _⟩).little)
  refine ⟨ε, t, p, ?_⟩
  intro i k a v hk hv
  obtain ⟨r, hr, cr⟩ := hv.graph
  have x : Ev (|toll d z i k v| ≤ ε * |cost d k r v|) := by
    filter_upwards [g, hk, hv.band, hr] with _ g hk b hr using g (i, k, r, v) ⟨hk, b, hr⟩
  unfold cost at *
  ugrow [p, x, T_one (hot_opened hk).k1, cr, subp_poly]

end Sail
end

structure FloatHigh (d : Cabin) (z : Hy Sheets) (ε : Hy ℝ) (s : Hy (ℝ → ℝ)) : Prop
    extends Sail d z, Lazy .wild s where
  ep : Ev (0 < ε)
  tiny : ε ≺[poly] 1
  reliefQ : Relief d z ε
  small (k : Hy ℝ) (hk : Ev (1 ≤ k)) : s k ≲ 1
  fit {k : Hy ℝ} (hk : Ev (1 ≤ k)) :
    1 ≲ s k * d.w 4.5 k ∧ s k * d.w 4.5 k ≲ ε ^ (-0.25:ℝ)

variable {ε : Hy ℝ}

lemma lag (ep : Ev (0 < ε)) (tiny : ε ≺[poly] 1)
    (a : ℝ) (pa : 0 < a) (δ : Hy ℝ) (p : Ev (0 < δ)) (sm : δ ≲ r) :
    ∃ s : Hy (ℝ → ℝ), Lazy .wild s ∧ ∀ k : Hy ℝ, Ev (1 ≤ k) →
      s k ≲ 1 ∧ 1 ≲ s k * tw δ a k ∧ s k * tw δ a k ≲ ε ^ (-0.125:ℝ) := by
  let c : Hy ℝ := ε ^ (0.125/a)
  have cp : Ev (0 < c) := ep.mono fun e => Real.rpow_pos_of_pos e _
  have e : Ev (c ^ a = ε ^ (0.125:ℝ)) := ep.mono fun e =>
    by unfold c; rw [← Real.rpow_mul e.le, div_mul_cancel₀ _ pa.ne']
  have ct : c ≺[poly] 1 := by
    intro g
    have q := g.rpow (Moderate.powers0 _) (.const a) (.of_forall pa.le) (cp.mono le_of_lt)
    simp only [Real.one_rpow] at q
    show False; ugrow [q, e, ep, tiny]
  have pc : Ev (0 < c*δ) := by ugrow [cp, p]
  refine ⟨_, lazy_taper .wild pc (-a) (fun _ => by ugrow [ct, sm, r_pos]), fun k hk => ?_⟩
  have y : Ev (1 ≤ tw (c*δ) a k ∧ tw (c*δ) a k ≤ tw δ a k ∧
      c ^ a * tw δ a k ≤ tw (c*δ) a k) := by
    filter_upwards [cp, p, hk, show Ev (c ≤ 1) by ugrow [ct]] with _ cp p hk h
    unfold tw tau
    rw [← Real.mul_rpow cp.le (by positivity)]
    have t : c*δ ≤ δ := mul_le_of_le_one_left p.le h
    exact ⟨Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) pa.le, by gcongr, by
      rw [mul_add, mul_one, ← mul_assoc]
      gcongr⟩
  have eq : Ev (tw (c*δ) (-a) k = (tw (c*δ) a k)⁻¹) := by
    filter_upwards [pc, hk] with _ pc hk
    exact Real.rpow_neg (by unfold tau; positivity) _
  ugrow [ep, y, e, eq, taper_same pc (-a) (hk.mono (lt_of_lt_of_le one_pos))]

variable {s : Hy (ℝ → ℝ)}

namespace FloatHigh

variable (h : FloatHigh d z ε s)
include h

omit [Early] in
lemma scale {c : Hy ℝ} (sm : c ≲[poly] 1) : FloatHigh d (c • z) ε s :=
  { h with
    toSail := h.toSail.scale sm
    reliefQ := h.reliefQ.scale sm }

end FloatHigh

variable [Slow] [Deep] [TorAPI] [CylAPI] [Gravity.API]

lemma Sail.floats (h : Sail d z) : ∃ ε s, FloatHigh d z ε s := by
  obtain ⟨ε, t, p, y⟩ := h.relief
  obtain ⟨s, b, f⟩ := lag p t (d.J+4.5) (by positivity) r r_pos (by ugrow [])
  have hm : 0 < (d.m:ℝ) := by exact_mod_cast (show 0 < d.m from lt_of_lt_of_le (by decide) h.world.hm)
  obtain ⟨v, a, g⟩ := lag p t d.m hm (r/d.N) (by ugrow [r_pos, h.N1]) (by ugrow [h.N1])
  refine ⟨ε, s*v, h, b.mul a, p, t, y, fun k hk => ?_, ?_⟩
  · simp only [Pi.mul_apply]; ugrow [f k hk, g k hk]
  · intro k hk
    unfold Setup.w wt
    simp only [Pi.mul_apply]
    ugrow [p, f k hk, g k hk]

namespace FloatHigh

variable (h : FloatHigh d z ε s)
include h

omit [Deep] [TorAPI] [CylAPI] [Gravity.API] in
lemma afford {A : Hy ℝ} {i : Hy ℤ} {v : Hy Vec}
    (g : Ev (opened k)) (sm : A ≲[poly] d.w 6 k)
    (hv : Packet (d.G i) 64 k (s k^2 * Mode.wild.L k * Mode.wild.tax k * logFee k * A) v)
    (m : mass 1 v ≲[subp] Mode.wild.L k * s k/√k) :
    toll d z i k v ≲[subp] (Mode.wild.L k)⁻¹ := by
  have p := h.reliefQ i k _ v g hv
  have hk := (hot_opened g).k1
  have t : Mode.wild.tax k ≲[poly] 1 := by
    have big := (hot_opened g).big
    simp only [Mode.tax, Mode.E, Mode.δ]
    tempoR [big, hk]
  have y : Mode.wild.L k ≲ T k ^ (0.01:ℝ) := by
    simp only [Mode.L, Mode.q, Mode.δ, T, tau]
    ugrow [hk, r_pos]
  have lp : Ev (0 < Mode.wild.L k) := Mode.wild.qpos (by ugrow [hk])
  unfold cost at p
  tempoB [p, m, h.ep, h.tiny, h.fit hk, t, y, lp, sm, hk, T_one hk, fee_bound hk,
    split_w d hk 4.5, split_w d hk 4, split_w d hk 6]

variable [WaveAPI]

omit [Deep] [Gravity.API] in
lemma coarse_score :
    ∃ c : Hy ℝ, Ev (1 ≤ c) ∧ ∀ (i : Hy ℤ) (j : Hy ℝ), Ev (1 ≤ j) →
      score s (d.W i) j (Z z i) ≲[subp] c/j := by
  have m : Moderate (fun k => k^2) := by
    simpa only [Pi.mul_def, pow_two] using Moderate.id.mul Moderate.id
  obtain ⟨u, g⟩ := ev_exists.mp (h.fine.x_mem m h.base)
  refine ⟨1+|u|, .of_forall (le_add_of_nonneg_right (abs_nonneg _)), fun i j p => ?_⟩
  have e := h.trace (by norm_num) p (h.ψ p m ⟨u, g, .refl _⟩ i)
  unfold score
  ugrow [p, e, log_cost p, h.small _ p]

lemma descend
    (all : ∀ (i : Hy ℤ) (j : Hy ℝ), Ev (1 ≤ j) →
      score s (d.W i) j (Z z i) ≲[subp] 1) (hk : Ev (1 ≤ k)) (i : Hy ℤ) :
    score s (d.W i) k (Z z i) ≺[subp] 1 := by
  obtain ⟨c, p, g⟩ := h.coarse_score
  let w : Hy Window := ⟨sill, (c/r)^2, s⟩
  have hw : LiveRange .wild w := by
    refine ⟨h.toLazy, Mode.wild_high ?_ ?_, ?_, fun e => by cases e⟩ <;>
      simp only [w, sill] <;> tempo [p]
  refine comm_boost h.wildOK hw h.nice all ?_ ?_ hk i
  · intro l j pj bad
    change (b ^ (-0.61:ℝ)+(r*j)^(0.01:ℝ))*score s (d.W l) j (Z z l) ≲[subp] 1
    by_cases hi : j ≺ w.hi
    · have low : ¬ sill ≺ j := fun e => bad ⟨by ugrow [pj], e, hi⟩
      unfold sill at low
      have f := h.cool_score pj (by unfold Cool T tau; tempoR [low]) l
      simp only [score, Pi.one_apply] at f ⊢
      tempoR [low, f, pj, h.small _ pj]
    · simp only [w] at hi
      tempo [p, g l j pj, hi, pj]
  · intro i j active
    have pj := (hw.high_of active).one
    obtain ⟨a, c, q⟩ := h.coarse pj i
    exact ⟨_, _, h.good i, h.inv i, q, fun _ t m => h.afford (opens pj active.lo) c t m⟩

theorem sink (hk : Ev (1 ≤ k)) (i : Hy ℤ) :
    score s (d.W i) k (Z z i) ≺[poly] 1 := by
  obtain ⟨c, p, g⟩ := h.coarse_score
  let f : Hy (ℤ × ℝ → ℝ) := fun t => score s (d.W t.1) t.2 (Z z t.1)
  obtain ⟨t, q, e⟩ := top_pick (B:=subp) (R:=c) (x:=(i, k)) (fun t => 1 ≤ t.2) f hk
    (fun t ht => by unfold f; ugrow [g t.1 t.2 ht, ht])
  change f (i, k) ≺[poly] 1
  suffices f t ≺[poly] 1 by ugrow [this, e (i, k) hk]
  intro bad
  let a : Hy ℝ := (f t)⁻¹
  have sc (l : Hy ℤ) (j : Hy ℝ) (pj : Ev (1 ≤ j)) :
      Ev (score s (d.W l) j (Z (a • z) l) = |(f t)⁻¹| * f (l, j)) := by
    filter_upwards [(h.Wt l).ok, pj] with _ w p
    unfold a f score
    rw [Z_smul, map_smul, mass_smul w (bands.psi_band p _).ok]
    ring
  have u := (h.scale (c:=a) (by unfold a; ugrow [bad])).descend (fun l j pj => by
    ugrow [sc l j pj, e (l, j) pj]) q t.1
  have z := sc t.1 t.2 q
  simp only [Prod.mk.eta] at z
  show False
  ugrow [z, u, bad]

end FloatHigh

namespace Sail

variable [WaveAPI] (h : Sail d z)
include h

lemma weighted (hk : Ev (1 ≤ k)) (i : Hy ℤ) :
    mass (d.W i) (psi k (Z z i)) ≺[poly] target (d.w 4.5)⁻¹ k := by
  obtain ⟨_, s, t⟩ := h.floats
  have x := t.sink hk i
  unfold score at x
  simp only [target, Pi.inv_apply]
  ugrow [hk, x, t.fit hk]

lemma fleck (i : Hy ℤ) :
    Fleck poly (d.w 4.5)⁻¹ (Z z i) ∧ Fleck poly (d.w 6)⁻¹ (Z z i) := by
  have f : Fleck poly (d.w 4.5)⁻¹ (Z z i) := by
    intro k p
    ugrow [h.plain i (p.mono fun e => (bands.psi_band e (Z z i)).ok), h.weighted p i, subp_poly]
  refine ⟨f, ?_⟩
  intro k p
  have x := f p
  simp only [target, Pi.inv_apply] at x ⊢
  ugrow [x, T_one p, split_w d p 4.5, split_w d p 6]

lemma wide (hot : Hot k) (i : Hy ℤ) :
    mass (d.W i) (Q k (Z z i)) ≺[poly] target (d.w 4.5)⁻¹ k := by
  obtain ⟨j, p, e, g⟩ := Q_mass (k:=k) (by ugrow [hot.k1, hot.high])
    ((h.Wt i).mono (by ugrow [hot.k1]) hot.big) (h.ok i)
  have t := h.weighted p i
  unfold target at *
  ugrow [t, p, e, g, subp_poly, (h.moderate 4.5).inv.same p hot.k1 (by ugrow [e]), hot.k1]

lemma signal (hk : Ev (1 ≤ k)) : Blip poly d z (d.w 6)⁻¹ k := by
  rcases temp_cases hk with lo | hot
  · exact h.cool_graph hk lo
  have w := split_w d hk 6
  have one := T_one hk
  have y := h.w_pair hk
  have f := fee_bound hk
  refine h.recover subp_poly (h.moderate 6).inv (fun i => (h.fleck i).2) le_rfl hk
    (by simp only [Pi.inv_apply]; ugrow [w, one, y]) (fun _ i v hv => ?_)
  simp only [Pi.inv_apply] at hv
  have x := h.wild_Q hv hot
    (by ugrow [w, one, y, f, subp_poly])
    (by ugrow [w, one, y, f, subp_poly, split_w d hk 4, hk, hv.mass1 hk (by norm_num)])
  have t := h.weight_change hk hot.big hv (h.ok i)
  have a := h.wide hot i
  simp only [target, Pi.inv_apply] at a
  simp only [Cabin.D, gap_run, map_sub] at t
  ugrow [w, one, y, f, x, t, a, split_w d hk 4.5, subp_poly, hk]

theorem done : Decay d.toSetup z := by
  have hx := h.deliver_x subp_poly (h.moderate 6).inv (fun i => (h.fleck i).2) (fun _ => h.signal)
  have hh := h.deliver_h subp_poly (h.moderate 4.5).inv (fun i => (h.fleck i).1)
  have e (j : Fin 2) : Ev (partMap j ∘ mix z = z j) := .of_forall (funext fun _ => part_mix j)
  exact ⟨fun j => (hx.xClm _).congr (e j), fun j => (hh.hClm _).congr (e j)⟩

end Sail

end

section
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Adj
open SmoothBranching.Render SmoothBranching.Rig.Spaces

theorem makeAPI [Gravity.API] [TorAPI] [CylAPI] [WaveAPI] : API where
  decay hd hc hz := by
    obtain ⟨_, rfl, h⟩ := hd.sails hc hz
    exact h.done

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Adj.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj
