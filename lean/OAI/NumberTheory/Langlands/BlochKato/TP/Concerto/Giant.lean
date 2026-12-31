module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Sounding
import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Collapse
import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Modulus

/-!
# Giant backlash: epoch calculation
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Set Filter Scale Amp
open scoped NNReal ENNReal Topology

namespace Concerto

variable {E : Point} {C : Concerto E Amp.w} {P : Tactus C}
variable {T : Zoom E} {I : ℕ → Type} [∀ n, Finite (I n)]
variable {x y : ℕ} {S : Finset ℕ} {η : ℝ}
variable {j k : ℕ → ℕ} {e : ℕ → C.Edge x y}
variable {b : Band} {r : ℝ≥0} {f : C.Edge x y}

/-- Bigger batch, for the very small charges in the backlash. -/
abbrev stadium : Batch := ensemble 200

namespace Cascade

/-- Extra law: Gear on blown-up pulses, the original pulses in ice. -/
structure Mighty (F : Cascade C T I) (P : Tactus C) : Prop extends F.Flowing P where
  grow {x y : ℕ} {e : ℕ → C.Edge x y} {k : ℕ → ℕ} (d : P.Drive e k) (hi : High k)
    {u : C.Pulse T I x k} {v : C.Pulse T I y (C.later e k)}
    (hu : C.Low room u) (hv : C.Low room v)
    {z} (den : Den z)
    (h : C.AtGear e k (T.hz _ z u) (T.hz _ z v)) :
    F.Resonates e k u v

end Cascade

lemma Fork.giant_cost (T : Zoom E) (p : Probe k) {A : ℕ → Set E.M}
    (st : ∀ᶠ n in uf.f, E.Stable (A n))
    (play : ∀ m : Fork T stadium, ∀ᶠ s in roll T stadium, m s ∈ A s.n) :
    ∀ᶠ n in uf.f, E.cost (A n) ≤ debit (100*k n) := by
  have size : ∀ᶠ n in uf.f, n^200 ≤ Nat.card (stadium n) :=
    .of_forall fun n => by simp
  have hs : ∀ᶠ n in uf.f, unit n ≤ Nat.card (stadium n) * (2 ^ (100*k n) : ℝ)⁻¹ := by
    growth [p, huge_N, size, Eventually.of_forall (f := uf.f) unit_eq]
  filter_upwards [collapse_at T stadium (fun _ => univ) A
    (.of_forall fun _ => Point.stable_univ) st hs (fun u _ => play (.raw u))] with n h
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat] at h
  simpa [debit] using (E.le_h (mem_univ (1 : E.M)) (A n)).trans h

private lemma dyadic_den (p : Probe k) {d : ℕ → ℕ}
    (small : ∀ᶠ n in uf.f, d n ≤ (2^(k n+1))^16) :
    Den (uf.cls fun n => (2:ℤ)^(d n)) := by
  apply dyadic
  growth [p,huge_N,small]

lemma succ_gain (p : Probe k) {x : HR} (hx : QP x) :
    x * W k ≤ W (fun n => k n + 1) / 2 := by
  rw [W_succ]
  growth [one_le_W k, p.high.gap hx, p.high.gap (x := 1) (by growth)]

omit [∀ n, Finite (I n)] in
lemma Track.atGear_dyadic (d : ℕ → ℕ)
    (u : C.PulseTrack T I x k)
    (v : C.PulseTrack T I y (C.later e k))
    (h : ∀ᶠ s in roll T I, ((2^d s.n:ℕ) • u s, (2^d s.n:ℕ) • v s) ∈ C.gear (e s.n) (k s.n)) :
    C.AtGear e k
      (T.hz _ (uf.cls fun n => (2:ℤ)^d n) u.val)
      (T.hz _ (uf.cls fun n => (2:ℤ)^d n) v.val) := by
  have rows : ∀ᶠ ω in T.env, ∀ i, ((2^d (T.idx ω):ℕ) • T.rep u.val ω i,
      (2^d (T.idx ω):ℕ) • T.rep v.val ω i) ∈ C.gear (e (T.idx ω)) (k (T.idx ω)) :=
    (u.test₂ v (fun s x y =>
      ((2^d s.n:ℕ) • x, (2^d s.n:ℕ) • y) ∈ C.gear (e s.n) (k s.n))).mpr h
  have cl : uf.cls (fun n => ((2^d n : ℕ) : ℤ)) = uf.cls (fun n => (2:ℤ)^d n) := by simp
  filter_upwards [rows,T.rep_hz cl u.val,T.rep_hz cl v.val] with ω h hu hv
  rw [hu,hv,natCast_zsmul,natCast_zsmul]
  exact h

namespace Cascade.Mighty

variable {F : Cascade C T I} (g : P.Steady) (a : F.Mighty P)
    (boost : P.booster f) (p : Probe k)
include g a boost p

lemma step (j) (succ : j = fun n => k n + 1)
    (u : C.PulseTrack T I x j)
    (v : C.PulseTrack T I y (C.later (fun _ => f) j))
    (hu : C.Low (W j) u.val)
    (hv : C.Low (W (C.later (fun _ => f) j)) v.val)
    {z} (den : Den z) (h : C.AtGear (fun _ => f) j (T.hz _ z u.val) (T.hz _ z v.val)) :
    C.AtGear (fun _ => f) k (u.down k).val (v.down _).val ∧
    ∀ᶠ s in roll T I, u s ∈ (C.voice x _).ball (w (j s.n)/2) := by
  have pre := g.probe (g.boost_ok boost) p
  have post : P.Drive (fun _ => f) j := succ.symm ▸ Tactus.drive_succ g pre
  have le : k ≤ᶠ[uf.f] j := succ.symm ▸ Eventually.of_forall (fun _ => Nat.le_succ _)
  have high : High j := succ.symm ▸ p.high
  have q := hu.mono post.fine.W_le_hush
  have r := hv.mono (g.later_fine post).W_le_hush
  have res := a.grow post high q.relax r.relax den h
  constructor
  · exact a.probe pre p
      (a.low_down post.fine pre.fine le hush_pos q)
      (a.low_down (g.later_fine post) (g.later_fine pre) (g.later_le pre le) hush_pos r)
      (a.toFlowing.down_pair g post pre le q.relax r.relax res)
  · have eq : C.later (fun _ => f) j = k := by
      funext n
      exact (g.boost_lag boost (j n)).trans (by rw [succ]; rfl)
    have noise : pitch⁻¹ ≤ 1 := by growth [pitch_huge]
    have low := a.toFlowing.press g boost post q.relax r.relax res
      (noise.trans (one_le_W _)) hv
    refine u.bound (fun n => w (j n)/2) low ?_
    intro t qp
    rw [vol_div, eq, succ, show vol (fun _ => 2) = 2 from ?_]
    · exact succ_gain p qp
    · unfold vol; ultra with n; simp

end Cascade.Mighty

namespace Fork

variable (m : Fork T I) (u : ℕ → C.Stream x)

lemma weight (h : ∀ᶠ n in uf.f, u n (k n) ∈ (C.voice x _).ball (w (k n))) :
    C.Low (W k) ((m.act u).read k).val :=
  ((m.act u).read k).low ((atSlots T I h).mono fun _ b => (C.voice _ _).stable _ _ b)

omit [∀ n, Finite (I n)] in
lemma step (h : ∀ᶠ n in uf.f, C.Compatible (u n)) (le : k ≤ᶠ[uf.f] j) :
    (((m.act u).read j).down k).val = ((m.act u).read k).val :=
  (m.act u).step_read le ((atSlots T I h).mono fun s c _ _ h =>
    (E.equivar_linearMap (C.lower x h) (m s) _).trans (congrArg _ (c h)))

end Fork

namespace Cascade.Mighty

variable {F : Cascade C T stadium} (g : P.Steady) (a : F.Mighty P)
    (boost : P.booster f) (p : Probe k)
include g a boost p

/-- Backlash step, ready for amplification. -/
theorem cost :
    ∀ᶠ n in uf.f, ∀ (u : C.Stream x) (v : C.Stream y) (d : ℕ), d ≤ (2^(k n+1))^16 →
      C.Compatible u → C.Compatible v →
      u (k n+1) ∈ (C.voice x _).ball (w (k n+1)) →
      v (C.lag f (k n+1)) ∈ (C.voice y _).ball (w (C.lag f (k n+1))) →
      ((2^d:ℕ) • u (k n+1), (2^d:ℕ) • v (C.lag f (k n+1))) ∈ C.gear f (k n+1) →
      E.cost {m | (m • u (k n), m • v (C.lag f (k n))) ∈ C.gear f (k n) ∧
        m • u (k n+1) ∈ (C.voice x _).ball (w (k n+1)/2)} ≤ debit (100*k n) := by
  refine uf.eventually_forall.mpr fun u => uf.eventually_forall.mpr fun v =>
    uf.eventually_forall.mpr fun d => Ultrafilter.eventually_imp.mpr fun small =>
    Ultrafilter.eventually_imp.mpr fun cu => Ultrafilter.eventually_imp.mpr fun cv =>
    Ultrafilter.eventually_imp.mpr fun hu => Ultrafilter.eventually_imp.mpr fun hv =>
    Ultrafilter.eventually_imp.mpr fun h => ?_
  have o := g.boost_ok boost
  refine Fork.giant_cost T p (.of_forall ?_) ?_
  · rintro n m m' ⟨edge,bd⟩
    change (((m*m') • _, (m*m') • _) ∈ _) ∧ (m*m') • _ ∈ _
    rw [mul_smul,mul_smul,mul_smul]
    exact ⟨g.stable o _ m edge,(C.voice _ _).stable _ m bd⟩
  intro m
  let j n := k n+1
  let e := fun _ : ℕ => f
  have le : k ≤ᶠ[uf.f] j := .of_forall fun _ => Nat.le_succ _
  have le' : C.later e k ≤ᶠ[uf.f] C.later e j := g.later_le (g.probe o p) le
  obtain ⟨edge,bd⟩ := a.step g boost p j rfl
    ((m.act u).read j) ((m.act v).read (C.later e j))
    (m.weight u hu) (m.weight v hv) (dyadic_den p small)
    (Track.atGear_dyadic d _ _ (by
      filter_upwards [atSlots T stadium h] with s gear
      change ((2^d s.n:ℕ) • m s • u s.n (j s.n), (2^d s.n:ℕ) • m s • v s.n (C.later e j s.n)) ∈ _
      rw [smul_comm _ (m s),smul_comm _ (m s)]
      exact g.stable o _ (m s) gear))
  rw [m.step u cu le, m.step v cv le', Track.atGear] at edge
  exact edge.and bd
