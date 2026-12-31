module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Scintilla
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Illation
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.CargoLot
import OAI.NumberTheory.Langlands.Price.Mass

/-!
# Frequent relighting and asymptotically conserved wages

On a domain filter where aperture tends to zero, mask averages of
a weight `w` can be chosen converging to it and `w` is a norm limit
of weights whose wages flare eventually, one gets scintillation of
its wage. The fixed-payroll lot doesn't itself need to cover those
flares (which may require shrinking the domain as `w` is approximated).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Cache Sweep Filter Topology
open UpperHalfPlane (I)

variable {M : Type} {X Y : Dial} {u : Parcel M X Y}
    {bx by' : ℚ} {L : Filter (Task M)}

structure Wet (u : Parcel M X Y) (D : Set (Task M)) (bx by' : ℚ) (L : Filter (Task M)) :
    Prop where
  tends : Tendsto (fun τ => τ.a) L (𝓝 0)
  mem : ∀ᶠ τ in L, τ ∈ D
  drops : ∃ U : Set ℚ, U.Infinite ∧ ∀ᶠ τ in L,
    u.XDrops U {s | s ∈ D ∧ s.mask = τ.mask ∧ s.label = τ.label} bx ∧
    u.YDrops U {s | s ∈ D ∧ s.mask = τ.mask ∧ s.label = τ.label} by'

variable {V : Type} [SeminormedAddCommGroup V] [NormedSpace ℂ V]
  {x : V → X.C.Obj → ℂ} {y : V → Y.C.Obj → ℂ} {t : Terms M V} {c : ℝ}

namespace CargoLot

theorem scintillates (h : CargoLot u t c x y) (q : Wet u t.domain bx by' L)
    {B : Submodule ℂ V} (ok : (B : Set V) = t.ok) {w : V} (hw : w ∈ t.ok)
    (avg : ∀ δ, 0 < δ → ∀ᶠ τ in L, ∃ v ∈ t.ok, t.avg τ.mask w v ∧ dist v w < δ)
    (light : w ∈ closure {v | v ∈ t.ok ∧ ∀ᶠ τ in L, u.Flare t.grid τ (fun a => (x v a).re)}) :
    Scintillates u t.grid bx by' L (fun a => (x w a).re) (fun a => (y w a).re) := by
  intro ε hp
  let d := max 1 c
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ := ε/2/d
  have pp : 0 < δ := by unfold δ; positivity
  have j := h.mono (le_max_right 1 c)
  have adj (v : V) (hv : v ∈ t.ok) (dd : dist v w < δ) :
      Adjacent X (ε/2) (fun a => (x v a).re) (fun a => (x w a).re) := by
    have sub : v - w ∈ t.ok := by
      rw [← ok] at hv hw ⊢
      exact B.sub_mem hv hw
    intro a
    have eq := j.left.plus sub hw (by simpa using hv) a
    rw [sub_add_cancel] at eq
    beta_reduce
    rw [eq, Complex.add_re, add_sub_cancel_right]
    exact (j.left.bound_real sub a).trans
      (mul_le_mul_of_nonneg_right (by
        rw [← dist_eq_norm_sub, mul_comm]
        exact ((lt_div_iff₀ hd).mp dd).le)
        ((X.price I).mass_nonneg a))
  obtain ⟨z, ⟨hz, lit⟩, dz⟩ := Metric.mem_closure_iff.mp light δ pp
  rw [dist_comm] at dz
  obtain ⟨U, hi, drops⟩ := q.drops
  have st := q.tends.eventually (illation t.deg hi (fun _ => d*‖w‖*2) (half_pos hp))
  have nn := mul_nonneg hd.le (norm_nonneg w)
  filter_upwards [avg δ pp, lit, drops, st, q.mem] with τ v hz' dr qa hτ
  obtain ⟨v, hv, hv', dv⟩ := v
  have mem : τ ∈ t.slice τ.mask τ.label := ⟨hτ, rfl, rfl⟩
  constructor
  · intro op g
    apply Adjacent.mono _ (half_le_self hp.le)
    exact (h.cargo.xSpire _ _ _ hw).drift dr.1 nn (j.left.bound_real hw) mem qa g
  · intro op g
    rw [← add_halves ε]
    refine Adjacent.trans ?_ (adj _ hv dv)
    exact (h.cargo.ySpire _ _ _ hw hv hv').drift dr.2 nn (j.right.bound_real hw) mem qa g
  · exact ⟨_, hz', h.left.real hz, (adj _ hz dz).mono (half_le_self hp.le)⟩

end CargoLot

namespace Wet

/-- Sampling apertures over a common interval with two slopes. -/
def pool (m : Meter) (bx by' : ℚ) (r : ℚ) : Set ℚ :=
  {a | a ∈ Set.Ioc 0 r ∧
    m.R * (a + |(bx:ℝ)*a|) ≤ 1 ∧ m.R * (a + |(by':ℝ)*a|) ≤ 1}

lemma pool_infinite (m : Meter) (bx by' : ℚ) {r : ℚ} (hr : 0 < r) :
    (pool m bx by' r).Infinite := by
  have small (b : ℚ) : ∀ᶠ a : ℚ in 𝓝 0, m.R * (a + |(b:ℝ)*a|) ≤ 1 := by
    have : Continuous (fun a : ℚ => m.R * (a + |(b:ℝ)*a|)) := by fun_prop
    exact this.continuousAt.eventually (ge_mem_nhds (by simp))
  have : pool m bx by' r ∈ 𝓝[>] 0 := by
    filter_upwards [Ioc_mem_nhdsGT hr, (small bx).filter_mono nhdsWithin_le_nhds,
      (small by').filter_mono nhdsWithin_le_nhds] with a h p q
    exact ⟨h,p,q⟩
  obtain ⟨b,hb,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp this
  exact (Set.Ioo_infinite hb).mono h

structure Pair (u : Parcel M X Y) (m : Meter) (bx by' : ℚ) (τ : Task M) : Prop where
  rate : 0 < (u τ).rate
  x : ∃ op ∈ (u τ).T (τ.label + bx*τ.a),
    m.Clutches X X op.tgt.ob τ.a ((τ.label + bx*τ.a : ℚ) - (τ.label:ℝ)) (u τ).rate
  y : ∃ op ∈ (u τ).S (τ.label + by'*τ.a),
    m.Clutches X Y op.tgt.ob τ.a ((τ.label + by'*τ.a : ℚ) - (τ.label:ℝ)) (u τ).rate

variable {D : Set (Task M)} {m : Meter} {r : ℚ}

lemma small {a b ℓ : ℚ} (h : m.R * (a + |(b:ℝ)*a|) ≤ 1) :
    m.Small I a ((ℓ + b*a : ℚ) - (ℓ:ℝ)) 1 :=
  ⟨by norm_num, le_rfl, by simpa using h⟩

lemma pool_drops
    (h : ∀ a ∈ Set.Ioc 0 r, ∃ τ ∈ D, τ.a = a ∧ Pair u m bx by' τ) :
    u.XDrops (pool m bx by' r) D bx ∧ u.YDrops (pool m bx by' r) D by' := by
  constructor
  · intro a p
    obtain ⟨τ, hτ, rfl, e⟩ := h a p.1
    obtain ⟨op, hop, g⟩ := e.x
    refine ⟨τ,hτ,rfl,e.rate,op,hop, fun v => ?_⟩
    simpa [← one_add_one_eq_two] using (g I 1 (small p.2.1) v).mass
  · intro a p
    obtain ⟨τ, hτ, rfl, e⟩ := h a p.1
    obtain ⟨op, hop, g⟩ := e.y
    refine ⟨τ,hτ,rfl,e.rate,op,hop, fun v => ?_⟩
    simpa [← one_add_one_eq_two] using (g I 1 (small p.2.2) v).mass

lemma of_pair (tends : Tendsto (fun τ => τ.a) L (𝓝[>] 0)) (hr : 0 < r)
    (h : ∀ᶠ τ in L, ∀ a ∈ Set.Ioc 0 r,
      {τ with a := a} ∈ D ∧ Pair u m bx by' {τ with a := a}) :
    Wet u D bx by' L where
  tends := tends.mono_right nhdsWithin_le_nhds
  mem := by
    filter_upwards [h, tends.eventually (Ioc_mem_nhdsGT hr)] with τ p q
    exact (p τ.a q).1
  drops := by
    refine ⟨_, pool_infinite m bx by' hr, ?_⟩
    filter_upwards [h] with τ p
    exact pool_drops fun a ha => ⟨_, ⟨(p a ha).1, rfl, rfl⟩, rfl, (p a ha).2⟩

end Wet

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
