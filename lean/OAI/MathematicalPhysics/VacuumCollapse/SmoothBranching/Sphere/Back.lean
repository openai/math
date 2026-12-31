module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereRide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DampingCycleAPI

/-!
# Slow cycles in chamber coordinates

Passage between the two shadowing interfaces. In chamber coordinates the
cycle is traversed with the same phase or the opposite phase depending
on the chamber; here the cycles themselves are even, so that both
chambers see the same input.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false

@[expose] public section
noncomputable section

open Bichar Cyl Ultra Filter Set Real
open scoped Topology ContDiff Matrix.Norms.Elementwise

theorem Tick.zero (P : Hy ℝ) : Tick P 0 0 := ⟨0, by simp [Near]⟩

theorem Tick.sgn {P s : Hy ℝ} {u : ℝ} (c : Ch) (h : Tick P s u) :
    Tick P (c.sgn * s) (c.sgn * u) := by
  cases c <;> simp only [Ch.sgn, neg_mul, one_mul]
  · exact h.neg
  · exact h
  · exact h

private theorem plus_mono {U W : Set (V 4)} {g : UIdx → Met} {c : UIdx → Corr} {b : Met}
    (h : Plus uf g c b W) (ho : IsOpen U) (hs : U ⊆ W) : Plus uf g c b U := by
  have ht : throughSet b U ⊆ throughSet b W := by
    intro x hx
    exact ⟨hx.1, fun t ht => hs (hx.2 t ht)⟩
  exact {
    op := ho
    regular := fun z hz => h.regular z (hs hz)
    eventually_regular := fun z hz => h.eventually_regular z (hs hz)
    metric := fun z hz => h.metric z (hs hz)
    lives := fun a ha => h.lives a (ht ha)
    flow := fun a ha => h.flow a (ht ha)
    corr := ⟨fun z hz => h.corr.regular z (hs hz),
      fun z hz => h.corr.eventually_regular z (hs hz),
      fun z hz => h.corr.value z (hs hz), fun z hz => h.corr.vert z (hs hz)⟩
    proj := fun a ha => h.proj a (ht ha)
    full := fun a ha => h.full a (ht ha)
  }

theorem base_of_tick (Q : Hy ℝ) {g : Hy Fabric} {seed : ℝ → Fabric}
    (hb : ∀ u, Base (seed u))
    (ht : ∀ {a : Hy ℝ} {u}, Tick Q a u →
      TendsCOn 0 uf (fun _ => met (dilate (exp a) g)) (met (seed u)) X) :
    Ev (Base g) := by
  refine stable_base_met (n := 0) zero_lt_one fun j => ?_
  obtain ⟨u, h⟩ := exists_tick Q (fun [i : UIdx] => Cyl.shift (j i * (1 : ℕ)))
  have t := ht h
  simp only [exp_shift] at t
  exact ⟨_, hb u, t⟩

namespace Ride

variable {n : ℕ} {p q : Hy ℕ} {g gb : Hy Fabric} {d : Hy Corr}
  {seed : ℝ → Fabric} (H : Ride n p g gb d seed q)
include H

theorem positive : Ev (0 < Cyl.shift p) := H.long.ev (eventually_gt_atTop _)

theorem echo_corr : Ev (Echo p d.fwd ∧ Echo p d.bwd) := by
  filter_upwards [H.periodic_corr] with i he
  rw [exp_shift] at he
  exact ⟨fun x => congrArg (fun c => c.fwd x) he, fun x => congrArg (fun c => c.bwd x) he⟩

theorem seed_sign (c : Ch) (u : ℝ) : seed (c.sgn * u) = seed u := by
  cases c <;> simp [H.even]

theorem plus_zero : Plus uf (fun _ => met g) (fun _ => d) (met (seed 0)) X := by
  have h := H.plus (Tick.zero _)
  unfold Corr.dilate dilate at h
  simpa only [exp_zero, one_smul] using h

theorem cd : Ev (ContDiffOn ℝ n g X ∧ ContDiffOn ℝ n gb X) := by
  filter_upwards [H.regular] with i h
  exact ⟨fun z hz => (h z hz).1.contDiffWithinAt, fun z hz => (h z hz).2.1.contDiffWithinAt⟩

theorem base : Ev (Base g) :=
  base_of_tick (Cyl.shift q) H.base_seed fun h => (H.plus h).metric

theorem base_aux : Ev (Base gb) :=
  base_of_tick (Cyl.shift q) H.base_seed fun h => tendsCOn_met (fun x hx => (H.aux h x hx).of_le bot_le)

variable (hn : 2 ≤ n)
include hn

theorem live : Ev (Live g ∧ Live gb) := by
  filter_upwards [H.cd, H.base, H.base_aux] with i hc hg hb
  have hm : (2 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  exact ⟨hg.good.live (hc.1.of_le hm), hb.good.live (hc.2.of_le hm)⟩

variable [ChangeAPI]

/-- Simple overlap of the corrections on inner slices. -/
theorem inside :
    Ev (∀ x ∈ Cyl.inside,
      (backCorr .i gb g d).fwd x = d.fwd (ofI x) ∧
      (backCorr .i gb g d).bwd x = d.bwd (ofI x)) := by
  filter_upwards [H.live hn, H.regular] with i hl h x hx
  exact inside_corr hl.2 hl.1 hx (h _ (ofI_ne x)).2.2.self_of_nhds.1

theorem plus_chamber (c : Ch) {a : Hy ℝ} {u : ℝ} (ht : Tick (Cyl.shift q) a u) :
    Plus uf (fun _ => Bichar.shift a (back c g)) (fun _ => (backCorr c gb g d).shift a)
      (back c (seed u)) (face c (seed u)) := by
  have hm : (2 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hs := ht.sgn c
  have hc := plus_back (H.plus hs) (fun z hz => (H.aux hs z hz).of_le hm) c
  rw [H.seed_sign] at hc
  unfold Bichar.shift
  simp only [backCorr_shift, back_shift]
  exact hc

theorem swim_chamber (c : Ch) {U : Set (V 4)}
    (hU : IsOpen U) (hs : ∀ a : ℝ, MapsTo (· + tx a 0) U U)
    (hf : ∀ {b}, Base b → U ⊆ face c b) :
    Swim n (Cyl.shift p) (back c g) (backCorr c gb g d) (fun u => back c (seed u)) U
      (Cyl.shift q) where
  toLooping := H.toLooping
  periodic := by
    filter_upwards [H.periodic] with i he
    exact funext (he.back c)
  periodic_corr := by
    filter_upwards [H.periodic_aux, H.periodic, H.echo_corr] with i hb hg hd
    exact backCorr_period c hb hg hd.1 hd.2
  regular := by
    have hm : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    filter_upwards [H.live hn, H.cd, H.regular, H.base, H.base_aux] with i hl hc hr hg hb z hz
    exact ⟨(contDiff_back hm hc.1 c).contDiffAt, regular_backCorr hm hl.2 hl.1 hc.2 hc.1
      (hf hb hz) (hf hg hz) (hr _ (place_ne c z)).2.2⟩
  stable := hs
  plus ht := plus_mono (H.plus_chamber hn c ht) hU (hf (H.base_seed _))

omit H hn [ChangeAPI] in
private theorem continuous_rad_sp : Continuous (fun z : V 4 => rad (sp z)) :=
  continuous_rad.comp (spCLM _).continuous

theorem swim_i : Swim n (Cyl.shift p) (gi g) (backCorr .i gb g d)
    (fun u => gi (seed u)) {z | rad (sp z) < 0.14} (Cyl.shift q) := by
  refine H.swim_chamber hn .i (isOpen_lt continuous_rad_sp continuous_const) ?_ ?_
  · simp only [MapsTo, mem_ofPred, sp_add, sp_tx, add_zero]
    exact fun _ _ h => h
  · intro _ h _ hz
    exact h.face_i (le_of_lt hz)

theorem swim_e : Swim n (Cyl.shift p) (ge g) (backCorr .e gb g d)
    (fun u => ge (seed u)) {z | 0.112 < rad (sp z)} (Cyl.shift q) := by
  refine H.swim_chamber hn .e (isOpen_lt continuous_const continuous_rad_sp) ?_ ?_
  · simp only [MapsTo, mem_ofPred, sp_add, sp_tx, add_zero]
    exact fun _ _ h => h
  · intro _ h _ hz
    exact h.face_e (le_of_lt hz)

theorem swim_d : Swim n (Cyl.shift p) (gd g) (backCorr .d gb g d)
    (fun u => gd (seed u)) {z | rad (sp z) < diskRadius 0.112} (Cyl.shift q) := by
  refine H.swim_chamber hn .d (isOpen_lt continuous_rad_sp continuous_const) ?_ ?_
  · simp only [MapsTo, mem_ofPred, sp_add, sp_tx, add_zero]
    exact fun _ _ h => h
  · intro _ h _ hz
    exact h.face_d (le_of_lt hz)

/-! ## Frequency damping -/

open Damping
variable [CycleAPI]

theorem freq_i {f : ℝ → ℝ} (hc : Continuous f) (hp : Function.Periodic f 1)
    (hs : ∀ u, Freq (f u) (gi (seed u)) coreI) :
    Ev (Freq (∫ x in (0 : ℝ)..1, f x) (gi g) coreI) :=
  (H.swim_i hn).freq isCompact_coreI
    (fun _ hz => lt_of_le_of_lt (show _ ≤ (0.138 : ℝ) from hz) (by norm_num)) hc hp hs

theorem freq_d {f : ℝ → ℝ} (hc : Continuous f) (hp : Function.Periodic f 1)
    (hs : ∀ u, Freq (f u) (gd (seed u)) coreD) :
    Ev (Freq (∫ x in (0 : ℝ)..1, f x) (gd g) coreD) :=
  (H.swim_d hn).freq isCompact_coreD
    (fun _ hz => lt_of_le_of_lt (show _ ≤ diskRadius 0.115 from hz)
      (diskRadius_strictAntiOn (by norm_num) (by norm_num) (by norm_num))) hc hp hs

theorem ma_mean {f : ℝ → ℝ} (hc : Continuous f) (hp : Function.Periodic f 1)
    (hs : ∀ u, Ma (f u) (seed u)) :
    Ev (Ma (∫ x in (0 : ℝ)..1, f x) g) := by
  filter_upwards [H.base, H.freq_i hn hc hp (fun u => (hs u).i),
    H.freq_d hn hc hp (fun u => (hs u).d)] with i hb hi hd
  exact ⟨hb, hi, hd⟩

theorem ma {ν : ℝ} (hs : ∀ u, Ma ν (seed u)) : Ev (Ma ν g) := by
  simpa using H.ma_mean hn continuous_const (fun _ => rfl) hs

theorem damped {k : ℕ} (hs : ∀ u, Damped k (seed u)) : Ev (Damped k g) :=
  H.ma hn hs

end Ride

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
