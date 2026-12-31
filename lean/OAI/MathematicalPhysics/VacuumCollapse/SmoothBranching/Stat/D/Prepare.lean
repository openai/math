module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err.Provider
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Chart.Canonical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Mass.PlanesAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Calendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.MusicAPI

/-!
# Preparing a statistical render

A classic calendar can be calibrated; a launch can feed the pre-solution
provider and also gives the spectral hypotheses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Render.ModuleShortcut
sb_fix_matrix

open Cyl

namespace Calendar.Classic

variable {C : Hy Calendar} (h : Calendar.Classic C)
include h

/-- Background assumptions for brightness. -/
public theorem weather [Gas.BoundsAPI] {d : Hy Core} (hd : Ev (d ∈ C.K)) : Weather d := by
  let k : Hy ℕ := 3000 + C.l
  refine Weather.of_harbor (k := k)
    (h.huge.mono (.of_forall (by exact_mod_cast Nat.le_add_left ..)))
    (h.old'.map Calendar.seeds) ?_
  filter_upwards [h.setup, hd] with _ hs hd
  have le : k ≤ gasBudget C.l := by
    rw [gasBudget_eq]
    have hle : C.l + 100 ≤ (C.l + 100)^3 := Nat.le_self_pow (by decide) _
    dsimp only [k]
    omega
  refine ⟨Gas.Harbor.of_image hs.compact _ (.inl rfl)
    (fun _ hm => .of_echo hs.hp (hs.loops hm).fst.fst.echo ((hs.gentle hm rfl).of_le le))
    (fun _ _ => rfl) (fun _ _ h => ⟨h.1.1, h.1.2.2⟩), ⟨_, hd, rfl⟩⟩

public theorem images :
    Ev ((cdGauge 2).Compact (Core.g '' C.K)) ∧
    Ev (∀ g ∈ Core.g '' C.K, Damping.Gentle C.l g ∧ ∃ p, 0 < p ∧ Cyl.Echo p g) := by
  constructor
  · filter_upwards [h.compact, h.high 2] with _ hc hi
    exact hc.image (fun d hd => (hc.mem hd).imp fun _ h => CdBall.lower h.1.1 hi)
      fun _ _ ε he => ⟨ε, he, fun _ _ h => CdBall.lower h.1.1 hi⟩
  · refine h.setup.mono fun hs => ?_
    rintro _ ⟨d,hd,rfl⟩
    exact ⟨(hs.gentle hd rfl).of_le (le_gasBudget _), _, hs.hp, (hs.loops hd).fst.fst.echo⟩

public theorem image_halo (g : Hy Tensor) (hg : Ev (g ∈ Core.g '' C.K)) (x : Hy (V 4)) (hx : Ev (x ≠ 0)) :
    Halo 1 {a | Sliced (EAlg.mat a)} (g x) := by
  obtain ⟨d,hd⟩ := ev_exists.mp hg
  exact (h.halo (ev_and.mp hd).1 hx).congr (hd.mono fun h => congrFun h.2 _)

public theorem image_nice (g : Hy Tensor) (hg : Ev (g ∈ Core.g '' C.K)) : CNice sharp 1 1 g := by
  obtain ⟨d,hd⟩ := ev_exists.mp hg
  exact (h.bg (ev_and.mp hd).1).g.congr (ev_and.mp hd).2

public theorem calibrate [Gas.BoundsAPI] [Freq] [Later] [Chart.CalibrateAPI] :
    ∃ c : Hy Chart, Chart.Valid c ∧ Std 1 c.B ∧
      ∀ d : Hy Core, Ev (d ∈ C.K) → Mass.Day c d := by
  obtain ⟨c,hc,sB,hcal⟩ := Chart.calibrate (h.old'.map fun C => Core.g '' C.K)
    (h.old'.map Calendar.l) h.huge h.images.1 h.images.2 h.image_nice h.image_halo
  exact ⟨c,hc,sB,fun d hd =>
    ⟨h.bg hd, h.weather hd, hcal _ (hd.mono fun hd => ⟨_, hd, rfl⟩)⟩⟩

end Calendar.Classic

local notation "N" => Freq.N

/-! ## Launching -/

public theorem good_numbers {a : ℝ} (ha : 0 < a) :
    ∃ ag δ, GoodAg ag ∧ ag ≤ a ∧ GoodDelta ag δ := by
  obtain ⟨ag, hp, h⟩ := exists_between (lt_min ha (by norm_num [gap] : 0 < gap))
  obtain ⟨δ, hd⟩ := exists_between (by positivity : 0 < ag / 1000000000)
  exact ⟨ag,δ,⟨hp,(lt_min_iff.mp h).2⟩,(lt_min_iff.mp h).1.le,hd⟩

public theorem compatibility [Freq] [Later] [Wave.Data] [Mass.BrightTheory] [Mass.PlanesAPI]
    {K : Hy (Set Core)} {P : Hy ℕ} {δ : ℝ} {op : Hy Divider} {c : Hy Chart}
    {d : Hy Core} {bs : Family (Backstage NoiseSlot)}
    (hr : Regime K P) (hop : Divider.Good op)
    (hy : Mass.Day c d)
    (hx : Scene c d (Mass.budget c d (op.face d)) P δ bs) :
    Err.Matched d δ (bs.toTroupe N c) op ∧ Spectral ((bs.toTroupe N c).wave 0) := by
  constructor
  · exact ⟨_,hy.rapid,fun _ hu => Mass.PlanesAPI.rule (hr.span hy.valid) hy hop hx hu.toSmall⟩
  · have hz : Boost δ (0 : Hy Tensor) :=
      fun i => CNice.null.congr (.of_forall (rpd_zero i).symm)
    exact ⟨_,_,hy.background,hy.rapid,
      (Mass.PlanesAPI.rule (hr.span hy.valid) hy hop hx ⟨.null,.zero⟩ hz).paired⟩

public theorem repeats [Freq]
    {K : Hy (Set Core)} {P : Hy ℕ} {ag δ : ℝ} {cast : Family (Core → Troupe NoiseSlot)}
    (h : Troupe.Good K P ag δ cast) (d : Hy Core) (hd : Ev (d ∈ K)) :
    Ev (∀ i, Loops P ((cast d).wave 0 i)) := by
  obtain ⟨n,hn⟩ := h.exact
  filter_upwards [hn,hd] with _ he hd i
  have h := (he d hd).echo .wave P (dvd_refl _) 0 i
  rw [map_zero] at h
  exact h.symm

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
