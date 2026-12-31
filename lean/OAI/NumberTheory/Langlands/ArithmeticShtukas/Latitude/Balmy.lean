module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.Domain
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Warmth of palettes

Blue: hub in a good position, speed bounded below.
Red: additionally each paid ray is funded near the limiting pose.
These are open conditions by definition, useful both at the limit and
eventually along trajectories.

Further high-activation conditions (daylight compact) are donor-local
and are logically separate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude

open LatticeModifications Clearance

variable {Leg : Type}
variable {c : ClockData Leg} {D : Domain c}

open Filter Topology

structure Balmy (D : Domain c) (t : c.Color) : Prop where
  colors : D.K ∈ 𝓝 t
  lower (i) : D.σ < c.speed t i

variable {I : Type*} [Fintype I]

structure Fertile (D : Domain c) (cols : I → c.Color) (h : I → ℚ) : Prop where
  colors (i) : D.K ∈ 𝓝 (cols i)
  load : ∀ᶠ u in 𝓝 cols, Load c D.σ u h

variable {t : c.Color} {cols : I → c.Color} {h : I → ℚ} {J : Type*} {l : Filter J}

lemma Balmy.mem (b : Balmy D t) : t ∈ D.K :=
  mem_of_mem_nhds b.colors

lemma Balmy.eventually [Fintype Leg] (b : Balmy D t) : ∀ᶠ t in 𝓝 t, Balmy D t := by
  have : ∀ᶠ t in 𝓝 t, ∀ i, D.σ < c.speed t i :=
    eventually_all.mpr fun i =>
      ((continuous_apply i).comp c.continuous_speed).continuousAt.eventually
        (lt_mem_nhds (b.lower i))
  exact (this.and (eventually_eventually_nhds.mpr b.colors)).mono fun _ h => ⟨h.2, h.1⟩

lemma Fertile.mem (f : Fertile D cols h) (i) : cols i ∈ D.K :=
  mem_of_mem_nhds (f.colors i)

lemma Fertile.now (f : Fertile D cols h) : Load c D.σ cols h :=
  f.load.self_of_nhds

lemma Fertile.positive (f : Fertile D cols h) (g : D.Good) (i) : 0 < h i := by
  exact_mod_cast g.pos.trans_le (f.now.base i)

lemma Fertile.eventually (f : Fertile D cols h) : ∀ᶠ u in 𝓝 cols, Fertile D u h := by
  have : ∀ᶠ u in 𝓝 cols, ∀ i, D.K ∈ 𝓝 (u i) :=
    eventually_all.mpr fun i =>
      (continuous_apply i).continuousAt.eventually (eventually_eventually_nhds.mpr (f.colors i))
  exact (this.and (eventually_eventually_nhds.mpr f.load)).mono fun _ h => ⟨h.1, h.2⟩

lemma Fertile.along (f : Fertile D cols h) {u : J → I → c.Color}
    (e : ∀ i, Tendsto (fun j => u j i) l (𝓝 (cols i))) :
    ∀ᶠ j in l, Fertile D (u j) h :=
  (tendsto_pi_nhds.mpr e).eventually f.eventually

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude
