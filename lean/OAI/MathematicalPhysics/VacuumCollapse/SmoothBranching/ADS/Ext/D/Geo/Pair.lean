module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Tabs.BinderPassportTabs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenHealthy

/-!
# Cuff: velocity criterion at annulus encounters

In the probe tests for geometry factors (including pairs of pens),
it matters that a speed can have very good *relative* stability, even
when a clearance estimate by itself would be too expensive for this.

Here are criteria for interactions of a pen with short-chord geometry
near the annulus pockets (ADS dann). They are on the pen's own velocities.
They'll let us beat a short pen or be beaten by one, exploiting angular
separation. All criteria are local to an occupancy region — in practice
they may also be used to witness the absence of any relevant contact.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Pair

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Silo Silo.Tabs ZoomCalc DSL Wing Stave
open scoped Matrix

variable [Zoom]

/-- A covector normalized in its time component. -/
def normed (Q : K4) : K4 :=
  (Q 0)⁻¹ • Q

/-- Conditions at one point. `g` metric, `Q` optical covector there.
`σ` price for separating the angles. `b` geometry budget.
`o` offsets frequencies, e.g. for a sail frequency take minus pitch. -/
structure Major (σ b o : ℝ) (g : M4) (x Q : K4) : Prop where
  low : Low (o + b / 8) (Q 0)
  price : Price 0 (normed Q)
  axial : Low σ (normed Q ⬝ᵥ AxK.axis x)
  null : High (2 * σ) (quadForm g (normed Q))

/-- Conditions along a ray. `W` required bandwidth.
Major criterion at the center and variation bounds. -/
structure SmoothMajor (W σ b o : ℝ) (g : K → M4) (x Q : K → K4) : Prop where
  center : Major σ b o (g 0) (x 0) (Q 0)
  arc : Arc Q
  firm : Tabs.arc.Firm W (fun t => Q t 0)
  variation : ∀ t ∈ delta, High (W + 2 * σ) (normed (Q t) - normed (Q 0))

variable {ρ : Type}

/-- Against an annulus pen, as the earlier ruling.
`g` ambient quiet metric, `occ` region to contain all required contacts.
In addition to palette readiness. -/
structure Hem (P : Weather ρ) (W σ b : ℝ) (g : K4 → M4)
    (occ : Set (State ρ)) (c : (ρ → K) → Ruling) : Prop where
  point {v x} : (v, x) ∈ occ → Bright ((c v).chart.pad x) →
    Major σ b 0 (g x) x (g x *ᵥ (c v).velocity x)
  smooth {v : K → ρ → K} {x} : ray (fun t => (v t, x t)) ∈ P \ iso (1000 * b) →
    Arc x → (∀ t ∈ delta, (v t, x t) ∈ occ) →
    Bright ((c (v 0)).chart.pad (x 0)) →
      SmoothMajor W σ b 0 (fun t => g (x t)) x
        (fun t => g (x t) *ᵥ (c (v t)).velocity (x t))

/-- Against an annulus ruling, as the later stave.
In addition to solo clearance. Wing point checks at offset 0.
Ray checks at all band offsets, asking also for analyticity of the
tiny spacetime shift on the chosen chart lifts. -/
structure Lapel (P : Weather ρ) (W σ : ℝ) (r : Gear) (g : K4 → M4)
    (occ : Set (State ρ)) (s : (ρ → K) → Stave K) (m : (ρ → K) → Mast) : Prop where
  wing (e) {v x a} : (v, x) ∈ occ → Bright (((s v).wing e).chart.light a) →
    ((s v).wing e).chart.pos a = x →
      Major σ r.b 0 (g x) x (g x *ᵥ (fun i => ((s v).wing e).jac 0 a i 3))
  sail {v x} : (v, x) ∈ occ → Bright ((m v).mark x) →
    Major σ r.b (-r.pitch) (g x) x ((s v).sail.freq x)
  wing_smooth {v : K → ρ → K} {x} :
    ray (fun t => (v t, x t)) ∈ P \ iso (1000 * r.b) →
    Arc x → (∀ t ∈ delta, (v t, x t) ∈ occ) →
    ∀ (e) {z}, z ∈ r.band (1 / 10) (9 / 10) →
      let w := fun t => (s (v t)).wing e
      Bright ((w 0).chart.pad (x 0)) →
        ∃ a, Lit Tabs.arc x (fun t => (w t).chart) a ∧
          let y := fun t => (w t).hit z (a t)
          Arc y ∧ ((∀ t ∈ delta, (v t, y t) ∈ occ) →
            SmoothMajor W σ r.b 0 (fun t => g (y t)) y
              (fun t => g (y t) *ᵥ (fun i => (w t).jac z (a t) i 3)))
  sail_smooth {v : K → ρ → K} {x} :
    ray (fun t => (v t, x t)) ∈ P \ iso (1000 * r.b) →
    Arc x → (∀ t ∈ delta, (v t, x t) ∈ occ) →
    Bright ((m (v 0)).mark (x 0)) →
      SmoothMajor W σ r.b (-r.pitch) (fun t => g (x t)) x
        (fun t => (s (v t)).sail.freq (x t))

/-- Both directions. -/
structure Cuff (P : Weather ρ) (W σ : ℝ) (r : Gear) (g : K4 → M4)
    (occ : Set (State ρ)) (s : (ρ → K) → Stave K) (m : (ρ → K) → Mast) : Prop where
  hem (e) : Hem P W σ r.b g occ (fun v => Tabs.ruling ((s v).wing e))
  lapel : Lapel P W σ r g occ s m

/-! ## Use on subsets -/

variable {P P' : Weather ρ} {W σ b : ℝ} {r : Gear} {g : K4 → M4}
  {occ occ' : Set (State ρ)} {s : (ρ → K) → Stave K} {m : (ρ → K) → Mast} {c : (ρ → K) → Ruling}

theorem Hem.sub (h : Hem P W σ b g occ c)
    (hp : P' ⊆ P) (ho : occ' ⊆ occ) : Hem P' W σ b g occ' c where
  point hocc := h.point (ho hocc)
  smooth hmem hx hocc := h.smooth ⟨hp hmem.1, hmem.2⟩ hx fun _ ht => ho (hocc _ ht)

theorem Lapel.sub (h : Lapel P W σ r g occ s m)
    (hp : P' ⊆ P) (ho : occ' ⊆ occ) : Lapel P' W σ r g occ' s m where
  wing e _ _ _ hocc := h.wing e (ho hocc)
  sail hocc := h.sail (ho hocc)
  wing_smooth hmem hx hocc e _ hz := by
    intro w hb
    obtain ⟨a, ha, hx', hy⟩ :=
      h.wing_smooth ⟨hp hmem.1, hmem.2⟩ hx (fun _ ht => ho (hocc _ ht)) e hz hb
    exact ⟨a, ha, hx', fun hocc' => hy fun _ ht => ho (hocc' _ ht)⟩
  sail_smooth hmem hx hocc := h.sail_smooth ⟨hp hmem.1, hmem.2⟩ hx fun _ ht => ho (hocc _ ht)

theorem Cuff.sub (h : Cuff P W σ r g occ s m)
    (hp : P' ⊆ P) (ho : occ' ⊆ occ) : Cuff P' W σ r g occ' s m where
  hem e := (h.hem e).sub hp ho
  lapel := h.lapel.sub hp ho

/-! ## Absence of contact -/

theorem Hem.vacant (h : ∀ v x, (v, x) ∈ occ → ¬Bright ((c v).chart.pad x)) :
    Hem P W σ b g occ c where
  point hx hb := (h _ _ hx hb).elim
  smooth _ _ hx hb := (h _ _ (hx 0 zero_mem_delta) hb).elim

variable {nom : (ρ → K) → K4 → M4}

theorem Lapel.vacant (hq : Stave.Quality r nom s)
    (hw : ∀ e v x, (v, x) ∈ occ → ¬Bright (((s v).wing e).chart.pad x))
    (hm : ∀ v x, (v, x) ∈ occ → ¬Bright ((m v).mark x)) :
    Lapel P W σ r g occ s m where
  wing e v _ _ hx hb he := by
    subst he
    exfalso
    apply hw e _ _ hx
    rw [((hq.wing e).chart.legal v).pad_at]
    · exact hb
    · obtain ⟨_, hc, le⟩ := hb
      exact lt_of_lt_of_le (by simpa using K.real_strictMono hc) le
  sail hx hb := (hm _ _ hx hb).elim
  wing_smooth _ _ hx e _ _ := by
    intro _ hb
    exact (hw e _ _ (hx 0 zero_mem_delta) hb).elim
  sail_smooth _ _ hx hb := (hm _ _ (hx 0 zero_mem_delta) hb).elim

theorem Cuff.vacant (hq : Stave.Quality r nom s)
    (hw : ∀ e v x, (v, x) ∈ occ → ¬Bright (((s v).wing e).chart.pad x))
    (hm : ∀ v x, (v, x) ∈ occ → ¬Bright ((m v).mark x)) :
    Cuff P W σ r g occ s m where
  hem e := Hem.vacant (hw e)
  lapel := Lapel.vacant hq hw hm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Pair
