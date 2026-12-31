module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Stability
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeSmooth

/-!
# Local smoothness of the gas renderer

The estimates on cubes are used to pass between launches and brightness,
and in smoothness of solution operators with finite regularity loss.
Here we use only crude regularity levels (cylinder C spaces on both sides),
not cube bounds at the top Sobolev level.

Both output and linearized output are covered, the latter jointly in
the data and direction arguments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Ultra Cyl Damping Set Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

structure IsSmoothNear (ℓ l j D : ℕ) (d : Seed) : Prop where
  output : (srcG ℓ l).SmoothNear (outG j) D (output ℓ) d
  linear ⦃e⦄ : (srcG ℓ l).mem e →
    ((srcG ℓ l).prod (srcG ℓ l)).SmoothNear (outG j) D
      (fun p => dOutput ℓ p.1 p.2) (d, e)

variable {k ℓ l j D : ℕ}

theorem IsSmoothNear.of_le {l' : ℕ} {d : Seed}
    (h : IsSmoothNear ℓ l j D d) (hl : l ≤ l') (hd : (srcG ℓ l').mem d) :
    IsSmoothNear ℓ l' j D d where
  output := h.output.change_src srcG_valid hd
    ⟨1, zero_le_one, fun _ s hx => (one_mul s).symm ▸ srcG_lower hl hx⟩
  linear _ he := (h.linear (he.imp fun _ => srcG_lower hl)).change_src
    (srcG_valid.prod srcG_valid) (by
      obtain ⟨r, hr⟩ := hd
      obtain ⟨s, hs⟩ := he
      exact ⟨max r s, srcG_valid.mono hr (le_max_left ..), srcG_valid.mono hs (le_max_right ..)⟩)
    ⟨1, zero_le_one, fun _ s hx => (one_mul s).symm ▸ ⟨srcG_lower hl hx.1, srcG_lower hl hx.2⟩⟩

theorem IsSmoothNear.stress {d : Seed} (h : IsSmoothNear 1 l j D d) :
    (srcG 1 l).SmoothNear (cdGauge j) D stressSeed d :=
  h.output.snd (cdGauge_valid _)

theorem IsSmoothNear.d_stress {d e : Seed} (h : IsSmoothNear 1 l j D d)
    (he : (srcG 1 l).mem e) :
    ((srcG 1 l).prod (srcG 1 l)).SmoothNear (cdGauge j) D
      (fun p => dStressSeed p.1 p.2) (d, e) :=
  (h.linear he).snd (cdGauge_valid _)

class BoxAPI : Prop where
  smooth {ℓ j D : ℕ} {d : Hy Seed} :
    (ℓ = 1 ∨ ℓ = 2) → Modeled (Gentle (j+D+8)) d.1 → Ev ((srcG ℓ (j+D+8)).mem d) →
      Ev (IsSmoothNear ℓ (j+D+8) j D d)

variable [BoxAPI]

theorem ev_smooth {d : Hy Seed} (hℓ : ℓ = 1 ∨ ℓ = 2)
    (hm : Modeled (Gentle k) d.1) (hd : Ev ((srcG ℓ l).mem d))
    (hjk : j+D+8 ≤ k) (hjl : j+D+8 ≤ l) :
    Ev (IsSmoothNear ℓ l j D d) := by
  have h := BoxAPI.smooth (d := d) hℓ (lower_modeled hm hjk)
    (filter_all _ => (¡hd).imp fun _ => srcG_lower hjl)
  exact filter_all _ => (¡h).of_le hjl ¡hd

theorem Gate.smooth {d : Hy Seed} (h : Gate ℓ (j+D) d) :
    Ev (IsSmoothNear ℓ (j+D+8) j D d) :=
  BoxAPI.smooth h.kind h.modeled h.src.mem

theorem Anchor.smooth [TransferAPI] {d : Seed} (h : Anchor k d.1) (hℓ : ℓ = 1 ∨ ℓ = 2)
    (hd : (srcG ℓ l).mem d) (hjk : j+D+8 ≤ k) (hjl : j+D+8 ≤ l) :
    IsSmoothNear ℓ l j D d :=
  (ev_const.mp (h.gate hℓ hd hjk hjl).smooth).of_le hjl hd

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas
