module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineFitTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMoment

/-!
# Linear operations on solid subspaces

Reflecting proof. A few more helpers for packet linear algebra:

* A linear map on a solid subspace, bounded with a fixed price loss,
  carries arcs to arcs and commutes with differentiation (`Solid.Link`).
  This needs only **pointwise** membership along the arc.
* On the sheaf and bank Plain subspaces, bundle the infinitesimal
  action of rotation, linear in the rotation direction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

/-! ## Bounded linear maps -/

namespace Solid

variable [Zoom] {E F : Type}
variable [AddCommGroup E] [Module K E] [Prices E]
variable [AddCommGroup F] [Module K F] [Prices F]

structure Link (P : E → Prop) (g : E → F) : Prop where
  add {x y} : P x → P y → g (x + y) = g x + g y
  smul {x} : P x → ∀ a : K, g (a • x) = a • g x
  cost : ∃ c : ℝ, ∀ {x p}, P x → Price p x → Price (p+c) (g x)

variable {P : E → Prop} {g : E → F} {ι : Type*} {s : Finset ι} {u : ι → E}

theorem finsetSum (hs : Solid P) (hu : ∀ i ∈ s, P (u i)) : P (∑ i ∈ s, u i) :=
  Finset.sum_induction _ P (fun _ _ => hs.add) hs.zero hu

namespace Link

theorem neg (h : Link P g) {x} (hx : P x) : g (-x) = -g x := by
  simpa only [neg_one_smul] using h.smul hx (-1)

variable (h : Link P g) (hs : Solid P)
include h hs

theorem sub {x y} (hx : P x) (hy : P y) : g (x - y) = g x - g y := by
  rw [sub_eq_add_neg, h.add hx (hs.neg hy), h.neg hy, sub_eq_add_neg]

theorem zero : g 0 = 0 := by simpa only [zero_smul] using h.smul hs.zero 0

theorem sum (hu : ∀ i ∈ s, P (u i)) : g (∑ i ∈ s, u i) = ∑ i ∈ s, g (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, h.zero hs]
  | insert i s hi ih =>
    have ha := hu _ (Finset.mem_insert_self _ _)
    have hb := fun j hj => hu j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h.add ha (hs.finsetSum hb), ih hb]

variable [ArcTheory] [Arcs E] [Gauze E] {x : K → E}
variable (hx : ∀ t ∈ delta, P (x t)) (ax : Arc x)
include hx ax

/-- Preservation of arcs, by scalar interpolation tested on all eyes. -/
theorem arc [Arcs F] [Gauze F] : Arc (fun t => g (x t)) := by
  apply Gauze.arc
  intro e
  apply arc_of_linear (fun i : Eye E K => i.arc ax)
  · intro t ht
    obtain ⟨p, hp⟩ := hs.priced (hx _ ht)
    exact ⟨p, fun i => i.price hp⟩
  obtain ⟨c, hc⟩ := h.cost
  intro p
  refine ⟨p-c, ?_⟩
  intro n t v a ht hv _ he
  have pp : Price (p-c) (x t - ∑ j, a j • x (v j)) :=
    Gauze.price fun i => by simpa only [i.sub, i.sum, i.smul] using he i
  have pt := hx t ht
  have pv : ∀ j ∈ Finset.univ, P (a j • x (v j)) := fun j _ => hs.smul (hx _ (hv j)) _
  have ps := hs.finsetSum pv
  have pf := e.price (hc (hs.sub pt ps) pp)
  rw [h.sub hs pt ps, h.sum hs pv] at pf
  simpa only [sub_add_cancel, e.sub, e.sum, h.smul (hx _ (hv _)), e.smul] using pf

theorem hasDifZ {t} (ht : t ∈ delta) :
    HasDifZ (fun u => g (x u)) t 1 (g (difZ x t 1)) := by
  obtain ⟨c, hc⟩ := h.cost
  intro p
  obtain ⟨r, hr⟩ := hs.hasDifZ ax hx ht (p - c)
  refine ⟨max r 1, ?_⟩
  intro u hu hn
  have pa := hx (t + u • 1) (by
    rw [smul_eq_mul, mul_one]
    exact (mem_delta.mp ht).add (hu.high (zero_lt_one.trans_le (le_max_right ..))))
  have pb := hx t ht
  have pl := hs.sub pa pb
  have ps := hs.smul pl u⁻¹
  have pd := hs.dif ax hx ht
  have pf := hc (hs.sub ps pd) (hr _ (hu.mono (le_max_left ..)) hn)
  rwa [sub_add_cancel, h.sub hs ps pd, h.smul pl, h.sub hs pa pb] at pf

theorem dif [PriceGroup F] {t} (ht : t ∈ delta) :
    difZ (fun u => g (x u)) t 1 = g (difZ x t 1) :=
  (h.hasDifZ hs hx ax ht).difZ

end Link
end Solid

/-! ## Infinitesimal rotation -/

variable [Request] [Design] [Block] [Loom]
open Pack

namespace Sheaf.Plain

variable [MomentTheory] {x : Sheaf}

theorem turn_linear (hx : x.Plain) (a b) (s t : K) :
    x.rTurn (s • a + t • b) = s • x.rTurn a + t • x.rTurn b := by
  funext w
  simp only [rTurn, Pi.add_apply, Pi.smul_apply]
  rw [ang_laws.param ⟨_, (hx.band w).band⟩, smul_add, smul_comm _ s, smul_comm _ t]

def turnL (hx : x.Plain) : (Fin 3 → K) →ₗ[K] Sheaf where
  toFun a := x.rTurn a
  map_add' a b := by simpa only [one_smul] using hx.turn_linear a b 1 1
  map_smul' s a := by simpa only [zero_smul, add_zero, RingHom.id_apply] using hx.turn_linear a a s 0

theorem turnL_apply (hx : x.Plain) (a) : hx.turnL a = x.rTurn a := rfl

end Sheaf.Plain

namespace Bank.Plain

variable [MomentTheory] {x : Bank}

def turnL (hx : x.Plain) : (Fin 3 → K) →ₗ[K] Bank :=
  LinearMap.pi fun i => (hx.site i).turnL

theorem turnL_apply (hx : x.Plain) (a) : hx.turnL a = x.rTurn a := rfl

end Bank.Plain

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
