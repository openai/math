module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedImplicit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Transverse depth interpolation

For shoulder motion and kernel crossings. The depth is transverse
on a disc, with enough regularity to retain the secant and continue
a zero analytically. This is in the price-scale setting, with no
bounds on standard higher derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

open Set
variable [Zoom]

theorem mvt [IntegrationTheory] {S : Set K} (h : S.OrdConnected)
    {f : K → K} (l : LiftsOn f S) (d : K → K)
    (dif : ∀ x ∈ S, HasDifZ f x 1 (d x))
    {x y} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ z ∈ S, f y - f x = d z * (y-x) := by
  have pos {x y} (hx : x ∈ S) (hy : y ∈ S) (lt : x < y) :
      ∃ z ∈ S, f y - f x = d z * (y-x) := by
    have sub := h.out hx hy
    have s := Ioo_subset_Icc_self.trans sub
    obtain ⟨z, hz, e⟩ := mean_valueZ lt (l.mono sub) fun _ hu => dif _ (s hu)
    exact ⟨z, s hz, e⟩
  rcases lt_trichotomy x y with h | rfl | h
  · exact pos hx hy h
  · exact ⟨x, hx, by simp⟩
  obtain ⟨z, hz, e⟩ := pos hy hx h
  exact ⟨z, hz, by rw [← neg_sub, e, ← mul_neg, neg_sub]⟩

theorem disc_ord (p : ℝ) (g : K) : (disc p g).OrdConnected := by
  refine ⟨fun {x} hx {y} hy z hz => disc_subset hx ?_⟩
  have l : 0 ≤ z-x := sub_nonneg.mpr hz.1
  have r : z-x ≤ y-x := sub_le_sub hz.2 le_rfl
  have g : y ∈ disc p x := by rwa [disc_eq hx]
  zprice +sign [l, r, g]

theorem dif_fixed {A : Type} [AddCommGroup A] [Module K A]
    (f : K × A → K) (x : K × A) (w : A) :
    difZ f x (0,w) = difZ (fun y => f (x.1, y)) x.2 w := by
  rw [← difZ_line, ← difZ_line (x := x.2)]
  simp only [Prod.smul_mk, smul_zero, Prod.add_def, add_zero]

structure Transverse (D : K → K → K) (T : ℝ) (g : K) : Prop where
  hol : Hol (Function.uncurry D) (delta ×ˢ disc T g)
  high : ∀ t ∈ delta, ∀ x ∈ disc T g, High T (D t x)
  low : Low 0 (difZ (D 0) g 1)

namespace Transverse
variable {D : K → K → K} {T : ℝ} {g t x y : K} (h : Transverse D T g)
include h

theorem slice (ht : t ∈ delta) : Hol (D t) (disc T g) :=
  fun _ ha hm => h.hol ((Arc.const _).pair ha) fun _ ht' => ⟨ht, hm ht'⟩

variable [ArcTheory]

theorem price (ht : t ∈ delta) (hx : x ∈ disc T g) : Price 0 (difZ (D t) x 1) := by
  simpa using (h.slice ht).price_difZ_disc
    (fun _ hy => (h.high _ ht _ hy).price) hx Price.one

theorem base : ExactPrice 0 (difZ (D 0) g 1) :=
  ⟨h.price High.zero mem_disc_self, h.low⟩

theorem variation (ht : t ∈ delta) (hx : x ∈ disc T g) :
    High 0 (difZ (D t) x 1 - difZ (D 0) g 1) := by
  have arc : Arc (fun t => difZ (D t) g 1) :=
    (h.hol.hol_difZ_const (WideZ.delta.prod (.disc ..)) (0,1)
      (Arc.id.pair (.const g)) (fun _ hu => ⟨hu, mem_disc_self⟩)).congr
      fun _ _ => dif_fixed ..
  refine High.sub_trans ?_ (arc.high_sub (fun _ hu => h.price hu mem_disc_self) ht High.zero)
  simpa using ((h.slice ht).hol_difZ_const (.disc ..) 1).high_sub_disc
    (fun _ hy => h.price ht hy) hx mem_disc_self (mem_disc.mp hx)

variable [IntegrationTheory]

theorem secant (ht : t ∈ delta) (hx : x ∈ disc T g) (hy : y ∈ disc T g) :
    ∃ k : K, ExactPrice 0 k ∧ High 0 (k - difZ (D 0) g 1) ∧
      D t y - D t x = k * (y-x) := by
  obtain ⟨z, hz, e⟩ := mvt (disc_ord ..) (h.slice ht).lifts_disc
    (fun z => difZ (D t) z 1)
    (fun _ hz => ((h.slice ht).atZ ((WideZ.disc ..).near hz)).hasDifZ _) hx hy
  have v := h.variation ht hz
  exact ⟨_, by zprice [v, h.base], v, e⟩

theorem root (ht : t ∈ delta) : ∃ x ∈ disc T g, D t x = 0 := by
  let c := difZ (D 0) g 1
  have hc : ExactPrice 0 c := h.base
  let y := g - 2 * D t g / c
  have hy : y ∈ disc T g := by
    rw [mem_disc, show y-g = -(2 * D t g / c) by dsimp only [y]; abel]
    zprice [h.high _ ht _ mem_disc_self, hc]
  obtain ⟨k, -, v, e⟩ := h.secant ht mem_disc_self hy
  have l : 0 < 1 + 2 * (k-c)/c := by
    change High 0 (k-c) at v
    zprice +sign [v, hc]
  have eq : D t y = (1 + 2 * (k-c)/c) * (- D t g) := by
    rw [← sub_add_cancel (D t y) (D t g), e]
    dsimp only [y]
    have := hc.low.ne_zero
    field_simp
    ring
  have z : 0 ∈ uIcc (D t g) (D t y) := by
    rw [eq, mem_uIcc]
    rcases le_total (D t g) 0 with r | r
    · exact .inl ⟨r, mul_nonneg l.le (neg_nonneg.mpr r)⟩
    · exact .inr ⟨mul_nonpos_of_nonneg_of_nonpos l.le (neg_nonpos.mpr r), r⟩
  have s := (disc_ord ..).uIcc_subset mem_disc_self hy
  obtain ⟨x, hx, r⟩ := intermediate_valueZ ((h.slice ht).lifts_disc.mono s) z
  exact ⟨x, s hx, r⟩

theorem inj (ht : t ∈ delta) : InjOn (D t) (disc T g) := by
  intro x hx y hy eq
  obtain ⟨k, hk, -, e⟩ := h.secant ht hy hx
  rw [eq, sub_self] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left hk.low.ne_zero)

theorem solve : ∃ β : K → K, Arc β ∧ ∀ t ∈ delta, β t ∈ disc T g ∧ D t (β t) = 0 := by
  choose! β r using fun t ht => h.root (t := t) ht
  refine ⟨β, arc_implicit T T D (.const g) (r _ High.zero).1
    (fun _ ht => (r _ ht).2)
    (fun _ a hm => h.hol (Arc.id.pair a) (fun _ ht => ⟨ht, hm _ ht⟩))
    (fun _ ht _ hz => (h.high _ ht _ hz).price) ?_, r⟩
  intro t ht z hz q _ hp
  obtain ⟨k, hk, -, e⟩ := h.secant ht hz (r _ ht).1
  rw [(r _ ht).2] at e
  zprice [hp, hk, e]

end Transverse

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones
