module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFEdgeKernels
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFHuntDispatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIAF
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIInstall
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackAPITubeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex

/-!
# Box calculus for flat ordered interactions

* `BoxCore.build` from symmetry, a dual witness, and lift/arc properties.
* `afO_core`, `wide_box_core`, `small_box_core`.
* Integral manipulations in a single slot.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

public section

noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

variable [Zoom]

namespace BoxCore

variable {F : Rad → Rad → Rad → Rad → KC}

private theorem lin {f : Rad → KC} (b : Rad) (h : ∀ u, RadNice u → f u = kip2 b u) :
    CLinOn RadNice f where
  zero := by rw [h _ .zero, kip2_zero_right]
  combo hx hy c d := by
    rw [h _ ((hx.smul c).add (hy.smul d)), h _ hx, h _ hy,
      kip2_add_right, kip2_smul_right, kip2_smul_right]
    rfl

private theorem anti {f : Rad → KC} (b : Rad) (h : ∀ u, RadNice u → f u = kip2 u b) :
    CAntiOn RadNice f where
  zero := by rw [h _ .zero, kip2_zero_left]
  combo hx hy c d := by
    rw [h _ ((hx.smul c).add (hy.smul d)), h _ hx, h _ hy,
      kip2_add_left, kip2_smul_left, kip2_smul_left]
    rfl

/-- It is enough to supply the non-linearity fields of `BoxCore`.
The multilinearity laws follow already from symmetry and the dual. -/
theorem build
    (swap : ∀ {x y w z}, RadNice x → RadNice y → RadNice w → RadNice z →
      F x y w z = F y x z w)
    (herm : ∀ {x y w z}, RadNice x → RadNice y → RadNice w → RadNice z →
      conj (F x y w z) = F w z x y)
    (dual : ∀ {x y z}, RadNice x → RadNice y → RadNice z →
      ∃ b : Rad, Lifts b ∧ ∀ w : Rad, RadNice w → F x y w z = kip2 w b)
    (lifts : ∀ {X R : Type} [Reps X R] {U : Set X} {x y w z : X → Rad} {p : ℝ},
      (∀ t ∈ U, RadBand p (x t)) → (∀ t ∈ U, RadBand p (y t)) →
      (∀ t ∈ U, RadBand p (w t)) → (∀ t ∈ U, RadBand p (z t)) →
      LiftPacket x U → LiftPacket y U → LiftPacket w U → LiftPacket z U →
      LiftsOn (fun t => F (x t) (y t) (w t) (z t)) U)
    (arc : ∀ {x y w z : K → Rad} {p : ℝ},
      (∀ t ∈ delta, RadBand p (x t)) → (∀ t ∈ delta, RadBand p (y t)) →
      (∀ t ∈ delta, RadBand p (w t)) → (∀ t ∈ delta, RadBand p (z t)) →
      Arc x → Arc y → Arc w → Arc z →
      Arc (fun t => F (x t) (y t) (w t) (z t))) :
    BoxCore F where
  swap := swap
  herm := herm
  dual := dual
  lifts := lifts
  arc := arc
  fst hy hw hz := by
    obtain ⟨b, _, eq⟩ := dual hw hz hy
    exact lin b fun x hx => by rw [← herm hw hz hx hy, eq _ hx, kip2_conj_symm]
  snd hx hw hz := by
    obtain ⟨b, _, eq⟩ := dual hz hw hx
    exact lin b fun y hy => by
      rw [swap hx hy hw hz, ← herm hz hw hy hx, eq _ hy, kip2_conj_symm]
  third hx hy hz := by
    obtain ⟨b, _, eq⟩ := dual hx hy hz
    exact anti b eq
  fourth hx hy hw := by
    obtain ⟨b, _, eq⟩ := dual hy hx hw
    exact anti b fun _ hz => (swap hx hy hw hz).trans (eq _ hz)

theorem sub {G} (h : BoxCore F) (g : BoxCore G) :
    BoxCore (fun x y w z => F x y w z - G x y w z) := by
  apply build
  · intro x y w z hx hy hw hz
    rw [h.swap hx hy hw hz, g.swap hx hy hw hz]
  · intro x y w z hx hy hw hz
    rw [map_sub, h.herm hx hy hw hz, g.herm hx hy hw hz]
  · intro x y z hx hy hz
    obtain ⟨a, la, ea⟩ := h.dual hx hy hz
    obtain ⟨b, lb, eb⟩ := g.dual hx hy hz
    exact ⟨a - b, la.sub lb, fun w hw => by rw [ea _ hw, eb _ hw, kip2_sub_right]⟩
  · intro X R _ U x y w z p hx hy hw hz lx ly lw lz
    exact (h.lifts hx hy hw hz lx ly lw lz).sub (g.lifts hx hy hw hz lx ly lw lz)
  · intro x y w z p hx hy hw hz lx ly lw lz
    exact (h.arc hx hy hw hz lx ly lw lz).sub (g.arc hx hy hw hz lx ly lw lz)

end BoxCore

theorem Hunt.WideLaws.softZ {s : K} (h : Hunt.WideLaws s) {x y z : Rad}
    (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) :
    SoftZ (wide_order s x y z) := by
  obtain ⟨a, hx⟩ := hx
  obtain ⟨b, hy⟩ := hy
  obtain ⟨c, hz⟩ := hz
  let p := max (max a b) (max c 0)
  have ha : a ≤ p := le_max_of_le_left (le_max_left ..)
  have hb : b ≤ p := le_max_of_le_left (le_max_right ..)
  have hc : c ≤ p := le_max_of_le_right (le_max_left ..)
  have hp : 0 ≤ p := le_max_of_le_right (le_max_right ..)
  exact ⟨p, h.band hp (hx.mono ha ha) (hy.mono hb hb) (hz.mono hc hc)⟩

variable [KIPTheory]

private theorem lifts_box {X R : Type} [Reps X R] {U : Set X} {w x : X → Rad} {p : ℝ}
    (hw : ∀ t ∈ U, RadBand p (w t)) (lw : LiftPacket w U) (lx : LiftPacket x U) :
    LiftsOn (fun t => kip2 (w t) (x t)) U :=
  liftsOn_kip2 (lw.mono fun _ h => h.1) (lx.mono fun _ h => h.1)
    (fun t ht a ne _ => (hw t ht).band.support a ne)

section

variable [IntegrationTheory]

private theorem arc_box {w x : K → Rad} {p : ℝ}
    (hw : ∀ t ∈ delta, RadBand p (w t)) (lw : Arc w) (lx : Arc x)
    (hx : ∀ t ∈ delta, SoftZ (x t)) : Arc fun t => kip2 (w t) (x t) :=
  arc_kip2 lw lx (fun t ht => (hw t ht).ess.1.integrableZ) (fun t ht => (hx t ht).integrableZ)

theorem afO_core [AFTheory] (L : K) : BoxCore (afO L) := by
  apply BoxCore.build
  · exact fun hx hy hw hz => afO_swap hx.ess.1 hy.ess.1 hw.ess.1 hz.ess.1 L
  · exact fun hx hy hw hz => afO_conj hx.ess.1 hy.ess.1 hw.ess.1 hz.ess.1 L
  · exact fun hx hy hz => ⟨_, (afOrder_laws.ess hx hy hz.ess.1 L).1.lifts, fun _ _ => rfl⟩
  · intro X R _ U x y w z p hx hy hw hz lx ly lw lz
    exact lifts_box hw lw (afOrder_laws.lifts
      (fun t h => (hx t h).band) (fun t h => (hy t h).band) (fun t h => (hz t h).band)
      (.const L) lx ly lz)
  · intro x y w z p hx hy hw hz ax ay aw az
    exact arc_box hw aw (afOrder_laws.arc
      (fun t h => (hx t h).band) (fun t h => (hy t h).band) (fun t h => (hz t h).band)
      (.const L) ax ay az)
      (fun t h => (afOrder_laws.ess (hx t h).nice (hy t h).nice (hz t h).ess.1 L).1)

variable [DispatchTheory] {s : K}

theorem wide_box_core (hs : 0 < s) : BoxCore (wide_box s) := by
  have H := DispatchTheory.wideLaws hs
  apply BoxCore.build
  · exact fun hx hy hw hz => H.swap hx.ess.1 hy.ess.1 hw.ess.1 hz.ess.1
  · exact fun hx hy hw hz => H.adj hx.ess.1 hy.ess.1 hw.ess.1 hz.ess.1
  · exact fun hx hy hz => ⟨_, (H.softZ hx.ess.1 hy.ess.1 hz.ess.1).lifts, fun _ _ => rfl⟩
  · intro X R _ U x y w z p _ _ hw hz lx ly lw lz
    exact lifts_box hw lw (H.lifts lx ly lz (fun t h => (hz t h).band))
  · intro x y w z p hx hy hw hz ax ay aw az
    exact arc_box hw aw (H.arc ax ay az
      (fun t h => (hx t h).ess.1) (fun t h => (hy t h).ess.1) (fun t h => (hz t h).ess.1))
      (fun t h => H.softZ (hx t h).ess.1 (hy t h).ess.1 (hz t h).ess.1)

theorem small_box_core [AFTheory] (L : K) (hs : 0 < s) : BoxCore (small_box L s) :=
  (afO_core L).sub (wide_box_core hs)

end

/-! ## Fubini in each slot -/

namespace BoxCore

variable [InstallTheory] [GenericAPI.CompactTheory] [IntegrationTheory]
  {F : Rad → Rad → Rad → Rad → KC}
  {X R : Type} [Reps X R] {μ : MeasureZ X} [μ.Finite] {p : ℝ}

theorem integral_fst (h : BoxCore F) {x : X → Rad} {y w z}
    (hx : ∀ t ∈ μ.set, RadBand p (x t)) (hy : RadNice y) (hw : RadNice w) (hz : RadNice z)
    (lx : LiftPacket x μ.set) :
    F (fun a => ∫ᶻ t, x t a ∂μ) y w z = ∫ᶻ t, F (x t) y w z ∂μ := by
  have hs : SupportZ (Function.uncurry x) (μ.set ×ˢ Set.univ) := by
    have hs : BoundSupportZ (fun a (t : μ.set) => x t a) := by
      refine ⟨-p, fun a hn => ?_⟩
      obtain ⟨t, ht⟩ := Function.ne_iff.mp hn
      exact (hx t t.2).band.support a ht
    obtain ⟨s, c, sub, hs⟩ := hs.hasCompactSupport
    refine ⟨_, μ.compact_set.prod c, Set.prod_mono le_rfl sub, ?_⟩
    rintro ⟨t, a⟩ ht ne
    exact ⟨ht.1, hs a ht.2 (Function.ne_iff.mpr ⟨⟨t, ht.1⟩, ne⟩)⟩
  obtain ⟨b, lb, eq⟩ := h.dual hw hz hy
  have d {u} (hu : RadNice u) : F u y w z = kip2 b u := by
    rw [← h.herm hw hz hu hy, eq _ hu, kip2_conj_symm]
  rw [d (integral_radBand μ hx lx).nice,
    kip2_integralZ lb (lx.mono fun _ h => h.1) hs]
  exact integralZ_congr' fun t ht => (d (hx t ht).nice).symm

theorem integral_snd (h : BoxCore F) {x} {y : X → Rad} {w z}
    (hx : RadNice x) (hy : ∀ t ∈ μ.set, RadBand p (y t)) (hw : RadNice w) (hz : RadNice z)
    (ly : LiftPacket y μ.set) :
    F x (fun a => ∫ᶻ t, y t a ∂μ) w z = ∫ᶻ t, F x (y t) w z ∂μ := by
  rw [h.swap hx (integral_radBand μ hy ly).nice hw hz,
    h.integral_fst hy hx hz hw ly]
  exact integralZ_congr' fun t ht => h.swap (hy t ht).nice hx hz hw

theorem integral_third (h : BoxCore F) {x y} {w : X → Rad} {z}
    (hx : RadNice x) (hy : RadNice y) (hw : ∀ t ∈ μ.set, RadBand p (w t)) (hz : RadNice z)
    (lw : LiftPacket w μ.set) :
    F x y (fun a => ∫ᶻ t, w t a ∂μ) z = ∫ᶻ t, F x y (w t) z ∂μ := by
  rw [← h.herm (integral_radBand μ hw lw).nice hz hx hy,
    h.integral_fst hw hz hx hy lw, conj_integralZ]
  exact integralZ_congr' fun t ht => h.herm (hw t ht).nice hz hx hy

theorem integral_fourth (h : BoxCore F) {x y w} {z : X → Rad}
    (hx : RadNice x) (hy : RadNice y) (hw : RadNice w) (hz : ∀ t ∈ μ.set, RadBand p (z t))
    (lz : LiftPacket z μ.set) :
    F x y w (fun a => ∫ᶻ t, z t a ∂μ) = ∫ᶻ t, F x y w (z t) ∂μ := by
  rw [h.swap hx hy hw (integral_radBand μ hz lz).nice,
    h.integral_third hy hx hz hw lz]
  exact integralZ_congr' fun t ht => h.swap hy hx (hz t ht).nice hw

end BoxCore

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
