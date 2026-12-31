module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Pole
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Paints
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore

/-!
# Invoices at a ray price
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Lab Supply Filter Topology StarPower

variable {A B : Face}

/-- Positive dilations remain in the tube. -/
lemma scale_in {z : A → ℂ} (hz : z ∈ A.cone.tube) {t : ℝ} (ht : 0 < t) :
    t • z ∈ A.cone.tube := by
  rw [mem_tube,map_smul]; exact Pos.smul hz ht

/-- Lift a price in the tube of a smaller palette to one in a larger palette,
moving only in the kernel of polarization. Here we vary only the imaginary part. -/
structure Invoice (col : Col → g.clock.Color) (z : A → ℂ) (w : B → ℂ) : Prop where
  from_mem : z ∈ A.cone.tube
  to_mem : w ∈ B.cone.tube
  re_eq : re w = re (A.route B z)
  im_eq : polar col B (im w) = polar col B (im (A.route B z))

namespace Invoice
variable {col : Col → g.clock.Color} {z : A → ℂ} {w : B → ℂ}

lemma scale (h : Invoice col z w) {t : ℝ} (ht : 0 < t) :
    Invoice col (t • z) (t • w) := by
  have e : A.route B (t • z) = t • A.route B z := by
    rw [Face.route_apply, Face.route_apply, LinearMap.map_smul_of_tower]
  refine ⟨scale_in h.from_mem ht, scale_in h.to_mem ht, ?_, ?_⟩
  · rw [e, map_smul, map_smul, h.re_eq]
  rw [e, map_smul, map_smul, map_smul, map_smul, h.im_eq]

lemma shift (h : Invoice col z w) (r : g.d.Leg → ℝ) :
    Invoice (fun i => g.clock.shift r (col i)) z w := by
  refine ⟨h.from_mem, h.to_mem, h.re_eq, funext fun j => ?_⟩
  let eq x := g.clock.polar_shift r (fun i : B => col i.1) x j
  exact (eq _).trans ((congrArg (fun y => y * _) (congrFun h.im_eq j)).trans (eq _).symm)

lemma exists_of_surj (hs : Function.Surjective ((polar col B).comp (A.route B).vec))
    (hz : z ∈ A.cone.tube) :
    ∃ w : B → ℂ, Invoice col z w := by
  obtain ⟨y,hy⟩ := B.cone.exists_pos
  obtain ⟨x,hx⟩ := hs (polar col B y)
  rw [LinearMap.comp_apply] at hx
  have h : Tendsto (fun t : ℝ => im z - t • x) (𝓝 0) (𝓝 (im z)) := by
    simpa using (show Continuous (fun t : ℝ => im z - t • x) by fun_prop).tendsto 0
  obtain ⟨t,ht,ht'⟩ := ((eventually_mem_nhdsWithin (a := 0) (s := Set.Ioi (0:ℝ))).and
    ((h.eventually (show ∀ᶠ y in 𝓝 (im z), A.cone.Pos y from Pos.mem hz)).filter_mono
      nhdsWithin_le_nhds)).exists
  refine ⟨rc (re (A.route B z)) + ic ((A.route B).vec (im z - t • x) + t • y),
    hz, ?_, by simp, ?_⟩
  · simpa only [mem_tube, map_add, im_rc, im_ic, zero_add] using
      ((A.safe_route B).nn ht'.nn).add_pos (hy.smul ht)
  rw [map_add, im_rc, im_ic, zero_add, map_sub, map_smul,
      map_add, map_sub, map_smul, map_smul, hx, sub_add_cancel,
      Route.im_run, Face.route_zero, map_zero, zero_add]

lemma at_spark (b : Spark g) (hb : b.face ⊆ B)
    (e : ∀ i ∈ b.face, col i = b.colors i)
    {z} (hz : z ∈ b.face.cone.tube) :
    ∃ w : B → ℂ, Invoice col z w := by
  have s : Has col b.star b.slot b.center :=
    ⟨fun k => (e _ (b.star.name_mem_face ..)).trans (b.colors_name k)⟩
  exact exists_of_surj (s.spans (Finset.Subset.refl _) hb) hz

end Invoice

/-- A price displacement bound can be taken uniform along rays. -/
lemma ray_fits {z w : A → ℂ} (hz : z ∈ A.cone.tube) :
    ∃ s : ℝ, 0 < s ∧ ∀ {t : ℝ}, 0 < t →
      A.cone.FitsC (t • w - t • z) (s • im (t • z)) := by
  obtain ⟨s,hs,h⟩ := Pos.exists_fitsC (mem_tube.mp hz) (w-z)
  refine ⟨s,hs,fun {t} ht => ?_⟩
  rw [map_smul, smul_comm s t, ← smul_sub]
  exact h.smul ht.le

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
