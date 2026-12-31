module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Admitted
import OAI.NumberTheory.Langlands.ArithmeticShtukas.StarPower
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quiet
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
For the entries of our construction: face prices at same
polarization are interchangeable. The row set here can
include dummy jumps (zero physical class), only tightening
the same-polarization test.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]

open Lab

/-- Complexified P as a pair. -/
def image {Leg : Type} {c : ClockData Leg}
    (col : Col → c.Color) (X : Face) (z : X → ℂ) :=
  (c.polar (fun a : X => col a.1) (re z),
    c.polar (fun a : X => col a.1) (im z))

section
variable {Leg : Type} {c : ClockData Leg}
variable {X Y : Face} {col : Col → c.Color}
open StarPower

lemma image_route (le : X ⊆ Y) (z) :
    image col Y (X.route Y z) = image col X z := by
  unfold image
  rw [Route.re_run, Route.im_run, Face.route_zero, map_zero, map_zero, zero_add, zero_add]
  exact Prod.ext (extends_map col le _) (extends_map col le _)

private lemma lifts (le : X ⊆ Y) {u}
    (e : polar col X u = polar col Y 1) {z} (hz : z ∈ X.cone.tube) :
    ∃ w ∈ Y.cone.tube, image col X z = image col Y w := by
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, X.cone.Pos (im z - t • u) := by
    have hm : X.cone.Pos (im z - (0:ℝ) • u) := by rw [zero_smul,sub_zero]; exact hz
    exact ((tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.smul tendsto_const_nhds))).eventually (X.cone.isOpen.mem_nhds hm))
  obtain ⟨t,h,hpos⟩ := (pos.and self_mem_nhdsWithin).exists
  refine ⟨rc ((X.route Y).vec (re z)) +
    ic ((X.route Y).vec (im z - t • u) + t • 1), ?_, ?_⟩
  · rw [mem_tube, map_add, im_rc, zero_add, im_ic]
    exact ((Face.safe_route _ _).nn h.nn).add_pos
      (Pos.smul (show Y.cone.Pos 1 from fun _ => zero_lt_one) hpos)
  · simp only [image, map_add, re_rc, im_rc, re_ic, im_ic, zero_add, add_zero]
    refine Prod.ext (extends_map col le _).symm ?_
    change polar col X (im z) =
      polar col Y ((X.route Y).vec (im z - t • u)) + polar col Y (t • 1)
    rw [extends_map _ le, map_sub, map_smul, map_smul, e, sub_add_cancel]

end

variable [Serre.Available.{0}] {G : GGov g L} {D : Depot L}
variable {x y : Parlor g} {i j : G.Pad mainU}

/-- Price reading on a widening face.
Each price has a larger match at the limiting colors,
and uses **any** match there. -/
lemma Enters.correspond (v : RankSafe G) (l : D.BasicLaw)
    {f} (h : Enters G D x y i j f) :
    ∃ col : Col → g.clock.Color,
      (∀ a ∈ y.shape, Tendsto (y.col a) mainU.f (𝓝 (col a))) ∧
      ∀ z ∈ x.shape.cone.tube,
        (∃ w ∈ y.shape.cone.tube, image col x.shape z = image col y.shape w) ∧
        ∀ w ∈ y.shape.cone.tube, image col x.shape z = image col y.shape w →
          f.Shows ((salon G D x i).P.price z) ((salon G D y j).P.price w) 1 := by
  obtain ⟨col,hc,n,u,e⟩ := h.expands
  refine ⟨col,hc,?_⟩
  intro z hz
  refine ⟨lifts h.edge.sub e hz, ?_⟩
  intro w hw eq
  have b := l.base.bench (h.dst.age v).grown
  have cp := h.passport v l
  refine cp.shows (l.base.bench (h.src.age v).grown) b hz
    (Chart.Quiet.redeems ?_ b (cp.safe.maps_closed (Lab.tube_subset_ctube _ hz)) hw)
  rw [← rc_add_ic (_ - _)]
  have E := ((image_route h.edge.sub z).trans eq).symm
  exact Chart.Quiet.add
    (n (by rw [map_sub, map_sub]; exact sub_eq_zero.mpr (congrArg Prod.fst E)))
    (.ic_of_silent (n (by rw [map_sub, map_sub]; exact sub_eq_zero.mpr (congrArg Prod.snd E))))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
