module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRHGeom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.RImpl.Blend -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRCover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

-- internal

/-!
# Construction of common sampling cone covers

See `Impl.Blend`: directional grid and smooth partition. Here adapt that
construction to periodic cells. `grid` gives a cover at any scale with
cost control and validity (for good cone geometry). Also bridge periodic
and cube-bounded domains.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

-- begin internal

section
namespace RImpl

open Torus Set Filter
open scoped Topology ContDiff Accelerate FastAdditive

variable {d : ℕ}

namespace Blend
open scoped Price

variable (b : Blend d)

/-! ### Torus grid -/

def IsPer : Prop := ∀ s ∈ b.sets, Per (· ∈ s)

def tor (hp : b.IsPer) : ConeCover d where
  N := b.N
  weight := b.weight
  stub := b.stub
  smooth := b.smooth
  partition := b.partition
  nonneg := b.nonneg
  per i x k := b.periodic (fun s hs y => iff_of_eq (hp s hs y k)) i x

theorem tor_valid (hp : b.IsPer) (h : b.Good) {s} (hs : cell s ∈ b.sets) :
    (b.tor hp).Valid s := by
  intro i z hz x y hxz _ hx hshift
  obtain ⟨t, ht, w, hw, e⟩ := hshift
  change dist x z ≤ 8 * (b.stub i).size at hxz
  change dist w (b.stub i).v ≤ (b.stub i).r at hw
  rw [show y = x + t • w by rw [← e, add_sub_cancel]]
  exact interior_subset ((b.cone h hz (w := w) (by price only [hw])).2 _ hs x hx
    (by price only [hxz, b.size_le i]) t ht)

theorem tor_cost (d k : ℕ) : ∃ C > (0 : ℝ),
    ∀ (b : Blend d) (hp : b.IsPer), b.a = b.r →
      (b.tor hp).cost k ≤ C * b.r⁻¹ ^ (d+2) := by
  obtain ⟨C, hC, h⟩ := weight_bound d k
  let K := max C (max (5^d) 256)
  have kc : C ≤ K := le_max_left ..
  have kn : (5 : ℝ)^d ≤ K := le_trans (le_max_left ..) (le_max_right ..)
  have kr : 256 ≤ K := le_trans (le_max_right ..) (le_max_right ..)
  refine ⟨K, hC.trans_le kc, fun b hp e => ((b.tor hp).cost_le_iff ..).mpr ?_⟩
  have k1 : 1 ≤ K := by price only [kr]
  refine ⟨by price +logs only [k1, b.rp, b.rl], b.count.trans ?_, fun i => ?_,
    fun i w hw x => (h b i x w hw).trans ?_⟩
  · rw [e]; price +logs only [kn, b.rp, b.rl]
  · change (b.stub _).r⁻¹ ≤ _
    erw [radius_eq, e]; price +logs only [kr, b.rp, b.rl]
  · rw [pow_succ']
    apply mul_le_mul_of_nonneg'
    · price +logs only [kc, hC, b.rp, b.rl]
    · exact pow_le_pow_left₀ (inv_nonneg.mpr b.rp.le)
        (by price +logs only [k1, b.rp, b.rl]) _
    · exact pow_nonneg (inv_nonneg.mpr b.rp.le) _
    · have := b.rp; exact mul_nonneg (hC.le.trans kc) (by positivity)

end Blend

def clip (r : ℝ) : ℝ := if 0 < r ∧ r ≤ 1 then r else 1

theorem clip_mem (r : ℝ) : clip r ∈ Ioc (0 : ℝ) 1 := by
  unfold clip; split
  · assumption
  · exact ⟨one_pos, le_rfl⟩

theorem clip_of {r : ℝ} (h : 0 < r) (h' : r ≤ 1) : clip r = r :=
  ite_eq_left ⟨h, h'⟩

def torBlend (F : Set (Set (X d))) (δ : ℝ) : Blend d :=
  ⟨cell '' F, univ, clip δ, clip δ, (clip_mem δ).1, (clip_mem δ).2,
    (clip_mem δ).1, (clip_mem δ).2⟩

theorem torBlend_per (F : Set (Set (X d))) (δ : ℝ) :
    (torBlend F δ).IsPer :=
  fun _ ⟨s, _, e⟩ => e ▸ per_cell s

theorem torBlend_good {F : Set (Set (X d))} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (h : CommonCones (cell '' F) δ) : (torBlend F δ).Good := by
  intro x
  obtain ⟨v, hv, hc⟩ := h x
  refine ⟨v, hv, ?_⟩
  intro w hw
  refine ⟨mem_univ _, fun s hs y hy hyx t ht => ?_⟩
  rw [show (torBlend F δ).r = δ from clip_of hδ hδ'] at hyx ht
  rw [show (torBlend F δ).a = δ from clip_of hδ hδ'] at hw
  exact hc s hs y hy hyx w hw t ht

end RImpl
end

-- end internal

public section

namespace Torus

open RImpl -- internal

variable {d : ℕ}

/-- A cone cover for a family at a given scale. -/
def grid (family : Set (Set (X d))) (δ : ℝ) : ConeCover d := /-impl-/
  (torBlend family δ).tor (torBlend_per family δ)

theorem grid_valid {family : Set (Set (X d))} {δ : ℝ}
    (h : CommonCones (cell '' family) δ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {s} (hs : s ∈ family) : (grid family δ).Valid s := /-impl-/
  (torBlend family δ).tor_valid _ (torBlend_good hδ hδ' h)
    ⟨s, hs, rfl⟩

theorem grid_cost (d k : ℕ) :
    ∃ C > (0 : ℝ), ∀ (family : Set (Set (X d))) (δ : ℝ), 0 < δ → δ ≤ 1 →
      (grid family δ).cost k ≤ C * (δ⁻¹)^(d + 2) := /-impl-/ by
  obtain ⟨C, hC, h⟩ := Blend.tor_cost d k
  refine ⟨C, hC, fun F δ hδ hδ' => ?_⟩
  have h' := h (torBlend F δ) (torBlend_per F δ) rfl
  rw [show (torBlend F δ).r = δ from clip_of hδ hδ'] at h'
  exact h'

theorem grid_size {family : Set (Set (X d))} {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (i : Fin (grid family δ).N) :
    ((grid family δ).stub i).size ≤ δ / 16 := /-impl-/ by
  have hi := (torBlend family δ).size_le i
  rw [show (torBlend family δ).r = δ from clip_of hδ hδ'] at hi
  exact hi

open Set

/-- Arbitrary cone cover adapted to a domain. See `localCover_valid`. -/
def localCover (s : Set (X d)) : ConeCover d :=
  letI : Nonempty (ConeCover d) := ⟨grid {s} 1⟩
  Classical.epsilon (fun c => c.Valid s)

end Torus

open Torus Set
open scoped Real

variable {d : ℕ} {s : Set (X d)}

/-- Common cones descend to the torus when the domains live in the
fundamental cube with margin. -/
theorem CommonCones.cells {S : Set (Set (X d))} {δ ε : ℝ}
    (h : CommonCones S δ) (hs : ∀ s ∈ S, ∀ x ∈ s, ‖x‖ ≤ π - δ)
    (hle : ε < δ) : CommonCones (cell '' S) ε := /-impl-/ by
  intro x
  obtain ⟨k, hk, hu⟩ := existsUnique_cube x
  obtain ⟨v, hn, hv⟩ := h (x + step k)
  refine ⟨v, hn, ?_⟩
  rintro _ ⟨s, hs', rfl⟩
  apply InwardAt.of_mem hle
  rintro y ⟨l, hl⟩ hyx w hw t ht
  have he : l = k := by
    apply hu
    apply mem_cube_of_lt
    rw [← dist_zero_right]
    refine (dist_triangle _ (y+step l) _).trans_lt ?_
    rw [dist_add_right, dist_comm x, dist_zero_right]
    exact (add_lt_add_of_lt_of_le hyx (hs s hs' _ (interior_subset hl))).trans_eq
      (add_sub_cancel _ _)
  subst l
  refine ⟨k, ?_⟩
  rw [add_right_comm]
  exact hv s hs' _ (subset_closure (interior_subset hl))
    (by rw [dist_add_right]; exact hyx.le) w hw.le t ⟨ht.1, ht.2.le⟩

theorem LipDomain.cell_lip (h : LipDomain s) (hs : closure s ⊆ interior (cube d)) :
    LipDomain (cell s) := /-impl-/ by
  have hb := (isBounded_cube d).subset
    ((subset_closure (s := s)).trans (hs.trans interior_subset))
  obtain ⟨δ, hδ, hc⟩ := h.commonCones hb
  obtain ⟨r, hr, hs'⟩ : ∃ r > (0 : ℝ), ∀ x ∈ s, ‖x‖ ≤ π - r := by
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨z, hz, hmax⟩ := hb.isCompact_closure.exists_isMaxOn
      (hne.mono subset_closure) continuous_norm.continuousOn
    have hnorm := hs hz
    rw [interior_cube, Metric.mem_ball, dist_zero_right] at hnorm
    refine ⟨_, sub_pos.mpr hnorm, fun x hx => ?_⟩
    rw [sub_sub_cancel]
    exact hmax (subset_closure hx)
  have hp := lt_min hδ hr
  apply ((hc.mono (min_le_left δ r)).cells _ (half_lt_self hp)).lipDomain
    (half_pos hp) (mem_image_of_mem _ (mem_singleton s))
  rintro _ rfl x hx
  exact (hs' x hx).trans (sub_le_sub_left (min_le_right ..) _)

open Filter
open scoped Topology

theorem LipDomain.per_commonCones (h : LipDomain s) (hp : Per (· ∈ s)) :
    ∃ δ > (0 : ℝ), CommonCones {s} δ := /-impl-/ by
  have hs : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ x ∈ closure (cube d), ∃ v, ‖v‖ ≤ 1 ∧ InwardAt s x v δ := by
    apply (isBounded_cube d).isCompact_closure.eventually_forall_of_forall_eventually
    intro x _
    obtain ⟨v, hn, δ, hδ, hv⟩ := h.exists_inward x
    filter_upwards [
      continuous_fst.continuousAt.eventually (ge_mem_nhds (half_pos hδ)),
      continuous_snd.continuousAt.eventually (Metric.closedBall_mem_nhds x (half_pos hδ))]
      with p hle hd
    refine ⟨v, hn, hv.move ((add_le_add hle hd).trans (add_halves δ).le) ?_⟩
    rw [dist_self, add_zero]
    exact hle.trans (half_lt_self hδ).le
  obtain ⟨δ, hδ, hd⟩ := ((eventually_mem_nhdsWithin (a := 0) (s := Ioi 0)).and
    (hs.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨δ, hδ, fun x => ?_⟩
  obtain ⟨k, hk, _⟩ := existsUnique_cube x
  obtain ⟨v, hn, hv⟩ := hd _ (subset_closure hk)
  refine ⟨v, hn, ?_⟩
  rintro _ rfl y hy hyx w hw t ht
  apply (hp.interior _ k).mp
  rw [add_right_comm]
  exact hv _ ((hp.closure y k).mpr hy) (by rwa [dist_add_right]) w hw t ht

theorem Torus.localCover_valid (h : LipDomain (cell s)) : (localCover s).Valid s := /-impl-/ by
  obtain ⟨δ, hδ, hc⟩ := h.per_commonCones (per_cell s)
  rw [← image_singleton] at hc
  let : Nonempty (ConeCover d) := ⟨grid {s} 1⟩
  exact Classical.epsilon_spec (p := fun c : ConeCover d => c.Valid s)
    ⟨_, grid_valid (hc.mono (min_le_left _ 1)) (lt_min hδ one_pos)
      (min_le_right ..) (mem_singleton s)⟩

theorem LipDomain.valid_localCover (h : LipDomain s) (hs : closure s ⊆ interior (cube d)) :
    (localCover s).Valid s :=
  localCover_valid (h.cell_lip hs)

/-- Canonical cover for scaled domain. -/
def hCover (s : Set (X d)) (L : ℝ) : ConeCover d :=
  grid {hScaled s L} ((100 * L^2)⁻¹)

theorem HGeom.valid {s : Set (X d)} {L : ℝ} (h : HGeom s L) :
    (hCover s L).Valid (hScaled s L) := /-impl-/ by
  have hl := one_le_pow₀ (n := 2) h.one_le
  have hp := zero_lt_one.trans_le hl
  have hl' : (L^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
  have hlt : (100 * L^2)⁻¹ < (L^2)⁻¹ :=
    inv_strictAnti₀ hp (lt_mul_of_one_lt_left hp (by norm_num))
  refine grid_valid (h.scaled.cones.cells ?_ hlt)
    (by positivity) (hlt.le.trans hl') (mem_singleton _)
  intro t ht
  rw [mem_singleton_iff.mp ht]
  intro x hx
  exact (h.scaled_small x hx).trans (by linarith only [Real.two_le_pi, hl'])

theorem hCover_cost (d k : ℕ) :
    ∃ C > (0 : ℝ), ∀ (s : Set (X d)) L, 1 ≤ L →
      (hCover s L).cost k ≤ C * L^(2*(d+2)) := /-impl-/ by
  obtain ⟨C, hC, h⟩ := grid_cost d k
  refine ⟨C*100^(d+2), by positivity, fun s L hl => ?_⟩
  have hb : 1 ≤ 100 * L^2 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hl)
  refine (h _ _ (inv_pos.mpr (zero_lt_one.trans_le hb)) (inv_le_one_of_one_le₀ hb)).trans ?_
  rw [inv_inv, mul_pow, pow_mul, mul_assoc]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
