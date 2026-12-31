module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Thin
public import OAI.NumberTheory.Langlands.BlochKato.Square.Post
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TestTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleBasic

/-!
# Active tiles for an age

Use P9 orientation (horizontal strip first).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

open Set

variable {f g : Age G}

/-- A strict triangle test. -/
def Active (f : Age G) (s t : Strip G) : Prop :=
  ∃ n : ℕ, Test (f.trunc n).toProfile t s

theorem trunc_profile_apply (f : Age G) (n : ℝ) (z : TimeGroup G) :
    (f.trunc n).toProfile z = if z.1.toAdd ∈ Icc (-n) n then max (f z) 0 else 0 := by
  rw [Age.toProfile_apply (f.compact_trunc _), Age.trunc_apply]
  split
  · rfl
  · exact max_self _

theorem trunc_profile_mono (f : Age G) :
    Monotone (fun n => (f.trunc n).toProfile) := by
  intro n m h z
  rw [trunc_profile_apply]
  split
  next hn => rw [trunc_profile_apply, ite_eq_left (Icc_subset_Icc (neg_le_neg h) h hn)]
  · exact Profile.nonneg_apply ..

theorem trunc_profile_check (f : Age G) (n : ℝ) :
    (f.check.trunc n).toProfile = (f.trunc n).toProfile.dual := by
  rw [← Age.toProfile_check]
  congr 1
  ext z
  have mem : z⁻¹.1.toAdd ∈ Icc (-n) n ↔ z.1.toAdd ∈ Icc (-n) n := by
    simp [neg_le, le_neg, and_comm]
  rw [Age.trunc_apply, Age.check_apply, Age.check_apply, Age.trunc_apply]
  simp only [mem]
  split
  · rfl
  · rw [mul_zero]

variable {s t : Strip G}

theorem Active.mono_max (h : Active f s t) (hle : ∀ z, max (f z) 0 ≤ max (g z) 0) :
    Active g s t := by
  obtain ⟨n,h⟩ := h
  refine ⟨n, h.mono fun z => ?_⟩
  rw [trunc_profile_apply, trunc_profile_apply]
  split
  · exact hle z
  · exact le_rfl

theorem Active.mono (h : Active f s t) (hle : f ≤ g) : Active g s t :=
  h.mono_max fun z => max_le_max (hle z) le_rfl

@[simp] theorem active_pos :
    Active (f ⊔ 0) s t ↔ Active f s t :=
  ⟨fun h => h.mono_max fun z => by simp, fun h => h.mono le_sup_left⟩

@[simp] theorem active_check :
    Active f.check s t ↔ Active f t s := by
  simp only [Active, trunc_profile_check, test_dual]

theorem active_of_profile {r : Profile G} (hr : ∀ z, r z ≤ max (f z) 0)
    (h : Test r t s) : Active f s t := by
  have m := (r.hasCompactSupport.image (f := fun z => |z.1.toAdd|) (by fun_prop)).bddAbove
  obtain ⟨b,hb⟩ := m
  obtain ⟨n,hn⟩ := exists_nat_gt b
  refine ⟨n, h.mono fun z => ?_⟩
  rw [trunc_profile_apply]
  split
  · exact hr z
  next hz =>
    exact (image_eq_zero_of_notMem_tsupport
      (fun hz' => hz (abs_le.mp ((hb (mem_image_of_mem _ hz')).trans hn.le)))).le

theorem active_compact (hc : f.Compact) :
    Active f s t ↔ Test f.toProfile t s := by
  refine ⟨?_, active_of_profile fun z => (Age.toProfile_apply hc z).le⟩
  rintro ⟨n,h⟩
  refine h.mono fun z => ?_
  rw [trunc_profile_apply]
  split
  · exact (Age.toProfile_apply hc z).ge
  · exact Profile.nonneg_apply ..

@[simp] theorem not_active_zero (s t : Strip G) : ¬ Active 0 s t := by
  rw [active_compact Age.Compact.zero, Age.toProfile_zero]
  exact not_test_zero t s

open TimeGroup _root_.Filter Topology

/-- A.e.-horizontal probe of a collection of tiles with vertical strip
shrinking near identity. -/
def Probes (f : Age G) (P : Strip G → Strip G → Prop) : Prop :=
  ∀ᵐ z ∂kappa G, ∀ a, ∀ ha : 0 < a, a < f z →
    ∀ᶠ c in Cell.near z, ∀ᶠ t in thin 1, P ⟨c,a,ha⟩ t

theorem probes_active (f : Age G) : Probes f (Active f) := by
  filter_upwards [f.ae_cont] with z hz
  intro a ha hz'
  obtain ⟨d,had,hd⟩ := exists_between hz'
  obtain ⟨n,hn⟩ := exists_nat_gt |z.1.toAdd|
  have room : ∀ᶠ w in 𝓝 z, d ≤ (f.trunc n).toProfile w := by
    have pitch : Continuous (fun w : TimeGroup G => |w.1.toAdd|) := by fun_prop
    filter_upwards [hz.eventually (lt_mem_nhds hd),
      (pitch.tendsto z).eventually (gt_mem_nhds hn)] with w hw hw'
    rw [trunc_profile_apply, ite_eq_left (show _ ∈ Icc _ _ from abs_le.mp hw'.le)]
    exact hw.le.trans (le_max_left _ _)
  have cut : ∀ᶠ uv in 𝓝 ((1 : TimeGroup G), z),
      scale z / 2 < scale (uv.2 * uv.1⁻¹) ∧
      ∀ᶠ w in 𝓝 (uv.2 * uv.1⁻¹), d ≤ (f.trunc n).toProfile w := by
    have map : Tendsto (fun uv => uv.2 * uv.1⁻¹) (𝓝 ((1 : TimeGroup G), z)) (𝓝 z) := by
      have c : Continuous (fun uv : TimeGroup G × TimeGroup G => uv.2 * uv.1⁻¹) := by fun_prop
      simpa using c.tendsto (1,z)
    exact map.eventually (((continuous_scale.tendsto z).eventually
      (lt_mem_nhds (half_lt_self (scale_pos z)))).and room.eventually_nhds)
  rw [nhds_prod_eq] at cut
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp cut
  filter_upwards [Cell.eventually_closure_subset hV] with c hc
  have bound : 0 < (d-a) * (scale z/2) :=
    mul_pos (sub_pos.mpr had) (half_pos (scale_pos z))
  filter_upwards [(tendsto_cell_thin 1).eventually (Cell.eventually_closure_subset hU),
    ((tendsto_age_thin 1).mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds bound)]
    with t ht ht'
  refine ⟨n, fun u hu v hv => ?_⟩
  obtain ⟨low,hv'⟩ := h (show (u,v) ∈ _ from ⟨ht hu,hc hv⟩)
  refine ⟨d, ?_, hv'⟩
  change a + t.age / _ < d
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (scale_pos _)]
  exact ht'.trans (mul_lt_mul_of_pos_left low (sub_pos.mpr had))

namespace Probes

variable {P Q R : Strip G → Strip G → Prop}

theorem imp (hp : Probes f P) (h : ∀ s t, P s t → Q s t) : Probes f Q :=
  hp.mono fun _ hz a ha hz' => (hz a ha hz').mono fun _ hc => hc.mono (h _)

theorem and (hp : Probes f P) (hq : Probes f Q) :
    Probes f (fun s t => P s t ∧ Q s t) := by
  filter_upwards [hp,hq] with z hp hq
  intro a ha hz
  filter_upwards [hp a ha hz,hq a ha hz] with c
  exact fun h k => h.and k

theorem sup (hp : Probes f P) (hq : Probes g P) : Probes (f ⊔ g) P := by
  filter_upwards [hp,hq] with z hp hq
  intro a ha hz
  exact (lt_max_iff.mp hz).elim (hp a ha) (hq a ha)

theorem pos (hp : Probes f P) : Probes (f ⊔ 0) P :=
  hp.sup (.of_forall fun _ _ ha hz => (ha.not_ge hz.le).elim)

theorem add (hp : Probes f P) (hq : Probes g Q)
    (left : ∀ s t, P s t → R s t) (right : ∀ s t, Q s t → R s t)
    (both : ∀ (s u t : Strip G), P s t → Q u t → s.cell = u.cell →
      R ⟨s.cell, s.age + u.age, add_pos s.pos u.pos⟩ t) :
    Probes (f+g) R := by
  filter_upwards [hp,hq] with z hp hq
  intro a ha hz
  change a < f z + g z at hz
  rcases lt_or_ge a (f z) with h|h
  · exact (hp a ha h).mono fun _ hc => hc.mono (left _)
  rcases lt_or_ge a (g z) with k|k
  · exact (hq a ha k).mono fun _ hc => hc.mono (right _)
  obtain ⟨x, hx, hx'⟩ := exists_between (show a - g z < f z by linarith)
  filter_upwards [hp x (by linarith) hx', hq (a-x) (by linarith) (by linarith)] with c hc hc'
  filter_upwards [hc,hc'] with t ht ht'
  convert both _ _ t ht ht' rfl using 2
  · change a = x + (a-x); ring

end Probes

end OAI.NumberTheory.Langlands.BlochKato.Square
