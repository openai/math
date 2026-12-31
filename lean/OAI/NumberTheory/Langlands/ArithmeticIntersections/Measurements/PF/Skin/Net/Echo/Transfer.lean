module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Net.Echo
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Net.Linked
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack

/-!
# Market transfers give lawful markets
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin

namespace Net.Echo

open Filter
open scoped Topology

variable {N L K : Type} [Finite L] [Finite K]
variable {B : Samples N} (G : Net B)

variable [Nontrivial N] [VerticalSystem] [TestAPI] {G}

theorem law (h : G.Echo) (M : Market B) [M.Law] : (G.market M).Law where
  regular_one := ⟨_,G.one,M.regular_one⟩
  regular_mul := by
    rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,c,d⟩
    exact ⟨_,a.mul c,b.mul d⟩
  regular_pull := by
    rintro _ _ _ _ _ ⟨_,a,b⟩ f
    exact ⟨_,a.pull f,b.pull f⟩
  regular_push := by
    rintro _ _ _ _ _ ⟨_,a,b⟩ f
    exact ⟨_,a.push f,b.push f⟩
  regular_vert := by
    rintro _ _ _ ⟨_,a,b⟩ f
    exact ⟨_,a.vert f,b.vert f⟩
  regular_lt_top := by
    rintro _ _ _ ⟨_,a,b⟩
    rw [a.price]
    exact b.lt_top
  regular_losses := by
    rintro _ _ _ ⟨_,a,b⟩
    simp_rw [a.price,a.av]
    exact b.losses
  dil_regular := by
    rintro _ _ _ ⟨_,a,b⟩ t ht
    exact ⟨_,a.2 _ ht,b.regular ht⟩
  dil_one :=
    ⟨_, ⟨fun w _ _ => G.samples.blend_one w, fun _ _ => G.one⟩, M.dil_one⟩
  dil_congr := by
    rintro _ _ _ _ ⟨_,a,b⟩ e
    exact ⟨_,a.congr e,b⟩
  dil_reparam := by
    rintro _ _ _ ⟨_,a,b⟩ u hu
    exact ⟨_,a.reparam hu,b.reparam hu⟩
  dil_mul := by
    rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,c,d⟩
    exact ⟨_,a.mul c,b.mul d⟩
  dil_pull := by
    rintro _ _ _ _ _ ⟨_,a,b⟩ f
    exact ⟨_,a.pull f,b.pull f⟩
  dil_push := by
    rintro _ _ _ _ _ ⟨_,a,b⟩ f
    exact ⟨_,a.push f,b.push f⟩
  dil_vert := by
    rintro _ _ _ ⟨_,a,b⟩ f
    exact ⟨_,a.vert f,b.vert f⟩
  dil_price := by
    rintro _ _ _ ⟨_,a,b⟩ t u ht hu
    rw [(a.2 _ (mul_nonneg ht.le hu)).price,(a.2 _ hu).price]
    exact b.price ht hu
  dil_blend := by
    rintro _ _ _ ⟨_,a,-⟩ _ _ w s v hs
    exact (a.1 w s hs).vert rfl
  compare_regular := by
    rintro _ _ _ _ _ _ ⟨_,_,a,-,b⟩ he
    filter_upwards [a,b.regular he] with δ a b
    exact ⟨_,a,b⟩
  compare_one E :=
    ⟨_,_,Eventually.of_forall (fun _ => G.one),G.one.below,M.compare_one E⟩
  compare_mono := by
    rintro _ _ _ _ _ _ _ _ _ ⟨_,_,a,b,c⟩ e m k
    refine ⟨_,_,?_,b.mono m,c.mono .rfl (fun _ _ => le_rfl) k⟩
    filter_upwards [a,e] with δ a e
    exact e ▸ a
  compare_mul := by
    rintro _ _ _ _ _ _ _ _ _ ⟨_,_,a,b,c⟩ ⟨_,_,u,v,w⟩
    refine ⟨_,_,?_,b.mul v,c.mul w⟩
    filter_upwards [a,u] with δ a u
    exact a.mul u
  compare_pull := by
    rintro _ _ _ _ _ _ _ _ ⟨_,_,a,b,c⟩ f
    exact ⟨_,_,a.mono (fun _ x => x.pull f),b.pull f,c.pull f⟩
  compare_push := by
    rintro _ _ _ _ _ _ _ _ ⟨_,_,a,b,c⟩ f
    exact ⟨_,_,a.mono (fun _ x => x.push f),b.push f,c.push f⟩
  compare_vertAvg := by
    rintro _ _ _ _ _ _ ⟨_,_,a,b,c⟩ u v e
    exact ⟨_,_,a.mono (fun _ x => x.vert u),b.vert v,c.vertAvg u v e⟩
  compare_bound := by
    rintro _ _ _ _ _ _ ⟨_,_,a,b,c⟩ ne ε he
    have z := mem_of_mem_nhdsWithin (Set.mem_Ici.mpr le_rfl) a
    filter_upwards [c.bound ne he, a.filter_mono (nhdsWithin_mono _ Set.Ioi_subset_Ici_self),
      self_mem_nhdsWithin] with δ r a' pos
    rw [a'.price,z.price]
    apply r.trans
    have : 0 ≤ (δ : EReal) := by exact_mod_cast (Set.mem_Ioi.mp pos).le
    exact add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add b.sum le_rfl) le_rfl) this) le_rfl
  dil_score a v f s := (h.tracks_score ..).dil (M.dil_score a v f s)
  compare_score E a v u f s d t e k :=
    ⟨_,_,Eventually.of_forall (fun _ => h.score _ _ _),
      fun p _ i => ⟨_,le_rfl,h.score _ _ _ p i⟩,
      M.compare_score E a v u f s d t e k⟩
  dil_sensor F a _ _ hy hr := (h.tracks_sensor _ _ hr).dil (M.dil_sensor F a hy hr)
  compare_sensor F a _ _ _ _ _ _ hy hr o i g k :=
    ⟨_,_,Eventually.of_forall (fun _ => (h.sensor _ _ hr _ _).mul (h.score _ _ _)),
      fun p _ j => ⟨_,le_rfl,h.sensor _ _ hr _ _ p j⟩,
      M.compare_sensor F a hy hr o i g k⟩

end Net.Echo
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin
