module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Wire.Warranty

/-! # Lattice and tame reductions -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Capstone.Wire

variable {E : Point} {S : BellTower E} (A : ProLattice E S.Full) (T : TanShift E)

open ProLattice

/-- Extending the kernel formula to the copy. -/
lemma copied_ker (m) [NeZero m]
    (k : ∀ a, S.proj m a = 0 ↔ ∃ b, a = m • b) (x : T.copy S.Full) :
    T.extend (S.proj m) x = 0 ↔ ∃ y, x = m • y := by
  let R := (S.proj m) ⁻¹' {0}
  have h : T.cset R = (T.extend (S.proj m)) ⁻¹' {0} := by
    rw [show T.cset R = _ from T.cset_preimage _ _]
    rw [show T.cset {(0 : S.V m)} = {0} from T.set_singleton_of T.rep_zero]
  have g : R = ((m • LinearMap.id : S.Full →ₗ[E.R] S.Full) '' univ) := by
    ext
    rw [image_univ]
    exact (k _).trans (exists_congr fun _ => eq_comm)
  rw [← mem_singleton_iff, ← mem_preimage, ← h, g,
    T.cset_image _ Point.stable_univ,T.cset_univ,image_univ]
  rw [show T.extend (m • LinearMap.id : S.Full →ₗ[E.R] S.Full) = m • LinearMap.id from lin_nsmul T m]
  exact exists_congr fun _ => eq_comm

def Covers : Prop :=
  ∀ m [NeZero m], ∀ v, ∃ x ∈ net A T, T.extend (S.proj m) x = v

lemma gauge {low} (h : S.Rungs A low) (g : Covers A T) : Gauge A T where
  proj_onto := A.proj_surjective T
  proj_small hr _ hx := (A.proj_mem_disk T).mpr (A.raw_tight T hr hx)
  proj_reflect hr _ hx := A.tight_raw T hr ((A.proj_mem_disk T).mp hx)
  proj_scale _ := rfl
  injective := A.lat_injective T
  lat_small hr _ := A.lat_forward T hr
  lat_reflect hr _ := A.lat_backward T hr
  separate _ := A.lat_small T
  cover hH := A.lat_cover T hH
  onto := g
  kernel m _ x hx := by
    rw [copied_ker T m (h.ker m)]
    refine ⟨?_,fun ⟨y,_,eq⟩ => ⟨y,eq⟩⟩
    rintro ⟨y,rfl⟩
    exact ⟨y,(A.cloud T).of_nsmul_tame (NeZero.pos m) (by rw [← map_nsmul]; exact hx),rfl⟩

lemma covers_of_small {low} (h : S.Rungs A low) (small : ∀ m [NeZero m] x, x ∈ low m m) :
    Covers A T := by
  intro m _ v
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.one_le
  have eq := T.cset_image (S.proj m) (A.stable hm)
  rw [h.image m hm,eq_univ_iff_forall.mpr (small m),T.cset_univ] at eq
  obtain ⟨x,hx,rfl⟩ := (Set.ext_iff.mp eq v).mp (mem_univ _)
  have b := A.lat_forward T hm hx
  rw [← A.cloud_ball T (by positivity)] at b
  exact ⟨x,(A.cloud T).bounded b, rfl⟩

lemma round {low} (h : S.Rungs A low) (small : ∀ m [NeZero m] x, x ∈ low m m)
    (x : A.Fiber T) : ∃ y, x - A.lat T y ∈ A.disk T ((A.C:ℝ)^2) := by
  obtain ⟨x,rfl⟩ := A.proj_surjective T x
  have v : x ∈ tube (weight T _) (A.raw T 1) := by
    unfold weight raw
    rw [← tube_set_eq T _ (A.raw_stable₀ one_pos),T.mem_set]
    apply Eventually.of_forall
    intro i
    rw [one_mul]
    let m := scale (T.idx i)
    let : NeZero m := ⟨(scale_pos _).ne'⟩
    have p := small m (S.proj m (T.rep x i))
    rw [← h.image m (scale_one _)] at p
    obtain ⟨a,ha,e⟩ := p
    obtain ⟨b,bh⟩ := (h.ker m (T.rep x i - a)).mp (by rw [map_sub,e,sub_self])
    refine ⟨b,?_⟩
    change T.rep x i - m • b ∈ _
    rwa [← bh,sub_sub_cancel]
  obtain ⟨y,hy⟩ := v
  refine ⟨y,?_⟩
  rw [lat,LinearMap.comp_apply, ← map_sub,proj_mem_disk, ← mul_one ((A.C:ℝ)^2)]
  exact A.raw_tight T one_pos hy

end Capstone.Wire
end OAI.NumberTheory.Langlands.BlochKato.TP
