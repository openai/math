module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat.Homology
import Mathlib.Tactic.Abel

/-!
# Degree bound

Reduced homology of a product indexed by I (kernel of every one-slot
reset) vanishes in degrees below |I|. We use commuting slot operations;
no Künneth theorem needed.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

namespace Slat

variable {I G : Type} [DecidableEq I] [Group G]

def reset (i : I) : (I → G) →* (I → G) where
  toFun x j := if j = i then 1 else x j
  map_one' := by ext; simp
  map_mul' a b := by ext; simp; split <;> simp

theorem reset_apply (i : I) (x : I → G) (j : I) :
    reset i x j = if j = i then 1 else x j := rfl

variable {d : ℕ}

def Reduced (y : Hom (I → G) d) : Prop :=
  ∀ i : I, fwd d (reset i) y = 0

namespace LowDegree

/-- Normalize just the i-th slot. -/
def key (i : I) (x : I → G) (j : I) := if j = i then (x j)⁻¹ else 1

def E (i : I) : Chain (I → G) →ₗ[ℚ] Chain (I → G) :=
  Finsupp.lmapDomain ℚ ℚ (fun s => s.tag (key i s.head))

def J (i : I) : Chain (I → G) →ₗ[ℚ] Chain (I → G) :=
  raw ∘ₗ E i - E i ∘ₗ raw

abbrev H (i : I) : Chain (I → G) →ₗ[ℚ] Chain (I → G) :=
  prism (reset i) id

theorem E_one (i : I) (s : Slat (I → G)) :
    E i (one s) = one (s.tag (key i s.head)) :=
  Finsupp.mapDomain_single

theorem E_cone (i : I) (v : I → G) (x : Chain (I → G)) :
    E i (cone v x) = send (· * key i v) (cone v x) := by
  rw [expand x]
  simp only [map_sum, map_smul, cone_one, E_one, head, send_one, tag]

theorem E_degree (i : I) {x : Chain (I → G)} (hx : x ∈ Degree _ d) :
    E i x ∈ Degree _ d :=
  by_support _ hx fun s hs => by
    rw [E_one]
    exact Finsupp.single_mem_supported _ _ ((len_tag ..).trans hs)

theorem N_E (i : I) (x : Chain (I → G)) :
    N (E i x) = N x := by
  rw [expand x]
  simp only [map_sum, map_smul, E_one, N_one, core_tag]

theorem E_send (i : I) (a : I → G) (x : Chain (I → G)) :
    E i (send (· * a) x) = send (· * reset i a) (E i x) := by
  have he (v) : a * key i (v * a) = key i v * reset i a := by
    ext; simp [key, reset_apply]; split <;> simp
  rw [expand x]
  simp only [map_sum, map_smul, send_one, E_one,
    show map (· * a) = tag a from rfl,
    show map (· * reset i a) = tag (reset i a) from rfl, head_tag, tag_tag, he]

theorem H_send (i : I) (a : I → G) (ha : reset i a = a) (x : Chain (I → G)) :
    H i (send (· * a) x) = send (· * a) (H i x) :=
  prism_natural (reset i) id (· * a) (· * a)
    (fun v => by rw [map_mul, ha]) (fun _ => rfl) x

theorem desc (i : I) (x : Chain (I → G)) :
    N (H i (E i (N x))) = N (H i (E i x)) := by
  refine through_N (H i ∘ₗ E i) (fun a => ⟨reset i a, fun z => ?_⟩) x
  rw [LinearMap.comp_apply, E_send, H_send, LinearMap.comp_apply]
  ext
  rw [reset_apply, reset_apply]
  split <;> rfl

theorem raw_H (i : I) (x : Chain (I → G)) :
    raw (H i x) = x - push (reset i) x - H i (raw x) := by
  rw [H, prism_boundary, send_id]
  rfl

section Distinct

variable {i j : I} (ne : i ≠ j)
include ne

theorem reset_key (v : I → G) :
    reset j (key i v) = key i v := by
  ext
  rw [reset_apply]
  split
  · subst_vars; simp [key, ne.symm]
  · rfl

theorem key_reset (v : I → G) :
    key i (reset j v) = key i v := by
  ext
  simp only [key, reset_apply]
  split
  · subst_vars; simp [ne]
  · rfl

theorem E_push (x : Chain (I → G)) :
    E i (push (reset j) x) = push (reset j) (E i x) := by
  rw [expand x]
  simp only [map_sum, map_smul, push_one, E_one, head_map, map_tag, reset_key ne, key_reset ne]

theorem E_H (x : Chain (I → G)) :
    E i (H j x) = H j (E i x) := by
  rw [expand x]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨z, hz⟩ : ∃ z, H j (one s) = cone (reset j s.head) z := prism_head ..
  rw [hz, E_cone, key_reset ne, E_one, tag, ← send_one, H_send j _ (reset_key ne _), hz]

theorem J_H (x : Chain (I → G)) :
    J i (H j x) = -H j (J i x) := by
  simp only [J, LinearMap.sub_apply, LinearMap.comp_apply, E_H ne, raw_H, map_sub, E_push ne]
  abel

end Distinct

/-- Range of a word in the prisms. -/
def U : List I → Submodule ℚ (Chain (I → G))
  | [] => ⊤
  | i :: l => (U l).map (H i)

theorem J_mem (i : I) (l : List I) (hl : i ∉ l) {x : Chain (I → G)} (hx : x ∈ U l) :
    J i x ∈ U l := by
  induction l generalizing x with
  | nil => trivial
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at hl
    rw [U] at hx ⊢
    obtain ⟨z, hz, rfl⟩ := hx
    rw [J_H hl.1]
    exact Submodule.neg_mem _ ⟨_, ih hl.2 hz, rfl⟩

theorem supported (l : List I) :
    U l ≤ Finsupp.supported ℚ ℚ {s : Slat (I → G) | l.length ≤ s.len} := by
  induction l with
  | nil =>
    exact fun _ _ => (Finsupp.mem_supported _ _).mpr fun _ _ => Nat.zero_le _
  | cons i l ih =>
    rw [U]
    rintro _ ⟨z, hz, rfl⟩
    refine by_support _ (ih hz) fun s (hs : l.length ≤ s.len) => ?_
    exact Finsupp.supported_mono
      (show {t : Slat (I → G) | t.len = s.len + 1} ⊆ _ from
        fun t (ht : t.len = _) => (Nat.succ_le_succ hs).trans_eq ht.symm)
      (prism_degree ..)

/-- Change representative of a cycle on which reset i acts trivially
(as zero). -/
theorem shift (i : I) (x : Chain (I → G)) (hd : x ∈ Degree _ d)
    (hz : bd (N x) = 0) (hr : push (reset i) (N x) ∈ Boundary _ d) :
    N x - N (H i (J i x)) ∈ Boundary _ d := by
  have he : N (H i (E i (raw x))) = 0 := by
    rw [← desc, ← bd_eq, ← bd_N, hz]
    simp
  have hb : bd (N (H i (E i x))) ∈ Boundary _ d :=
    ⟨_, N_graded (prism_mem _ _ (E_degree i hd)), rfl⟩
  rw [bd_N, bd_eq, raw_H, map_sub, map_sub, N_push, N_E, sub_right_comm] at hb
  rw [J, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    map_sub, map_sub, he, sub_zero]
  exact (Boundary _ d).sub_mem_iff_left hr |>.mp hb

theorem repr (hd : 0 < d) (y : Hom (I → G) d) (hy : Reduced y)
    (l : List I) (hl : l.Nodup) :
    ∃ x ∈ Degree _ d, x ∈ U l ∧ ∃ z : Cycle _ d, N x = z.val ∧ cl d z = y := by
  induction l with
  | nil =>
    obtain ⟨z, hz⟩ := cl_surj _ y
    exact ⟨z, graded_le z.prop.1, trivial, z, N_eq z.prop.1, hz⟩
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨x, hx, hu, z, hz, hz'⟩ := ih hl.2
    have hr := hy i
    rw [← hz', fwd_cl, cl_zero, coe_pushCycle, ← hz] at hr
    have hm := shift i x hx (by rw [hz]; exact z.prop.2) hr
    rw [hz] at hm
    refine ⟨H i (J i x), ?_, ?_, ⟨N _, ?_⟩, rfl, ?_⟩
    · have hj : J i x ∈ Degree _ (d-1) :=
        Submodule.sub_mem _ (raw_degree (E_degree i hx)) (E_degree i (raw_degree hx))
      simpa only [Nat.sub_add_cancel hd] using prism_mem (reset i) id hj
    · rw [U]; exact ⟨_, J_mem i l hl.1 hu, rfl⟩
    · exact (Submodule.sub_mem_iff_right _ z.prop).mp (boundary_le hm)
    · symm
      rw [← hz', ← sub_eq_zero, ← map_sub, cl_zero]
      exact hm

end LowDegree

theorem reduced_zero [Fintype I] (hd : 0 < d) (hI : d < Fintype.card I)
    (y : Hom (I → G) d) (hy : Reduced y) : y = 0 := by
  obtain ⟨x, hx, hu, z, hz, hz'⟩ :=
    LowDegree.repr hd y hy Finset.univ.toList (Finset.nodup_toList _)
  have hx' : x = 0 := by
    refine Finsupp.ext fun s => ?_
    rw [Finsupp.zero_apply]
    by_contra hs
    have hs' := Finsupp.mem_support_iff.mpr hs
    have he : s.len = d := (Finsupp.mem_supported _ _).mp hx hs'
    have := (Finsupp.mem_supported _ _).mp (LowDegree.supported _ hu) hs'
    have : Fintype.card I ≤ d := by simpa [he] using this
    omega
  have hz0 : z = 0 := Subtype.ext (hz.symm.trans <| by rw [hx', map_zero]; rfl)
  rw [← hz', hz0, map_zero]

end Slat
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
