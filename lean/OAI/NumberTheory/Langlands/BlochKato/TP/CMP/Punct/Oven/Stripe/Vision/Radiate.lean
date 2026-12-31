module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Stripe.Vision

/-!
# Radial light
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Oven.Stripe.Vision

open Studio Filter Function
open scoped _root_.Topology Classical
open Finset Octave.Tile

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K]
  {F : Oven K} [F.Oiled] {O : Octave K F.v} {S : Stripe O}
  {X : Type} [AddCommGroup X] [Module F.target.R X]
  (V : S.Vision X) {x : X}
  {s s' : F.Axis → ℝ} {t t' : F.Axis → WithTop ℝ}
  {i j k l : F.Axis} {a b r u : ℝ}

/-- Kernel in model space. -/
def kernel (i j r) := V.panel (S.rope i j r)

theorem sym (i j r) : V.kernel i j r = V.kernel j i r := by unfold kernel; rw [S.rope_symm]

@[simp] theorem selfK (i r) : V.kernel i i r = ⊥ := by
  rw [kernel,S.self]
  exact le_bot_iff.mp (fun _ h => V.zero h)

theorem tri (ha : 0 ≤ a) (hb : 0 ≤ b) :
    V.kernel i j (a+b) ≤ V.kernel i k a ⊔ V.kernel k j b := by
  unfold kernel
  rw [← V.both S.rope_sub]
  exact Submodule.comap_mono (S.rope_tri ha hb)

theorem knot (ij : i ≠ j) (h : V.film.On x (quad s)) (g : x ∈ V.kernel i j r) :
    V.incl x ∈ S.knot s ⊤ i j r := S.localize live_top rfl rfl ij (V.quarter.mp h) g

theorem solid_K (s i j r) : Solid (V.film.part (quad s) ⊓ V.kernel i j r) := by
  by_cases ij : i = j
  · rw [ij,V.selfK,inf_bot_eq]; exact solid_bot
  have p := S.two (s := s) live_top rfl rfl ij
  have e : V.film.part (quad s) ⊓ V.kernel i j r = V.panel (S.knot s ⊤ i j r) :=
    le_antisymm (fun _ h => V.knot ij (V.film.mem_part.mp h.1) h.2)
      (fun _ h => ⟨(V.quarter.mpr (S.net_le p h)).mem, S.rope_gen ij h⟩)
  rw [e]
  exact V.toMirror.solid ((S.rope_gen ij).trans S.rope_sub) (S.net_solid p)

theorem separate (h : V.film.On x (gate i a r)) (g : x ∈ V.kernel i j r) : x = 0 := by
  by_cases ij : i = j
  · rw [ij,selfK] at g; exact g
  by_cases rp : 0 < r
  · obtain ⟨s,y⟩ := V.cover x
    let t := update s i a
    have y' : V.film.On x (quad t) := (y.inter h.left).mono raise
    refine V.zero (disjoint_iff_inf_le.mp (S.exchange (s := t) live_top rfl rfl ij rp).2
      ⟨(V.gate_iff rp).mp (y'.inter ?_),V.knot ij y' g⟩)
    simpa [t] using h
  exact h.zero (fun _ y => rp ((lt_add_iff_pos_right a).mp (y.1.trans_lt y.2)))

theorem trivial (ij : i ≠ j) (rp : r ≤ 0) (x) : x ∈ V.kernel i j r := by
  obtain ⟨s,h⟩ := V.cover x
  apply S.rope_gen (s := s) (t := ⊤) ij
  rw [S.knot_zero live_top rfl rfl ij rp]
  exact V.quarter.mp h

theorem send (ij : i ≠ j) (r : ℝ) (h : V.film.On x (quad s)) :
    ∃ y, V.film.On y (quad s ∩ gate i (s i) r) ∧ x ≡ y [SMOD V.kernel i j r] := by
  rcases le_or_gt r 0 with rp|rp
  · exact ⟨0, V.film.on_zero _, SModEq.zero.mpr (V.trivial ij rp x)⟩
  obtain ⟨y,z,u,g,rfl⟩ := V.divide _ ((S.rope_gen ij).trans S.rope_sub)
    ((S.exchange live_top rfl rfl ij rp).1.ge (V.quarter.mp h))
  exact ⟨y,(V.gate_iff rp).mpr u,by rw [SModEq.sub_mem,add_sub_cancel_left]; exact S.rope_gen ij g⟩

theorem send_K (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (r : ℝ) (h : V.film.On x (quad s)) (g : x ∈ V.kernel k l u) :
    ∃ y ∈ V.kernel k l u, V.film.On y (gate i (s i) r) ∧ x ≡ y [SMOD V.kernel i j r] := by
  rcases le_or_gt r 0 with rp|rp
  · exact ⟨0, Submodule.zero_mem _, V.film.on_zero _, SModEq.zero.mpr (V.trivial ij rp x)⟩
  by_cases kl : k = l
  · exact ⟨0, Submodule.zero_mem _, V.film.on_zero _, SModEq.zero.mpr (by
      rw [kl,selfK] at g; rw [show x = 0 from g]; exact Submodule.zero_mem _)⟩
  obtain ⟨y,z,c,d,rfl⟩ := V.divide _ ((S.rope_gen ij).trans S.rope_sub)
    (S.straddle live_top rfl rfl ij rfl rfl kl ik il rp (V.knot kl h g))
  refine ⟨y,S.rope_gen kl c, ((V.gate_iff rp).mpr ?_).right, ?_⟩
  · exact S.knot_le (live_top.lo (lt_add_of_pos_right _ rp))
      (by simp [ik.symm]) (by simp [il.symm]) kl c
  rw [SModEq.sub_mem,add_sub_cancel_left]
  exact S.rope_gen ij d

theorem cut_K (ik : i ≠ k) (il : i ≠ l)
    (a : ℝ) (g : x ∈ V.kernel k l r) : V.film.below (axis i) a x ∈ V.kernel k l r := by
  by_cases kl : k = l
  · rw [kl,selfK] at g ⊢
    rw [show x = 0 from g,map_zero]
    exact Submodule.zero_mem _
  obtain ⟨s,h⟩ := V.cover x
  rcases le_or_gt a (s i) with e|e
  · rw [((h.axis i).hi e).below_zero]
    exact Submodule.zero_mem _
  obtain ⟨y,z,c,d,rfl⟩ := V.divide _ ((S.rope_gen kl).trans S.rope_sub)
    (S.chop live_top rfl rfl rfl kl ik il e (V.knot kl h g))
  have hy := (V.frame_live (live_top.lo e)).mpr (S.knot_le (live_top.lo e)
    (by simp [ik.symm]) (by simp [il.symm]) kl c)
  rw [border_half] at hy
  have hz := (V.quarter.mpr (S.knot_le live_top rfl rfl kl d)).axis i
  rw [update_self] at hz
  rw [map_add, hz.below_zero, add_zero, hy.right.below_eq]
  exact S.rope_gen kl c

private theorem corner' (ij : i ≠ j)
    (pa : 0 ≤ a) (pb : 0 ≤ b) (p : 0 < a+b)
    (h : V.film.On x (quad s)) (g : x ∈ V.kernel i j (a+b)) :
    V.film.On x (high (axis i) (s i+a) ∪ high (axis j) (s j+b)) := by
  have z := S.corner (S.two live_top rfl rfl ij) pa pb p (V.knot ij h g)
  have u : S.twist (update s i (s i+a)) ⊤ = S.twist s ⊤ - S.post i a := by
    rw [S.twist_left, add_sub_cancel_left]
  have v : S.twist (update s j (s j+b)) ⊤ = S.twist s ⊤ - S.post j b := by
    rw [S.twist_left, add_sub_cancel_left]
  rw [←u,←v] at z
  obtain ⟨y,z,c,d,rfl⟩ := V.divide _ (S.whole_sub ..) z
  have p := (V.quarter.mpr c).axis i
  have q := (V.quarter.mpr d).axis j
  rw [update_self] at p q
  exact (p.mono Set.subset_union_left).add (q.mono Set.subset_union_right)

theorem corner (h : V.film.On x (quad s)) (g : x ∈ V.kernel i j r) :
    V.film.On x (high (duo i j) (s i+s j+r)) := by
  by_cases ij : i = j
  · rw [ij,selfK] at g
    rw [show x = 0 from g]; exact V.film.on_zero _
  rw [show duo i j = axis i + axis j from rfl,high_add]
  rw [V.film.on_iInter (fun _ => (closed_high (cont_axis _) _).union (closed_high (cont_axis _) _))]
  intro t
  rcases le_or_gt t (s i) with u|u
  · exact ((h.axis i).hi u).mono Set.subset_union_left
  rcases le_or_gt (s i+s j+r-t) (s j) with v|v
  · exact ((h.axis j).hi v).mono Set.subset_union_right
  simpa only [add_sub_cancel] using V.corner' ij
    (sub_nonneg.mpr u.le) (sub_nonneg.mpr v.le) (by linarith) h (by
      rw [show t-s i+(s i+s j+r-t-s j)=r by ring]; exact g)

def ray [Loc F.target X] : Radial F.target X F.Axis where
  toScreen := V.film
  cover := V.cover
  solid _ := V.solid
  finite _ _ := V.finite
  K := V.kernel
  sym := V.sym
  selfK := V.selfK
  anti h := Submodule.comap_mono (S.rope_anti h)
  tri _ _ _ _ _ p q := V.tri p q
  solid_K := V.solid_K
  separate := V.separate
  corner := V.corner
  send ij r := V.send ij r
  send_K ij ik il r _ _ _ h g := V.send_K ij ik il r h g
  cut_K ik il a := V.cut_K ik il a

end Oven.Stripe.Vision
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
