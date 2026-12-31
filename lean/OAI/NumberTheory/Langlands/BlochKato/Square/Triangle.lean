module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Price
public import OAI.NumberTheory.Langlands.BlochKato.Square.Active
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRect

/-!
# Triangle predicates on packet pairs

Active tiles generate, with projection onto any infinite epoch set.
Rank estimates for effective triangles.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {S : Space}

open Set _root_.Filter Topology

namespace Post

open Langlands

variable (P : Post G ι) (A : Slots G ι S)

def tile (j : ι) (s t : Strip G) : Cut S := A.tile P.v P.h j t s

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
theorem box_v : A.box P.v P.h = P.box A := Ivl.tensor_comm ..

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
@[simp] theorem swap_box : P.swap.box A = P.box A := P.box_v A

theorem has_tile (j s t) : (P.box A).Has (P.tile A j s t) := by
  rw [← P.box_v]
  exact A.has_tile ..

@[simp] theorem swap_tile (j s t) :
    P.swap.tile A j s t = P.tile A j t s := Ivl.rect_comm ..

theorem has_tri (r) : (P.box A).Has (P.tri A r) := by
  rw [← P.box_v]
  exact A.has_tri ..

variable {f g : Age G} {r : Profile G} {s t : Strip G}

theorem tile_le_tri (j) (h : Test r t s) : P.tile A j s t ≤ P.tri A r :=
  A.tile_le_tri _ _ j h

theorem bdd_trunc (f : Age G) :
    BddAbove (range (fun n : ℕ => P.tri A (f.trunc n).toProfile)) :=
  Cut.bdd_range _ (fun _ => (P.has_tri ..).2)

theorem trunc_le_triAge (f : Age G) (n : ℕ) :
    P.tri A (f.trunc n).toProfile ≤ P.triAge A f :=
  Cut.le_span (P.bdd_trunc A f) n

theorem has_triAge (f) : (P.box A).Has (P.triAge A f) :=
  ⟨(P.has_tri ..).1.trans (P.trunc_le_triAge A f 0),
    Cut.span_le fun _ => (P.has_tri ..).2⟩

theorem tile_le_triAge (j) (h : Active f s t) :
    P.tile A j s t ≤ P.triAge A f := by
  obtain ⟨n,hn⟩ := h
  exact (P.tile_le_tri A j hn).trans (P.trunc_le_triAge A f n)

theorem triAge_le {x} :
    P.triAge A f ≤ x ↔
      (P.box A).lo ≤ x ∧ ∀ j s t, Active f s t → P.tile A j s t ≤ x := by
  refine ⟨fun h => ⟨(P.has_triAge ..).1.trans h,
    fun _ _ _ k => (P.tile_le_triAge A _ k).trans h⟩, fun h => ?_⟩
  exact Cut.span_le fun n => (A.tri_le ..).mpr
    ⟨by rw [P.box_v]; exact h.1, fun _ _ _ k => h.2 _ _ _ ⟨n,k⟩⟩

theorem triAge_mono : Monotone (P.triAge A) :=
  fun _ _ h => (P.triAge_le _).mpr
    ⟨(P.has_triAge ..).1, fun _ _ _ k => P.tile_le_triAge _ _ (k.mono h)⟩

@[simp] theorem triAge_pos (f) :
    P.triAge A (f ⊔ 0) = P.triAge A f := by
  apply eq_of_forall_ge_iff
  intro x
  simp only [triAge_le, active_pos]

@[simp] theorem swap_triAge (f) :
    P.swap.triAge A f = P.triAge A f.check := by
  apply eq_of_forall_ge_iff
  intro x
  simp only [triAge_le, swap_box, swap_tile, active_check]
  exact and_congr_right fun _ => forall_congr' fun _ => forall_comm

@[simp] theorem triAge_zero : P.triAge A 0 = (P.box A).lo := by
  refine le_antisymm ?_ (P.has_triAge ..).1
  simp [triAge_le]

theorem tri_le_triAge (hr : ∀ z, r z ≤ max (f z) 0) :
    P.tri A r ≤ P.triAge A f :=
  (A.tri_le ..).mpr ⟨by rw [P.box_v]; exact (P.has_triAge ..).1,
    fun j _ _ h => P.tile_le_triAge A j (active_of_profile hr h)⟩

theorem triAge_compact (hc : f.Compact) :
    P.triAge A f = P.tri A f.toProfile :=
  le_antisymm ((P.triAge_le _).mpr
    ⟨(P.has_tri ..).1, fun _ _ _ h => P.tile_le_tri _ _ ((active_compact hc).mp h)⟩)
    (P.tri_le_triAge A (fun z => (Age.toProfile_apply hc z).le))

theorem tendsto_trunc (f : Age G) :
    Tendsto (fun n : ℕ => P.tri A (f.trunc n).toProfile)
      atTop (𝓝 (P.triAge A f)) :=
  Cut.tendsto_span_mono (P.bdd_trunc A f)
    (fun _ _ h => A.tri_mono _ _ (trunc_profile_mono f (by exact_mod_cast h)))

variable {A}

theorem triAge_le_of (h : A.Generated) {E : Set ι} (he : E.Infinite)
    {x} (hx : (P.box A).lo ≤ x)
    (ht : ∀ j ∈ E, ∀ s t, Active f s t → P.tile A j s t ≤ x) :
    P.triAge A f ≤ x := by
  refine Cut.span_le fun n => ?_
  rw [Post.tri, ← h.generate P.ne.symm _ he]
  exact A.triOn_le_of _ _ (by rw [P.box_v]; exact hx)
    (fun j hj _ _ k => ht j hj _ _ ⟨n,k⟩)

theorem tri_size (h : A.Seams) (r) :
    (P.box A).size (P.tri A r) = A.number r (P.w true) (P.w false) := by
  rw [← P.box_v]
  exact h.size P.ne.symm _

theorem triAge_size (h : A.Seams) (f : Age G) :
    Tendsto (fun n : ℕ => A.number (f.trunc n).toProfile (P.w true) (P.w false))
      atTop (𝓝 ((P.box A).size (P.triAge A f))) := by
  simp_rw [← P.tri_size h]
  exact (P.tendsto_trunc A f).cut_rk.sub tendsto_const_nhds

end Post

namespace Payload

variable {A : Slots G ι S} {M : Age.Score G} (h : Payload A M)
variable (P : Post G ι) {f : Age G}
include h

theorem triAge_lower (hf : 0 ≤ f) :
    vol P.w - vol (P.w - Surface.moment f) ≤ (P.box A).size (P.triAge A f) :=
  le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub (h.vol_trunc P.w f))
    (P.triAge_size h.toSeams f)
    (fun _ => h.price_lower (trunc_nonneg hf _) (f.compact_trunc _) _)

theorem triAge_upper (hf : 0 ≤ f) :
    (P.box A).size (P.triAge A f) ≤
      vol P.w - vol (P.w - Surface.moment f) + M.Q f :=
  le_of_tendsto_of_tendsto' (P.triAge_size h.toSeams f)
    ((tendsto_const_nhds.sub (h.vol_trunc P.w f)).add (h.sound.converges_trunc f).tendsto_Q)
    (fun _ => h.price_upper (trunc_nonneg hf _) (f.compact_trunc _) _)

theorem triAge_size_null (hf : 0 ≤ f) (hn : M.Null f) :
    (P.box A).size (P.triAge A f) = vol P.w - vol (P.w - Surface.moment f) :=
  le_antisymm (by simpa [hn.Q] using h.triAge_upper P hf) (h.triAge_lower P hf)

theorem triAge_asym (hf : 0 ≤ f) (hw : P.Pos) :
    (P.box A).size (P.triAge A f) ≤
      min (P.w false) (Age.H f) * P.w true + P.w false * Age.V f + M.Q f := by
  apply (h.triAge_upper P hf).trans
  gcongr
  rw [vol, vol, max_eq_left (hw false).le, max_eq_left (hw true).le]
  simp only [Pi.sub_apply, Surface.moment_h, Surface.moment_v]
  have h₁ : max (P.w false - Age.H f) 0 ≤ P.w false :=
    max_le (sub_le_self _ (Age.H_nonneg hf)) (hw _).le
  have h₂ : min (P.w false) (Age.H f) =
      P.w false - max (P.w false - Age.H f) 0 := by
    rcases le_total (P.w false) (Age.H f) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), sub_sub_cancel]
  rw [h₂]
  linarith [mul_le_mul_of_nonneg_right h₁ (Age.V_nonneg hf),
    mul_le_mul_of_nonneg_left (le_max_left (P.w true - Age.V f) 0)
      (le_max_right (P.w false - Age.H f) 0)]

end Payload

end OAI.NumberTheory.Langlands.BlochKato.Square
