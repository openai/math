module
public import OAI.NumberTheory.EllipticRank.FW.Cube
public import OAI.NumberTheory.EllipticRank.HX.Journey
public import OAI.NumberTheory.RankCircuits.Trop

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FW
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj Geo Hue
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open Growth
variable {p : ★(Stage)}

@[internal] def width (p : ★(Stage)) (i : Color) : ℕˢ := ★(p.full i)

namespace Scene

variable (s : Scene p)

@[internal] def fill (i : Color) : Scene p := s.push i (width p i)

@[simp] theorem push_zero (i) : s.push i 0 = s := by standardize; exact Board.push_zero ..

theorem push_add (i k l) : (s.push i k).push i l = s.push i (k+l) := by
  standardize; exact Board.push_add ..

theorem push_comm (i k j l) : (s.push i k).push j l = (s.push j l).push i k := by
  standardize; exact Board.push_comm ..

theorem push_fixed (i k) (h : ¬s.Pending i) : s.push i k = s := by
  standardize with h; apply Board.push_self; exact le_antisymm (s.le _) (not_lt.mp h)

theorem push_pending (i k j) (ne : j ≠ i) :
    (s.push i k).Pending j ↔ s.Pending j := by
  standardize with ne; rw [Board.push_off _ _ _ _ ne]

theorem fill_comm (i j) : (s.fill i).fill j = (s.fill j).fill i := s.push_comm ..

end Scene

namespace Cube

variable (a : Cube p V)

def N (_a : Cube p V) := pop p G

attribute [local legal] legal_store legal_edge

theorem width_bound (p : ★(Stage)) (i : Color) :
    0 ≤ (width p i : ℝˢ) ∧ (width p i : ℝˢ) ≤ ★(p.N)^140 := by
  standardize
  exact ⟨by positivity,by rw [← p.cast_spec]; exact_mod_cast p.full_hi i⟩

include a in
theorem mod_width (i : Color) : G.Mod (width p i) := by
  trop only [a.mod_n,a.big,width_bound p i]

theorem stage_pos (p : ★(Stage)) : 0 < ★(p.N) := by standardize; exact p.N_pos

theorem size : 1 ≺ a.N ∧ 0 < a.N := by
  unfold N pop
  constructor <;> rtrop only [a.mod_n,a.big,stage_pos p]

theorem size_width (i : Color) : G.res (width p i) ≤ a.N ^ 141 := by
  unfold N pop; rtrop only [a.mod_n,a.big,stage_pos p,width_bound p i]

def δ := a.signal / a.N

theorem δ_pos : 0 < a.δ := by unfold δ; trop only [a.signal_pos,a.size]

theorem sends_all (s : Scene p) (i) :
    (a.edge s i).image (a.store s) ≤ a.store (s.push i 1) := by
  by_cases h : s.Pending i
  · exact a.sends s i h
  · rw [s.push_fixed i _ h,a.fixed _ _ h,Hom.self_image]

theorem short_all (s : Scene p) (i) :
    (a.store (s.push i 1)).dim - ((a.edge s i).image (a.store s)).dim ≤ a.signal / a.N ^ 200 := by
  by_cases h : s.Pending i
  · exact a.short s i h
  · rw [s.push_fixed i _ h,a.fixed _ _ h,Hom.self_image,sub_self]
    trop only [a.size,a.signal_pos]

theorem square_all (s : Scene p) (i j) (ne : i ≠ j) :
    (a.edge (s.push i 1) j).comp (a.edge s i) = (a.edge (s.push j 1) i).comp (a.edge s j) := by
  by_cases hi : s.Pending i
  · by_cases hj : s.Pending j
    · exact a.square _ _ _ ne hi hj
    rw [a.fixed _ _ (mt (s.push_pending _ _ _ (Ne.symm ne)).mp hj),a.fixed _ _ hj,
      s.push_fixed j _ hj,Hom.id_comp,Hom.comp_id]
  · rw [a.fixed _ _ (mt (s.push_pending _ _ _ ne).mp hi),a.fixed _ _ hi,
      s.push_fixed i _ hi,Hom.id_comp,Hom.comp_id]

/-- Whole completion. -/
def ride (s : Scene p) (i : Color) : V ⟶ₕ V :=
  Hom.advance (width p i) (a.mod_width i) (fun k => a.edge (s.push i k) i)
    (by legal) (width p i)

@[legal] theorem legal_ride : Legal a.ride := by unfold ride; legal

theorem ride_in (s i) : (a.ride s i).image (a.store s) ≤ a.store (s.fill i) := by
  have h := Hom.advance_in _ (a.mod_width i) (fun k => a.edge (s.push i k) i)
    (by legal) (fun k => a.store (s.push i k)) (fun k _ => by
      simpa only [Scene.push_add] using a.sends_all (s.push i k) i) le_rfl
  rw [s.push_zero] at h; exact h

theorem ride_short (s i) :
    (a.store (s.fill i)).dim - ((a.ride s i).image (a.store s)).dim ≤ a.δ := by
  have h := Hom.advance_short _ (a.mod_width i) (fun k => a.edge (s.push i k) i)
    (by legal) (fun k => a.store (s.push i k)) (fun k _ => by
      simpa only [Scene.push_add] using a.sends_all (s.push i k) i)
    (a.signal / a.N ^ 200)
    (fun k _ => by simpa only [Scene.push_add] using a.short_all (s.push i k) i)
  rw [s.push_zero] at h
  refine h.trans ?_
  refine (mul_le_mul_of_nonneg_right (a.size_width i)
    (by trop only [a.size,a.signal_pos])).trans ?_
  unfold δ; trop only [a.size,a.signal_pos]

theorem ride_natural (s t : Scene p) (i)
    (f : ℕˢ → (V ⟶ₕ V))
    (h : ∀ k < width p i, (f (k+1)).comp (a.edge (s.push i k) i) =
      (a.edge (t.push i k) i).comp (f k))
    (hf : Legal f := by legal) :
    (f (width p i)).comp (a.ride s i) = (a.ride t i).comp (f 0) :=
  Hom.advance_square _ _ _ _ _ _ _ h

theorem ride_edge (s i j) (ne : i ≠ j) :
    (a.edge (s.fill i) j).comp (a.ride s i) =
      (a.ride (s.push j 1) i).comp (a.edge s j) := by
  have h := a.ride_natural s (s.push j 1) i (fun k => a.edge (s.push i k) j) (fun k _ => by
    rw [← Scene.push_add,a.square_all _ _ _ ne,s.push_comm])
  rw [s.push_zero] at h; exact h

theorem ride_comm (s i j) (ne : i ≠ j) :
    (a.ride (s.fill i) j).comp (a.ride s i) =
      (a.ride (s.fill j) i).comp (a.ride s j) := by
  have h := a.ride_natural s (s.fill j) i (fun k => a.ride (s.push i k) j) (fun k _ => by
    rw [← Scene.push_add, ← a.ride_edge _ _ _ (Ne.symm ne)]
    unfold Scene.fill
    rw [s.push_comm])
  rw [s.push_zero] at h; exact h

/-- Kernel of completion along a color (within state space).
By small cokernel its dimension is approximately the dimension loss. -/
def drop (s : Scene p) (i) := a.store s ⊓ (a.ride s i).ker

@[legal] theorem legal_drop : Legal a.drop := by unfold drop; legal

theorem drop_bill (s i) :
    let loss := (a.store s).dim - (a.store (s.fill i)).dim
    loss ≤ (a.drop s i).dim ∧ (a.drop s i).dim ≤ loss + a.δ := by
  dsimp only
  unfold drop
  have h := (a.ride s i).dim_inf_ker_add_image (a.store s)
  constructor <;>
    linarith only [h,Sub.dim_mono (a.ride_in s i),a.ride_short s i]

theorem drop_bound (s i) : (a.drop s i).dim ≤ a.signal * a.N ^ 3 := by
  calc
    _ ≤ _ := (a.drop_bill s i).2
    _ ≤ 2 * (a.signal * a.N ^ 2) + a.δ := by
      unfold N; linarith only [(abs_le.mp (a.rough s)).2,(abs_le.mp (a.rough (s.fill i))).1]
    _ ≤ _ := by unfold δ; trop only [a.size,a.signal_pos]

theorem drop_in (s t : Scene p) (i) (f g : V ⟶ₕ V)
    (in_store : f.image (a.store s) ≤ a.store t)
    (comm : g.comp (a.ride s i) = (a.ride t i).comp f) :
    f.image (a.drop s i) ≤ a.drop t i := by
  refine le_inf ((f.image_mono (show a.drop s i ≤ a.store s from inf_le_left)).trans in_store) ?_
  rw [Hom.image_le,Hom.ker,← Hom.preimage_comp,← comm,Hom.preimage_comp]
  exact (show a.drop s i ≤ (a.ride s i).ker from inf_le_right).trans
    (Hom.ker_le_preimage ..)

theorem edge_drop (s i j) (ne : i ≠ j) :
    (a.edge s i).image (a.drop s j) ≤ a.drop (s.push i 1) j :=
  a.drop_in _ _ _ _ _ (a.sends_all s i) (a.ride_edge s j i (Ne.symm ne))

theorem ride_drop (s i j) (ne : i ≠ j) :
    (a.ride s i).image (a.drop s j) ≤ a.drop (s.fill i) j :=
  a.drop_in _ _ _ _ _ (a.ride_in s i) (a.ride_comm s j i (Ne.symm ne))

end Cube
end OAI.NumberTheory.EllipticRank.FW
