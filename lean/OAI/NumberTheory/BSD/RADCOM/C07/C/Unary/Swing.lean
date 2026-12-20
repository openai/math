module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Gear
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Defs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Pull
import OAI.NumberTheory.BSD.RADCOM.Pencil.Tens
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI
import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Basic
import OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Ren

/-!
# Pullback for a single rotation
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Sheet Pen Filter Topology
open scoped Quaternion

set_option maxHeartbeats 60000

namespace Recipe
variable (r : Recipe)

def send (i : ℕ) : ℕ := if i = r.x then r.b else i

def swing (n : ℕ) (d : HMat ℕ) := d.ren r.send + r.geo.offset n

def stake (d : HMat ℕ) : ℚ :=
  Classical.epsilon fun c : ℚ => (d r.x r.x).re = (c : ℝ)

structure Swing (d : HMat ℕ) : Prop where
  pos : 0 < r.stake d
  hi (n) : (r.slot (r.stake d) n).hi d = r.swing n d

theorem color_send (S : Finset ℕ) : ∀ i ∈ S, color (r.send i) = color i := by
  intro i _
  by_cases h : i = r.x <;> simp [send,h,r.hb,r.hx]

variable {S : Finset ℕ} {v d : HMat ℕ}

theorem send_eqOn (hx : r.x ∉ S) : Set.EqOn r.send id (S : Set ℕ) := by
  intro i hi
  simp [send, show i ≠ r.x from fun h => hx (h ▸ hi)]

theorem of_widths (hd : d ∈ widths r.x) : r.Swing d := by
  obtain ⟨c,hc,he⟩ := hd
  have h : (d r.x r.x).re = (c : ℝ) := by
    simp [he, QMat.diagId_apply]
  have hs : r.stake d = c := by
    apply Rat.cast_injective (α := ℝ)
    rw [← h]
    exact (Classical.epsilon_spec (p := fun c : ℚ => (d r.x r.x).re = (c : ℝ)) ⟨c,h⟩).symm
  refine ⟨by rwa [hs], fun n => ?_⟩
  rw [hs, he, swing, HMat.ren_rat_smul, HMat.ren_diagId (by simp)]
  simp [slot, Slot.hi, Geo.move, geo, send, LinkRay.axis]

theorem swing_add (hv : v.On S) (hx : r.x ∉ S) (n d) :
    r.swing n (v + d) = v + r.swing n d := by
  rw [swing,swing,HMat.ren_add,hv.ren_congr (r.send_eqOn hx),HMat.ren_id,add_assoc]

theorem stake_add (hv : v.On S) (hx : r.x ∉ S) (d) :
    r.stake (v + d) = r.stake d := by
  have hv0 : v r.x r.x = 0 := by_contra fun h => hx (hv.1 h)
  simp [stake,hv0]

theorem add (hv : v.On S) (hx : r.x ∉ S) (hd : r.Swing d) : r.Swing (v + d) :=
  ⟨by rw [r.stake_add hv hx]; exact hd.pos, fun n => by
    rw [r.stake_add hv hx, Slot.hi_add, hd.hi, r.swing_add hv hx]⟩

theorem sends {S' : Finset ℕ} (h : S ⊆ S') (hb : r.b ∈ S') :
    Set.MapsTo r.send (S : Set ℕ) (S' : Set ℕ) := by
  intro i hi
  rw [send]
  split
  · exact hb
  · exact h hi

end Recipe

namespace Gear
variable {T : Tower} {C D : Sheet} [C.Tensor] {r : Recipe}
  (g : Gear T C r)

section
variable (S : Finset ℕ) (H : Pen T C) (n : ℕ)

/-- Rename, shift and normalize. -/
def swing : Pen T C :=
  (H.renAdd S r.send (r.geo.offset n)).tensR (g.P n)

theorem swing_supp : (g.swing S H n).supp = S := rfl
theorem mem_swing (d) : d ∈ (g.swing S H n).dom ↔ d.Width S ∧ r.swing n d ∈ H.dom := Iff.rfl
theorem swing_obj (d) : (g.swing S H n).obj d = H.obj (r.swing n d) * g.P n := rfl
theorem swing_map (d d' s) : (g.swing S H n).map d d' s =
    H.map (r.swing n d) (r.swing n d') (T.ren r.send s) * (g.P n).id := rfl

theorem push_swing [D.Tensor] (η : C.Map D) [η.Total] [η.Sym] [η.StrictMul] :
    (g.push η).swing S (H.push η) n = (g.swing S H n).push η := by
  refine Pen.ext rfl rfl ?_ ?_
  · simp [swing_obj, push, η.ob_mulT]
  · simp [swing_map, push, η.arr_mulT, η.arr_idT]

end

variable {S : Finset ℕ} {H K Z : Pen T C} [T.BasicLaws]

theorem fine_swing [C.Linear KB] [C.Compatible KB] [C.Biexact] (hh : H.Fine)
    (hm : Set.MapsTo r.send (S : Set ℕ) (H.supp : Set ℕ))
    (n) (hne : (g.swing S H n).dom.Nonempty) : (g.swing S H n).Fine :=
  (hh.renAdd (r.color_send _) hm hne).tensR (g.P n).flat

theorem hom_swing {β : HMat ℕ → C.Arr} (h : H.Hom K β) (S n) :
    (g.swing S H n).Hom (g.swing S K n)
      (fun d => β (r.swing n d) * (g.P n).id) :=
  Hom.tensR (h.renAdd (r.color_send S) _) (by wt)

/-- Swing commutes with adding a passive factor on the left. -/
theorem joint_swing (hj : K.Joint Z H) (hz : Widths Z.supp Z.dom)
    (hd : Disjoint Z.supp S) (hx : r.x ∉ Z.supp) (n) :
    (g.swing (Z.supp ∪ S) K n).Joint Z (g.swing S H n) where
  supp := rfl
  disjoint := hd
  mem hu hv := by
    rw [mem_swing] at hv ⊢
    rw [r.swing_add (hz.width hu).on hx]
    exact ⟨((hz.width hu).mono Finset.subset_union_left).add
      (hv.1.mono Finset.subset_union_right), hj.mem hu hv.2⟩
  obj hu hv := by
    rw [mem_swing] at hv
    rw [swing_obj, swing_obj, r.swing_add (hz.width hu).on hx, hj.obj hu hv.2, mul_assoc]
  map {u u' v v' s t} hu hu' hv hv' hs ht := by
    rw [mem_swing] at hv hv'
    have hs' := ((hz.width hu').on.sub (hz.width hu).on)
    have ht' : T.ren r.send t ∈ T.H (r.swing n v' - r.swing n v) := by
      rw [Recipe.swing, Recipe.swing, add_sub_add_right_eq_sub, ← HMat.ren_sub]
      exact T.ren_mem ht (fun i => r.color_send {i} i (by simp))
    rw [swing_map, swing_map, r.swing_add (hz.width hu).on hx,
      r.swing_add (hz.width hu').on hx, T.ren_mul hs ht, T.ren_congr hs hs' (r.send_eqOn hx),
      T.ren_id hs, hj.map hu hu' hv.2 hv'.2 hs ht', mul_assoc]

end Gear
end OAI.NumberTheory.BSD.RADCOM.Rot
