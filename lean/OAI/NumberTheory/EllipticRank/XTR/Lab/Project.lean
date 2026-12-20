module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Projector
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Slice

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

open Dither
variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}

namespace Room

def fixedCut (pos : 0 < V.dim) (z : V.Sub) : (room Ω pos).Cut := ⟨fun _ => z,by legal⟩

@[legal] theorem legal_fixedCut : Legal (fixedCut (Ω:=Ω) pos) := by unfold fixedCut; legal
@[labEval] theorem fixed_val (z) (w : Ω) : fixedCut pos z w = z := rfl

/-- Half-density criterion on mixed cuts. -/
structure Half (a b : (room Ω pos).Cut) (ε : G.R) : Prop where
  low : 1 - ε ≤ a.dim + b.dim
  high (z) : let u := fixedCut (Ω:=Ω) pos z; (a ⊓ u).dim + (b ⊓ u).dim ≤ u.dim + ε

variable {p : G.R}

variable {a b : (room Ω pos).Cut} {ε : G.R}

theorem Half.stable (h : Half a b ε) :
    Stable (deal a b) (ε * V.dim/2) := by
  apply stable_deal a.legal b.legal
  · have l := h.low; unfold Cut.dim mean at l; rw [room_mass] at l
    rw [@ravg_add]; swap; · legal
    swap; · legal
    rw [← add_div] at l
    xtrop only [pos,l]
  intro Z
  have u := h.high Z
  dsimp only [Cut.dim,mean,labEval] at u
  rw [room_mass,ravg_const,← add_div] at u
  rw [@ravg_add]; swap; · legal
  swap; · legal
  xtrop only [pos,u]

theorem Half.mono (h : Half a b ε) {δ} (e : ε ≤ δ) : Half a b δ :=
  ⟨by trop [h.low],fun z => (h.high z).trans (add_le_add le_rfl e)⟩

theorem half_compl (h : IsCompl (wall p a) (wall p b)) :
    ∃ ε, ε ≺ₐ[p] 1 ∧ Half a b ε := by
  have x := h.inf_eq_bot; have y := h.sup_eq_top
  rw [← wall_inf,wall_eq_bot] at x
  rw [← wall_sup,wall_eq_top] at y
  refine ⟨(a ⊓ b).dim + (1 - (a ⊔ b).dim),by trop, ⟨by trop [a.valuation b],fun z => ?_⟩⟩
  intro u
  rw [← Cut.valuation]
  have k := Cut.dim_mono (show (a ⊓ u) ⊓ (b ⊓ u) ≤ a ⊓ b from inf_le_inf inf_le_left inf_le_left)
  have m := Cut.dim_mono (show (a ⊓ u) ⊔ (b ⊓ u) ≤ u from sup_le inf_le_right inf_le_right)
  trop only [k,m,(a ⊔ b).unit]

end Room

variable {p : G.R}

/-- Ability to pad the sector so both mixed endpoint
distributions are semistable of density 1/2 up to a sufficiently
small error, relative to share. -/
def Tray.Packed (s : Tray (room Ω pos)) (p : G.R) :=
  ∃ (a b : (room Ω pos).Cut) (ε : G.R), ε ≺ₐ[p] s.share ∧ a ≤ b ∧
    Room.Half s.hi a ε ∧ Room.Half s.lo b ε

theorem Tray.Packed.project {s : Tray (room Ω pos)} (h : s.Packed p) (t : Tilt G)
    [Testable (t.Hand Ω)] [Testable (t.Key Ω)] [Testable (t.Hand (Draw Ω))] [Testable t.Mat]
    (big : t.B⁻¹ ≺ₐ[p] s.share) : Nonempty (Projector p s t) := by
  obtain ⟨a,b,ε,k,e,x,y⟩ := h
  let pad (w) : V.Sector := ⟨a w,b w,e w⟩
  obtain ⟨c⟩ := codec (t := t) (P := pad) (by unfold pad; legal) s.legal _ x.stable y.stable
  refine ⟨⟨_,c,?_⟩⟩
  unfold share at k big; rw [room_mass] at k big
  xtrop only [k,big,pos,s.lab.mass_pos,t.MB,t.B_pos]

namespace Slice
variable {F : Bay (room Ω pos) p} {R R' : (room Ω pos).Ray} {i j : ℤˢ}
    (s : Slice F R R' i j)

/-- Slice sector is packed, by complements. -/
theorem packed : s.tray.Packed p := by
  obtain ⟨a,k,x⟩ := Room.half_compl (s.wave.compl i)
  obtain ⟨b,l,y⟩ := Room.half_compl (s.wave.compl j)
  exact ⟨_,_,max a b,by trop [s.thick],
    fun w => (R' w).antitone (by exact_mod_cast sub_le_sub_left s.le 1),
    x.mono (le_max_left ..),y.mono (le_max_right ..)⟩

/-- Covariance for the slice channel, given invariance of
the slicing ray. -/
theorem follows {g : HPerm Ω} (k : R.pull g ≈ᵣ[p] R)
    {X Y} (x : X.Whole p) (y : Y.Whole p) (e : X.pull g ≈ᵣ[p] Y) :
    s.tray.Follows p g (s.tray.see X) (s.tray.see Y) := by
  have eq := k.high (s.wave.fst.pull g).integral s.wave.fst.integral
  exact s.thick.follows (eq j) (eq i) x y e

end Slice
end OAI.NumberTheory.RankCircuits.XTR.Lab
