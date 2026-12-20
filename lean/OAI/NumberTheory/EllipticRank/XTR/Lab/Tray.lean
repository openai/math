module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Room
public import OAI.NumberTheory.EllipticRank.XTR.Grade.See

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

structure Tray (E : Lab C) where
  box : ∀ w, (E.V w).Sector
  legal : Legal box
  pos : 0 < ravg (fun w => (box w).obj.dim)

attribute [legal] Tray.legal

namespace Tray
variable (s : Tray E)

abbrev lab : Lab C where
  Ω := E.Ω
  V w := (s.box w).obj
  legal_V := by legal
  pos := s.pos

def lo : E.Cut := ⟨fun w => (s.box w).lo,by legal⟩
def hi : E.Cut := ⟨fun w => (s.box w).hi,by legal⟩

@[labEval] theorem lo_val (w) : s.lo w = (s.box w).lo := rfl
@[labEval] theorem hi_val (w) : s.hi w = (s.box w).hi := rfl

def up (a : s.lab.Cut) : E.Cut :=
  ⟨fun w => (s.box w).up (a w), by legal⟩
def down (x : E.Cut) : s.lab.Cut :=
  ⟨fun w => (s.box w).down (x w), by legal⟩
/-- Induced flag by taking `down` of each cut. -/
def see (X : E.Ray) : s.lab.Ray :=
  ⟨fun w => (s.box w).see (X w), by legal⟩

@[legal] theorem legal_up : Legal s.up := by unfold up; legal
@[legal] theorem legal_down : Legal s.down := by unfold down; legal
@[legal] theorem legal_see : Legal s.see := by unfold see; legal
@[labEval] theorem up_val (a w) : s.up a w = (s.box w).up (a w) := rfl
@[labEval] theorem down_val (a w) : s.down a w = (s.box w).down (a w) := rfl
@[labEval] theorem see_val (X w) : s.see X w = (s.box w).see (X w) := rfl

@[simp] theorem up_bot : s.up ⊥ = s.lo := rfl
@[simp] theorem up_top : s.up ⊤ = s.hi := rfl
@[simp] theorem up_inf (a b) : s.up (a ⊓ b) = s.up a ⊓ s.up b := rfl
@[simp] theorem up_sup (a b) : s.up (a ⊔ b) = s.up a ⊔ s.up b := rfl

theorem up_down (a) : s.up (s.down a) = a ⊓ s.hi ⊔ s.lo := rfl
theorem up_down' (a) : s.up (s.down a) = (a ⊔ s.lo) ⊓ s.hi := by
  pilot E; exact fun _ => Sector.up_down' ..

@[simp] theorem down_top : s.down ⊤ = ⊤ := by pilot s.lab; intro; exact Sector.down_top _
@[simp] theorem down_bot : s.down ⊥ = ⊥ := by pilot s.lab; intro; exact Sector.down_bot _

@[simp] theorem see_cut (X t) : (s.see X).cut t = s.down (X.cut t) := rfl

/-- Fraction of total mass. -/
def share := s.lab.mass / E.mass

theorem rebase (f) : s.share * s.lab.mean f = E.mean f := by
  unfold share mean
  field_simp [s.lab.mass_pos.ne']

theorem share_eq : s.share = s.hi.dim - s.lo.dim := by
  change E.stat (fun w => (s.box w).obj.dim) = _
  pilot E; intro; exact Sector.dim_obj _

@[trop_trigger share] theorem share_pos : 0 < s.share :=
  div_pos s.lab.mass_pos E.mass_pos

theorem small : s.share ≤ 1 := by trop only [s.share_eq,s.hi.unit]

theorem leak_up (a b) : (s.up a).leak (s.up b) = s.share * a.leak b := by
  unfold Cut.leak
  rw [rebase]
  congr 1; funext; exact Sector.leak_up ..

theorem dim_down (a) : s.share * (s.down a).dim ≤ a.dim := by
  unfold Cut.dim; rw [rebase]
  exact (stat_mean E _).le (stat_mean E _) (fun w => by
    dsimp only [labEval]; rw [Sector.dim_down]
    exact (sub_le_self _ (Sub.dim_nonneg _)).trans (Sub.dim_mono inf_le_left))

theorem zbox {r} {X : E.Ray} (h : X.ZBox r) : (s.see X).ZBox r := by
  intro w
  rw [see_val]
  refine ⟨fun t => ?_,⟨fun l => ?_,fun l => ?_⟩⟩
  · rw [Sector.cut_see,Sector.cut_see,(h w).integral t]
  · rw [Sector.cut_see,(h w).within.low l,Sector.down_top]
  · rw [Sector.cut_see,(h w).within.high l,Sector.down_bot]

theorem whole {p} {X : E.Ray} : X.Whole p → (s.see X).Whole p :=
  fun ⟨r,n,m,x⟩ => ⟨r,n,m,s.zbox x⟩

variable {p : G.R}

@[trop_unfold] def Wide (p : G.R) := s.share⁻¹ ≼ₐ[p] 1

variable {s} (h : s.Wide p)
include h

theorem Wide.up_wall {a b} : wall p (s.up a) ≤ wall p (s.up b) ↔
    wall p a ≤ wall p b := by
  rw [wall_le,wall_le]; constructor <;> intro <;> trop [s.small,s.leak_up a b]

theorem Wide.up_eq {a b} : wall p (s.up a) = wall p (s.up b) ↔
    wall p a = wall p b := by rw [le_antisymm_iff,h.up_wall,h.up_wall,← le_antisymm_iff]

end Tray
end OAI.NumberTheory.RankCircuits.XTR.Lab
