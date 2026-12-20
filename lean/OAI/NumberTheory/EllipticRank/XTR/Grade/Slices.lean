module
public import OAI.NumberTheory.EllipticRank.XTR.Grade.Square
public import OAI.NumberTheory.EllipticRank.XTR.Grade.Pack
public import OAI.NumberTheory.RankCircuits.NSA.Step
public import OAI.NumberTheory.RankCircuits.Flags.MeanValue

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Stepwise descending cuts U j with U 0=⊤ and U n=⊥. -/
structure Slices (V : C.Obj) (n : ℕˢ) where
  U : ℕˢ → V.Sub
  desc (j) : U (j+1) ≤ U j
  start : U 0 = ⊤
  stop : U n = ⊥
  leg : Legal U

namespace Slices
variable {n : ℕˢ}

instance : Law (Slices V n) (internalSpace Dyn.{0} |>.hom C.zoneSpace) := Law.pull U
instance : AllLegal (Slices V n) := ⟨fun s => s.leg⟩
@[legal] theorem legal_mk : Legal (@Slices.mk G κ C) := by
  legal_intro I X l m k u h d i a b c e t f
  exact h
@[legal] theorem legal_U : Legal (@U G κ C) := by
  legal_intro I X l m k u h; exact h

variable (s : Slices V n)

def atLevel (j : ℕˢ) : V.Sector := ⟨_,_,s.desc j⟩
def slice (i : HFin n) := s.atLevel (hval i)

@[legal] theorem legal_atLevel : Legal (@atLevel G κ C) := by unfold atLevel; legal
@[legal] theorem legal_slice : Legal (@slice G κ C) := by unfold slice; legal

variable [G.Small (HFin n)]


theorem sum_drop (f : V.Sub → G.R) (l : Legal f := by legal) :
    Scale.sum (fun i => f (s.slice i).hi - f (s.slice i).lo) = f ⊤ - f ⊥ := by
  have h := (show Legal (fun j => f (s.U j)) by legal).sum_step n
  rw [s.stop,s.start] at h
  rw [← neg_sub, ← h]
  focus_sum
  intro i
  rw [neg_sub]; rfl

theorem dim : Scale.sum (fun i => (s.slice i).obj.dim) = V.dim := by
  simp only [Sector.dim_obj,s.sum_drop Sub.dim,Sub.dim_top,Sub.dim_bot,sub_zero]

theorem dim_down (A : V.Sub) : Scale.sum (fun i => ((s.slice i).down A).dim) = A.dim := by
  simp only [Sector.dim_down,s.sum_drop (fun T => (A ⊓ T).dim)]
  simp

theorem tr (X : V.Flag) : Scale.sum (fun i => ((s.slice i).see X).tr) = X.tr := by
  simp only [Sector.tr_see,s.sum_drop X.moment]
  simp

abbrev page : C.Obj := Πₕ i, (s.slice i).obj
def printCut (A : V.Sub) : s.page.Sub := Sub.pi (fun i => (s.slice i).down A)

theorem printCut_dim (A : V.Sub) : (s.printCut A).dim = A.dim := by
  rw [printCut,Sub.dim_pi (fun i => (s.slice i).down A),s.dim_down]

def showMap : CutMap V s.page where
  toFun := s.printCut
  mono := fun _ _ h => Sub.pi_mono (fun i => (s.slice i).down_mono h)
  bot := by simp [printCut]
  top := by simp only [printCut,Sector.down_top]; exact Sub.pi_top (by legal)
  legal := by unfold printCut; legal

theorem leak (A B : V.Sub) :
    (s.showMap A).leak (s.showMap B) ≤ A.leak B := by
  rw [Sub.leak, Sub.leak]
  change (s.printCut A).dim - _ ≤ _
  rw [printCut_dim]
  gcongr
  rw [← s.printCut_dim (A ⊓ B)]
  exact Sub.dim_mono (le_inf (s.showMap.mono inf_le_left) (s.showMap.mono inf_le_right))

/-- Graded flag (induced on each slice, taken together in one page). -/
def issue := s.showMap.map
theorem issue_eq (X : V.Flag) :
    s.issue X = Flag.pi (fun i => (s.slice i).see X) := by
  ext1 t; rfl

variable (X Y : V.Flag)

theorem over : (s.issue X).over (s.issue Y) ≤ X.over Y := by
  layer t; exact s.leak ..

theorem owe (t : G.R) : (s.issue X).owe (s.issue Y) t ≤ X.owe Y t := by
  rw [← Scale.res_val t, Flag.owe_eq _ _ t.mod, Flag.owe_eq _ _ t.mod,issue, ← CutMap.map_shift]
  exact s.over ..

theorem excess (r : G.R) : Scale.sum
    (fun i => ((s.slice i).see X).excess ((s.slice i).see Y) r) ≤ X.excess Y r := by
  suffices (s.issue X).excess (s.issue Y) r ≤ X.excess Y r from by
    rwa [issue_eq,issue_eq,Flag.excess_pi] at this
  exact add_le_add
    (pow_le_pow_left₀ (Arena.Pt.tail_nonneg ..)
      (Arena.Pt.tail_le_of_owe_le _ _ _ _ _ (fun _ _ => s.owe X Y _)) 2)
    (pow_le_pow_left₀ (Arena.Pt.tail_nonneg ..)
      (Arena.Pt.tail_le_of_owe_le _ _ _ _ _ (fun _ _ => s.owe Y X _)) 2)

theorem d_sq : Scale.sum
    (fun i => ((s.slice i).see X).d ((s.slice i).see Y)^2) ≤ X.d Y ^ 2 := by
  have e : (s.issue X).d (s.issue Y) ≤ X.d Y :=
    Arena.Pt.d_le_of_owe_le _ _ _ _ (fun _ _ => s.owe ..) (fun _ _ => s.owe ..)
  have := pow_le_pow_left₀ (Flag.d_nonneg ..) e 2
  rwa [issue_eq,issue_eq,Flag.d_sq_pi] at this

theorem norm_sq : Scale.sum
    (fun i => ((s.slice i).see X).norm^2) = X.norm^2 := by
  -- double integrate
  simp only [← Flag.d_zero, Flag.d_sq_pair, Flag.pair_zero, add_zero,mul_zero,sub_zero]
  unfold Flag.pair
  layer t; unfold Flag.moment; layer u
  conv_rhs =>
    rw [← s.dim_down (X.cut t ⊓ _),← s.dim_down (X.cut t ⊓ Flag.cut 0 u),
      ← s.dim_down (Flag.cut 0 t ⊓ X.cut u),
      ← s.dim_down (Flag.cut 0 t ⊓ Flag.cut 0 u)]
  focus_sum; intro i
  have e (W : C.Obj) (w : W.Flag) :
      w.cut t ⊓ w.cut u = w.cut (max t u) := by
    rcases le_total t u with h|h
    · rw [max_eq_right h]; exact inf_eq_right.mpr (w.antitone h)
    · rw [max_eq_left h]; exact inf_eq_left.mpr (w.antitone h)
  rw [e _ ((s.slice i).see X),e _ X]
  simp only [Sector.cut_see,Flag.cut_zero]
  split_ifs <;> simp

end Slices
end OAI.NumberTheory.RankCircuits.HX.Obj
