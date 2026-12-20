module
public import OAI.NumberTheory.EllipticRank.SAM.Paint

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
open Mask Flag
namespace Screen
variable {A : NSA.Obj.{0}}

variable (s : Screen A V) (n : ℕˢ) (x : A ⟶ᵢ fixed ℕ)

def palette (n : ℕˢ) (m : G.Mod n) (u : ℝˢ) (mu : G.Mod u) : Grain G :=
  have : Nonempty (HFin (n+1)) := by standardize; infer_instance
  have : G.Small (HFin (n+1)) := Scale.small_hFin (by xrtrop +cash)
  Grain.image (fun i : HFin (n+1) => u * hval i) (fun i => by
    have e : (hval i : ℝˢ) ≤ n := by standardize; exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    rtrop)

@[legal] theorem legal_palette : Legal (@palette G) := by unfold palette; legal

/-- Flags painted with bounded natural values in units of u. -/
def ink (h : ∀ a, x a ≤ n) (u : ℝˢ) (m : G.Mod n := by score_mod)
    (mu : G.Mod u := by score_mod) : V.Flag :=
  s.canvas ★(fun a => u * x a) (palette n m u mu) fun a =>
    by rw [palette,@Grain.mem_image]
       obtain ⟨i,hi⟩ : ∃ i : HFin (n+1), hval i = x a := by
         standardize with h
         exact ⟨⟨_,Nat.lt_succ_of_le (h a)⟩,rfl⟩
       exact ⟨i,by rw [hi]; standardize; rfl⟩

@[legal] theorem legal_ink : Legal (@ink _ _ _ _ _ s) := by unfold ink; legal

theorem paint_ink (h u m mu) : s.Paint (fun a => u * x a) (s.ink n x h u m mu) :=
  (s.paint_canvas ..).congr (by intro; standardize; rfl)

end Screen
end OAI.NumberTheory.EllipticRank.SAM
