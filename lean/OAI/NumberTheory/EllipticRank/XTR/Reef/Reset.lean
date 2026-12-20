module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Dock

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

variable {A : NSA.Obj.{0}} [locTier.Small A] {X : Board A V}
variable {f : Menu A} {m : G.R} {T : Scale}

open Classical in
def reset (X : Board A V) (a : HFinset A) := if a = ∅ then (fun _ => 0) else X a

@[legal] theorem legal_reset : Legal (@reset G κ C) := by unfold reset; legal
omit [locTier.Small A] in
@[simp] theorem reset_empty : reset X ∅ = fun _ => 0 := by simp [reset]

namespace Dock
variable {s : HFinset A} (h : Dock f X m s)
include h

theorem large : ¬ ledgerD.Tiny V.dim.val := by
  rtrop only [h.heavy,h.surf.big]

theorem pos : 0 < V.dim := by rtrop only [h.large,V.dim_nonneg]

theorem growth_old (a) :
    (d2 (X a) (X ∅) / V.dim).val ^ 2 ≼ₐ[pebble.v] ((HFinset.card a:ℝˢ)+1)^3 := by
  have l : Legal X := h.surf.legal
  have n : 0 ≤ d2 (X a) (X ∅) := d2_nn
  rtrop only [h.surf.escape a,h.heavy,h.surf.pos,h.pos,n,ex_fee (X a) (X ∅) (1/1000000)]

theorem error : Small wave V.dim (d2 (X ∅) (fun _ => 0)) := by
  have l : Legal X := h.surf.legal
  have m : G.Mod grain := by trop
  have n : 0 ≤ d2 (X ∅) (fun _ => 0) := d2_nn
  have b : d2 (X ∅) (fun _ => 0) ≤ (G.res' grain m)^2*V.dim := by
    unfold d2; focus_sum; intro x; unfold e
    stage (X ∅ x) (X ∅ x) [h.ground x]; intros; cash
  rtrop only [h.pos,n,b,h.surf.coarse]

theorem change_base (a) :
    Small beach V.dim (d2 (X a) (X ∅) - d2 (X a) (fun _ => 0)) := by
  have l : Legal X := h.surf.legal
  have u := via_soft (show 0 < G.res wave.v by rtrop only [h.surf.coarse])
    (X a) (X ∅) (X a) (fun _ => 0)
  rw [d2_self] at u
  have b : Mild beach V.dim (d2 (X a) (X ∅)) := by
    have c := card_mod a; unfold locTier at c; rtrop only [c,h.growth_old a]
  have n : 0 ≤ d2 (X a) (fun _ => 0) := d2_nn
  rtrop only [b,n,via (X a) (X ∅) (fun _ => 0),u,h.error,h.surf.coarse,h.pos]

theorem change_pair (a b) :
    Small beach V.dim (d2 (X a) (X b) - d2 (reset X a) (reset X b)) := by
  unfold reset
  split_ifs <;> subst_vars
  · rw [d2_self,d2_self]; rtrop only
  · rw [d2_sym,d2_sym (fun _ => 0)]; exact h.change_base _
  · exact h.change_base _
  · rtrop only

theorem smooth (a b c d) (away : Away s a b c d) :
    Small locTier V.dim (gap (reset X a) (reset X b) (reset X c) (reset X d)) := by
  have g := h.flat a b c d away
  rw [show gap (reset X a) (reset X b) (reset X c) (reset X d) = gap (X a) (X b) (X c) (X d)
    - (d2 (X a) (X b) - d2 (reset X a) (reset X b))
    - (d2 (X b) (X c) - d2 (reset X b) (reset X c))
    - (d2 (X c) (X d) - d2 (reset X c) (reset X d))
    - (d2 (X d) (X a) - d2 (reset X d) (reset X a))
    + (d2 (X a) (X c) - d2 (reset X a) (reset X c))
    + (d2 (X b) (X d) - d2 (reset X b) (reset X d)) by unfold gap; ring]
  unfold locTier
  rtrop only [h.heavy,g,h.change_pair a b,h.change_pair b c,h.change_pair c d,
    h.change_pair d a,h.change_pair a c,h.change_pair b d]

theorem growth (a) :
    (d2 (reset X a) (reset X ∅) / V.dim).val ^ 2
      ≼ₐ[locPrice.v] ((HFinset.card a:ℝˢ)+1)^3 := by
  unfold locPrice; rtrop only [h.growth_old a,h.change_pair a ∅]

theorem tail (a) {b} (step : LocStep T b) (small : T.Mod (HFinset.card a)) :
    Small T V.dim (ex (reset X a) (reset X ∅) (G.res b)) := by
  have l : Legal X := h.surf.legal
  obtain ⟨i,lo,hi⟩ := step
  have q : pebble ≤ QS i := by
    have := Q_gap (show 5 < i by omega); trop
  have q' : QS i < wave := by
    have := Q_gap (show i < 509999960 by omega); trop
  have n : 0 ≤ G.res (Q (i+2)) := by
    rtrop only [Q_gap (show i+2 < 509999960 by omega),h.surf.coarse]
  have z : 0 ≤ ex (reset X a) (reset X ∅) (G.res (Q (i+2))) := ex_nn _
  rw [reset_empty] at z ⊢
  unfold reset at z ⊢
  split at z
  · rename_i w; rw [ite_eq_left w]
    have d := ex_down (X:=fun _ : Sea A => (0:V.Flag)) (Y:=fun _ => 0) n
    rw [ex_zero,d2_self] at d
    rtrop only [d,z]
  rename_i w; rw [ite_eq_right w]
  have d := ex_tri (X a) (X ∅) (fun _ => 0) (G.res (Q (i+2))) 0
  rw [add_zero,ex_zero] at d
  have e := ex_down (X:=X a) (Y:=X ∅) (half_le_self n)
  rtrop only [z,d,e,h.error,h.heavy,h.pos,h.surf.tail a i (by omega) small,q,q']

theorem gate (a g) (u : g ∈ f) (w : Pure g a) :
    Small locTier V.dim (cost (reset X a) (align g)) := by
  unfold reset; split
  · simp [cost]; rtrop only
  unfold locTier; rtrop only [h.heavy,h.surf.gate a g u w]

theorem perm (a p) :
    Small locTier V.dim (d2 (reset X a) (fun x => reset X (himage p a) (align (sew p) x))) := by
  have e : himage p a = ∅ ↔ a = ∅ := by standardize; simp
  unfold reset; by_cases w : a = ∅
  · rw [ite_eq_left w,ite_eq_left (e.mpr w),d2_self]; rtrop only
  rw [ite_eq_right w,ite_eq_right (e.not.mpr w)]
  unfold locTier; rtrop only [h.heavy,h.surf.perm a p]

theorem active (i : A) :
    ¬ Small locPrice V.dim (d2 (reset X {i}) (reset X ∅)) := by
  have l : Legal X := h.surf.legal
  obtain ⟨j,d⟩ := h.signal
  obtain ⟨p,e⟩ : ∃ p : HPerm A, himage p {j} = {i} := by
    standardize
    classical
    exact ⟨Equiv.swap j i,by simp⟩
  have u := h.perm {j} p
  rw [e] at u
  have v := via (reset X {j}) (fun x => reset X {i} (align (sew p) x)) (reset X ∅)
  have k := compose (reset X {i}) (reset X ∅) (align (sew p))
  simp only [reset_empty] at v k
  rw [k,← reset_empty (X:=X)] at v
  have n : 0 ≤ d2 (reset X {j}) (reset X ∅) := d2_nn
  unfold locTier at u; unfold locPrice
  rtrop only [n,u,v,d,h.change_pair {j} ∅,h.weight,h.pos]
