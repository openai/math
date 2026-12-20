module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Center

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

variable {A : NSA.Obj.{0}} [locTier.Small A] {X : Board A V}
variable {f : Menu A} {m : G.R} {T : Scale}

theorem twins (X Y : Sea A → V.Flag) (r)
    (lx : Legal X := by legal) (ly : Legal Y := by legal) :
    ex X Y r + ex X Y (-r) = 2*(d2 X Y + V.dim*r^2) := by
  unfold ex d2; focus_sum; intro i
  unfold Flag.excess e; stage (X i) (Y i); intros; cash

theorem near_self (X : V.Flag) : X.excess X 2 = 0 := by
  have a := excess_down (by norm_num : (0:G.R) ≤ 2) X X
  rw [excess_zero] at a; exact le_antisymm (by simpa using a) (X.excess_nonneg ..)

theorem drop {O : C.Obj} (s : Stack O V)
    (h : Surf water f X m) (flat : Smooth water X m) (loud : Loud X m) :
    ∃ (W : C.Obj) (Y : Board A W) (t : G.R), Stack O W ∧ Surf wave f Y t ∧
      Smooth wave Y t ∧ Loud Y t ∧ Ground Y := by
  obtain ⟨b,mb,nb,u⟩ := h.bounded
  have gp : 0 < grain := by trop
  obtain ⟨n,nl,nr⟩ : ∃ n : ℕˢ, 2*b/grain ≤ n ∧ (n:ℝˢ) ≤ 2*b/grain+1 := by
    have y : 0 ≤ 2*b/grain := by trop
    generalize 2*b/grain=a at y ⊢; standardize with y
    exact ⟨_,Nat.le_ceil _,(Nat.ceil_lt_add_one y).le⟩
  have r : Ridge water 509999960 := ⟨by decide,by trop,by trop,by trop⟩
  obtain ⟨g,gn,ga,gh,w⟩ := arch h flat r n (-b) grain (by trop) (by trop) (by trop) gp (by trop)
  let p := X ∅ Classical.ofNonempty
  have hp x : X ∅ x = p := h.reads ∅ x _ (by standardize; simp)
  have d : g.trim p = p := by
    apply Flag.Within.clamp
    refine (u _ _).mono ga.le ?_
    rw [Bins.b,ga,gn,gh]
    linarith only [(div_le_iff₀ gp).mp nl]
  have loss := w.loss ∅ (by intro; rw [hp,d]; exact near_self _)
  let Y S x := sewBox g p (X S x)
  have fl := w.float p
  have lx : Legal X := h.legal
  have ly : Legal Y := by legal
  have dist S T : d2 (Y S) (Y T) = prints g * (d2 (X S) (X T) - bill g X ∅ S T) := by
    unfold d2 Y bill; focus_sum; intro; rw [nest_d,hp]
  refine ⟨_,Y,prints g*m,w.stack p s,fl.surf h (by trop),?_,?_,?_⟩
  · intro a b c d t
    unfold gap; simp only [dist]
    rw [← mul_add, ← mul_add, ← mul_add, ← mul_sub, ← mul_sub]
    suffices Small wave m (gap (X a) (X b) (X c) (X d) -
        bill g X ∅ a b - bill g X ∅ b c - bill g X ∅ c d -
        bill g X ∅ d a + bill g X ∅ a c + bill g X ∅ b d) by
      unfold Small; rw [mul_div_mul_left _ _ (show prints g ≠ 0 by rtrop only [fl.one])]
      unfold gap Small at this; ring_nf at this ⊢; exact this
    rtrop only [flat _ _ _ _ t,loss a b,loss b c,loss c d,loss d a,loss a c,loss b d]
  · intro i
    have z : ex (Y {i}) (Y ∅) (-1) ≤ prints g * ex (X {i}) (X ∅) (-1) := by
      unfold ex Y; focus_sum; intro; exact fl.excess ..
    have e : prints g * (ex (X {i}) (X ∅) 1 - 2*bill g X ∅ {i} ∅) ≤ ex (Y {i}) (Y ∅) 1 := by
      have v := twins (Y {i}) (Y ∅) 1
      rw [nest_dim,dist] at v
      linarith only [z,v,congrArg (prints g * ·) (twins (X {i}) (X ∅) 1)]
    have n : 0 ≤ ex (X {i}) (X ∅) 1 := ex_nn _
    rtrop only [loud i,h.pos,e,n,fl.one,loss {i} ∅]
  · intro x; unfold Y; rw [hp,← gh]; exact nest_pivot _ _ d
