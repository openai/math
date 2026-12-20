module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Ex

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

/-- Contraction for excess (allowing a mass multiplier c).
Not assuming preservation of origin or gaps. Used to propagate Surf. -/
structure Float {W : C.Obj} (F : V.Flag → W.Flag) (c : G.R) : Prop where
  legal : Legal F
  mod : ledgerD.Mod c.val
  one : 1 ≤ c
  dim : W.dim ≤ c*V.dim
  excess : ∀ Y Z r, (F Y).excess (F Z) r ≤ c*Y.excess Z r
  bound (a : ℝˢ) (ma : ledgerD.Mod a) (na : 1 ≤ a) :
    ∃ b : ℝˢ, ledgerD.Mod b ∧ 1 ≤ b ∧
      ∀ Y : V.Flag, Y.Within (-a) a → (F Y).Within (-b) b

theorem Float.surf {W : C.Obj} {F : V.Flag → W.Flag} {c : G.R} (k : Float F c)
    (h : Surf T f X m) {L : Scale} (le : L ≤ T) :
    Surf L f (fun S x => F (X S x)) (c*m) := by
  have lf : Legal F := k.legal
  have lx : Legal X := h.legal
  let Y S x := F (X S x)
  have ly : Legal Y := by legal
  have cn : 0 < c := zero_lt_one.trans_le k.one
  have compare {x y : G.R} (nn : 0 ≤ y) (d : y ≤ c*x) :
      0 ≤ (y/(c*m)).val ∧ (y/(c*m)).val ≤ (x/m).val := by
    have p : 0 < c*m := mul_pos cn h.pos
    have u : y/(c*m) ≤ x/m :=
      (div_le_div_of_nonneg_right d p.le).trans
        (mul_div_mul_left x m cn.ne').le
    rtrop only [u,div_nonneg nn p.le]
  have tail S r : ex (Y S) (Y ∅) r ≤ c*ex (X S) (X ∅) r := by
    unfold ex; focus_sum; intro; exact k.excess ..
  have dist (S T') (p : HPerm (Sea A))
      (t : Small T m (d2 (X S) (fun x => X T' (p x)))) :
      Small L (c*m) (d2 (Y S) (fun x => Y T' (p x))) := by
    have d : d2 (Y S) (fun x => Y T' (p x)) ≤ c*d2 (X S) (fun x => X T' (p x)) := by
      rw [← ex_zero,← ex_zero]; unfold ex; focus_sum; intro; exact k.excess ..
    trop only [compare d2_nn d,t,le]
  change Surf L f Y _
  refine ⟨h.coarse,by rtrop only [k.dim,W.dim_nonneg,k.mod,h.mass,h.coarse],
    mul_pos cn h.pos, by rtrop only [h.size,k.mod,h.coarse],
    by rtrop only [k.one,h.big,h.coarse],ly,?_,fun _ _ _ b => congrArg F (h.reads _ _ _ b),
    ?_,?_,fun S g a b => dist S S _ (h.gate S g a b),fun S p => dist _ _ _ (h.perm S p)⟩
  · obtain ⟨a,ma,na,u⟩ := h.bounded
    obtain ⟨b,mb,nb,d⟩ := k.bound a ma na
    exact ⟨b,mb,nb,fun _ _ => d _ (u ..)⟩
  · intro S
    trop only [h.escape S,compare (ex_nn _) (tail S (1/1000000))]
  · intro S i j a
    trop only [h.tail S i j a,compare (ex_nn _) (tail S (G.res (Q (i+2))/2))]
