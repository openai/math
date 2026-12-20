module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Brake
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Float
public import OAI.NumberTheory.EllipticRank.XTR.Stack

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

variable {I : NSA.Obj.{0}} [G.Small I] [Nonempty I]

theorem one_copies : 1 ≤ G.res (hcard I) := by
  have n : (1:ℝˢ) ≤ hcard I := by
    have h : HFinite I := inferInstance
    have e : Nonempty I := inferInstance
    standardize with h e; exact_mod_cast Nat.card_pos
  rtrop [G.small_mod I]

theorem sum_card (f : I → G.R) (lf : Legal f := by legal) :
    Scale.sum f = G.res (hcard I) * ravg f := by
  rw [ravg,rexpect_unif lf,mul_div_cancel₀ _ (by rtrop only [one_copies (I:=I) (G:=G)])]

theorem excess_shift (X Y : V.Flag) (a ma r) :
    (X.shift a ma).excess (Y.shift a ma) r = X.excess Y r := by
  unfold Flag.excess; stage X Y; intros; ring_nf

variable (g : Bins G) (p : V.Flag)

abbrev Box := g.Shift ×ᵢ g.Row
def bankPart (i : Box g) := g.part (ifst i) p (isnd i)
@[legal] theorem legal_bankPart : Legal (bankPart g p) := by unfold bankPart; legal

abbrev Nest := Πₕ i, (bankPart g p i).obj

/-- Graded flag on all layers and shifts at once, recentering in each bin. -/
def sewBox (X : V.Flag) : (Nest g p).Flag := Flag.pi fun i =>
  ((bankPart g p i).see X).shift _ ((g.center_mod (hval (isnd i))).neg)

def prints := G.res (hcard g.Shift)


@[legal] theorem legal_sewBox : Legal (sewBox g p) := by unfold sewBox; legal

theorem part_eq (j i) : bankPart g p (ipair j i) = g.part j p i := by simp [bankPart]

theorem nest_dim : (Nest g p).dim = prints g * V.dim := by
  rw [Nest,dim_pi _ (by legal),Scale.sum_prod (by legal),sum_card _ (by legal)]
  refine congrArg (_ * ·) ?_
  focus_sum; intro; simp only [part_eq]; exact Slices.dim ..

theorem nest_ex (X Y : V.Flag) (r) :
    (sewBox g p X).excess (sewBox g p Y) r =
      prints g * ravg (fun j => Scale.sum fun i =>
        ((g.part j p i).see X).excess ((g.part j p i).see Y) r) := by
  rw [sewBox,sewBox,Flag.excess_pi,Scale.sum_prod (by legal),sum_card _ (by legal)]
  simp only [excess_shift]
  unfold prints; congr 1; focus_sum; intro; focus_sum; intro
  rw [part_eq]

theorem nest_d (X Y : V.Flag) :
    e (sewBox g p X) (sewBox g p Y) = prints g * (e X Y - g.loss X Y p) := by
  rw [← excess_zero,nest_ex]
  congr 1; unfold Bins.loss; focus_sum; intro
  simp only [excess_zero,Slices.loss,e,Bins.part]; ring

theorem nest_pivot (h : g.trim p = p) : (sewBox g p p).Within (-g.h) g.h := by
  apply Flag.within_pi; intro i
  have d := g.within (ifst i) p (isnd i)
  unfold Bins.trim at h; rw [Sector.see,Bins.trim,← CutMap.map_clamp,h] at d
  exact (d.shift _ _).mono (by linarith only) (by linarith only)

variable {A : NSA.Obj.{0}} [locTier.Small A] {X : Board A V}
variable {f : Menu A} {m : G.R} {T : Scale}

variable {g}

theorem Weir.stack (w : Weir g T X m) {O} (s : Stack O V) : Stack O (Nest g p) := by
  have a : ledgerD.Small g.Shift := Scale.small_hFin w.shifts
  have b : ledgerD.Small g.Row := Scale.small_hFin (by push_cast; trop [w.count])
  exact s.sectors _

theorem Weir.float (w : Weir g T X m) :
    Float (sewBox g p) (prints g) := by
  refine ⟨by legal,?_,one_copies,(nest_dim g p).le,?_,?_⟩
  · unfold prints Bins.Shift; rw [hcard_hFin]; rtrop only [w.shifts]
  · intro y z r; rw [nest_ex]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans one_copies)
    focus_sum; intro; exact Slices.excess ..
  · intro a ma na
    refine ⟨a+(|g.a|+g.n*g.h), by trop [w.start,w.count,w.mesh],
      by trop [g.nn],fun y h => Flag.within_pi ?_⟩
    intro i
    refine (((h.map _).shift _ _)).mono ?_ ?_
    all_goals
      have u : ((min (hval (isnd i)) g.n : ℕˢ):ℝˢ)*g.h ≤ g.n*g.h :=
        mul_le_mul_of_nonneg_right (by standardize; gcongr; exact min_le_right ..) g.nn
      unfold Bins.center
      trop [g.nn]
