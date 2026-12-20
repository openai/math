module
public import OAI.NumberTheory.EllipticRank.Bisq.Dust
public import OAI.NumberTheory.EllipticRank.Bisq.Halves
public import OAI.NumberTheory.EllipticRank.XTR.Metric

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}

theorem same_spot {A B : z.rawDeck.Flag} {x y}
    (p : z.Z.Projects A x) (q : z.Z.Projects B y)
    {F : z.rawDeck.Frame} (a : F.Code A) (b : F.Code B)
    (h : ∀ i, |a.val i - b.val i| ≤ δ) : x = y := by
  have e : topS.Tiny (δ - (0:topS.R).val) := by rtrop
  have l : x ≤ y.shift 0 :=
    p.le (q.shift e) ((a.le_iff (b.shift δ)).mpr fun i _ => by
      rw [Frame.Code.val_shift]
      linarith only [(abs_le.mp (h i)).2])
  have u : y ≤ x.shift 0 :=
    q.le (p.shift e) ((b.le_iff (a.shift δ)).mpr fun i _ => by
      rw [Frame.Code.val_shift]
      linarith only [(abs_le.mp (h i)).1])
  exact le_antisymm (by simpa using l) (by simpa using u)

namespace Dust

variable {x y w : Dust z}

theorem of_add (h : w.val = x.val + y.val) :
    w.valPt = x.valPt + y.valPt := by
  have p := w.projects
  unfold toRaw at p
  rw [h, Flag.scale_add] at p
  exact p.uniq (x.projects.add y.projects)

private theorem price_round (a c : ℝˢ) (l : 0 ≤ c) (u : c ≤ 1) :
    |δ * hfloor (a + c) - δ * a| ≤ δ := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (by trop : 0 ≤ δ)]
  apply mul_le_of_le_one_right (by trop)
  standardize with l u
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (a+c),Int.lt_floor_add_one (a+c)]

theorem of_halve (u) (h : w.val = x.val.halve y.val u) :
    w.valPt = x.valPt.seg y.valPt (1/2) := by
  have p := w.projects
  unfold toRaw at p
  rw [h,Flag.halve] at p
  obtain ⟨F,a,b,_⟩ := x.val.frame y.val
  refine same_spot p (x.projects.seg y.projects
    (t := 1/2) (by rtrop))
    ((((a.add b).scale _ _).shift _ _).zfloor.scale _ _)
    ((a.scale _ _).seg (b.scale _ _) _)
    (fun i => ?_)
  have e : (0:ℝˢ) ≤ 1/2 := by trop
  simp only [Frame.Code.val_scale,max_eq_left (by trop : 0 ≤ δ), Frame.Code.val_zfloor,
    Frame.Code.val_shift,Frame.Code.val_seg,max_eq_left e,Frame.Code.val_add,
    min_eq_left (by trop : (1:ℝˢ)/2 ≤ 1)]
  rw [show (1-1/2)*(δ*a.val i) + 1/2*(δ*b.val i) = δ * (1/2*(a.val i + b.val i)) by ring]
  apply price_round <;> split <;> trop
