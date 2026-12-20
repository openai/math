module
public import OAI.NumberTheory.RankCircuits.HX.DimPi
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Bits

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

theorem mean_eval {I : NSA.Obj} (μ : HMeasure I) [G.ModMass μ] [HMeasure.SlimSupport μ]
    (f : I → E.Ω → G.R) (hf : Legal f) :
    reval μ (fun i => E.mean (f i)) =
      E.mean (fun w => reval μ (fun i => f i w)) := by
  unfold mean ravg rexpect
  simp only [div_eq_inv_mul]
  rw [reval_mul _ _ (by legal),reval_comm _ _ hf]

theorem mean_sum {I : NSA.Obj} [G.Small I] (f : I → E.Ω → G.R) (hf : Legal f) :
    Scale.sum (fun i => E.mean (f i)) =
      E.mean (fun w => Scale.sum (fun i => f i w)) :=
  mean_eval _ _ hf

namespace Ray
variable {p : G.R} {X X' Y Y' Z Z' : E.Ray}

/-- Horn implications on literals. -/
def Horn (p : G.R) (X Y Z : E.Ray) :=
  ∀ i j : ℤˢ, X.high p i ⊓ Y.high p j ≤ Z.high p (i+j)

theorem horn (e : X + Y ≈ᵣ[p] Z)
    (x : X.Whole p) (y : Y.Whole p) (z : Z.Whole p) :
    Horn p X Y Z := by
  intro i j
  rw [← e.high (x.add y).integral z.integral,high,high,high,← wall_inf]
  refine wall_mono p (fun w => ?_)
  exact Flag.le_cut_add (by push_cast; exact le_rfl)

/-- Sum over bits to get dominance. -/
theorem Horn.high (h : Horn p X Y Z) (x : X.Whole p) (t) :
    (X + Y).high p t ≤ Z.high p t := by
  obtain ⟨r,n,m,x⟩ := x
  let I := ZSeg (-r) r
  have : G.Small I := ZSeg.small _ _ (by push_cast; rtrop) (by rtrop)
  have : G.res (hcard I) ≼ₐ[p] 1 := by unfold I; rw [ZSeg.card]; push_cast; rtrop
  have b :
      ((X+Y).cut t).leak (Z.cut t) ≤
      Scale.sum (fun i : I =>
        (X.cut (ZSeg.val i) ⊓ Y.cut (t-ZSeg.val i:ℤˢ)).leak (Z.cut t)) := by
    unfold Cut.leak
    rw [@mean_sum]; swap; · legal
    exact (stat_mean E _).le (stat_mean E _) (by
      intro w
      dsimp only [labEval]
      rw [(x w).add_cut ((neg_nonpos.mpr n).trans n)]
      exact Sub.join_leak ..)
  rw [Ray.high,Ray.high,wall_le]
  suffices Scale.sum (fun i : I =>
        (X.cut (ZSeg.val i) ⊓ Y.cut (t-ZSeg.val i:ℤˢ)).leak (Z.cut t)) =ₐ[p] 0 by trop
  focus_sum; intro i
  have a := h (ZSeg.val i) (t-ZSeg.val i)
  rw [add_sub_cancel,Ray.high,Ray.high,Ray.high,← wall_inf,wall_le] at a
  trop

end Ray
variable {p : G.R} {X X' Y Y' Z Z' : E.Ray}
namespace Bay

/-- Paired integral rays. -/
structure Wave (F : Bay E p) (X X' : E.Ray) : Prop where
  beam : F.Beam X X'
  fst : X.Whole p
  snd : X'.Whole p

namespace Wave
variable {F : Bay E p}

theorem zero : F.Wave 0 0 := ⟨.zero,.zero,.zero⟩

theorem symm (x : F.Wave X X') : F.Wave X' X := ⟨x.beam.symm,x.snd,x.fst⟩

theorem add (x : F.Wave X X') (y : F.Wave Y Y') : F.Wave (X+Y) (X'+Y') :=
  ⟨x.beam.add y.beam,x.fst.add y.fst,x.snd.add y.snd⟩

theorem compl (x : F.Wave X X') : Ray.OppBits p X X' :=
  x.beam.opp.bits x.fst.integral x.snd.integral

theorem split (x : F.Wave X X') (y : F.Wave Y Y') : Ray.SplitBits p X Y Y' :=
  Ray.beam_bits y.beam x.beam.fst y.fst y.snd x.fst

theorem eq (x : F.Wave X X') (y : F.Wave Y Y')
    (a : ∀ i, X.high p i ≤ Y.high p i) (b : ∀ i, X'.high p i ≤ Y'.high p i) : X ≈ᵣ[p] Y := by
  apply Ray.near_of_high x.fst y.fst
  intro i
  apply wall_eq_of_dim (a i)
  trop only [wall_compl_dim (x.compl i),wall_compl_dim (y.compl i),wall_dim_le (b (1-i))]

theorem add_iff (x : F.Wave X X') (y : F.Wave Y Y') (z : F.Wave Z Z') :
    X + Y ≈ᵣ[p] Z ↔ Ray.Horn p X Y Z ∧ Ray.Horn p X' Y' Z' :=
  ⟨fun e => ⟨Ray.horn e x.fst y.fst z.fst,
    Ray.horn ((x.add y).beam.dual z.beam e) x.snd y.snd z.snd⟩,
   fun h => (x.add y).eq z (h.1.high x.fst) (h.2.high x.snd)⟩

end Wave
end Bay

theorem Curve.Whole.flip {f : Curve G} (h : f.Whole) : f.flip.Whole := by
  intro x; rw [Curve.flip_run,← hintCast_neg,← h,← hintCast_neg]
  standardize; push_cast; rw [← Int.cast_neg,Int.floor_intCast]

theorem Bay.Wave.bend {F : Bay E p} {f : Curve G}
    (x : F.Wave X X') (t : f.Tame p) (w : f.Whole) :
    F.Wave (X.bend f) (X'.bend f.flip) :=
  ⟨x.beam.bendZ t x.fst x.snd,x.fst.bend t w,x.snd.bend t.flip w.flip⟩

end OAI.NumberTheory.RankCircuits.XTR.Lab
