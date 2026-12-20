module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Line

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Gain Tally

theorem vector (g : Gain) (s) {x} (h : |x| ≤ (cap : ℤˢ)) :
    (stepGain g x).val * sign (turn s x) = sign s * (g.val*x) := by
  rw [stepGain_val _ h]
  simp [turn,side,val_entr h]
  split
  · rw [sign_rev,abs_of_neg (by xtrop +cash)]; ring
  · rw [abs_of_nonneg (by xtrop +cash)]; ring

namespace Deck
variable {d : Deck E}
variable {g h : Gain} {u v w : Weights} {s t : Bit} {Z : E.Ray}

theorem cell_pair (g : Gain) (s i) (ok : Valid v) (z : d.bay.Cal Z) :
    (d.cell g v s i).pair Z =ₐ[peak G]
      G.res (sign s * (g.val * v i)) * (d.X (ipair live i) plus).pair Z := by
  unfold cell; rw [Gain.pair,←vector _ _ (ok i)]
  have e := (d.X_beam (ipair live i) plus).splits z
  rw [rev_plus, Ray.Splits, Ray.pair_comm Z, Ray.pair_comm Z] at e
  rcases signs (turn s (v i)) with k|k
  · rw [k,sign_plus,mul_one]; xrtrop
  · rw [k,sign_minus,mul_neg_one]; xrtrop

theorem Plays.line_eq (p : d.Plays) (ov : Valid v) (ow : Valid w)
    (e : ∀ i, sign s * (g.val * v i) = sign t * (h.val * w i)) :
    d.line g v s N ≈ᵣ[peak G] d.line h w t N := by
  refine Bay.Cal.ext (d.line_beam ..).fst (d.line_beam ..).fst ?_
  intro Z z
  have card := smallCard (G:=G)
  have k : Scale.sum (fun i => (d.cell g v s i).pair Z) =ₐ[peak G]
      Scale.sum (fun i => (d.cell h w t i).pair Z) := by
    focus_sum; intro i
    have m := cell_pair g s i ov z
    rw [e i] at m
    trop only [m,cell_pair h t i ow z]
  trop only [k,(p.sheet g v s).eq z,(p.sheet h w t).eq z]

theorem Plays.line_zero (p : d.Plays) (g s) (e : ∀ i, v i = 0) :
    d.line g v s N ≈ᵣ[peak G] 0 := by
  refine Bay.Cal.ext (d.line_beam ..).fst .zero ?_
  intro Z z
  have k : Scale.sum (fun i => (d.cell g v s i).pair Z) = 0 := by
    focus_sum; intro i; rw [d.cell_zero _ _ _ (e i),Ray.zero_pair]
  trop only [k,(p.sheet g v s).eq z,Ray.zero_pair Z]

theorem Plays.line_add (p : d.Plays) (g : Gain)
    (ou : Valid u) (ov : Valid v) (ow : Valid w) (e : ∀ i, u i = v i + w i) :
    d.line g u plus N ≈ᵣ[peak G] d.line g v plus N + d.line g w plus N := by
  have vc := (d.line_beam g v plus N).fst
  have wc := (d.line_beam g w plus N).span
  refine Bay.Cal.ext (d.line_beam ..).fst (vc.add wc.cal) ?_
  intro Z z
  have card := smallCard (G:=G)
  have k : Scale.sum (fun i => (d.cell g u plus i).pair Z) =ₐ[peak G]
      Scale.sum (fun i => (d.cell g v plus i).pair Z) +
      Scale.sum (fun i => (d.cell g w plus i).pair Z) := by
    focus_sum; intro i
    have a := cell_pair g plus i ou z
    have c : G.res (sign plus * (g.val * u i)) =
        G.res (sign plus * (g.val * v i)) + G.res (sign plus * (g.val * w i)) := by
      rw [e i,hintCast_add,mul_add,mul_add,sign_plus]
      xrtrop +cash only [ov i,ow i]
    rw [c,add_mul] at a
    trop only [a,cell_pair g plus i ov z,cell_pair g plus i ow z]
  trop only [k,wc.add_pair vc z,(p.sheet g u plus).eq z,(p.sheet g v plus).eq z,
    (p.sheet g w plus).eq z]

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
