module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Tap

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Gain Tally

abbrev divisor := pool*dry

namespace Deck

/-- Reserve variance proxy, before scaling by divisor. -/
def raw (d : Deck E) (s : Bit := plus) := d.path spare spread s N

def probe (G : Scale) (t : ℝˢ) : Curve G where
  run x := if t ≤ x then 1 else 0
  mono := by intro x y h; dsimp; split_ifs <;> trop
  mod := by intros; split <;> trop
  legal := by legal

variable {d : Deck E}

theorem First.trace (h : d.First) (p : d.Plays) :
    G.res (Q 1000)⁻¹ ≤ (d.Vane spare plus).tr := by
  let Z := E.const 1
  have z : Pale Z := by
    intro w; dsimp [Z,labEval]
    stage ((E.const 2) w) ((E.const 2) w); intros; trop
  have x := p.tap_avg spare (h.mean p _ _) (d.cal_one) z
  have eq : (d.Vane spare plus).tr = (d.Vane spare plus).pair Z := by
    unfold Z; pilot E; intro w; stage (d.Vane spare plus w) (d.Vane spare plus w); simp
  have k : 2 * G.res (Q 1000)⁻¹ ≤ ravg (fun i => d.tap (ipair spare i) plus Z) := by
    focus_sum
    intro i
    unfold Z; rtrop only [d.tap_one (ipair spare i),h.low (ipair spare i),h.tail (ipair spare i)]
  unfold Z at *
  xrtrop only [k,x,eq]

theorem First.upper (h : d.First) (p : d.Plays)
    {Z} (cal : d.bay.Cal Z) (z : Pale Z) :
    (d.Vane spare plus).pair Z ≤ₐ[wGoal G] G.res' (warm^2) (by trop) * Z.tr := by
  have k : ravg (fun i => d.tap (ipair spare i) plus Z) ≤ₐ[wGoal G]
      G.res' (warm^2) (by trop) * Z.tr := by
    focus_sum; intro i
    trop only [d.tap_le (ipair spare i) z,h.warm_tail (ipair spare i)]
  rtrop only [k,p.tap_avg spare (h.mean p _ _) cal z]

/-- Compare normalized threshold with warm². Indeed for Z bit of
raw at t with mass m: Vane pairing Z between m times threshold and m times
warm² (upper bound through wGoal), and trace at most threshold plus that pairing. -/
theorem First.inspect (h : d.First) (p : d.Plays)
    (t : ℝˢ) (n : 0 ≤ divisor.val*t) (m : G.Mod (divisor.val*t)) :
    G.res (Q 1000)⁻¹ ≤ₐ[wGoal G] G.res' (divisor.val*t) m +
        G.res' (warm^2) (by trop) * ((d.raw plus).cut t).dim ∧
    G.res' (divisor.val*t) m * ((d.raw plus).cut t).dim ≤ₐ[wGoal G]
        G.res' (warm^2) (by trop) * ((d.raw plus).cut t).dim := by
  let X := d.raw plus
  let Z := X.bend (probe G t)
  have w := d.path_wave spare spread plus N
  have cal : d.bay.Cal Z := by
    refine w.beam.fst.bendZ ?_ w.fst
    intro x; dsimp [probe]; intros; split <;> trop
  have z : Pale Z := by
    intro a; dsimp [Z,labEval]; stage (X a) (X a)
    intros; dsimp [probe]; split <;> trop
  have trace : Z.tr = (X.cut t).dim := by
    unfold Z; pilot E; intro a; stage (X a) (X a)
    intros; dsimp [probe]
  have lo : (d.Vane spare plus).tr ≤ G.res' (divisor.val*t) m + (d.Vane spare plus).pair Z := by
    change (divisor.on X).tr ≤ _ + (divisor.on X).pair Z
    unfold Z; pilot E; intro a; stage (X a) (X a)
    intro x; intros; change divisor.val*x ≤ divisor.val*t*1 + divisor.val*x*(if t ≤ x then 1 else 0)
    split <;> xtrop
  have hi : G.res' (divisor.val*t) m * Z.tr ≤ (d.Vane spare plus).pair Z := by
    change _ ≤ (divisor.on X).pair Z
    unfold Z; pilot E; intro a; stage (X a) (X a)
    intro x; intros; change divisor.val*t*(if t ≤ x then 1 else 0) ≤ divisor.val*x*(if t ≤ x then 1 else 0)
    split <;> xtrop
  rw [←show Z.tr = ((d.raw plus).cut t).dim from trace]
  trop only [lo,hi,h.trace p,h.upper p cal z]

/-- Mass between a low and high threshold. -/
theorem First.drop (h : d.First) (p : d.Plays)
    (a b : ℝˢ) (al : 0 ≤ divisor.val*a)
    (au : divisor.val*a ≤ 2*(Q 2000)⁻¹)
    (bl : catchMax ≤ divisor.val*b)
    (bu : divisor.val*b ≤ 3*catchMax) :
    G.res catchMax⁻¹ < ((d.raw plus).cut a).dim - ((d.raw plus).cut b).dim := by
  have l := (h.inspect p a al (by trop)).1
  have u := (h.inspect p b (by trop) (by trop)).2
  xrtrop only [al,au,bl,bu,l,u]

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
