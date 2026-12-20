module
public import OAI.NumberTheory.EllipticRank.SAM.Mix

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open scoped Clock
variable {I J D : NSA.Obj.{0}}
variable [Testable I] [Nonempty I]

theorem sq_ravg (f : I → G.R) (l : Legal f := by legal) :
    ravg f ^ 2 ≤ ravg (fun i => f i ^ 2) := by
  let a := ravg f
  have h (z : G.R) : 2*z*ravg f - z^2 ≤ ravg (fun i => f i ^ 2) := by
    focus_sum; intro i; linarith only [sq_nonneg (f i-z)]
  linarith only [h (ravg f)]

theorem variance_bound (F : I → V.Flag) (l : Legal F) (v : ∀ i, (F i).Within 0 1) :
    variance F ≤ V.dim := by
  unfold variance; focus_sum; intro; focus_sum; intro; exact d_sq_unit (v _) (v _)

variable [Testable D] [Nonempty D]

theorem diagonal {d : G.R} (F : D → I → V.Flag) (lF : Legal F)
    (tiny : ravg (fun x => variance (F x)) ≤ₐ[d] 0)
    (S : I → V.Flag → G.R) (lS : Legal S)
    {L : G.R} (mod : L ≼ₐ[d] 1) (lip : ∀ i X Y, S i X - S i Y ≤ L * X.d Y) :
    ravg (fun x => ravg fun i => S i (F x i)) ≤ₐ[d]
      ravg (fun x => ravg fun j => ravg fun i => S i (F x j)) := by
  let r := ravg (fun x => ravg fun j => ravg fun i => (F x j).d (F x i))
  have b : r^2 ≤ ravg (fun x => variance (F x)) := by
    unfold r variance; apply (sq_ravg _).trans
    focus_sum; intro; apply (sq_ravg _).trans
    focus_sum; intro; exact sq_ravg _
  suffices ravg (fun x => ravg fun i => S i (F x i)) -
      ravg (fun x => ravg fun j => ravg fun i => S i (F x j)) ≤ L*r by
    trop only [this,tiny,b,mod]
  unfold r; focus_sum; intro x
  rw [←ravg_const (I:=I) (ravg (fun i => S i (F x i)))]
  focus_sum; intro; focus_sum; intro
  rw [Flag.d_comm]; exact lip ..

variable [Testable J] [Nonempty J]
variable {c : Clock G}
open Deck

/-- Fixed-flag score bound implies lazy-endpoint bound. Expected gossiped score
at starting vertex dominates mean score on endpoint flags (concavity)
and can be bounded via evolved flags at independent vertex (low variance).
Allow negligible loss. -/
theorem decouple [c.Fast] (p : Net I J) (ex : Expands c.d V p)
    (vol : V.dim ≼ₐ[c.d] 1)
    [Testable (Trail c.t J)] [Testable (Deck c.t J)]
    (F : I → V.Flag) (lF : Legal F) (vF : ∀ i, (F i).Within 0 1)
    (S : I → V.Flag → G.R) (lS : Legal S)
    (cv : ∀ i X Y, (S i X + S i Y)/2 ≤ S i (X.mid Y))
    {L : G.R} (mod : L ≼ₐ[c.d] 1) (lip : ∀ i X Y, S i X - S i Y ≤ L * X.d Y)
    (b : G.R)
    (bound : ∀ X : V.Flag, X.Within 0 1 →
      (∀ g, (∀ i, Holds g (F i)) → Holds g X) →
      ravg (fun i => S i X) ≤ₐ[c.d] b) :
    ravg (fun i => ravg fun z : Trail c.t J => S i (F (walk p z c.t i))) ≤ₐ[c.d] b := by
  obtain ⟨d,eq⟩ : ∃ d : Driver c.t I J, ∀ t x, d t x = p := by
    generalize c.t = n
    standardize; exact ⟨fun _ _ => p,fun _ _ => rfl⟩
  obtain ⟨Y,m⟩ := Mix.run c (by trop) (Classical.ofNonempty : J) d F lF vF vol
  have ly : Legal Y := m.lic
  have mild : Mix.Mild c V p := by
    intro A l v
    trop only [ex A l v,edge_nonneg p A]
  have tiny : ravg (fun x => variance (Y c.t x)) ≤ₐ[c.d] 0 := by
    have k := Mix.shrink m (fun t _ x => by rw [eq]; exact mild) (by trop) lF vol
    have w := decay_long c (a:=Mix.rate) (by unfold Mix.rate; norm_num)
      (by unfold Mix.rate; trop) (by unfold Mix.rate; norm_num) (by unfold Mix.rate; trop)
    trop only [k,w,vol,variance_nonneg F,variance_bound F lF vF]
  have upper : ravg (fun x => ravg fun i => S i (Y c.t x i)) ≤ₐ[c.d] b := by
    apply (diagonal (Y c.t) (by legal) tiny S lS mod lip).trans
    focus_sum; intro; focus_sum; intro
    exact bound _ (m.within ..) (fun _ h => m.holds h _ _ _)
  have w : Wind p Y c.t := by
    refine ⟨ly,?_⟩
    intro t tn q lq; rw [Mix.law m t tn q lq]; simp only [eq]
  apply Growth.AlmostLE.trans _ upper
  rw [ravg_swap (I:=Deck c.t J) _]
  focus_sum; intro i
  have low := w.compare i (fun _ X => -S i X) (by legal)
    (fun _ X Y => by linarith only [cv i X Y]) c.t le_rfl (by trop)
  have l : ravg (fun x => ravg fun z : Trail c.t J => S i (Y 0 x (walk p z c.t i))) ≤
      ravg (fun x => S i (Y c.t x i)) := by
    apply le_trans (b := -ravg (fun x => ravg fun z : Trail c.t J => -S i (Y 0 x (walk p z c.t i))))
    · focus_sum; intro; focus_sum; intro; rw [neg_neg]
    apply (neg_le_neg low).trans
    focus_sum; intro; rw [neg_neg]
  apply Growth.AlmostLE.trans _ (show _ from by exact Growth.AlmostLE.of_le l)
  rw [← ravg_const (I:=Deck c.t J) (ravg (fun z : Trail c.t J => S i (F (walk p z c.t i))))]
  focus_sum; intro x; focus_sum; intro z
  let j := walk p z c.t i
  change S i (F j) ≤ₐ[c.d] S i (Y 0 x j)
  have k := lip i (F j) (Y 0 x j)
  rw [Flag.d_comm] at k
  trop only [k,mod,m.zero x j]

end OAI.NumberTheory.EllipticRank.SAM
