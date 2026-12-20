module

public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Evaluation
public import OAI.NumberTheory.RankCircuits.Virtual.Dominated
public import OAI.NumberTheory.RankCircuits.Virtual.Project

@[expose] public section
noncomputable section

/-! ## Source: RC Virtual.Fence -/

namespace OAI.NumberTheory.RankCircuits.Virtual.XWorld
export OAI.NumberTheory.RankCircuits.Virtual.World (fence)
end OAI.NumberTheory.RankCircuits.Virtual.XWorld

/-!
# Fences and paths; steep support notation
-/

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

variable {F : Frame S}

namespace XWorld

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : XWorld S v α}
    {z w : Sig S L α} {x : ℝ} {s : Gates F} {f : Fence F}

def Steep (W : XWorld S v α) (z : Sig S L α) (x : ℝ) (f : Fence F) :=
  ∃ a, W.Tap z (plot F (f.line x a))

def Keeps (W : XWorld S v α) (z : Sig S L α) (x : ℝ) (s : Gates F) :=
  ∀ f ∈ s, W.Steep z x f

/-- Weaker: anchors can be arbitrary. -/
def Guard (W : XWorld S v α) (z : Sig S L α) (s : Gates F) :=
  ∀ f ∈ s, ∃ x, W.Steep z x f

lemma Keeps.guard (h : W.Keeps z x s) : W.Guard z s :=
  fun _ hf => ⟨x,h _ hf⟩

lemma keeps_empty (W : XWorld S v α) (z x) : W.Keeps z x (∅ : Gates F) := by simp [Keeps]

lemma keeps_insert : W.Keeps z x (insert f s) ↔ W.Steep z x f ∧ W.Keeps z x s := by simp [Keeps]

lemma keeps_singleton : W.Keeps z x {f} ↔ W.Steep z x f := by simp [Keeps]

lemma Keeps.insert (h : W.Keeps z x s) (hf : W.Steep z x f) : W.Keeps z x (insert f s) :=
  keeps_insert.mpr ⟨hf,h⟩

lemma Guard.insert (h : W.Guard z s) (hf : W.Steep z x f) : W.Guard z (insert f s) := by
  intro g hg
  rcases Finset.mem_insert.mp hg with rfl|hg
  · exact ⟨x,hf⟩
  · exact h g hg

lemma Keeps.capture (h : W.Keeps z x s) :
    ∃ T : Lines F, W.Tapped F z T ∧ ∀ ⦃w⦄, W.Tapped F w T → W.Keeps w x s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp [Tapped], fun _ _ => keeps_empty _ _ _⟩
  | @insert f s _ ih =>
    obtain ⟨⟨a,ha⟩,g⟩ := keeps_insert.mp h
    obtain ⟨T,hT,q⟩ := ih g
    exact ⟨_,hT.insert ha,fun _ hw =>
      (q (fun _ hp => hw _ (Finset.mem_insert_of_mem hp))).insert ⟨a,hw _ (by simp)⟩⟩

lemma Tap.steep_lower {a b} (h : W.Tap z (plot F (f.line x a))) (g : b ≤ a) :
    W.Tap z (plot F (f.line x b)) :=
  h.weaken (Eventually.of_forall fun _ => ⟨rfl, sub_le_sub g le_rfl⟩)

lemma Steep.sub (h : W.Steep z x f) (g : W.Steep w x f) :
    W.Steep (z-w) x f :=
  let ⟨a,ha⟩ := h
  let ⟨b,hb⟩ := g
  ⟨min a b,(ha.steep_lower (min_le_left ..)).sub (hb.steep_lower (min_le_right ..))⟩

lemma Steep.neg (h : W.Steep z x f) : W.Steep (-z) x f :=
  let ⟨a,ha⟩ := h
  ⟨a,ha.neg⟩

lemma Steep.add (h : W.Steep z x f) (g : W.Steep w x f) : W.Steep (z+w) x f := by
  simpa using h.sub g.neg

lemma Keeps.add (h : W.Keeps z x s) (g : W.Keeps w x s) : W.Keeps (z+w) x s :=
  fun _ hf => (h _ hf).add (g _ hf)

lemma Keeps.sub (h : W.Keeps z x s) (g : W.Keeps w x s) : W.Keeps (z-w) x s :=
  fun _ hf => (h _ hf).sub (g _ hf)

lemma keeps_zero (W : XWorld S v α) (x) (s : Gates F) : W.Keeps 0 x s :=
  fun _ _ => ⟨0,W.tap_zero _⟩

lemma steep_scalar (W : XWorld S v α) (x) (r : L) {f : Fence F} (hb : 0 ≤ f.b) :
    W.Steep (algebraMap L _ r) x f := by
  obtain ⟨a,ha⟩ := exp_bound ‖r‖
  exact ⟨a,W.tap_scalar r (Eventually.of_forall fun n => ha.trans (Real.exp_le_exp.mpr (by
    change -a ≤ -(a-n*f.b)
    cash)))⟩

lemma steep_mul {a b} (h : W.Steep z x (fence f a)) (g : W.Steep w x (fence f b))
    (le : a + b ≤ f.b) : W.Steep (z*w) x f := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := g
  refine ⟨c+d, (Tap.mul (x := fun n => F.site (f.loc x n))
    (a := fun n => c-n*a) (b := fun n => d-n*b) hc hd).weaken ?_⟩
  exact Eventually.of_forall fun n => ⟨rfl,by change c+d-n*f.b ≤ c-n*a+(d-n*b); cash⟩

lemma Steep.smul (h : W.Steep z x f) (r : L) : W.Steep (r • z) x f := by
  rw [Algebra.smul_def]
  exact steep_mul (a := 0) (b := f.b) (W.steep_scalar x r le_rfl) h (by simp)

lemma Keeps.smul (h : W.Keeps z x s) (r : L) : W.Keeps (r • z) x s :=
  fun _ hf => (h _ hf).smul r

/-- Some line at this steep location; no control of score. -/
def Contact (W : XWorld S v α) (z : Sig S L α) (x : ℝ) (f : Fence F) :=
  ∃ a : ℕ → ℝ, W.Tap z (plot F (fun n => ⟨f.loc x n,a n⟩))

lemma Steep.contact (h : W.Steep z x f) : W.Contact z x f :=
  let ⟨a,ha⟩ := h
  ⟨fun n => a-n*f.b,ha⟩

lemma Contact.sub (h : W.Contact z x f) (g : W.Contact w x f) : W.Contact (z-w) x f :=
  let ⟨a,ha⟩ := h
  let ⟨b,hb⟩ := g
  ⟨fun n => min (a n) (b n),
    Tap.sub (ha.weaken (Eventually.of_forall fun _ => ⟨rfl,min_le_left ..⟩))
      (hb.weaken (Eventually.of_forall fun _ => ⟨rfl,min_le_right ..⟩))⟩

variable {r : ℝ}

lemma Steep.right (h : W.Steep z x (east F r)) (hx : W.Eval x z)
    {y} (hy : x < y) : W.Eval y z := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := h
  have hb' : W.Tap z (fun n => ⟨S.core (n+x), b-n*r⟩) :=
    hb.weaken (Eventually.of_forall fun n =>
      ⟨by change _ = F.site ((east F r).loc x n); rw [east_loc,site_core], le_rfl⟩)
  refine ⟨min a b - (y-x)*r-1, ha.bridge hb' ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (y-x))] with n hn
  let t := (y-x)/n
  have ht : 0 < t := by cash
  have hg : t < 1 := by cash
  have he : t*n = y-x := by cash
  exact ⟨t,⟨ht,hg⟩, by cash -zeta, by cash -zeta⟩

lemma Steep.left (h : W.Steep z x (west F r)) (hx : W.Eval x z)
    {y} (hy : y < x) : W.Eval y z := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := h
  have hb' : W.Tap z (fun n => ⟨S.core (-(n:ℝ)+x), b-n*(-r)⟩) :=
    hb.weaken (Eventually.of_forall fun n =>
      ⟨by change _ = F.site ((west F r).loc x n); rw [west_loc,site_core], le_rfl⟩)
  refine ⟨min a b - (x-y)*(-r)-1, ha.bridge hb' ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (x-y))] with n hn
  let t := (x-y)/n
  have ht : 0 < t := by cash
  have hg : t < 1 := by cash
  have he : t*n = x-y := by cash
  exact ⟨t,⟨ht,hg⟩, by cash -zeta, by cash -zeta⟩

end XWorld
end OAI.NumberTheory.RankCircuits.Virtual

/-! ## Source: RC Virtual.Split -/

namespace OAI.NumberTheory.RankCircuits.Virtual.XWorld
export OAI.NumberTheory.RankCircuits.Virtual.World (spare)
end OAI.NumberTheory.RankCircuits.Virtual.XWorld

/-!
# The binary split lemma
-/

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : XWorld S v α}
  {z w : Sig S L α}

namespace XWorld

variable {F : Frame S} {T V : Lines F} {p m : Line F.M} {x y h a : ℝ}

lemma Tapped.sub (hz : W.Tapped F z T) (hw : W.Tapped F w T) : W.Tapped F (z-w) T :=
  fun _ hp => (hz _ hp).sub (hw _ hp)

lemma tapped_insert :
    W.Tapped F z (insert p T) ↔ W.Tap z (plot F p) ∧ W.Tapped F z T := by simp [Tapped]

lemma tapped_union :
    W.Tapped F z (T ∪ V) ↔ W.Tapped F z T ∧ W.Tapped F z V := by simp [Tapped,or_imp,forall_and]

lemma tapped_singleton :
    W.Tapped F z {p} ↔ W.Tap z (plot F p) := by simp [Tapped]

lemma Tapped.on_axis (hz : W.Tapped F z T) (h : axis F x a ∈ T) :
    W.Tap z (rod (S.core x) a) := plot_axis F x a ▸ hz _ h

lemma Tapped.with_axis (hz : W.Tapped F z T) (h : W.Tap z (rod (S.core x) a)) :
    W.Tapped F z (Insert.insert (Virtual.axis F x a) T) :=
  hz.insert (by rwa [plot_axis])

variable {r : Row S L} {R : Recipe F T} {d : ℕ → ℝ}

abbrev HasRecipe (W : XWorld S v α) (r z) (R : Recipe F T) :=
  W.Exposes r z (design F R.s)

lemma Tapped.recipe (hz : W.Tapped F z T) (R : Recipe F T) :
    ∃ r, W.HasRecipe r z R := (hz.ready R).get

lemma HasRecipe.tapped (hr : W.HasRecipe r z R)
    (pr : Promise V d m R) (hd : ∀ n, 0 ≤ d n) :
    W.Tapped F (variableAt r) V := by
  intro p hp
  exact hr.row_line ((pr.row p hp).mono fun n hu => hu.weaken ⟨rfl,le_add_of_nonneg_right (hd n)⟩)

/-- Removing an error: taps preserved, new line, and same values. -/
structure Substitute (W : XWorld S v α) (T : Lines F) (p : Line F.M) (z w : Sig S L α) : Prop where
  tapped : W.Tapped F w (insert p T)
  val {y a : ℝ} : axis F y a ∈ T → W.val y w = W.val y z

lemma HasRecipe.substitute (hr : W.HasRecipe r z R) (pr : Promise T (fun n => n) m R)
    (hz : W.Tapped F z T) : W.Substitute T m z (z - variableAt r) := by
  have hv := hr.tapped pr (fun _ => Nat.cast_nonneg _)
  refine ⟨(hz.sub hv).insert (hr.lo_line pr.lo), fun {y a} ha => ?_⟩
  have he := (hv.on_axis ha).eval
  rw [(hz.on_axis ha).eval.val_sub he]
  apply sub_eq_self.mpr
  apply he.zero_iff.mpr
  intro b
  rw [← plot_axis F]
  apply hr.row_line
  filter_upwards [pr.row _ ha,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b-a))]
    with n h hn
  exact h.weaken ⟨rfl,by change b ≤ a+n; cash⟩

/-- Splitting outcome; pieces sum up to error. -/
structure Branch (W : XWorld S v α) (T : Lines F) (x h : ℝ) (f : Fence F)
    (z l r : Sig S L α) : Prop where
  left : W.Tapped F l T
  left_line : W.Tap l (plot F (f.line x (h-2)))
  right : W.Tapped F r T
  right_line : W.Tap r (plot F (f.flip.line x (h-2)))
  add {y a : ℝ} : axis F y a ∈ T → W.val y l + W.val y r = W.val y z

variable {f : Fence F}

lemma HasRecipe.branch (hr : W.HasRecipe r z R)
    (pr : Promise (insert (f.flip.line x (h-2)) T) (fun _ => 0) (f.line x (h-2)) R)
    (hz : W.Tapped F z T) : W.Branch T x h f z (z-variableAt r) (variableAt r) := by
  obtain ⟨ha,hb⟩ := tapped_insert.mp (hr.tapped pr (fun _ => le_rfl))
  exact ⟨hz.sub hb,hr.lo_line pr.lo,hb,ha,fun g => by
    rw [(hz.on_axis g).eval.val_sub (hb.on_axis g).eval, sub_add_cancel]⟩

lemma split_exact (hz : W.Tapped F z T) (hc : axis F x h ∈ T)
    (hf : 0 ≤ f.b) (ok : Allowed T x h f) :
    ∃ l r, W.Branch T x h f z l r ∧ z = l+r := by
  obtain ⟨R,pr⟩ := promise_exact hc hf ok
  obtain ⟨r,hr⟩ := hz.recipe R
  exact ⟨_,_,hr.branch pr hz,(sub_add_cancel ..).symm⟩

lemma substitute (hz : W.Tapped F z T) (hc : axis F x h ∈ T) (f : Fence F) :
    ∃ b w, W.Substitute T (spare f x b) z w := by
  obtain ⟨b,R,pr⟩ := promise_error hc (f.loc x)
  obtain ⟨r,hr⟩ := hz.recipe R
  exact ⟨b,_,hr.substitute pr hz⟩

section
variable {l r : Sig S L α}

lemma Substitute.branch (s : W.Substitute T m z w)
    (b : W.Branch (insert m T) x h f w l r) : W.Branch T x h f z l r :=
  ⟨(tapped_insert.mp b.left).2,b.left_line,(tapped_insert.mp b.right).2,b.right_line,
    fun g => (b.add (Finset.mem_insert_of_mem g)).trans (s.val g)⟩

lemma Branch.left_steep (b : W.Branch T x h f z l r) : W.Steep l x f := ⟨_,b.left_line⟩
lemma Branch.right_steep (b : W.Branch T x h f z l r) : W.Steep r x f.flip := ⟨_,b.right_line⟩

lemma Branch.flip (b : W.Branch T x h f.flip z l r) : W.Branch T x h f z r l :=
  ⟨b.right,by simpa using b.right_line,b.left,b.left_line,fun g => (add_comm ..).trans (b.add g)⟩
end
lemma split_pos (hz : W.Tapped F z T) (hc : axis F x h ∈ T) (hf : 0 ≤ f.b) :
    ∃ l r, W.Branch T x h f z l r := by
  obtain ⟨a,w,s⟩ := substitute hz hc f
  obtain ⟨l,r,b,-⟩ := split_exact s.tapped (Finset.mem_insert_of_mem hc) hf
    (.inl ⟨a,Finset.mem_insert_self ..⟩)
  exact ⟨l,r,s.branch b⟩

/-- **Binary split** in a world. -/
lemma split (hz : W.Tapped F z T) (hc : axis F x h ∈ T) (f : Fence F) :
    ∃ l r, W.Branch T x h f z l r := by
  rcases le_total 0 f.b with hf|hf
  · exact split_pos hz hc hf
  obtain ⟨l,r,b⟩ := split_pos hz hc (show 0 ≤ f.flip.b from neg_nonneg.mpr hf)
  exact ⟨_,_,b.flip⟩

end XWorld
end OAI.NumberTheory.RankCircuits.Virtual

/-! ## Source: RC Virtual.Dominated -/

/-!
# Pay at most the limiting excess
-/

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip MeasureTheory Momentum

variable {F : Frame S}

variable {s : Gates F} {t : Finset (Pair F.M)} {p : Pair F.M}

namespace XWorld

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : XWorld S v α}
    {z : Sig S L α}

/-- Weak fixed tap. -/
def Weak (W : XWorld S v α) (z : Sig S L α) (x : S.Site) (a : ℝ) :=
  ∀ b < a, W.Tap z (rod x b)

lemma Tap.weak {x a} (h : W.Tap z (rod x a)) : W.Weak z x a :=
  fun _ hb => h.lower hb.le

lemma Eval.weak {x} (h : W.Eval x z) {a}
    (g : ‖W.val x z‖ ≤ exp (-a)) : W.Weak z (S.core x) a :=
  fun _ hb => h.tap (g.trans_lt (Real.exp_lt_exp.mpr (neg_lt_neg hb)))

lemma Guard.collect (h : W.Guard z s) :
    ∃ T : Lines F, W.Tapped F z T ∧ ∀ f ∈ s, ∃ x a, f.line x a ∈ T := by
  choose x a hx using h
  refine ⟨s.attach.image (fun f => f.val.line (x _ f.property) (a _ f.property)), ?_, ?_⟩
  · intro p hp; obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hp
    exact hx _ _
  · intro f hf; exact ⟨_,_, Finset.mem_image_of_mem _ (s.mem_attach ⟨f,hf⟩)⟩

lemma Guard.buy (h : W.Guard z s)
    (tap : ∀ q ∈ t, W.Weak z (F.site q.site) q.score)
    (same : ∃ q ∈ t, q.site = p.site)
    {g : F.M → ℝ} (hg : Integrable g (Λ F.M)) (g0 : ∀ k, 0 ≤ g k)
    (w : Witness s t p 0 0)
    (point : ∀ᵐ k ∂Λ F.M, ∀ r > g k, Witness s t p k r) :
    W.Can (∫ k, g k ∂Λ F.M) (Lit z (plot F (flat p))) := by
  obtain ⟨T,hT,steep⟩ := h.collect
  let test (m) (q : Pair F.M) := flat (bump (-slack m) q)
  let V m := T ∪ t.image (test m)
  have vt {q} (hq : q ∈ t) m : test m q ∈ V m :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)
  have tapped m : W.Tapped F z (V m) := by
    refine tapped_union.mpr ⟨hT,?_⟩
    intro p hp; obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact tap q hq (q.score + -slack m) (by cash [slack_pos m])
  obtain ⟨o,ho,eq⟩ := same
  have ne m n : (level (V m) n).Nonempty := ⟨_,to_level (vt ho m) n⟩
  choose A hA using fun m n => round_book (ne m n) (neg_neg_of_pos (slack_pos m))

  refine can_close fun b hb => ?_
  obtain ⟨m,hm⟩ := witness_limit hg g0 w point (A := A) (by
      intro q hq m n k
      have e := (hA m n).below (to_level (vt hq m) n) k
      simp only [test,flat,bump_profile] at e
      cash)
    (fun f hf => by
      obtain ⟨x,a,ha⟩ := steep f hf
      refine ⟨x,a,fun m n k => ?_⟩
      rw [sub_eq_add_neg]
      exact (hA m n).below (to_level (Finset.mem_union_left _ ha) n) k)
    ⟨o,ho,eq⟩ hb
  refine (tapped m).buy (A m) _ ?_ (fun _ he => hm.mono fun _ hn =>
    hn.2.trans (le_add_of_nonneg_right he.le))
  filter_upwards [hm] with n hn
  refine ⟨⟨?_,hn.1⟩,fun _ => (hA m n).under⟩
  rw [(hA m n).sites]
  exact ⟨_,to_level (vt ho m) n,eq⟩

variable {x : ℝ}

/-- **DCT improvement rule.** Cost for tapping a destination,
using fences and two weak fixed taps. -/
lemma Guard.improve (h : W.Guard z s) (hx : W.Eval x z)
    {u v' : F.M} {a b : ℝ} (hu : W.Weak z (F.site u) a) (hv : W.Weak z (F.site v') b)
    (d : ℝ) (low : Away s ∨ d < a)
    (g : F.M → ℝ) (hg : Integrable g (Λ F.M)) (g0 : ∀ k, 0 ≤ g k)
    (ex : ∀ k ∈ region s, d+x*k.fst ≤ g k + max (a+⟪u,k⟫) (b+⟪v',k⟫)) :
    W.Can (∫ k, g k ∂Λ F.M) (Lit z (rod (S.core x) d)) := by
  obtain ⟨c,hc⟩ := hx
  rw [← site_core F x] at hc ⊢
  refine h.buy (p := ⟨_,d⟩)
    (t := {⟨u,a⟩,⟨v',b⟩,⟨x • F.H,c⟩}) ?_ ⟨⟨x • F.H,c⟩,by simp,rfl⟩ hg g0 ?_ ?_
  · simpa [hu,hv] using hc.weak
  · rcases low with ⟨f,hf,hb⟩|hb
    · exact .inr ⟨f,hf,by simpa using hb⟩
    · exact .inl ⟨⟨u,a⟩,by simp,by simpa only [Pair.profile,inner_zero_right,add_zero,sub_zero]⟩

  · filter_upwards [clean s] with k clean r hr
    by_cases hk : k ∈ region s
    · have := ex k hk
      left
      rcases le_total (a+⟪u,k⟫) (b+⟪v',k⟫) with g|g
      · exact ⟨⟨v',b⟩,by simp, by
          simp only [Pair.profile,real_inner_smul_left,Frame.inner_H]
          cash⟩
      · exact ⟨⟨u,a⟩,by simp, by
          simp only [Pair.profile,real_inner_smul_left,Frame.inner_H]
          cash⟩
    · simp only [region,mem_ofPred_eq,Fence.side,mem_half,not_forall,not_lt] at hk
      obtain ⟨f,hf,hb⟩ := hk
      exact .inr ⟨f,hf,hb.lt_of_ne (clean f hf).symm⟩

/-- Transport a fixed weak tap to a lower bound on valuation. -/
lemma Guard.transport (h : W.Guard z s) (hx : W.Eval x z)
    (ok : 0 ∈ region s ∨ Away s) {u : F.M} {a : ℝ} (hu : W.Weak z (F.site u) a)
    (d : ℝ) (hd : ∀ k ∈ region s, d+x*k.fst ≤ a+⟪u,k⟫) :
    ‖W.val x z‖ ≤ exp (-d) := by
  refine exp_test (Real.exp_pos _).le ?_
  intro b hb
  rw [Real.exp_lt_exp,neg_lt_neg_iff] at hb
  suffices tap : W.Tap z (rod (S.core x) b) from tap.norm_le

  have low : Away s ∨ b < a := ok.symm.imp_right fun hz =>
    hb.trans_le (by simpa using hd 0 hz)
  simpa only [Tap,integral_zero] using
    h.improve hx hu hu b low (fun _ => 0) (integrable_zero ..) (fun _ => le_rfl)
      (fun k hk => by cash [hd k hk])

lemma Guard.zero (h : W.Guard z s) (hx : W.Eval x z) (ok : Away s)
    (empty : region s = ∅) : W.val x z = 0 := by
  refine norm_le_zero_iff.mp (exp_test le_rfl fun a _ => ?_)
  have g := hx
  obtain ⟨b,hb⟩ := g
  rw [← site_core F x] at hb
  exact h.transport hx (.inr ok) hb.weak a (by simp [empty])

end XWorld
end OAI.NumberTheory.RankCircuits.Virtual

/-! ## Source: RC Virtual.Band -/

/-!
# Spectral support: additive decomposition
-/

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : XWorld S v α}
  {z w : Sig S L α}

namespace XWorld

variable {F : Frame S} {U V : Set F.M} {s : Gates F} {f : Fence F}
  {x y : ℝ}

/-- Support in U. Demand simultaneous steep taps for any fences covering U. -/
def BandAt (W : XWorld S v α) (x : ℝ) (F : Frame S) (U : Set F.M) (a : W.A x) :=
  ∀ s : Gates F, U ⊆ region s →
    ∃ z, W.Eval x z ∧ W.val x z = a ∧ W.Keeps z x s

def band (W : XWorld S v α) (x : ℝ) (F : Frame S) (U : Set F.M) : Submodule L (W.A x) where
  carrier := {a | W.BandAt x F U a}
  zero_mem' := fun _ _ => ⟨0,W.eval_zero x,W.val_zero x,W.keeps_zero _ _⟩
  add_mem' := by
    intro a b ha hb s h
    obtain ⟨z,hz,rfl,gz⟩ := ha s h
    obtain ⟨w,hw,rfl,gw⟩ := hb s h
    exact ⟨z+w,hz.add hw,hz.val_add hw,gz.add gw⟩
  smul_mem' := by
    intro r a ha s h
    obtain ⟨z,hz,rfl,g⟩ := ha s h
    exact ⟨_,hz.smul r,hz.val_smul r,g.smul r⟩

lemma wrong_zero (p : Path U s) (sub : U ⊆ f.side) (hz : W.Eval x z)
    (h : W.Guard z (insert f.flip s)) : W.val x z = 0 := by
  apply h.zero hz
  · rcases p.dichotomy with h0|ha
    · exact ⟨_,Finset.mem_insert_self ..,neg_neg_of_pos (f.zero_mem.mp (sub h0))⟩
    · exact ha.insert _
  · rw [region_insert,p.eq]
    exact ((fence_disjoint f).mono_left sub).inter_eq

/-- One path's steep taps (even with different center as anchor)
suffice for support. -/
lemma Keeps.band (h : W.Keeps z y s) (p : Path U s) (hz : W.Eval x z) :
    W.val x z ∈ W.band x F U := by
  intro t ht
  suffices ∃ w, W.Eval x w ∧ W.val x w = W.val x z ∧ W.Keeps w y s ∧ W.Keeps w x t from
    let ⟨w,hw,e,_,g⟩ := this
    ⟨w,hw,e,g⟩
  induction t using Finset.induction_on with
  | empty => exact ⟨z,hz,rfl,h,W.keeps_empty z _⟩
  | @insert f t _ ih =>
    rw [region_insert,subset_inter_iff] at ht
    obtain ⟨w,⟨a,ha⟩,e,h₁,h₂⟩ := ih ht.1
    obtain ⟨T,g₁,c₁⟩ := h₁.capture
    obtain ⟨V,g₂,c₂⟩ := h₂.capture
    have hc := Finset.mem_insert_self (axis F x a) (T∪V)
    obtain ⟨l,r,b⟩ := split ((tapped_union.mpr ⟨g₁,g₂⟩).with_axis ha) hc f

    obtain ⟨lr,ll⟩ := tapped_union.mp (tapped_insert.mp b.left).2
    have rr := (tapped_union.mp (tapped_insert.mp b.right).2).1
    have zero := wrong_zero p ht.2 (b.right.on_axis hc).eval ((c₁ rr).guard.insert b.right_steep)
    exact ⟨l,(b.left.on_axis hc).eval,
      by rw [← e, ← b.add hc, zero, add_zero], c₁ lr,(c₂ ll).insert b.left_steep⟩

lemma band_rep {a : W.A x} (ha : a ∈ W.band x F U) (p : Path U s) :
    ∃ z, W.Eval x z ∧ W.val x z = a ∧ W.Keeps z x s :=
  ha _ (by rw [p.eq])

lemma band_all (a : W.A x) : a ∈ W.band x F univ :=
  let ⟨z,hz,he⟩ := W.exists_eval x a
  he ▸ (W.keeps_empty z x).band .start hz

lemma band_empty {a : W.A x} (ha : a ∈ W.band x F ∅) : a = 0 := by
  obtain ⟨s,p⟩ := path (IsCell.empty (E := F.M))
  obtain ⟨z,hz,rfl,g⟩ := band_rep ha p
  exact g.guard.zero hz (p.dichotomy.resolve_left (by simp)) p.eq

lemma band_split (h : IsCut U f.u f.b) {a : W.A x} (ha : a ∈ W.band x F U) :
    ∃ b ∈ W.band x F (U ∩ f.side), ∃ c ∈ W.band x F (U ∩ f.flip.side), b+c = a := by
  obtain ⟨s,p⟩ := path h.cell
  obtain ⟨z,⟨b,hb⟩,rfl,g⟩ := band_rep ha p
  obtain ⟨T,tap,cap⟩ := g.capture
  have hc := Finset.mem_insert_self (axis F x b) T
  obtain ⟨l,r,b⟩ := split (tap.with_axis hb) hc f
  exact ⟨_,
    ((cap (tapped_insert.mp b.left).2).insert b.left_steep).band (p.cut f h)
      (b.left.on_axis hc).eval, _,
    ((cap (tapped_insert.mp b.right).2).insert b.right_steep).band (p.cut _ h.flip)
      (b.right.on_axis hc).eval,
    b.add hc⟩

/-- Pre-warm representative with an extra contact. -/
lemma Keeps.prepareX (h : W.Keeps z x s) (hz : W.Eval x z) (f : Fence F) :
    ∃ w, W.Eval x w ∧ W.val x w = W.val x z ∧ W.Keeps w x s ∧ W.Contact w x f := by
  obtain ⟨T,tap,cap⟩ := h.capture
  obtain ⟨a,ha⟩ := hz
  have hc := Finset.mem_insert_self (axis F x a) T
  obtain ⟨b,w,h⟩ := substitute (tap.with_axis ha) hc f
  obtain ⟨h₁,h₂⟩ := tapped_insert.mp h.tapped
  exact ⟨w,(h₂.on_axis hc).eval,h.val hc,cap (tapped_insert.mp h₂).2,b,h₁⟩

/-- **Directness.** Pre-warm a representative on one side. Then
the difference splits *exactly*, preserving arbitrarily high valuation. -/
lemma band_disjoint (h : IsCut U f.u f.b) (hf : 0 ≤ f.b) {a : W.A x}
    (hl : a ∈ W.band x F (U ∩ f.side)) (hr : a ∈ W.band x F (U ∩ f.flip.side)) :
    a = 0 := by
  obtain ⟨s,p⟩ := path h.cell
  obtain ⟨l,el,rfl,gl⟩ := band_rep hl (p.cut _ h)
  obtain ⟨w,ew,eq,gw⟩ := band_rep hr (p.cut _ h.flip)
  obtain ⟨r,er,eq',gr,warm⟩ := gw.prepareX ew f
  obtain ⟨sl,kl⟩ := keeps_insert.mp gl
  obtain ⟨sr,kr⟩ := keeps_insert.mp gr
  have high := (el.sub er).zero_iff.mp (by rw [el.val_sub er,eq',eq,sub_self])
  obtain ⟨b,hb⟩ := sl.contact.sub warm
  obtain ⟨T,tap,cap⟩ := (kl.sub kr).capture
  apply norm_le_zero_iff.mp
  refine exp_test le_rfl fun a _ => ?_
  have hc := Finset.mem_insert_self (axis F x a) (insert (spare f x b) T)
  obtain ⟨l',r',branch,e⟩ := split_exact ((tap.insert hb).with_axis (high a)) hc hf
    (.inl ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩)
  -- l-l' = r+r', simultaneously steep tapped on both sides

  have ee : l-l' = r+r' := by rw [sub_eq_iff_eq_add, ← sub_add_cancel l r, e]; abel
  have kl' := (cap (tapped_insert.mp (tapped_insert.mp branch.left).2).2).insert branch.left_steep
  have steep : W.Steep (l-l') x f.flip := by rw [ee]; exact sr.add branch.right_steep
  have ht := branch.left.on_axis hc
  have zero := wrong_zero (p.cut f h) inter_subset_right (el.sub ht.eval)
    ((gl.sub kl').guard.insert steep)
  rw [el.val_sub ht.eval,sub_eq_zero] at zero
  exact zero.symm ▸ ht.norm_le

lemma grains (W : XWorld S v α) (x) (F : Frame S) : Grains (W.band x F) where
  all := band_all
  hit_empty := band_empty
  mono := fun _ _ le _ ha s hs => ha s (le.trans hs)
  split {U u b} h := fun {_} => band_split (f := ⟨u,b,h.dir⟩) h
  disj {U u b} h a hl hr := by
    let f : Fence F := ⟨u,b,h.dir⟩
    rcases le_total 0 f.b with hb|hb
    · exact band_disjoint (f := f) h hb hl hr
    · exact band_disjoint (f := f.flip) h.flip (neg_nonneg.mpr hb) hr
        (by rw [Fence.flip_flip]; exact hl)

/-- Projection in the evaluation algebra. -/
def e (W : XWorld S v α) (x) (F : Frame S) (U) := (W.grains x F).e U

end XWorld
end OAI.NumberTheory.RankCircuits.Virtual
