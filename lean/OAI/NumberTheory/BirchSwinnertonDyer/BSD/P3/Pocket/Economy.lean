module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Wallet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Ribbon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PriceGuard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CashCtrl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cruise
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Uniform
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Slopes

/-!
# Economy of depths

Putting together the polynomial estimates for a window pool and
a prescribed node. We can charge a single fee of polynomial growth;
in particular it is uniform in active list (of the given size) and
all spectator choices.
-/

/-!
## Transfer budget with colour-splitting

Separate by the distinct actions on the coefficient. For computing
the budget we need the guard costs of some extra splits, namely those
separating colours themselves.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section

namespace BSD.P3.Pocket.Till

open Common Raw Stars P4 P2 _root_.CategoryTheory CategoryTheory Real

variable {S : Finset Nat.Primes} (M : FRep (GalS ℚ S)) (pool : Set Window)

abbrev action := fun g : G => M.spin (GalS.proj ℚ S g⁻¹)

lemma hue : (Node.glob S).Hue (action M) where
  lc := M.lc_spin.comp_continuous ((GalS.proj ℚ S).continuous.comp continuous_inv)
  eq_of e := congrArg M.spin (Node.Agree.glob_iff.mp e.inv)

def colours := (hue M).lc.range_finite.toFinset

def count := (colours M).card

structure Stock (w : Spoke) : Prop where
  factors : Function.FactorsThrough w (action M)
  value (g : G) : w g ∈ pool

structure Quote (L : ℝ) where
  x : Spoke
  l : Spoke
  r : Spoke
  parent : Stock M pool x
  left : Stock M pool l
  right : Stock M pool r
  short : ShortWind L x
  up : l ≤ x
  dn : r ≤ x
  apart (g : G) (t : ℝ) : x g t = l g t ∨ x g t = r g t

/-- Transfer budget good after the colour-separation steps too. -/
structure Good (L gap fee : ℝ) : Prop where
  zero : 0 ∈ pool
  nonneg : 0 ≤ gap
  enough : gap ≤ fee
  split (q : Quote M pool L) (d e : ℝ) (h : d + gap ≤ e) :
    Fork S q.x q.l q.r d e
  reverse (x : Window) (h : x ∈ pool) (v : Place ℚ) (hv : v ∈ Splaces ℚ S) :
    (white x).revPrice v (count M * gap) ≤ fee

lemma common : ∃ F, ∀ pool w, Stock M pool w → w.AtLevel F := by
  obtain ⟨F,h⟩ := lc_level (hue M).lc
  exact ⟨_,fun _ _ e _ _ a => e.factors (h a)⟩

variable {M pool} {w : Spoke} {x : Window}

lemma Stock.eq_of (h : Stock M pool w) {a b} (e : (Node.glob S).Agree a b) :
    w a = w b :=
  h.factors ((hue _).eq_of e)

lemma Stock.white (h : x ∈ pool) : Stock M pool (white x) :=
  ⟨fun _ _ _ => rfl, fun _ => h⟩

variable (M)
open Classical

private def paint (x : Window) (s : Finset (M.ab ⟶ M.ab)) : Spoke :=
  fun g => if action M g ∈ s then x else 0

private lemma paint_stock (h : x ∈ pool) (z : 0 ∈ pool) (s) :
    Stock M pool (paint M x s) :=
  ⟨fun _ _ e => by simp [paint,e], fun _ => by simp [paint]; split <;> assumption⟩

private lemma paint_dye (x s) : Dye S x (paint M x s) :=
  ⟨fun _ => by unfold paint; split; exact le_rfl; exact Window.zero_le _,
    (hue M).map (fun c => if c ∈ s then x else 0)⟩

variable {M} {L gap fee : ℝ} (g : Good M pool L gap fee)

namespace Good

include g

/-- Even with an extra colour charge, the undyed window buys
sufficient clearance, so all its dyes do. -/
private lemma buys (hx : x ∈ pool) (live : ∃ t, 0 < x t)
    (h : Dye S x w) (d e : ℝ) (he : fee ≤ e)
    (cost : ∀ t, 0 < x t → Real.exp (-t) * e + fee ≤ d)
    (y : ℝ) (hy : y ≤ e + count M * gap) (v : Place ℚ) :
    w.Buys v (ticket S d v) (ticket S y v) := by
  by_cases hv : v ∈ Splaces ℚ S
  swap
  · simp [ticket_supp _ hv]
  rw [ticket_eq _ hv,ticket_eq _ hv]
  have valid : (white x).Valid := .const _
  have closed : IsClosed {t | Real.exp (-t) * e + fee ≤ d} :=
    isClosed_le (by fun_prop) continuous_const
  obtain ⟨t,pt⟩ := live
  have base : Real.exp (-(white x).lo) * e + fee ≤ d :=
    closure_minimal (s := (white x).times) (by rintro _ ⟨_,p⟩; exact cost _ p) closed
      (csInf_mem_closure ⟨t,1,pt⟩ valid.bddBelow)
  let k := e + count M * gap
  have gp := g.nonneg
  have kn : 0 ≤ k := add_nonneg ((gp.trans g.enough).trans he) (by positivity)
  have pay : (white x).revPrice v k ≤ d := by
    calc
      _ = Real.exp (-(white x).lo) * e + (white x).revPrice v (count M * gap) := by
        rw [Spoke.revPrice, Seam.price, Spoke.revPrice, Seam.price]
        dsimp [k]
        ring
      _ ≤ _ := (add_le_add le_rfl (g.reverse _ hx _ hv)).trans base
  refine Spoke.Buys.mono ((Spoke.buys_neg ((white x).revPrice_nonneg v kn) kn).mpr ?_)
    (neg_le_neg pay) (neg_le_neg hy)
  refine ((white x).guards_revPrice v kn).weaken ((Rx.ofSeam_le_ofSeam ..).mpr ?_) le_rfl
  intro z
  simp only [Seam.toProfile_transpose, Profile.transpose_apply]
  have sw : w.Valid := lc_level h.hue.lc
  exact mul_le_mul_of_nonneg_left ((sw.profile_le valid).mpr h.le _) (inv_nonneg.mpr (exp_pos _).le)

lemma crossing (hx : x ∈ pool) (short : ShortWind L (white x))
    (live : ∃ t, 0 < x t) (d e : ℝ) (he : fee ≤ e)
    (cost : ∀ t, 0 < x t → Real.exp (-t) * e + fee ≤ d) :
    Blends S M x d e := by
  intro quiet mono merge
  have final : paint M x (colours M) = white x := by
    funext a; simp [paint,white,colours]
  rw [←final]
  suffices h : ∀ s y, e ≤ y → y + s.card * gap ≤ e + count M * gap → quiet (paint M x s) y by
    exact h _ _ le_rfl le_rfl
  intro s y hy h
  induction s using Finset.induction_on generalizing y with
  | empty =>
    exact mono _ _ (paint_dye ..) ⟨0,fun _ n => by simp [paint] at n⟩
      (g.buys hx live (paint_dye ..) _ _ he cost _ (by simpa using h))
  | @insert a s ha ih =>
    have k : y ≤ y + gap := le_add_of_nonneg_right g.nonneg
    have k' : y + gap + s.card * gap ≤ e + count M * gap := by
      rw [Finset.card_insert_of_notMem ha] at h
      push_cast at h
      linarith only [h]
    have add : paint M x (insert a s) = paint M x {a} + paint M x s := by
      funext c; by_cases e : action M c = a <;> simp [paint,e,ha]
    refine merge _ _ _ _ _ (paint_dye ..) (paint_dye ..) (paint_dye ..) add hy k ?_
      (mono _ _ (paint_dye ..) ⟨a,?_⟩
        (g.buys hx live (paint_dye ..) _ _ he cost _
          ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg s.card) g.nonneg)).trans k')))
      (ih _ (hy.trans k) k')
    · refine g.split ⟨_,_,_, paint_stock M hx g.zero (insert a s),
        paint_stock M hx g.zero {a},paint_stock M hx g.zero s,?_,?_,?_,?_⟩ _ _ le_rfl
      · obtain ⟨u,v,l,t⟩ := short
        exact ⟨u,v,l,fun _ _ p => t _ _ (p.trans_le ((paint_dye ..).le ..))⟩
      · rw [add]; exact fun _ _ => le_add_of_nonneg_right (Window.nonneg ..)
      · rw [add]; exact fun _ _ => le_add_of_nonneg_left (Window.nonneg ..)
      · intro c; by_cases e : action M c = a <;> simp [paint,e]
    · intro c n
      exact by_contra fun en => n (by simp [paint,(en : action M c ≠ a)])

lemma split_white
    (m a b : Window) (s : ShortWind L (white (m + a + b)))
    (t : m + a + b ∈ pool) (l : m + a ∈ pool) (r : m + b ∈ pool)
    (sep : Disjoint (tsupport a) (tsupport b)) (d : ℝ) :
    Fork S (white (m + a + b)) (white (m + a)) (white (m + b)) d (d + fee) := by
  refine g.split ⟨_,_,_,.white t,.white l,.white r,s,?_,?_,?_⟩ _ _ (add_le_add le_rfl g.enough)
  · exact fun _ _ => le_add_of_nonneg_right (Window.nonneg ..)
  · rw [add_right_comm]; exact fun _ _ => le_add_of_nonneg_right (Window.nonneg ..)
  · intro c t
    by_cases p : a t = 0
    · simp [white,p]
    have : b t = 0 := by_contra fun n =>
      Set.disjoint_left.mp sep (subset_tsupport _ p) (subset_tsupport _ n)
    simp [white,this]

end Good

end BSD.P3.Pocket.Till

end

/-! ## Paying split fees uniformly -/

namespace BSD.P3.Pocket

open Common Raw Stars P4 P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

namespace Till

variable {S : Finset Nat.Primes} {M : FRep (GalS ℚ S)}
    {pool : Set Window} {L : ℝ}

namespace Quote

noncomputable section

variable (q : Quote M pool L)

-- The profile differences for which we need a guard.
abbrev a : Seam := q.x.seam - q.l.seam
abbrev b : Seam := q.x.seam - q.r.seam

section level

variable {F : Level}
    (allF : ∀ pool w, Stock M pool w → w.AtLevel F)

include allF

lemma a_pos : 0 ≤ q.a :=
  sub_nonneg.mpr (((allF _ _ q.left).valid.profile_le (allF _ _ q.parent).valid).mpr q.up)

lemma b_pos : 0 ≤ q.b :=
  sub_nonneg.mpr (((allF _ _ q.right).valid.profile_le (allF _ _ q.parent).valid).mpr q.dn)

lemma a_eq (z : TimeAxis) :
    q.a z = q.x z.g z.t - q.l z.g z.t := by
  change q.x.profile z - q.l.profile z = _
  rw [(allF _ _ q.left).valid.apply,(allF _ _ q.parent).valid.apply]

lemma b_eq (z : TimeAxis) :
    q.b z = q.x z.g z.t - q.r z.g z.t := by
  change q.x.profile z - q.r.profile z = _
  rw [(allF _ _ q.right).valid.apply,(allF _ _ q.parent).valid.apply]

lemma disjoint : Apart.apart q.a q.b :=
  (Seam.apart_def ..).mpr fun z => by
    simpa only [a_eq q allF,b_eq q allF,sub_eq_zero] using q.apart z.g z.t

lemma level_a : q.a.AtLevel F :=
  (allF _ _ q.parent).profile.sub (allF _ _ q.left).profile
lemma level_b : q.b.AtLevel F :=
  (allF _ _ q.parent).profile.sub (allF _ _ q.right).profile

open Rx
lemma waived (reach : L ≤ Node.reach S) (w : FPlace F) (nw : w.p ∉ S) :
    cost F (.finite w) (ofSeam q.a) (ofSeam q.b) = 0 := by
  apply Waiver.waiver (n := .glob S) nw (q.level_b allF)

  · obtain ⟨u,v,l,t⟩ := q.short
    intro x y p r
    rw [a_eq _ allF,sub_pos] at p
    rw [b_eq _ allF,sub_pos] at r
    obtain ⟨x₁,x₂⟩ := t _ _ ((Window.nonneg ..).trans_lt p)
    obtain ⟨y₁,y₂⟩ := t _ _ ((Window.nonneg ..).trans_lt r)
    exact (show |y.t - x.t| < L from abs_lt.mpr ⟨by linarith,by linarith⟩).trans_le
      (reach.trans (Node.reach_le nw))
  · intro x y p r eq col
    rw [a_eq _ allF,sub_pos,eq,q.parent.eq_of col,q.left.eq_of col] at p
    rw [b_eq _ allF,sub_pos] at r
    exact (q.apart _ _).elim p.ne' r.ne'

lemma split (reach : L ≤ Node.reach S)
    (ka : q.a.Compact) (kb : q.b.Compact)
    (gap : ℝ)
    (bound : ∀ x, leastGuard F (ofSeam q.a) (ofSeam q.b) x ≤ gap)
    (d e : ℝ) (h : d + gap ≤ e) :
    Fork S q.x q.l q.r d e := by
  have g := finiteCosts_apart (F := F) (q.a_pos allF) (q.b_pos allF)
    (q.disjoint allF) ka kb
  apply (g.guards_uniform ⟨q.level_a allF, .zero _, .zero _⟩
      ⟨q.level_b allF, .zero _, .zero _⟩).mono _ (Pole.isPin_uniform _)
  rw [Pole.uniform_le]
  intro v
  rw [Finsupp.sub_apply]
  by_cases hv : v ∈ Splaces ℚ S
  · rw [ticket_eq _ hv,ticket_eq _ hv]
    exact Pole.baseMax_le fun x _ => (bound _).trans (by linarith)

  rw [ticket_supp _ hv,ticket_supp _ hv,sub_self]
  refine (leastUniformGuard_zero ?_).le
  rintro (w|w) rfl
  · exact q.waived allF reach w (by simpa [Place.below] using hv)
  · simp [Place.below] at hv

end level
end
end Quote

variable {I : Type} {n : I → ℕ} {packs : I → Set Window}
  (M) (h : Coaches n packs)

include M h

lemma stock {J : Type} (i : J → I) (w : J → Spoke)
    (e : ∀ j, Stock M (packs (i j)) (w j)) :
    Spoke.Ctrl (fun j => ell (n (i j))) w where
  level := (common M).imp fun _ b _ => b _ _ (e _)
  radius := by
    obtain ⟨R,b⟩ := h.bound
    exact ⟨_, .const _ R, fun j g => b _ _ ((e j).value g)⟩
  deriv k := by
    obtain ⟨p,b⟩ := h.smooth k
    have f : ExpLin (fun j => ell (n (i j))) (fun j => (n (i j) : ℝ)) := Lin.refl _
    exact ⟨_, f.growth p, fun j g => b _ _ ((e j).value g)⟩

omit M h in
lemma bound {J : Type} {n : J → ℕ} {f : J → ℝ}
    (g : ExpLin (fun j => ell (n j)) f) :
    ∃ p : Growth, ∀ j, f j ≤ p (n j) := by
  obtain ⟨p,b⟩ := g.poly_ell
  exact ⟨_,fun j => (le_abs_self _).trans (by simpa using b j)⟩

lemma valuation (reach : L ≤ Node.reach S) :
    ∃ p : Growth, ∀ i (q : Quote M (packs i) L)
      (d e : ℝ), d + p (n i) ≤ e → Fork S q.x q.l q.r d e := by
  let J := Σ i, Quote M (packs i) L
  let i : J → I := Sigma.fst
  obtain ⟨F,allF⟩ := common M
  have x := stock M h i _ (fun j => j.2.parent)
  have l := stock M h i _ (fun j => j.2.left)
  have r := stock M h i _ (fun j => j.2.right)
  have a := x.short.sub l.short
  have b := x.short.sub r.short
  obtain ⟨_,ctrl,k⟩ := (controlled_leastGuard (F := F) (x.seam.sub l.seam)
    (x.seam.sub r.seam) a b (fun j => j.2.a_pos allF) (fun j => j.2.b_pos allF)
    (fun j => j.2.disjoint allF)).pole_bound
  obtain ⟨p,bp⟩ := bound ctrl
  exact ⟨_, fun y q => q.split allF reach (a.compact ⟨y,q⟩) (b.compact ⟨y,q⟩)
    (p (n y)) (fun z => (le_abs_self _).trans (((k ⟨y,q⟩).depth _).trans (bp ⟨y,q⟩)))⟩

lemma funded (reach : L ≤ Node.reach S) (b : ℝ) :
    ∃ fee : Growth, (∀ x, 1 ≤ fee x) ∧ ∀ i, Wallet S M b L (n i) (packs i) (fee (n i)) := by
  let c := Real.log (Nat.card M.obj) * ((1 + (Nat.card (SPlace ℚ S) : ℝ)) / b)
  let J := Σ i, packs i × SPlace ℚ S
  let i : J → I := Sigma.fst
  let u : J → ℝ := fun j => ell (n (i j))
  let v (j : J) := j.2.2.val
  let w (j : J) := white j.2.1.val
  obtain ⟨p,forks⟩ := valuation M h reach
  have n' : ExpLin u (fun j => (n (i j) : ℝ)) := Lin.refl _
  have p' := n'.growth p
  have hw := stock M h i w (fun j => .white j.2.1.prop)
  have hv : ExpLin u (fun j => (v j).size) := by
    obtain ⟨d,k⟩ := (Set.finite_range (fun v : SPlace ℚ S => |(v.val.size : ℝ)|)).bddAbove
    exact (ExpLin.const u d).of_le' (fun j => k ⟨j.2.2,rfl⟩)
  obtain ⟨f,k⟩ := bound ((((ExpLin.const u b).max (ExpLin.const u c)).max p').max
    (((ExpLin.const u b).add ((hw.cash (.const _ 1) (.const ..) (.const _ b)).mul n')).max
      (hw.revPrice hv ((ExpLin.const u (count M)).mul p'))))

  let fee := f + Growth.const 1
  have pos (x) : 1 ≤ fee x := by simp [fee,f.nonneg]
  refine ⟨fee,pos,fun a => ?_⟩
  have k' (x) (hx : x ∈ packs a) (z : SPlace ℚ S) :=
    (k ⟨a, ⟨x,hx⟩, z⟩).trans (show f (n a) ≤ fee (n a) by simp [fee])
  simp only [max_le_iff,w,v,i] at k'
  obtain ⟨z⟩ : Nonempty (SPlace ℚ S) := inferInstance
  obtain ⟨⟨⟨bf,cf⟩,pf⟩,_⟩ := k' 0 (h.zero a) z
  have g : Good M (packs a) L (p (n a)) (fee (n a)) :=
    ⟨h.zero a,p.nonneg _,pf,forks a,fun x hx v hv => (k' x hx ⟨v,hv⟩).2.2⟩
  exact ⟨pos _,bf,h.zero a,fun x hx => (k' x hx z).2.1,cf,g.split_white,
    fun _ hx => g.crossing hx⟩

end Till

/-- The budget on each pool is covered by one polynomial-growth fee. -/
public lemma Coaches.wallet {I : Type} {n : I → ℕ} {packs : I → Set Window}
    (h : Coaches n packs)
    {S : Finset Nat.Primes} (M : FRep (GalS ℚ S))
    {L : ℝ} (reach : L ≤ Node.reach S) (b : ℝ) :
    ∃ fee : Growth, (∀ x, 1 ≤ fee x) ∧
      ∀ i, Wallet S M b L (n i) (packs i) (fee (n i)) :=
  Till.funded M h reach b

end BSD.P3.Pocket

end OAI.NumberTheory.BirchSwinnertonDyer
