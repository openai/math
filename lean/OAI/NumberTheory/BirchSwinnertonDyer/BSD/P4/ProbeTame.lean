module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TideBerth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.TightPole.Tight


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open CategoryTheory Wide BSD.Bound

universe v u₀
variable {I V : Type} {u : I → ℝ} {h : V → ℝ}

theorem Wide.SmallPole.toLow {a} {x} {w : I → V} (ha : SmallPole h u a)
    (mw : Moderate u (h ∘ w)) (mx : Moderate u x) :
    SmallPole h u (fun i => toLow (a i) (w i) (x i)) :=
  ha.update mw (((mx.sub ha.degree).add (ha.eval w)).min (ha.eval w))

theorem Wide.TightPole.toLow {a} {x} (ha : TightPole u a) (w : V) (mx : Poly u x) :
    TightPole u (fun i => toLow (a i) w (x i)) :=
  ha.update w (((mx.sub ha.degree).add (ha.eval w)).min (ha.eval w))

namespace XTide

variable [Nontrivial V] {v : V} {C : Type u₀} [Category.{v} C] [Preadditive C]
variable {T : TameSys C} [T.Law] {X : I → XTide v C} {rX : ∀ i, (X i).Regular}


omit [T.Law] in
theorem Test.alpha (hx : Test T h u X) {q r a} (mq : Poly u q) (mr : Poly u r) (hqr : q ≤ r)
    (ma : SmallPole h u a) (hq : High X q a) (hr : High X r a) :
    T.GoodMap u (fun i => (X i).alpha (hqr i) (hq i) (hr i)) :=
  (hx.inc mq mr hqr).onE ma ma hq hr _

theorem Test.probeCore (hx : Test T h u X)
    {q r a} (mq : Poly u q) (mr : Poly u r) (hqr : q ≤ r)
    (ma : SmallPole h u a) (hq : High X q a) (hr : High X r a)
    {w : I → V} (mw : Moderate u (h ∘ w))
    (s : ∀ i, SplitMono ((X i).alphaBand (hqr i) (w i) (-(a i (w i)))
      ((X i).probeEnd (q i) (a i) (w i))))
    (hs : T.GoodMap u (fun i => (s i).retraction)) :
    T.GoodMap u (fun i => ((X i).probeCore (hqr i) (hq i) (hr i) (w i) (s i)).retraction) := by
  have md := ma.toLow mw (hx.frame mq).obj.floor
  refine ((hx.frame mr).obj.read mw ma (ma.eval w).neg (md.eval w).neg hr _).comp
    (hs.comp ((hx.frame mq).detect mw md ma _ hq _))


omit [T.Law] in
theorem Test.betaBand (hx : Test T h u X) {q k l}
    (mq : Poly u q) (mk : Moderate u k) (ml : Moderate u l) :
    T.GoodMap u (fun i => (X i).port.betaBand (q i) (k i) (l i)) :=
  (hx.beta mq).app mk ml mk ml _ _

omit [T.Law] in
theorem Test.invFixed (hx : Test T h u X) (q : ℝ) {k l}
    (mk : Moderate u k) (ml : Moderate u l)
    (len : Poly u (fun i => max (l i - k i) 0)) :
    T.GoodMap u (fun i => CategoryTheory.inv ((X i).port.betaBand q (k i) (l i))) :=
  hx.inv (.const ..) mk ml (by
    simpa only [div_eq_mul_inv] using len.mul (Poly.const u (Real.exp q)⁻¹))

theorem Test.archBack (hx : Test T h u X) {q r : ℝ} (hqr : q ≤ r)
    {k l} (mk : Poly u k) (ml : Poly u l) :
    T.GoodMap u (fun i => ((X i).archBack hqr (k i) (l i)).retraction) :=
  (hx.betaBand (.const ..) mk.moderate ml.moderate).comp
    (hx.invFixed q mk.moderate ml.moderate ((ml.sub mk).max (.const ..)))


theorem Test.archProbe (hx : Test T h u X) (tx : Tight u X)
    {q r : ℝ} (hqr : q ≤ r) {a} (ma : TightPole u a)
    (hq : High X (fun _ => q) a) (hr : High X (fun _ => r) a) :
    T.GoodMap u (fun i => ((X i).archProbe hqr (hq i) (hr i)).retraction) :=
  hx.probeCore (.const ..) (.const ..) (fun _ => hqr) (ma.small h) hq hr
    (w := fun _ => v) (.const ..) _ (hx.archBack hqr (ma.eval v).neg
      ((ma.toLow v (tx.floor q)).eval v).neg)

theorem Tight.berthPole (tx : Tight u X) (q r) :
    TightPole u (fun i => (X i).berthPole q r) :=
  .single _ ((tx.ceil q).max (tx.ceil r))

theorem Test.berth (hx : Test T h u X) (tx : Tight u X)
    (P : Pack C) [T.Packs P] {q r : ℝ} (hqr : q ≤ r) :
    T.GoodObj u (fun i => ((X i).berth P hqr).K) ∧
    T.GoodMap u (fun i => ((X i).berth P hqr).π) ∧
    Splitting.Tame T u (fun i => (X i).berthSplitting P hqr) := by
  let hq := fun i => (X i).high_left q r
  let hr := fun i => (X i).high_right q r
  have ma := tx.berthPole q r
  have mr := hx.archProbe tx hqr ma hq hr

  have mo := (hx.frame (.const ..)).obj.E (ma.small h) hr
  have me : T.GoodMap u (fun i => Kernel.residual ((X i).berthProbe hqr)) :=
    mo.id.sub (mr.comp (hx.alpha (.const ..) (.const ..) (fun _ => hqr) (ma.small h) hq hr))
  exact ⟨TameSys.Packs.im _ mo me, TameSys.Packs.proj _ mo me, mr, TameSys.Packs.incl _ mo me⟩

end XTide

namespace Tide.Regular

variable [Nontrivial V] {C : Type u₀} [Category.{v} C] [Preadditive C]
    {T : Tide V C} (reg : T.Regular) {q r : ℝ}

@[reassoc (attr := simp)]
theorem alphaBand_back (h : q ≤ r) (w : V) (k l : ℝ) :
    T.alphaBand h w k l ≫ reg.back h w k l = 𝟙 _ := by
  have := reg h w k l
  exact IsIso.hom_inv_id _

@[reassoc (attr := simp)]
theorem back_alphaBand (h : q ≤ r) (w : V) (k l : ℝ) :
    reg.back h w k l ≫ T.alphaBand h w k l = 𝟙 _ := by
  have := reg h w k l
  exact IsIso.inv_hom_id _

end Tide.Regular

namespace XTide

variable [Nontrivial V] {v : V} {C : Type u₀} [Category.{v} C] [Preadditive C]

theorem back_eq_arch (X : XTide v C) (reg : X.Regular) {q r : ℝ} (h : q ≤ r) (k l) :
    reg.back h v k l = (X.archBack h k l).retraction := by
  have := reg h v k l
  apply (cancel_epi (X.alphaBand h v k l)).mp
  simp

def probe (X : XTide v C) (reg : X.Regular) {q r : ℝ} {a : Pole V}
    (hqr : q ≤ r) (hq : (X.X q).High a) (hr : (X.X r).High a) :
    SplitMono (X.alpha hqr hq hr) :=
  X.probeCore hqr hq hr (exists_ne v).choose
    ⟨reg.back _ _ _ _, reg.alphaBand_back ..⟩

variable {T : TameSys C} [T.Law] {X : I → XTide v C} {rX : ∀ i, (X i).Regular}

theorem FixedBandTest.back (H : FixedBandTest T u rX) (hx : Test T h u X)
    {q r : ℝ} (hqr : q ≤ r) (w : V) {k l} (mk : Poly u k) (ml : Poly u l) :
    T.GoodMap u (fun i => (@rX i).back hqr w (k i) (l i)) := by
  by_cases e : w = v
  · subst w; exact (hx.archBack hqr mk ml).congr (fun _ => (back_eq_arch ..).symm)
  exact H hqr w e mk ml


theorem FlexBandTest.probe (H : FlexBandTest T h u rX) (hx : Test T h u X)
    {q r a} (mq : Poly u q) (mr : Poly u r) (hqr : q ≤ r)
    (ma : SmallPole h u a) (hq : High X q a) (hr : High X r a) :
    T.GoodMap u (fun i => ((X i).probe (rX i) (hqr i) (hq i) (hr i)).retraction) := by
  let w : I → V := fun _ => (exists_ne v).choose
  have mw : Moderate u (h ∘ w) := .const u (h (exists_ne v).choose)
  refine hx.probeCore mq mr hqr ma hq hr mw _ ?_
  exact H mq mr hqr mw (fun _ => (exists_ne v).choose_spec) (ma.eval w).neg
    ((ma.toLow mw (hx.frame mq).obj.floor).eval w).neg

end XTide
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
