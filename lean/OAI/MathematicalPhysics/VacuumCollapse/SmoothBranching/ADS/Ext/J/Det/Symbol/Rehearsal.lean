module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Symbol.Curtain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.SymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.AMAFrequency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.LiftRay

/-!
# The ordinary symbol theorem

Verify the geometric hypotheses and recover packet support of
singleton fields (including the gauge and marked terms). Use the
local camp to run the induction, given the slow and singleton
amplitude approximations. Check these. Provide SymbolTheory.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Symbol

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc

variable [Zoom]

open Code

variable [Request] [Design] [Forecast] [Stencil] {N : ℕ}

/- Keep the `Finite` instances syntactically aligned with Plot.Run
for heavy recipe expansions. -/

attribute [-instance] Finite.instSum

structure Plan (F : Script N) (B : Battle (Quire N)) (y k : K) : Prop where
  ord : B.Ordinary F.s y F.c
  matched : B.Matches F.s k
  ok : OkTag F.s k
  score : F.a = B.score y

variable {s : Stage} {F : Script N} {B : Battle (Quire N)} {y k : K} {I : Code (Quire N)}

omit [Stencil] in
theorem label_q (B : Battle (Quire N)) (s : Stage) (y : K) (A : Finset (Quire N)) :
    ∑ i ∈ A, ((B.score y).shape s i).q = (B.label (code A)).q / s.n := by
  rw [Battle.label_code]
  simp only [Label.q,Prod.fst_sum, Prod.snd_sum,Finset.sum_div]
  rfl

omit [Stencil] in
theorem top {s : Stage} (v : s.Valid) (m : B.Matches s k) (ok : OkTag s k) :
    B.topLabel.q = 0 ∧ Price (s.fy 0.49) B.topLabel.b := by
  have sh := Frequency.tag_shift v ok
  have f : B.topLabel.1 = -(tag s k).1 := eq_neg_of_add_eq_zero_left m.1.1
  constructor
  · rw [Label.q,f]; exact neg_eq_zero.mpr sh.q
  rw [Label.b,f]; exact sh.b.neg

omit [Stencil] in
theorem frame (h : B.Ready s) : B.t.toFrame = s.frame := by
  obtain ⟨_,_,e⟩ := h.keys
  rw [e]; rfl

section
variable [PlaneTheory]
omit [Stencil]

theorem label_b (h : B.Ready s) (y : K) (A : Finset (Quire N)) :
    let w := (B.score y).shape s
    let l := B.label (code A)
    Price (3*s.bandN)
      ((∑ i ∈ A, (w i).q * (w i).y) - (l.b - y*l.q)/s.n) := by
  dsimp only
  rw [Battle.label_code]
  simp only [Label.q,Label.b,Prod.fst_sum, Prod.snd_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib,Finset.sum_div]
  refine Price.sum (fun i _ => ?_)
  change Price _ ((B.n i).q / s.n * (((B.t.reed (B.n i)).B - y * (B.n i).q) / (B.n i).q) -
    ((B.n i).b - y * (B.n i).q) / s.n)
  have q : (B.n i).q ≠ 0 := (h.tuned i).audible.low.ne_zero
  rw [frame h,div_mul_eq_mul_div, mul_div_cancel₀ _ q, ← sub_div, sub_sub_sub_cancel_right]
  exact ((((h.tuned i).b_reed h.valid).sub_symm).div (num_price s).low).mono
    (by eprice [s.weight_pos])

theorem level (h : B.Ready s) (m : B.Matches s k) (ok : OkTag s k) (y : K) :
    Level s ((B.score y).shape s) := by
  obtain ⟨q,b⟩ := top h.valid m ok
  refine ⟨by rw [label_q,code_univ,B.label_war,q,zero_div],?_⟩
  have e := label_b h y Finset.univ
  dsimp only at e
  rw [code_univ,B.label_war,q,mul_zero,sub_zero] at e
  simpa only [sub_add_cancel] using e.add
    ((b.div (num_price s).low).mono (by eprice [s.weight_pos]))

end

namespace Plan
variable (P : Plan F B y k)

theorem obtain_script [PlaneTheory] [BeamTheory] [HitsTheory] [StencilLaw]
    {c} (h : B.Ordinary s y c) (m : B.Matches s k) (ok : OkTag s k) :
    ∃ F : Script N, F.s = s ∧ F.c = c ∧ Plan F B y k := by
  obtain ⟨F,rfl,e,rfl⟩ := Script.exists_of_plays h.valid h.plays (level h.toReady m ok _)
  exact ⟨F,rfl,rfl,h,m,ok,e⟩

include P

theorem charge (ha : Active I) : ExactPrice (-F.s.bandN) (B.label I).q := by
  have h (J) (a : Active J) (d : small J) : ExactPrice (-F.s.bandN) (B.label J).q := by
    have ne : J.leaves.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun z =>
      a.1 (by rw [← code_leaves a.le,z,code_empty])
    have u := (F.facts.charge _ ne d).exactPrice.mul (num_price F.s)
    rw [P.score,label_q,code_leaves a.le,div_mul_cancel₀ _ (num_pos _).ne',zero_add] at u
    exact u
  by_cases e : small I
  · exact h I ha e
  have u := h _ ha.co (by by_contra g; exact e ((minority_small.split ha).mpr g))
  have f : (B.label (war - I)).q = -(B.label I).q := by
    rw [B.label_compl ha.le]
    change B.topLabel.q - _ = _
    rw [(top F.valid P.matched P.ok).1,zero_sub]
  simpa only [f,neg_neg] using u.neg

variable [PlaneTheory]

theorem near : B.Near y := by
  intro I ha _
  have e := label_b P.ord.toReady y I.leaves
  dsimp only at e
  rw [← P.score, code_leaves ha.le] at e
  let l := B.label I
  have a : Price 0 ((l.b - y*l.q)/F.s.n) := by
    have p := Price.sum (s := I.leaves) (fun i _ => (F.facts.good i).charge.price.mul (F.pay_y i))
    rw [zero_add] at p
    simpa using p.sub (e.mono (by linarith only [F.pos]))
  have q : ExactPrice _ l.q := P.charge ha
  have g := a.div (q.div (num_price F.s)).low
  rw [sub_self,sub_self,div_div_div_cancel_right₀ (num_pos _).ne',
    sub_div,mul_div_cancel_right₀ _ q.low.ne_zero] at g
  exact g

theorem aims {i X l} (hx : Yard X) (h : WF.Oval F.s y (B.n i) X l) :
    F.onOval X i l := by
  have a := P.ord.tuned i
  have q : (B.n i).q ≠ 0 := a.audible.low.ne_zero
  refine F.leaf_of_packet hx h i ?_ ?_ ?_ <;> rw [Script.w,P.score]
  · change _ / F.s.n = _
    rw [num, mon_neg, div_inv_eq_mul]
    exact mul_comm ..
  · change High 0 ((localReed _ _).B / (localReed _ _).q - _)
    rw [Function.comp_apply,Frequency.local_pitch (r := B.t.reed _) q,frame P.ord.toReady,sub_sub_sub_cancel_right]
    exact ((a.pitch_reed F.valid).high (by eprice [F.s.weight_pos])).sub_symm
  · change 2 * (((B.n i).level + _) / |(B.n i).q|) = _
    ring

theorem test (i) : F.s.TestReed (F.a i) := by
  rw [P.score,Battle.score,Function.comp_apply,Function.comp_apply,frame P.ord.toReady]
  exact Frequency.test_shift P.ord.pitch (Frequency.model_tuned F.valid (P.ord.tuned i))

omit [PlaneTheory] in
theorem long [WF.LongTheory] : WF.LongLaws F.s B.t := by
  obtain ⟨_,g,e⟩ := P.ord.keys
  rw [e]; exact WF.LongTheory.actual F.valid g

omit [PlaneTheory] in
theorem localLaw [RelayTheory] : LocalLaw F.s B.t y := by
  obtain ⟨_,g,e⟩ := P.ord.keys
  rw [e]; exact RelayTheory.atSite F.valid g P.ord.pitch

theorem runs [WF.LongTheory] (i) : WF.Running F.s B.t y (B.n i) :=
  P.long.running (P.ord.tuned i) (by
    have e := P.charge (P.ord.toDuty.leaf i)
    rw [B.label_leg] at e; exact e) (P.near.leaf P.ord.toDuty i)

end Plan

def Deep (I : Code (Quire N)) : Prop := 2 ≤ I.leaves.card ∧ small I

omit [Stencil] in
structure Slot (s : Stage) (B : Battle (Quire N)) (y : K) (I : Code (Quire N))
    : Prop extends Ticket s y (B.label I) where
  charge : ExactPrice (-s.bandN) (B.label I).q
  gap (d : Deep I) : s.Gap (B.label I) (s.fy 0.1)

section
omit [Zoom] [Request] [Design] [Forecast] [Stencil]

theorem leaves_append (I : Code (Quire N)) : (I + mark).leaves = I.leaves := by
  rw [leaves_add,leaves_mark,Finset.union_empty]

theorem away (h : I.leaves.Nonempty) : I ≠ 0 ∧ I ≠ mark := by
  constructor <;> rintro rfl <;> simp at h

theorem size (hi : I ≤ war) : I.size = I.leaves.card := by
  rw [← size_code, code_leaves hi]

theorem Deep.nonempty (d : Deep I) : I.leaves.Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le (by decide) d.1)

theorem active (hi : I ≤ war) (h : I.leaves.Nonempty) (p : small I) : Active I := by
  refine ⟨(away h).1,hi.lt_of_ne ?_⟩
  rintro rfl
  rw [← code_univ,small_code] at p
  simp [Quire.count] at p

theorem pair (hi : I ≤ bout) :
    I = code I.leaves ∨ I = code I.leaves + mark := by
  rcases cases_bout hi with g|⟨_,g,rfl⟩
  · exact .inl (code_leaves g).symm
  · exact .inr (by rw [leaves_append,code_leaves g])

end

theorem Plan.ticket [PlaneTheory] (P : Plan F B y k) (a : Active I) :
    Ticket F.s y (B.label I) :=
  ⟨P.ord.audible I a (P.ord.full I), P.near I a (P.ord.full I)⟩

theorem Plan.slot [PlaneTheory] (P : Plan F B y k)
    (hi : I ≤ bout) (h : I.leaves.Nonempty) (p : small I) : Slot F.s B y I := by
  rcases cases_bout hi with g|⟨J,g,rfl⟩
  · have a := active g h p
    exact ⟨P.ticket a,P.charge a,fun d => P.ord.gap I a (P.ord.full I)
      ⟨by rw [size g]; exact d.1,fun _ => minority_small.compl_size a p⟩⟩
  unfold small at p
  rw [leaves_append] at h p
  have a := active g h p
  constructor <;> rw [B.label_mark_eq g]
  · exact (P.ticket a.co).neg
  · exact (P.charge a.co).neg
  · intro d
    apply gap_neg
    exact P.ord.gap _ a.co (P.ord.full _)
      ⟨minority_small.compl_size a p,fun _ => by
        rw [tsub_tsub_cancel_of_le g,size g, ← leaves_append J]; exact d.1⟩

/-! ### Packet constraints on the marked singletons -/

open WF

namespace View
omit [Request] [Design] [Forecast] [Stencil]
variable [PacketTheory] {ι : Type} {X : X4} {V : View ι} {A : Finset ι} {u v : MF}

theorem At.sum {α : Type} {S : Finset α} {f : α → X4 → KC}
    (h : ∀ a ∈ S, V.At X A (f a)) :
    V.At X A (fun y => ∑ a ∈ S, f a y) := by
  classical
  induction S using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert _ _ hi g =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (g (fun _ k => h _ (Finset.mem_insert_of_mem k)))

theorem AtM.lie (hu : V.AtM X A u) {Z : Wind} (hz : ∀ a, V.At X ∅ (fun y => Z y a))
    (h : 0 ≤ V.N) : V.AtM X A (EE.Spot.lieCov Z u) := by
  intro i j
  simp only [EE.Spot.lieCov,EE.lieCov,Matrix.of_apply]
  refine .sum (fun a _ => ?_)
  exact (((hz a).mul_slow ((hu i j).der h a)).add (((hz a).der h i).mul_slow (hu a j))).add
    (((hz a).der h j).mul_slow (hu i a))

theorem AtM.add (hu : V.AtM X A u) (hv : V.AtM X A v) : V.AtM X A (u+v) :=
  fun _ _ => (hu _ _).add (hv _ _)

theorem AtM.smul (hu : V.AtM X A u) (c : KC) : V.AtM X A (c • u) :=
  fun _ _ => (At.const c).mul_slow (hu _ _)

theorem AtM.sub (hu : V.AtM X A u) (hv : V.AtM X A v) : V.AtM X A (u-v) :=
  sub_eq_add_neg u v ▸ hu.add (fun _ _ => (hv _ _).neg)

end View

variable {H T L : MF} {Z : Wind} {χ : KC} {A : K} {X : X4}

section
omit [Stencil]

theorem ring (hx : Yard X) : X 2 ∈ rink s :=
  (show Price 0 (X 2) from hx).mono (by eprice [s.weight_pos])

theorem tag_zero (s : Stage) : tag s 0 = 0 := by simp [tag,Frame.lab]

theorem margin (s : Stage) : leafRate s ≤ s.bandN*0.01 := by eprice [s.weight_pos]

theorem Script.single {l i} (h : F.view.Span {i} X l) : F.onOval X i l := by
  obtain ⟨p,v,a,b⟩ := F.split h
  rw [Finset.sum_singleton] at b
  exact ⟨p,v i,a i (Finset.mem_singleton_self _),b⟩

theorem gauze_lifts (h : Lifts Z) : Lifts (gauze s k y Z) :=
  (((LiftsOn.const _).mul (LiftsOn.id.apply 0)).add
    ((LiftsOn.const _).mul (LiftsOn.id.apply 3))).phase.smul h

end

namespace Plan

variable [PlaneTheory] [LongTheory] (P : Plan F B y k)
include P

theorem onRun {i l u}
    (r : Runs F.s y (B.n i) l u)
    (d : Ticket F.s y l) (q : ExactPrice (-F.s.bandN) l.q) (hx : Yard X) :
    F.view.AtM X {i} (F.s.siteF y u) :=
  fun a b => ⟨(P.long.screen d.toAudible q d.near r.hard X).1 a b,
    fun _ _ g => .single (P.aims hx (r.oval hx ⟨a,b,g⟩))⟩

omit [LongTheory] in
theorem leaf (i) :
    Ticket F.s y (B.n i).lab ∧ ExactPrice (-F.s.bandN) (B.n i).lab.q := by
  have a := P.ord.toDuty.leaf i
  rw [← B.label_leg]; exact ⟨P.ticket a,P.charge a⟩

theorem wave (hx : Yard X) (i) :
    F.view.AtM X {i} (F.s.siteF y (B.X i)) :=
  P.onRun (P.runs i).wave (P.leaf i).1 (P.leaf i).2 hx

variable [RelayTheory]

theorem raw (hx : Yard X) (l : Lawn F.s k H T) (i) :
    F.view.AtM X {i} (F.s.siteF y (waveVar B.t k H (B.n i))) := by
  have hol : InsertHol F.s y H := fun X hx =>
    (P.localLaw.hol P.ok l.toScion _ (ring hx)).mono
      (disc_anti (by linarith only [margin F.s,F.pos]))
  obtain ⟨d,q⟩ := P.leaf i
  unfold waveVar; split
  · subst k
    have f := l.flo; rw [tag_zero] at f
    exact P.onRun ((P.runs i).var l.reg l.sym f.still hol) d q hx
  · rename_i ne
    have shift := Frequency.tag_shift F.valid P.ok
    have g := shift.add d
    rw [add_comm] at g
    have gap := (RelayTheory.fast F.valid (P.ord.tuned i) P.ok ne).1
    refine P.onRun ((P.runs i).beat l.reg l.sym l.flo hol ?_ ?_ g.toAudible ?_) g ?_ hx
    · rw [shift.q]; exact .zero
    · change Price _ ((tag F.s k).b - _)
      rw [shift.q,mul_zero,sub_zero]
      exact shift.b.mono (by eprice [F.s.weight_pos])
    · exact fun i a h => (gap i a h).mono (by eprice [F.s.weight_pos])
    · change ExactPrice _ (_ + (tag F.s k).q); rwa [shift.q,add_zero]

theorem adjusted [PacketTheory] (hx : Yard X) (l : Lawn F.s k H T)
    (p : Pose F.s (tag F.s k).ell (F.s.siteF y T) Z χ A L) (i) :
    F.view.AtM X {i} (gaugedVar F.s B.t k y H Z χ (B.n i)) := by
  have pos : 0 ≤ F.view.N := F.pos.le
  have m := P.localLaw.posed P.ok l p
  exact (P.raw hx l i).sub (((P.wave hx i).lie (fun a => View.At.slow
    ⟨((gauze_lifts p.twig.uniform.lifts).apply a).mono (Set.subset_univ _),
      fun Y _ => (m.wind Y).apply a⟩
    ((margin F.s).trans_lt (show _ < F.s.bandN by linarith only [F.pos]))) pos).add
    ((P.wave hx i).smul _))

end Plan

/-! ### Action computation -/

structure Festival (F : Script N) (B : Battle (Quire N)) (y k : K)
    (g : Duel (Quire N)) (H T : MF) (Z : Wind) (χ : KC) (A : K) (L : MF)
    (r : Quire N → KC) (μ δ : KC) (u : Duel (Quire N)) : Prop where
  plan : Plan F B y k
  lawn : Lawn F.s k H T
  pose : Pose F.s (tag F.s k).ell (F.s.siteF y T) Z χ A L
  camp : Camp F.s y B small δ u
  receipt : Receipt F.s k y B g H Z χ r μ δ u

variable {g u : Duel (Quire N)} {r : Quire N → KC} {μ δ : KC}

theorem Plan.stage [PlaneTheory] [RelayTheory] (P : Plan F B y k)
    (l : Lawn F.s k H T)
    (p : Pose F.s (tag F.s k).ell (F.s.siteF y T) Z χ A L)
    (hg : HardCombat F.s B g) (r : Quire N → KC) (μ : KC) :
    ∃ δ u, Festival F B y k g H T Z χ A L r μ δ u := by
  obtain ⟨_,_,c,b⟩ := (P.localLaw.posed P.ok l p).result
    rfl P.ord.toReady P.matched P.near hg minority_small r μ
  exact ⟨_,_,P,l,p,c,b⟩

namespace Festival

variable (a : Festival F B y k g H T Z χ A L r μ δ u)
include a

theorem light (d : Deep I) : Light (u I) :=
  a.camp.light I (away d.nonempty).1 (away d.nonempty).2

theorem empty (h : I.leaves.Nonempty) (p : ¬small I) : u I = 0 := by
  by_contra nz
  rcases a.camp.keeps I (away h).1 (away h).2 nz with k|⟨J,k,rfl⟩
  · exact p k.2.2
  · exact p (by rw [small,leaves_append]; exact k.2.2)

local notation "G" => bed F.s B.t y
local notation "lam" => rates G δ

theorem solves (hi : I ≤ bout) (d : Deep I) :
    keepOff 1 ((G).scrap lam u I) = 0 := by
  rcases cases_bout hi with g|⟨J,g,rfl⟩
  · exact a.camp.solves I ⟨active g d.nonempty d.2, a.plan.ord.full I,d.2⟩
      (by rw [size g]; exact d.1)
  have e : Deep J := by unfold Deep small at *; rw [leaves_append] at d; exact d
  exact a.camp.solves_mark J ⟨active g e.nonempty e.2, a.plan.ord.full J,e.2⟩
      (by rw [size g]; exact e.1)

theorem trial [Cal.ZoomTheory] (hi : I ≤ bout) (d : Deep I)
    {v : MF} (hv : HolAt v X) :
    off ((G).scrap lam (Pit.tryAt u I v) I X) = off ((G).L (v - u I) X) := by
  have nz := (away d.nonempty).1
  have w : off ((G).scrap lam u I X) = 0 := congrFun (a.solves hi d) X
  have e := a.camp.valid.scrap_sub lam (rates_zero ..)
    (u := Pit.tryAt u I v) (v := u)
    (by rw [Pit.try_diff u (Ne.symm nz),a.camp.head]) nz
    (fun _ h => Pit.try_diff u h.ne v)
    (by rwa [Pit.try_same]) ((a.camp.wears I).reg.holAt X)
  rw [Pit.try_same] at e
  rw [← e,map_sub,w,sub_zero]

variable [PlaneTheory] [LongTheory]

theorem transfer (hi : I ≤ bout) (d : Deep I) :
    Transit F.s (u I) (keepOff 1 ((G).L (u I))) := by
  have j := a.plan.slot hi d.nonempty d.2
  exact a.plan.long.residual j.charge j.near j.toAudible (j.gap d) (a.light d)
    (a.camp.hard I (away d.nonempty).1 (away d.nonempty).2)

theorem singleton [RelayTheory] [PacketTheory] (hi : I ≤ bout)
    {i} (s : I.leaves = {i}) (hx : Yard X) {l p}
    (q : GrabM F.s.bandN (u I) X l p) :
    F.onOval X i l := by
  apply Script.single
  refine View.AtM.drag ?_ q
  have h := pair hi
  rw [s,code_singleton] at h
  rcases h with h|h
  · rw [h,a.receipt.leaf]
    exact (a.plan.wave hx i).smul _
  · rw [h,a.receipt.leaf_mark]
    exact (a.plan.adjusted hx a.lawn a.pose i).smul _

variable [ProfileTheory]

theorem field (hi : I ≤ bout) (h : I.leaves.Nonempty) :
    UniformZ F.s.bandN (u I) ∧ ∀ X, u I X ≠ 0 → Yard X := by
  by_cases d : small I
  · have j := a.plan.slot hi h d
    have r := a.plan.long.site j.toAudible j.charge j.near
      (a.camp.hard I (away h).1 (away h).2)
    have e := F.plane.fieldSite
    rw [← e.add_siteF,neg_add_cancel,e.zero_siteF] at r
    exact ⟨r.1,r.2.2.1⟩
  rw [a.empty h d]
  exact ⟨⟨.const _,fun _ => .const _⟩,fun _ q => (q rfl).elim⟩

theorem short (hi : I ≤ bout) (h : I.leaves.Nonempty)
    (hne : (G).paper lam u I X ≠ 0) : Yard X := by
  contrapose! hne
  obtain ⟨i,hi'⟩ := h
  refine (Invoice.lagr I).vanish ((G).post lam u X) (some i) ?_
    (MI.basis_le_iff.mp (mem_leaves.mp hi'))
  intro J hj hpos
  have g : (leaves J).Nonempty := ⟨i,mem_leaves.mpr (MI.basis_le_iff.mpr hpos)⟩
  have vanish : jet4 (u J) X = 0 := by
    rw [jet4_congr (g := 0) _, jet4_zero,Pi.zero_apply]
    filter_upwards [disc_mem_nhdsZ 0] with Y hy
    by_contra nz
    exact hne (yard_stays Y ((a.field (hj.trans hi) g).2 Y nz)
      ((disc_eq hy).symm ▸ mem_disc_self))
  obtain ⟨z,m⟩ := away g
  rintro (_|_|_|_|_) <;> simp [Rest.post,vanish,rates_off _ _ z m,Series.C_apply,z]

end Festival

/-! ### Comparing to the plane -/

omit [Request] [Design] [Forecast] [Stencil] in
theorem Rated.of_uniform {D : Set X4} {r} {f : X4 → KC} (h : UniformZ r f) :
    Rated D r f :=
  ⟨h.lifts.mono (Set.subset_univ _),fun X _ => h.hol X⟩

namespace Script
omit [Stencil]
variable [ProfileTheory] (F)

theorem flat : F.Flat := by
  have c := (F.plane.fieldTape.coat F.r)
  have tape {X} (hx : X ∈ F.D) : Rest.Tape 0 0 F.p.rest F.p.rest F.p.rest X :=
    F.plane.fieldTape.tape le_rfl (by rw [neg_zero]; exact hx.1.apply 2) 0
  have r : max F.r F.r ≤ F.Q := max_le F.rq F.rq
  exact {
    g := fun i j => ⟨(RatedM.of_uniform c.field.gc.uniform i j).mono r,
      fun _ hx => by simpa only [mul_zero] using ((tape hx).gc.center.entry i j)⟩
    u := fun i j => ⟨(RatedM.of_uniform c.field.inv.uniform i j).mono r,
      fun _ hx => by simpa only [mul_zero] using ((tape hx).inv.center.entry i j)⟩
    vol := ⟨(Rated.of_uniform c.field.mu.uniform).mono r, fun _ hx => (tape hx).mu.center⟩
    low := fun X => (c.toValid.fieldCost.mu X).low
  }

theorem di : Fit F.D F.Q (fun X => (F.p.rest.gc X).det⁻¹) := by
  have c := F.plane.fieldTape.coat F.r
  exact ⟨(Rated.of_uniform (c.field.base.apply .di).uniform).mono (max_le F.rq F.rq),
    fun X _ => by simpa using (c.toValid.fieldCost.det X).low.inv⟩

end Script

/-- Background comparison at a site. -/
structure Rental (F : Script N) (G : Rest) : Prop where
  gc : UniformZ F.Q G.gc
  vol : UniformZ F.Q G.mu
  di : UniformZ F.Q (fun X => (G.gc X).det⁻¹)
  lam : Price (F.s.fy 0.4) G.lam
  g {X : X4} : Yard X → Price (2*F.s.bandN) (G.gc X - F.p.rest.gc X)
  m {X : X4} : Yard X → Price (2*F.s.bandN) (G.mu X - F.p.rest.mu X)
  d {X : X4} : Yard X → Price (2*F.s.bandN) ((G.gc X).det⁻¹ - (F.p.rest.gc X).det⁻¹)

theorem Plan.rents [ProfileTheory] (P : Plan F B y k) :
    Rental F (bed F.s B.t y) := by
  obtain ⟨G,h,e⟩ := P.ord.keys
  rw [e]
  let a := F.s.fy ((1-F.s.β)/2)
  let w := F.s.fy F.s.b'
  have ha : ExactPrice a F.s.α := .mon _
  have v := F.valid.fieldStage.plane
  have p := v.fieldTape
  have c := (p.coat_pen h ha).field.site v (P.ord.pitch.mono
    (by unfold a; eprice [F.s.weight_pos]))
  let r := F.s.pitchR
  have nn : 0 ≤ r := by unfold r; eprice [F.s.weight_pos]
  have tape {X} (hx : Yard X) :
      Rest.Tape r (a-r-6*w) F.p.rest _ _ X :=
    p.tape_site h ha le_rfl nn (by unfold r a; eprice [F.s.weight_pos]) P.ord.pitch
      ((show Price 0 (X 2) from hx).mono (neg_nonpos.mpr nn))
  have max_le : max (w-a) w ≤ F.Q := max_le
    (by unfold w a Script.Q; eprice [F.s.weight_pos])
    (by unfold w Script.Q; eprice [F.s.weight_pos])
  have later {E S : Type} [Arcs E] [Reps E S] {f : X4 → E}
      (hf : Sleeve (w-a) w f) : UniformZ F.Q f :=
    ⟨hf.lifts,fun X => (hf.uniform.hol X).mono (disc_anti max_le)⟩
  have gap : 2*F.s.bandN ≤ -6*r+(a-r-6*w) := by unfold a r w; eprice [F.s.weight_pos]
  exact {
    gc := later c.field.gc
    vol := later c.field.mu
    di := later (c.field.base.apply .di)
    lam := by
      have v := (tape (X := 0) (show Price 0 (0:K) from .zero)).lam.gap
      rw [show F.p.rest.lam = 0 from rfl, sub_zero] at v
      exact v.mono (by unfold a r w; eprice [F.s.weight_pos])
    g := fun hx => (tape hx).gc.gap.mono gap
    m := fun hx => (tape hx).mu.gap.mono (by linarith only [gap,nn])
    d := fun hx => ((tape hx).base.apply .di).gap.mono gap
  }

/-! ### Marker scaling -/

def token (s : Stage) : K := mon (s.ny 0.005)

def scale (s : Stage) (A : K) : K := token s / (s.n * A)

def ink (s : Stage) : KC := token s * KC.I

section
omit [Stencil]

theorem token_exact (s : Stage) : ExactPrice (s.ny 0.005) (token s) := .mon _

theorem scale_price (h : Size s A) :
    Price (-s.ny (s.v 230.14)) (scale s A) :=
  ((token_exact s).price.div ((num_price s).low.mul h.low)).mono
    (by eprice [s.weight_pos])

theorem scale_eq (h : Size s A) :
    scale s A * A = token s / s.n := by
  unfold scale; field_simp [h.low.ne_zero,(num_pos s).ne']

end

namespace Festival

variable (a : Festival F B y k g H T Z χ A L r μ δ u)
include a

theorem delta [ProfileTheory] (sm : μ = scale F.s A) : Price 0 δ := by
  rw [a.receipt.shift,sm]
  have l : Price _ B.t.G.lam := a.plan.rents.lam
  exact (((scale_price a.pose.size).ofK.mul a.pose.scale).mul l.ofK).mono
    (by eprice [F.s.weight_pos])

theorem posed [RelayTheory] :
    Posed F.s B.t k y H Z χ A L :=
  a.plan.localLaw.posed a.plan.ok a.lawn a.pose

theorem marked (sm : μ = scale F.s A) :
    u mark = scale F.s A • gauged F.s B.t k y H Z χ := by
  rw [a.receipt.test,sm]
  exact IsScalarTower.algebraMap_smul KC _ _

theorem marked_price [RelayTheory] (sm : μ = scale F.s A)
    (hx : X ∈ F.D) : Price F.s.bandN (u mark X) := by
  have h := hx.1
  have g := a.posed.test X (ring (h.apply 2)) (h.apply 0) (h.apply 1) (h.apply 3)
  have m := (scale_price a.pose.size).smul g
  rw [Pi.sub_apply,Pi.smul_apply,smul_sub,smul_smul,scale_eq a.pose.size] at m
  have z := ((token_exact F.s).price.div (num_price F.s).low).smul (a.pose.bud.balm X (h.apply 2))
  rw [a.marked sm,Pi.smul_apply]
  simpa only [sub_add_cancel] using (m.mono (show F.s.bandN ≤ _ by eprice [F.s.weight_pos])).add
    (z.mono (by eprice [F.s.weight_pos]))

theorem marked_rated [RelayTheory] (sm : μ = scale F.s A) :
    RatedM {X | Yard X} F.Q (u mark) := by
  intro i j
  refine ⟨((a.camp.wears mark).reg.lifts.entry i j).mono (Set.subset_univ _),?_⟩
  rw [a.marked sm]
  intro X hx z g d
  exact (((Hol.const (scale F.s A)).smul (a.posed.hol X (ring hx))).mono
    (disc_anti (margin F.s)) g d).entry i j

end Festival

section
omit [Request] [Design] [Forecast] [Stencil]

theorem Rated.subset {D E : Set X4} {w} {f} (h : Rated E w f) (s : D ⊆ E) :
    Rated D w f :=
  ⟨h.lifts.mono s,fun _ x => h.hol _ (s x)⟩

open Pit

theorem Pit.faint {ι : Type} [Fintype ι] [DecidableEq ι] (P : Pit ι)
    {f : X4 → KC} (hf : Rated P.D P.w f)
    (e : ∀ X ∈ P.D, Price P.a (f X)) : P.Acts ∅ f (fun _ _ => 0) :=
  (Acts.slow ⟨hf, fun X hx => (e X hx).mono
    (by unfold a; linarith only [P.pos])⟩).tweak
    (fun _ X hx => by rw [sub_zero]; exact e X hx)

end

namespace Script
omit [Stencil]

theorem lot : F.D ⊆ {X | Yard X} := fun _ hx => hx.1.apply 2

theorem q_le : F.Q ≤ F.s.bandN := by unfold Q; linarith only [F.pos]

variable [ArcTheory]

theorem cost : F.pit.a ≤ F.s.bandN := by
  change _ * 0.8 ≤ F.pit.N
  linarith only [F.pit.pos]

theorem costs : F.pit.a + F.pit.a ≤ 2*F.s.bandN := by
  linarith only [cost (F := F)]

end Script

namespace Festival

variable (a : Festival F B y k g H T Z χ A L r μ δ u)
include a
local notation "G" => bed F.s B.t y
local notation "lam" => rates G δ
variable [ProfileTheory] [RelayTheory]

theorem slow (sm : μ = scale F.s A) (hi : I ≤ bout) (e : I.leaves = ∅) :
    RatedM {X | Yard X} F.Q (u I) := by
  have h := pair hi
  rw [e,code_empty,zero_add] at h
  rcases h with rfl|rfl
  · rw [a.camp.head]; exact .of_uniform a.plan.rents.gc
  · exact a.marked_rated sm

theorem rated [PlaneTheory] [LongTheory] (sm : μ = scale F.s A) (hi : I ≤ bout) :
    RatedM {X | Yard X} F.s.bandN (u I) := by
  rcases I.leaves.eq_empty_or_nonempty with e|e
  · exact fun i j => (a.slow sm hi e i j).mono F.q_le
  · exact .of_uniform (a.field hi e).1

variable [ArcTheory] (R : Response) (m : KC)

omit [RelayTheory] in
theorem actsGC :
    F.pit.ActsM ∅ (u 0) (fun τ X => (F.lib R m τ X).cell 0) := by
  rw [a.camp.head]
  simp only [F.base]
  intro i j
  exact (Pit.Acts.slow (F.flat.g i j)).adjust
    ((RatedM.of_uniform a.plan.rents.gc i j).mono F.q_le)
    (fun _ hx => ((a.plan.rents.g (F.lot hx)).entry i j).mono F.costs)

omit [ProfileTheory] in
theorem actsMark (sm : μ = scale F.s A) :
    F.pit.ActsM ∅ (u mark) (fun τ X => (F.lib R m τ X).cell mark) := by
  simp only [Script.lib,Plot.lib,Overture.mark_cell]
  exact fun i j => F.pit.faint ((a.marked_rated sm i j).subset F.lot)
    (fun _ hx => ((a.marked_price sm hx).entry i j).mono F.cost)

omit [RelayTheory] in
theorem shift (sm : μ = scale F.s A) (I : Code (Quire N)) :
    Price (F.pit.a + F.pit.a) (F.pit.step ^ 2 * lam I) := by
  have l : Price 0 (lam I) := by
    by_cases h : I = 0
    · rw [h, rates_zero]; exact (a.plan.rents.lam.mono (by eprice [F.s.weight_pos])).ofK
    by_cases g : I = mark
    · rw [g, rates_mark]; exact a.delta sm
    rw [rates_off _ _ h g]; exact .zero
  apply Price.mono _ F.costs
  change Price (2*F.pit.N) _
  unfold Pit.step
  zprice [l]

omit [RelayTheory] in
theorem backing [PlaneTheory] [Tree.Theory] (sm : μ = scale F.s A) :
    F.pit.Backing G lam (F.lib R m) where
  vol := by
    simp only [F.volume]
    exact (Pit.Acts.slow F.flat.vol).adjust ((Rated.of_uniform a.plan.rents.vol).mono F.q_le)
      (fun _ hx => (a.plan.rents.m (F.lot hx)).mono F.costs)
  di := by
    simp only [F.base]
    exact (Pit.Acts.slow F.di).adjust ((Rated.of_uniform a.plan.rents.di).mono F.q_le)
      (fun _ hx => (a.plan.rents.d (F.lot hx)).mono F.costs)
  lamActs I _ := Pit.Acts.zero.adjust (.const _) (fun _ _ => by rw [sub_zero]; exact a.shift sm I)
  mom τ X _ I j := congrFun (F.vector R m τ X I) j
  shaped τ _ hx := (F.prelude R m τ hx).shaped

end Festival

/-! ### Evaluation on both slots -/

variable [ArcTheory]

/-- Remaining WKB hypotheses for a festival. -/
structure Duets (F : Script N) (R : Response) (u : Duel (Quire N)) : Prop where
  leaf (i) :
    F.pit.ActsM {i} (u (leg i)) (fun τ X => (F.lib R (ink F.s) τ X).cell (leg i))
  marked (i) :
    F.pit.ActsM {i} (u (leg i + mark))
      (fun τ X => (F.lib R (ink F.s) τ X).cell (leg i + mark))

namespace Festival

variable (a : Festival F B y k g H T Z χ A L r μ δ u)
include a
variable [ProfileTheory] [RelayTheory]
variable (sm : μ = scale F.s A) {R : Response} (d : Duets F R u)
include sm d

theorem acts (hi : I ≤ bout) (one : I.leaves.card ≤ 1) :
    F.pit.ActsM I.leaves (u I) (fun τ X => (F.lib R (ink F.s) τ X).cell I) := by
  have p := pair hi
  rcases I.leaves.eq_empty_or_nonempty with e|h
  · rw [e]; rw [e,code_empty,zero_add] at p
    rcases p with rfl|rfl
    · exact a.actsGC _ _
    · exact a.actsMark _ _ sm
  obtain ⟨i,e⟩ := Finset.card_eq_one.mp (one.antisymm h.card_pos)
  rw [e]; rw [e,code_singleton] at p
  rcases p with rfl|rfl
  · exact d.leaf i
  · exact d.marked i

variable [PlaneTheory] [PacketTheory] [LongTheory] [Cal.ZoomTheory] [Tree.Theory]

local notation "G" => bed F.s B.t y
local notation "lam" => rates G δ

theorem run (hi : I ≤ bout) (all : I.leaves = Finset.univ)
    (b : Profile 0 ((G).paper lam u I)) :
    (F.plot R (ink F.s)).Run G lam u I where
  valid := a.camp.valid
  square := hi
  full := all
  still := b.flo.still
  reg := b.reg
  short _ := a.short hi (by rw [all]; exact ⟨.inl 0,Finset.mem_univ _⟩)
  measured := a.backing _ _ sm
  vol _ hx := (Rated.of_uniform a.plan.rents.vol).screen (yard_stays _ hx)
  di _ hx := (Rated.of_uniform a.plan.rents.di).screen (yard_stays _ hx)
  rate J _ nz := Finset.not_nonempty_iff_eq_empty.mp
    (fun h => nz (rates_off _ _ (away h).1 (away h).2))
  field _ j := a.rated sm (j.trans hi)
  baseSlow _ j e _ hx r s := (a.slow sm (j.trans hi) e r s).screen (yard_stays _ hx)
  simple _ j := a.acts sm d (j.trans hi)
  singleton _ j _ e _ hx _ _ := a.singleton (j.trans hi) e hx
  high _ _ z := a.empty (Finset.card_pos.mp (by omega))
  light _ _ := a.light
  trial _ j z _ _ _ := a.trial (j.trans hi) z
  transfer _ j z X hx k _ q := by
    have e := a.transfer (j.trans hi) z
    by_cases h : High 0 (char F.p X k)
    · obtain ⟨_,_,y,g,r⟩ := e.characteristic hx q h
      exact .inr ⟨_,_,_,y,fun v => v.1 g,r⟩
    · exact .inl ⟨_,e.elliptic hx q h⟩
  sharp _ f l _ hx _ good _ q :=
    a.plan.long.elliptic a.plan.ord.pitch (F.lot hx) l
      (fun i j => (f i j).screen (F.stays _ hx)) q good.1 good.2

variable [TransferTheory] [FilterTheory] [ElemTheory] [OscTheory]
  [IntegrationTheory] [SW.Theory]

theorem value (hi : I ≤ bout) (all : I.leaves = Finset.univ)
    (b : Profile 0 ((G).paper lam u I)) :
    Price (F.s.bandN*0.2)
      (↑(mon F.s.bandN) * pave ((G).paper lam u I) -
        (F.plot R (ink F.s)).response I) :=
  (a.run sm d hi all b).result (F.proper _ _ F.flat)
    (fun _ h r s => LongTheory.zero_freq' F.pos ⟨r,s,h.flo⟩)

end Festival

/-! ### Normalization -/

variable {f : Quire N → K}

section
omit [Stencil] [ArcTheory]

def root (s : Stage) : K := K.sqrt (s.n * s.τ)

theorem root_pos (h : s.Valid) : 0 < root s :=
  K.sqrt_pos.mpr (mul_pos (num_pos _) h.frame.drift.τ_pos)

theorem song_pos (h : s.Valid) (N) : 0 < songScale s N :=
  div_pos (num_pos _) (pow_pos (root_pos h) _)

/-- Scalar factors on leaves, extracting the inverse root in
normalizing Hermite functions. -/
structure Gain (s : Stage) (f : Quire N → K) (r : Quire N → KC) : Prop where
  exact (i) : ExactPrice 0 (f i)
  eq (i) : (f i : KC) * r i = root s

namespace Gain

theorem total (b : Gain s f r) : ExactPrice 0 (∏ i, f i) := by
  induction (Finset.univ (α := Quire N)) using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; zprice []
  | insert i S hi g =>
    rw [Finset.prod_insert hi,← zero_add (0:ℝ)]
    exact (b.exact i).mul g

theorem read (b : Gain s f r) (x : KC) :
    ↑(∏ i, f i) * (↑(mon s.bandN) * ((∏ i ∈ MI.letters _, r i) * x)) =
      x / songScale s N := by
  have a : (↑(∏ i, f i) : KC) * (∏ i ∈ MI.letters _, r i) =
      (root s : KC) ^ (5+N) := by
    rw [Finset.eq_univ_of_forall MI.mem_letters,KC.ofK_prod, ← Finset.prod_mul_distrib]
    simp [b.eq, Quire]
  rw [mul_left_comm,← mul_assoc (↑(∏ i, f i) : KC),a]
  unfold songScale root
  rw [num,mon_neg,KC.ofK_div,KC.ofK_pow,KC.ofK_inv]
  simp only [div_eq_mul_inv,mul_inv_rev, inv_inv]; ring

theorem plain (b : Gain s f r) {x v : KC}
    (h : Price (s.bandN*0.2) (↑(mon s.bandN) * ((∏ i ∈ MI.letters _, r i) * x) - v)) :
    Price (s.ny 0.1) (x / songScale s N - ↑(∏ i, f i) * v) := by
  rw [← b.read,← mul_sub]
  exact (b.total.price.ofK.mul h).mono (by eprice [s.weight_pos])

theorem marked (b : Gain s f r) (sm : μ = scale s A) {x v : KC}
    (h : Price (s.bandN*0.2)
      (↑(mon s.bandN) * (μ * (∏ i ∈ MI.letters _, r i) * x) - ink s * v)) :
    Price (s.ny 0.09)
      (x / (songScale s N * A * s.n : K) - ↑(∏ i, f i) * KC.I * v) := by
  rw [mul_comm μ, mul_assoc _ μ] at h
  have d := b.total.price.ofK.mul h
  rw [mul_sub, b.read,sm] at d
  have e : ↑(scale s A) * x / songScale s N =
      token s * (x / (songScale s N * A * s.n : K)) := by
    rw [scale, KC.ofK_div, KC.ofK_mul, KC.ofK_mul, KC.ofK_mul]
    ring
  rw [e, ink, mul_assoc _ KC.I, mul_left_comm _ (↑(token s) : KC), ← mul_sub] at d
  rw [mul_assoc _ KC.I]
  have q := (token_exact s).low.ofK
  rw [← inv_mul_cancel_left₀ q.ne_zero (_ - _)]
  exact (q.inv.mul d).mono (by eprice [s.weight_pos])

end Gain
end

namespace Festival
variable [PlaneTheory] [PacketTheory] [LongTheory] [ProfileTheory]
  [RelayTheory] [Cal.ZoomTheory] [Tree.Theory]
variable [TransferTheory] [FilterTheory] [ElemTheory] [OscTheory]
  [IntegrationTheory] [SW.Theory]
variable [Chime] [Det.Resonance]

/-- Both readouts in the normalization of the symbol theorem. -/
theorem perform {R}
    (a : Festival F B y k g H T Z χ A L r μ δ u)
    (gain : Gain F.s f r) (sm : μ = scale F.s A)
    (d : Duets F R u) :
    ∃ f : K, ExactPrice 0 f ∧
      (B.Still → Price (F.s.ny 0.1)
        (B.signal g / songScale F.s N - f * ping F.s (B.score y) F.c)) ∧
      Price (F.s.ny 0.09)
        ((B.test g H - B.adjustment χ (φ F.s k y Z) * B.signal g) /
            (songScale F.s N * A * F.s.n : K) -
          f * KC.I * echo F.s R (B.score y) F.c) := by
  have w : (war : Code (Quire N)).leaves = Finset.univ := by rw [← code_univ,leaves_code]
  refine ⟨_,gain.total,fun b => ?_,?_⟩
  · have h := a.value sm d war_le_bout w (a.camp.bill b)
    rw [a.receipt.value b, F.signal, a.plan.score] at h
    exact gain.plain h
  · have h := a.value sm d le_rfl (by rw [bout,leaves_append,w]) a.camp.bill_mark
    rw [a.receipt.value_mark, F.response, a.plan.score] at h
    exact gain.marked sm h

end Festival
end

section
open ZoomCalc

/-! ### Signal by zero response -/

variable [Zoom] [Request] [Design] [Forecast] {s : Stage}

theorem twig_zero {E R : Type} [AddCommGroup E] [Module K E] [Module KC E] [Reps E R] [Arcs E]
    {ℓ d} : Twig s ℓ d (0 : K4 → E) :=
  ⟨⟨.const _, fun _ => .const _⟩, .zero, fun _ => ⟨0,fun _ => by simp⟩⟩

theorem outline_zero [Cal.ZoomTheory] : outline s 0 0 = 0 := by
  have e (X) : EE.Spot.dv (0 : Wind) X = 0 := EE.Spot.dv_const _ _
  funext X
  simp [outline,EE.Spot.lieCov,e,EE.lieCov]
  rfl

variable [Stencil] [Chime] [PlaneTheory] [ProfileTheory] [Cal.ZoomTheory]

theorem signal {N} {B : Battle (Quire N)} {y c : K} {g : Duel (Quire N)}
    (solo : s.Valid → ∀ {k L}, OkTag s k → Bud s (tag s k).ell L → Silenced s k L →
      ∃ R, Ray s (tag s k).ell L R ∧ Soloist s k L R)
    (h : B.Ordinary s y c) (b : B.Still) (hg : HardCombat s B g) :
    ∃ f : K, ExactPrice 0 f ∧ Price (s.ny 0.1)
      (B.signal g / songScale s N - f * ping s (B.score y) c) := by
  have j := h.valid.frame.plane.geometry.valid.fieldLive.L_zero
  have bud : Bud s (tag s 0).ell 0 := ⟨twig_zero,.zero,j, fun _ _ => .zero⟩
  have sil : Silenced s 0 0 := fun _ _ _ => by
    rw [Keyboard.P,Keyboard.direct,Rest.trio,couple_zero_left]; exact .zero
  obtain ⟨_,_,ok⟩ := solo h.valid ⟨.zero,.zero⟩ bud sil
  have m : B.Matches s 0 :=
    ⟨by rw [tag_zero,add_zero]; exact b, fun _ => rfl, fun _ => b⟩
  have l : Lawn s 0 0 0 :=
    ⟨⟨.zero,.zero,.zero,fun _ => .const _⟩,twig_zero,.zero,j,fun _ _ => .zero,
      fun _ _ _ => by rw [sub_self]; exact .zero⟩
  have pose : Pose s (tag s 0).ell (s.siteF y 0) 0 0 1 0 := by
    refine ⟨twig_zero,fun _ _ => .zero,.zero,fun _ => rfl,⟨.one,?_⟩,bud,?_⟩
    · exact (show Low 0 (1:K) by zprice []).mono (by eprice [s.weight_pos])
    · rw [outline_zero,smul_zero,add_zero]
      funext X; simp [Plane.siteF]
  obtain ⟨_,fee,value,_⟩ := ok h m hg l pose (by rw [sub_self]; exact fun _ _ => .zero)
  exact ⟨_,fee,value b⟩

end

section
open ZoomCalc

variable [Zoom]

open Code WF

variable [Request] [Design] [Forecast] {N : ℕ}

namespace Script

variable (F : Script N)

/-! ### Normalization -/

theorem tall (i) : Tall F.s (F.a i) :=
  ⟨_,F.shadows.apply i,F.arranged.charge i,F.arranged.action i⟩

def amp (i) := Radial.factor (F.a i).level
def gain (i) := Lift.gain F.s (F.a i)

theorem large (i) :
    Radial.Large F.s.bandN |(F.a i).q| (F.a i).level := by
  have h := F.tall i
  have e : F.s.ny (-1) = -F.s.bandN := by unfold Params.ny Params.fy Params.bandN; ring
  exact ⟨F.pos,e ▸ h.q_price.abs,e ▸ h.level_price,
    abs_pos.mpr h.q_ne,h.level_pos,(F.validReed i).int⟩

section
variable [HermiteTheory]

theorem exact (i) : ExactPrice 0 (F.amp i) :=
  ((HermiteTheory.laws _ 0 F.pos le_rfl (by linarith only [F.pos])).formula (F.large i)).unit

theorem normalize : Gain F.s F.amp (fun i => F.gain i) := by
  refine ⟨F.exact,fun i => ?_⟩
  change (F.amp i : KC) * ↑(root F.s / F.amp i) = _
  rw [← KC.ofK_mul, mul_div_cancel₀ _ (F.exact i).ne_zero]

theorem gain_price (i) : Price (-F.s.bandN) (F.gain i) :=
  ((((num_price F.s).price.mul F.valid.frame.drift.τ_price).sqrt).div (F.exact i).low).mono
    (by eprice [F.s.weight_pos])

end

/-! ### WKB on the domain -/

variable [ArcTheory]

omit [ArcTheory] in
theorem regular (i) {X} (hx : X ∈ F.D) : Beam.Regular F.p (F.w i) X := ⟨hx.1,hx.2 i⟩

theorem carrier (i b X) :
    Lift.carrier F.s (F.a i) b X = KC.phase (mon (-F.pit.N) * F.pit.phase i b X) := by
  rw [Lift.carrier,num]
  rfl

theorem chief (R i τ X) :
    ((F.plot R (ink F.s)).overture τ X).h (some i) =
      Lift.chief F.s (F.a i) (τ i) X := by
  dsimp only [plot,data,solo,Option.elim',Resonance.polar]
  rw [F.floor]; rfl

theorem solo_cell (R i τ X) :
    (F.lib R (ink F.s) τ X).cell (leg i) = Lift.chief F.s (F.a i) (τ i) X := by
  rw [lib,Plot.lib,Overture.leaf,F.chief]

theorem marker (R i τ X) :
    ((F.plot R (ink F.s)).overture τ X).w (some i) =
      token F.s • Lift.turn F.s (F.a i) R (τ i) X := by
  dsimp only [plot,data,Option.elim',ink]
  rw [mul_assoc,mul_smul_comm,KC.smul_def (token F.s)]
  rfl

theorem marked_cell (R i τ X) :
    (F.lib R (ink F.s) τ X).cell (leg i + mark) = token F.s •
      Lift.turn F.s (F.a i) R (τ i) X • Lift.chief F.s (F.a i) (τ i) X := by
  rw [lib,Plot.lib,Overture.cue_leaf,F.chief,F.marker,smul_assoc]

variable [ElemTheory]

/-- Import an exact WKB expansion at suitable scaling. -/
theorem play {i} {w : MF} {lead : Bool → MF} {fee}
    (h : Lift.Split F.s (F.a i) fee w lead)
    {t : K} {q} (c : Price q t) (hq : 0 ≤ q) (hf : 0 ≤ q + fee) :
    F.pit.ActsM {i} (t • w) (fun τ X => t • lead (τ i) X) := by
  obtain ⟨f,l,p,e⟩ := h
  refine Pit.ActsM.single i (m := fun b X => t • f b X) (fun b => ?_) ?_ ?_ ?_
  · exact RatedM.mk (.smul (.const _) ((l b).mono (fun _ hx => F.regular i hx)))
      (fun X hx => .smul (.const _) ((p b X (F.regular i hx)).1.mono
        (disc_anti (show _ ≤ F.s.bandN * 0.01 by eprice [F.s.weight_pos]))))
  · exact fun b X hx => (c.smul (p b X (F.regular i hx)).2.1).mono hf
  · intro τ X hx
    rw [← smul_sub]
    exact ((c.mono hq).smul (p (τ i) X (F.regular i hx)).2.2).mono
      (show F.s.bandN * 0.8 ≤ _ by eprice [F.s.weight_pos])
  · intro X hx
    rw [Pi.smul_apply,e X (F.regular i hx),Finset.smul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [F.carrier,smul_comm]

theorem play_one {i} {w : MF} {lead}
    (h : Lift.Split F.s (F.a i) 0 w lead) :
    F.pit.ActsM {i} w (fun τ => lead (τ i)) := by
  simpa using F.play h Price.one le_rfl (by norm_num)
end Script

/-! ### Error accounting -/

variable [Stencil] {F : Script N} {B : Battle (Quire N)}
    {y k : K} {g u : Duel (Quire N)} {H T L : MF} {Z : Wind} {χ : KC} {A : K} {δ : KC}

theorem Plan.here [PlaneTheory] (P : Plan F B y k) (i) :
    Lift.Here F.s (F.a i) :=
  ⟨P.test i,F.pay_y i,by simpa using
    (F.tall i).level_price.price.div (F.tall i).q_price.low⟩

omit [Stencil] in
theorem prefix_le (s : Stage) : prefixGap s ≤ s.fy 0.05 := by eprice [s.weight_pos]

namespace Festival
variable (a : Festival F B y k g H T Z χ A L (fun i => F.gain i) (scale F.s A) δ u)
include a

variable [HermiteTheory] [RelayTheory]

theorem leaf_gap (i) {X} (hx : X ∈ F.D) :
    Price (2*F.s.bandN) (u (leg i) X - F.gain i • wave0 F.s (F.a i) X) := by
  have h := a.plan.localLaw.wave (a.plan.ord.tuned i) (prefix_le _) (a.plan.ord.resonance i)
    X (hx.1.apply 0) (hx.1.apply 1) (hx.1.apply 3)
  rw [a.receipt.leaf,Pi.smul_apply, show (↑(F.gain i) : KC) = algebraMap K KC _ from rfl,
    IsScalarTower.algebraMap_smul, ← smul_sub, a.plan.score]
  exact ((F.gain_price i).smul h).mono (by eprice [F.s.weight_pos])

theorem gauge_gap (i) {X} (hx : X ∈ F.D) :
    Price (2*F.s.bandN) (u (leg i + mark) X -
      token F.s • (F.gain i / F.s.n) • var0 F.s k L (F.a i) X) := by
  have h := a.posed.wave (a.plan.ord.tuned i) (prefix_le _) (a.plan.ord.resonance i)
    X (hx.1.apply 0) (hx.1.apply 1) (hx.1.apply 3)
  have g := ((F.gain_price i).mul (scale_price a.pose.size)).smul h
  rw [Pi.sub_apply,Pi.smul_apply, smul_sub, smul_smul, mul_assoc, scale_eq a.pose.size] at g
  rw [a.receipt.leaf_mark, Pi.smul_apply, ← KC.ofK_mul,
    show (↑(F.gain i * _) : KC) = algebraMap K KC _ from rfl, IsScalarTower.algebraMap_smul,
    smul_smul, show token F.s * (F.gain i / F.s.n) = F.gain i * (token F.s/F.s.n) by ring,
    a.plan.score]
  exact g.mono (by eprice [F.s.weight_pos])

variable [PlaneTheory] [LiftTheory]
variable {Lstar : MF} (bud : Bud F.s (tag F.s k).ell Lstar)
    (gap : Balm (F.s.ny (F.s.v 230.20)) (L - Lstar))
include bud gap

theorem marked_gap (i) {X} (hx : X ∈ F.D) :
    Price (2*F.s.bandN) (u (leg i + mark) X -
      token F.s • (F.gain i / F.s.n) • var0 F.s k Lstar (F.a i) X) := by
  have d := (LiftTheory.bounds F.valid).var_lip a.plan.ok a.pose.bud bud
    (a.plan.here i) (a.plan.here i) gap (by rw [sub_self]; exact .zero)
    X (hx.1.apply 0) (hx.1.apply 1) (hx.1.apply 3)
  rw [← sub_add_sub_cancel _ (token F.s • (F.gain i / F.s.n) • var0 F.s k L (F.a i) X)]
  refine (a.gauge_gap i hx).add ?_
  rw [← smul_sub, ← smul_sub]
  exact ((token_exact F.s).price.smul (((F.gain_price i).div (num_price _).low).smul d)).mono
    (by eprice [F.s.weight_pos])

/-! ### Assembly -/

variable [LongTheory] [ProfileTheory]

omit bud gap [LiftTheory] [HermiteTheory] in
theorem band {I} (hi : I ≤ bout) : RatedM F.D F.s.bandN (u I) :=
  fun i j => (a.rated rfl hi i j).subset F.lot

theorem duets [ArcTheory] [ElemTheory] (R : Response)
    (h : ∀ r, F.s.TestReed r → Tall F.s r →
      Lift.Split F.s r (-(F.s.ny 0.00001))
        ((Lift.gain F.s r / F.s.n) • var0 F.s k Lstar r)
        (fun b X => Lift.turn F.s r R b X • Lift.chief F.s r b X)) :
    Duets F R u := by
  constructor
  · intro i
    simp only [F.solo_cell]
    exact (F.play_one (LiftTheory.plain F.valid _ (a.plan.test i) (F.tall i))).adjust
      (a.band ((leg_le_war i).trans war_le_bout))
      (fun _ hx => (a.leaf_gap i hx).mono F.costs)
  · intro i
    simp only [F.marked_cell]
    exact (F.play (h _ (a.plan.test i) (F.tall i)) (token_exact _).price
      (by eprice [F.s.weight_pos]) (by eprice [F.s.weight_pos])).adjust
      (a.band (add_le_add (leg_le_war i) le_rfl))
      (fun _ hx => (a.marked_gap bud gap i hx).mono F.costs)

end Festival

variable [ArcTheory] [PlaneTheory] [PacketTheory] [LongTheory] [ProfileTheory]
  [RelayTheory] [Cal.ZoomTheory] [Tree.Theory] [LiftTheory] [HermiteTheory]
  [TransferTheory] [FilterTheory] [ElemTheory] [OscTheory]
  [IntegrationTheory] [SW.Theory] [BeamTheory] [HitsTheory] [StencilLaw]
  [Chime] [Det.Resonance]

theorem response {s : Stage} {k : K} {Lstar : MF}
    (v : s.Valid) (ok : OkTag s k) (bud : Bud s (tag s k).ell Lstar)
    (h : Silenced s k Lstar) :
    ∃ R, Ray s (tag s k).ell Lstar R ∧ Soloist s k Lstar R := by
  obtain ⟨R,ray,split⟩ := LiftTheory.response v ok bud h
  refine ⟨R,ray,?_⟩
  intro N B y c g H T Z χ A L ord m hg lawn pose gap
  obtain ⟨F,rfl,rfl,P⟩ := Plan.obtain_script ord m ok
  obtain ⟨_,_,a⟩ := P.stage lawn pose hg (fun i => F.gain i) (scale F.s A)
  exact a.perform F.normalize rfl (a.duets bud gap R split)

omit [Zoom] in
theorem theory : SymbolTheory where
  songScale_pos := song_pos
  signal := signal (fun v => response v)
  response := response

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Det.Symbol.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Symbol
