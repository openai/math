module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Statistic
public import OAI.NumberTheory.BSD.C14.Separate.Shop
public import OAI.NumberTheory.BSD.C14.Register.API

import OAI.NumberTheory.BSD.C14.Separate.Tests
import OAI.NumberTheory.BSD.C14.Dual.Tensor
import OAI.NumberTheory.BSD.Cat.Grid.Complete

/-!
# Bundle pricing gives the abstract market

Frame choice and support do not matter on neutral inputs. This allows
testing against markers on any covering frame.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14.Separate.Shop
open ShaFiniteness Stage Obj HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] {w : Word A} {R : Frames w}
  {V : Type} [Fintype V] {s : StageLights A V}
  (σ : Shop s)
  {K L : A.Bundle} {S T : Sites A}
  (f : R.Frame K S)
  {p q : V → R.B.X}

@[expose] def post (p : V → R.B.X) : R.B.X :=
  f.lift (σ.pay K (f.unlift ∘ p))

section
omit [Fintype V]

lemma offer (hp : ∀ i, R.B.Step S (p i)) : Offer K (f.unlift ∘ p) := by
  refine ⟨f.neutral, fun i => ?_⟩
  rw [← f.simple_lift, Function.comp_apply, f.lift_unlift (hp i).supp]
  exact (hp i).simple

lemma box {x} (hx : R.B.On S x) (hb : Boxed x) : Boxed (f.unlift x) := by
  simpa only [Boxed, ← f.lift_le_lift, f.lift_anchor, f.lift_unlift hx]

lemma len_unlift {x} (hx : R.B.On S x) :
    len (f.unlift x) = len x * K.rank := by
  conv => rhs; rw [← f.lift_unlift hx, f.len_lift]
  field_simp [f.pos.ne']

lemma send_cut {x} (hx : R.B.On S x) (t : ℝ) :
    f.send (cut (f.unlift x) t) = cut x t := by
  rw [← f.cut_lift, f.lift_unlift hx]

end

lemma len_post (hp : ∀ i, R.B.Step S (p i)) :
    len (σ.post f p) = ∑ i, (s.place i).n * len (p i) := by
  rw [post, f.len_lift, σ.trace (offer f hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, len_unlift f (hp i).supp, mul_comm, ← mul_assoc,
    mul_assoc _ K.rank, mul_inv_cancel₀ f.pos.ne', mul_one]

lemma le_post (g : R.Frame L T) (h : S = T)
    (hp : ∀ i, R.B.Step S (p i)) (hq : ∀ i, R.B.Step T (q i)) (hpq : p ≤ q) :
    σ.post f p ≤ σ.post g q := by
  subst T
  refine le_iff_cut.mpr fun t => ?_
  rw [post, post, f.cut_lift, g.cut_lift, ← g.send_iso_dmap f, g.send_le_send]
  refine σ.arrow (g.iso f).hom (offer g hq) (offer f hp) (fun i x => ?_) t
  change (g.iso f).fiber.hom.dmap _ ≤ _
  rw [← g.send_le_send, g.send_iso_dmap, Function.comp_apply, Function.comp_apply,
    send_cut f (hp i).supp, send_cut g (hq i).supp]
  exact le_iff_cut.mp (hpq i) x

lemma eq_post (g : R.Frame L T) (h : S = T)
    (hp : ∀ i, R.B.Step S (p i)) :
    σ.post f p = σ.post g p := by
  subst T
  exact le_antisymm (σ.le_post f g rfl hp hp le_rfl) (σ.le_post g f rfl hp hp le_rfl)

lemma external_post (g : R.Frame L T) (d : Disjoint S T)
    (hp : ∀ i, R.B.Step S (p i)) {x} (hx : R.B.Step T x) :
    σ.post (f.tens g d) (fun i => cadd (p i) x) = cadd (σ.post f p) x := by
  have h i := ((hp i).mono (Finset.subset_union_left (s₂ := T))).cadd
    (hx.mono Finset.subset_union_right)
  symm
  apply eq_of_len_eq
  · refine le_iff_cut.mpr fun t => le_cut_of_forall_lt fun c hc =>
      (cut_cadd_le _ _ hc).trans (iSup_le fun a => ?_)
    rw [post, f.cut_lift, ← send_cut g hx.supp, ← f.tens_send g d, post, (f.tens g d).cut_lift,
      (f.tens g d).send_le_send]
    conv => rhs; rw [show c = a + (c-a) from (add_sub_cancel ..).symm]
    refine σ.external (offer f hp) (offer (f.tens g d) h) ?_ (fun i b => ?_) a
    · rw [← g.send_neutral, send_cut g hx.supp]
      exact hx.neutral _
    · rw [← (f.tens g d).send_le_send, f.tens_send, Function.comp_apply, Function.comp_apply,
        send_cut f (hp i).supp, send_cut g hx.supp, send_cut _ (h i).supp]
      exact inf_le_cut_cadd ..
  · rw [len_cadd, σ.len_post f hp, σ.len_post _ h]
    simp only [len_cadd, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, s.weight, one_mul]

lemma widen_post (g : R.Frame L T) (h : S ⊆ T) (hp : ∀ i, R.B.Step S (p i)) :
    σ.post f p = σ.post g p := by
  have a := σ.external_post f (R.frame (T \ S)) Finset.disjoint_sdiff hp (R.B.step_zero _)
  simp only [cadd_zero] at a
  rw [← a]
  apply σ.eq_post _ g (Finset.union_sdiff_of_subset h)
  exact fun i => (hp i).mono Finset.subset_union_left

private lemma pre_act {g : Gate} {e : K ≅ᵦ K} (he : f.Handles g e.fiber) (y) :
    (f.pre e).lift y = R.B.act g (f.lift y) := by
  rw [f.pre_lift]
  exact he.lift y

lemma post_act (hp : ∀ i, R.B.Step S (p i))
    {g : Gate} {I : Finset ℕ} (hg : g.On I) (hs : bits I ⊆ S) :
    σ.post f (fun i => R.B.act g (p i)) = R.B.act g (σ.post f p) := by
  obtain ⟨e,he⟩ := f.exists_handles hg hs
  have hp' i := (hp i).act hg hs
  have eq : (f.pre e).unlift ∘ (fun i => R.B.act g (p i)) = f.unlift ∘ p := by
    funext i
    apply (f.pre e).lift_injective
    rw [Function.comp_apply, Function.comp_apply, (f.pre e).lift_unlift (hp' i).supp,
      pre_act f he, f.lift_unlift (hp i).supp]
  rw [σ.eq_post f (f.pre e) rfl hp', post, eq, pre_act f he]
  rfl

lemma post_zero : σ.post f (fun _ => 0) = 0 := by
  have e : f.unlift ∘ (fun _ : V => 0) = fun _ => 0 := by
    funext i; rw [Function.comp_apply, ← f.lift_zero, f.unlift_lift]
  rw [post, e, σ.zero _ f.neutral, f.lift_zero]

/-- Pricing in the register bank. -/
def market (R : Frames w) : Market R.B V where
  lens := s.lens
  price I := σ.post (R.page I)
  supp _ := (R.page _).lift_on _
  zero I := σ.post_zero _
  mono hp hq := σ.le_post _ _ rfl hp hq
  trace hp hq c hc := by
    rw [σ.len_post _ hp, σ.len_post _ hq, ← Finset.sum_sub_distrib]
    conv => rhs; rw [← one_mul c, ← s.weight, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hc i) (s.place i).n_pos.le
  act hp _ hg := σ.post_act _ hp hg Finset.Subset.rfl
  external {I p} hp J x d hx := by
    rw [← σ.external_post (R.page I) (R.page J) (disjoint_bits.mpr d) hp hx]
    symm
    apply σ.eq_post _ _ (bits_union I J).symm
    exact fun i =>
      ((hp i).mono Finset.subset_union_left).cadd (hx.mono Finset.subset_union_right)

lemma lens : (σ.market R).lens = s.lens := by unfold market; rfl

lemma price {I : Finset ℕ} (hs : bits I ⊆ S) (hp : Input R.B I p) :
    (σ.market R).price I p = f.lift (σ.pay K (f.unlift ∘ p)) :=
  σ.widen_post _ f hs hp

lemma price_cut {I : Finset ℕ} (hs : bits I ⊆ S) (hp : Input R.B I p) (t) :
    f.back (cut ((σ.market R).price I p) t) = cut (σ.pay K (f.unlift ∘ p)) t := by
  rw [σ.price f hs hp, f.cut_lift, f.back_send]

open C07

/-! ## Marker tests -/

section Joins
variable {X Y : A.G.Obj} {ι : Type} {pkt : ι → X.DCut} {l k : ι → Y.DCut}

private lemma iSup_tens (j : ι → X.DCut) (U : Y.DCut) :
    (⨆ i, j i) ⊗ᵈ U = ⨆ i, j i ⊗ᵈ U :=
  congrArg OrderDual.toDual (Cut.iInf_cross _ _)

lemma join_mono {q : ι → X.DCut} (hp : pkt ≤ q) (h : l ≤ k) :
    testedJoin pkt l ≤ testedJoin q k :=
  iSup_mono fun i => DCut.tens_mono (hp i) (h i)


private lemma submod {m j : ι → Y.DCut} (hl : m ≤ l) (hk : m ≤ k) (hj : j ≤ l ⊔ k) :
    len (testedJoin pkt m) + len (testedJoin pkt j) ≤
      len (testedJoin pkt l) + len (testedJoin pkt k) := by
  rw [← len_val (testedJoin pkt l)]
  apply add_le_add
  · exact len_mono (le_inf (join_mono le_rfl hl) (join_mono le_rfl hk))
  refine len_mono (testedJoin_le fun i => ?_)
  have he : pkt i ⊗ᵈ (l i ⊔ k i) = pkt i ⊗ᵈ l i ⊔ pkt i ⊗ᵈ k i :=
    congrArg OrderDual.toDual (Cut.cross_inf _ _ _)
  exact (DCut.tens_mono le_rfl (hj i)).trans (he.le.trans <| sup_le_sup (le_testedJoin i) (le_testedJoin i))

private lemma gain (s : Finset ι) {c : ℝ} (h : ∀ i ∈ s, c ≤ len (l i)) :
    len (s.sup pkt) * c ≤ len (s.sup fun i => pkt i ⊗ᵈ l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    have hg := gap_anti_right (pkt i ⊗ᵈ l i)
      (show (s.sup fun i => pkt i ⊗ᵈ l i) ≤ s.sup pkt ⊗ᵈ ⊤ from
        Finset.sup_le fun j hj => DCut.tens_mono (Finset.le_sup hj) le_top)
    rw [gap_eq, ← DCut.inf_tens_inf, inf_top_eq, DCut.len_tens, DCut.len_tens,
      ← sub_mul, ← gap_eq] at hg
    have hm := (mul_le_mul_of_nonneg_left (h i (Finset.mem_insert_self ..))
      (gap_nonneg _ _)).trans hg
    rw [gap_eq_sup, sub_mul, gap_eq_sup] at hm
    exact (sub_le_sub_iff_right _).mp <|
      hm.trans (sub_le_sub_left (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) _)

private lemma lower [Finite ι] {P : ι → Prop}
    (h : (⨆ i, ⨆ (_ : P i), pkt i) = ⊤)
    {c : ℝ} (hl : ∀ i, P i → c ≤ len (l i)) :
    X.vol * c ≤ len (testedJoin pkt l) := by
  classical
  cases nonempty_fintype ι
  let s := Finset.univ.filter P
  have hs : s.sup pkt = ⊤ := by
    apply top_unique
    rw [← h]; exact iSup₂_le fun i hi => Finset.le_sup (by simp [s, hi])
  rw [← DCut.len_top, ← hs]
  exact (gain s (fun i hi => hl i (Finset.mem_filter.mp hi).2)).trans
    (len_mono (Finset.sup_le fun i _ => le_testedJoin i))

end Joins

variable {B : A.Bundle} {u : Param} {d n : ℕ} {rad err : ℝ}
    {pkt : Site u d → B.DCut} {I : Finset ℕ}

def mass (pkt : Site u d → B.DCut) (k : Site u d → R.B.L) : ℝ :=
  len (testedJoin pkt (f.back ∘ k)) / (B ⊗ᵦ K).rank

variable {l : Lighting s B u d rad}

private lemma blockBudget (l : Lighting s B u d rad)
    {G : Finset (Site u d)} {p : Site u d → V → R.B.X}
    (hp : Listed (σ.market R) I rad err G p) (he : 0 ≤ err)
    (hs : bits I ⊆ S) (i : V) (b : l.Block) :
    ∃ x : F K.DCut, Simple x ∧ Boxed x ∧ len x ≤ err * K.rank ∧
      ∀ g ∈ G, l.near i b g → f.unlift (p g i) ≤ x := by
  classical
  let T := G.filter (l.near i b)
  have ha (g) := (hp.input g i).mono hs
  by_cases ht : T.Nonempty
  · let y := T.sup' ht fun g => p g i
    have hy : R.B.Step S y := by
      apply Finset.sup'_induction
      · exact fun _ hx _ hz => hx.sup hz
      · exact fun g _ => ha g
    have hyb : Boxed y :=
      Finset.sup'_induction ht _ (fun _ hx _ hz => hx.sup hz) (fun g _ => hp.box g i)
    refine ⟨_, ?_, box f hy.supp hyb, ?_, ?_⟩
    · rw [← f.simple_lift, f.lift_unlift hy.supp]; exact hy.simple
    · rw [len_unlift f hy.supp]
      refine mul_le_mul_of_nonneg_right
        (hp.localBudget i T ht (Finset.filter_subset ..) ?_) f.pos.le
      rw [lens]
      exact fun g hg g' hg' =>
        l.close i b (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hg').2
    · intro g hg hn
      rw [← f.lift_le_lift, f.lift_unlift (ha g).supp, f.lift_unlift hy.supp]
      exact Finset.le_sup' (fun g => p g i) (Finset.mem_filter.mpr ⟨hg,hn⟩)
  · refine ⟨0, simple_zero, ?_, ?_, fun g hg hn =>
      (ht ⟨g, Finset.mem_filter.mpr ⟨hg,hn⟩⟩).elim⟩
    · rw [← anchor_zero]; exact ⟨anchor_mono (by norm_num), anchor_mono (by norm_num)⟩
    · rw [len_zero]; exact mul_nonneg he f.pos.le

private lemma back_mono {x y : R.B.L} (hx : R.B.Here S x) (hy : R.B.Here S y)
    (h : x ≤ y) : f.back x ≤ f.back y := by
  rw [← f.send_le_send, f.send_back hx, f.send_back hy]; exact h

include f in
private lemma pos (h : l.Enough n err pkt) : 0 < (B ⊗ᵦ K).rank := by
  rw [AC.Bundle.rank_tens]; exact mul_pos h.pos f.pos

private lemma mono (hs : bits I ⊆ S) (h : l.Enough n err pkt) {k k' : Site u d → R.B.L}
    (hk : HereAll R.B I k) (hk' : HereAll R.B I k') (hk'' : k ≤ k') :
    mass f pkt k ≤ mass f pkt k' :=
  div_le_div_of_nonneg_right (len_mono <| join_mono le_rfl fun g =>
    back_mono f ((hk g).mono hs) ((hk' g).mono hs) (hk'' g)) (pos f h).le

private lemma upper (h : l.Enough n err pkt) (hs : bits I ⊆ S)
    {G : Finset (Site u d)} {p : Site u d → V → R.B.X}
    (hp : Listed (σ.market R) I rad err G p) :
    area (fun t => mass f pkt (levels (σ.market R) I G p t)) ≤ err + err := by
  choose q sim bq lq near using σ.blockBudget f l hp h.lo hs
  obtain ⟨y,yl,yh,ly,dom⟩ :=
    σ.shadow l q h.neutral f.neutral h.lo h.hi sim bq lq
  have hr : rate (F (B ⊗ᵦ K).DCut) = (B ⊗ᵦ K).rank := by
    rw [rate_F, total, DCut.len_top]; rfl
  have harea := area_tail (x := y) ⟨yl,yh⟩ ((pos f h).trans_eq hr.symm)
  rw [hr] at harea
  apply le_trans _ (harea.le.trans ((div_le_iff₀ (pos f h)).mpr ly))
  refine area_mono (span_anti _ (mono f hs h) hp)
    (fun _ _ ht => div_le_div_of_nonneg_right (tail_anti y ht) (pos f h).le)
    (fun t => div_le_div_of_nonneg_right (len_mono ?_) (pos f h).le)
  refine testedJoin_le fun g => ?_
  rw [Function.comp_apply, levels]
  split
  · rename_i hg
    obtain ⟨_,J,hJ,gen⟩ := h.gen g
    rw [σ.price_cut f hs (hp.input g), hJ, iSup_tens]
    have st i := (hp.input g i).mono hs
    exact iSup_le fun j => dom g _ (offer f st)
      (fun i => box f (st i).supp (hp.box g i))
      (fun i b hn => near i b g hg hn) (J j) (gen j) t
  · rw [← f.send_bot, f.back_send, DCut.tens_bot]
    exact bot_le

/-- Marker test on any covering frame. -/
def test (hs : bits I ⊆ S) (h : l.Enough n err pkt) :
    Test (σ.market R) I u n d rad err where
  mass := mass f pkt
  mono := mono f hs h
  submod {k k'} hk hk' := by
    have kt g := (hk g).mono hs
    have kt' g := (hk' g).mono hs
    unfold mass
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right (submod ?_ ?_ ?_) (pos f h).le
    · exact fun g => back_mono f ((kt g).inf (kt' g)) (kt g) inf_le_left
    · exact fun g => back_mono f ((kt g).inf (kt' g)) (kt' g) inf_le_right
    · intro g
      rw [Function.comp_apply, Pi.sup_apply, Pi.sup_apply, Function.comp_apply, Function.comp_apply,
        ← f.send_le_send, f.send_sup, f.send_back ((kt g).sup (kt' g)), f.send_back (kt g),
        f.send_back (kt' g)]
  lower {k} hk z c hc := by
    rw [mass, le_div_iff₀ (pos f h), AC.Bundle.rank_tens, mul_left_comm]
    refine lower (h.spans z) (fun g hg => ?_)
    have ht := hc g hg
    rw [← f.send_back ((hk g).mono hs), f.len_send, ← div_eq_inv_mul, le_div_iff₀ f.pos] at ht
    exact ht
  upper := σ.upper f h hs

lemma test_mass (hs : bits I ⊆ S) (h : l.Enough n err pkt) (k) :
    (σ.test f hs h).mass k =
      len (testedJoin pkt (f.back ∘ k)) / (B ⊗ᵦ K).rank := by
  unfold test; rfl

variable {e : Separator u R.B} {a : Seed} {G : Gauge R.B}

/-- Cost of the priced cut in a target separator. -/
lemma bargain (ht : Target (σ.market R) G a e) (hs : bits e.I ⊆ S) :
    Bargain K 3 (f.back e.X) := by
  obtain ⟨p,hp,hb,t,ht',eq⟩ := ht.priced
  rw [eq, σ.price_cut f hs hp]
  have st i := (hp i).mono hs
  exact σ.cheap (offer f st) (fun i => box f (st i).supp (hb i)) _ ht'

private lemma bargain_pair (ht : Target (σ.market R) G a e)
    (hs : bits e.I ⊆ S) {g : Gate} {I : Finset ℕ} (hg : g.On I) (hs' : bits I ⊆ S)
    {T : A.Bundle} (j : B ⟶ᵦ T) {c} (hc : T.Semistable c) (hc1 : c ≤ 1) :
    Bargain (B ⊗ᵦ K) 3 (j.fiber.drange ⊗ᵈ f.back (R.B.gate g e.X)) := by
  obtain ⟨p,hp,hb,t,ht',eq⟩ := ht.priced
  rw [eq, σ.price f hs hp, ← post, ← Bank.cut_act]
  have st i := (hp i).mono hs
  have st' i := (st i).act hg hs'
  rw [← σ.post_act f st hg hs', post, f.cut_lift, f.back_send]
  exact σ.cheap_pair j hc hc1 (offer f st') (fun i => box f (st' i).supp ((hb i).act g)) _ ht'

/-- Cost of a marked span in a target separator. -/
lemma bargain_join (ht : Target (σ.market R) G a e)
    (h : l.Generated err pkt) (he : err ≤ 1)
    (x : Site u d → TapeBits → u.Γ) (hx : ∀ g, DependsOn (x g) I)
    (hs : bits (e.I ∪ I) ⊆ S) :
    Bargain (B ⊗ᵦ K) 3 (testedJoin pkt (fun g => f.back (e.translate (x g)))) := by
  refine Bargain.iSup fun g => ?_
  have on : (e.y.subGate (x g)).On (e.I ∪ I : Finset ℕ) :=
    Reg.subGate_on (fun _ h => Finset.mem_union_left _ (e.sub h))
      (fun _ _ eq => hx g fun _ h => eq _ (Finset.mem_union_right _ h))
  obtain ⟨_,J,hJ,gen⟩ := h g
  rw [hJ, iSup_tens]
  refine Bargain.iSup fun i => ?_
  obtain ⟨_,j,_,hc,hc',eq,_⟩ := gen i
  rw [← eq]
  exact σ.bargain_pair f ht ((bits_mono Finset.subset_union_left).trans hs) on hs j hc' (hc.trans he)

end OAI.NumberTheory.BSD.C14.Separate.Shop
