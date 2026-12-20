module
public import OAI.NumberTheory.BSD.C13.Amplify.API
public import OAI.NumberTheory.BSD.C13.Amplify.Lift
public import OAI.NumberTheory.BSD.C13.Light.Scalar
public import OAI.NumberTheory.BSD.C13.Mixed.Leading
import OAI.NumberTheory.BSD.C13.Frame.Good
import OAI.NumberTheory.BSD.AG.Widths.Add
import OAI.NumberTheory.BSD.AG.Widths.Scale

set_option autoImplicit false
@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.HeckeWeil.AR
open scoped ComplexOrder
open OAI.NumberTheory.RankCircuits.EC (Geo)

attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

namespace OAI.NumberTheory.BSD.C13.Amplify
variable {E : Geo} {I : Scope} {S : Split I} {A : AC}
    {F : BLex (widthChart E I) A}

def breadth (F : BLex (widthChart E I) A) (N : Screen F.gen) : Width → ℝ :=
  fun W => len (N W)

def value (F : BLex (widthChart E I) A) (N : Screen F.gen) : Width → ℝ :=
  fun W => (F.eval W).price (N W)

structure Fair (S : Split I) (F : BLex (widthChart E I) A) (N : Screen F.gen) : Prop where
  clear : Clear F N
  steady : Steady F.gen N
  blind : S.Blind (breadth F N)

structure Kit (L : Light S F) : Prop where
  mul : Multiplies F.gen
  exactRow {H R U V} (h : MarkPair E H) : EStep I H → F.Good R →
    U = R+H → V = U+H → RowExact F h R U V
  formula (n : F.RCut) {H V} (h : MarkPair E H) :
    EStep I H → GoodWidthIn I V →
    len (lifts F n h V) = 2 * n.len (V-H) - n.len (V-H-H)
  onto (n : F.RCut) {H W} (h : MarkPair E H) : EStep I H → n.Good W →
    lifts F n h (W+H+H) = n.eval (W+H+H)
  stepLe {U D} (f : MarkPair E D)
    {X : (F.gen.eval U).Cut} {Y : (F.gen.eval (U+D)).Cut} :
    GoodWidthIn I U → EStep I D →
    (F.gen.act U (U+D) f.s).map X ≤ Y → (F.gen.act U (U+D) f.t).map X ≤ Y →
    len X ≤ len Y
  stepCall (n : F.RCut) {U V K} (f : MarkPair E K) {Y : (F.gen.eval V).Cut} :
    GoodWidthIn I U → EStep I K → V = U+K →
    (F.eval V).Good Y → Y ≤ n.eval V →
    (F.gen.act U V f.s).map (n.eval U) ≤ Y → (F.gen.act U V f.t).map (n.eval U) ≤ Y →
    (F.eval U).D.callBetween (n.eval U) ⊤ 0 ≤ (F.eval V).D.callBetween Y ⊤ 0
  blind (n : F.RCut) : S.Blind n.len
  convex (n : F.RCut) : WideConvex I n.len
  secant {f g} : WideConvex I g → S.Blind g → WideMono I f →
    WideMono I (fun W => g W - f W) → S.Blind f
  twist (N X : Screen F.gen) : Fair S F N → Fair S F X → (∀ W, X W ≤ N W) →
    ∀ {W T}, S.pos W → GoodWidthIn S.u T →
    ∀ {c}, (∀ i j, c ≤ L.lamp.g ((L.mesh i).point j) T) →
      c * (len (N W) - len (X W)) ≤
        (value F N (W+T) - value F X (W+T)) - (value F N W - value F X W)
  mixed (n : F.RCut) (T : Width) :
    (∀ W, S.inTail T W → n.Good W) → S.HasFlatLeading T n.degree

lemma step_pair [MarkAPI] (E : Geo) {H} (h : EStep I H) :
    Nonempty (MarkPair E H) := by
  obtain ⟨_,_,hx,hq,rfl⟩ := h
  exact MarkPair.row E hx.1 hq.le

variable {L : Light S F} (k : Kit L)

namespace Kit
include k

lemma fair (n : F.RCut) : Fair S F n.eval :=
  ⟨clear F n, steady n.toCut, k.blind n⟩

lemma mono [MarkAPI] {X : Screen F.gen} (hx : Steady F.gen X) :
    WideMono I (breadth F X) := by
  intro U D hu hd
  obtain ⟨f⟩ := step_pair E hd
  refine k.stepLe f hu hd (hx hu (hu.add hd.good) _ ?_) (hx hu (hu.add hd.good) _ ?_)
  · rw [add_sub_cancel_left]; exact f.s_mem
  · rw [add_sub_cancel_left]; exact f.t_mem

/-- Column membership on unrestricted twists. -/
lemma cancel {D} (f : MarkPair E D) (h : EStep S.u D)
    {X : Screen F.gen} (hx : Fair S F X) (U) (hu : GoodWidthIn I U)
    (x : F.gen.eval U)
    (hs : F.gen.act U (U+D) f.s x ∈ X (U+D))
    (ht : F.gen.act U (U+D) f.t x ∈ X (U+D)) : x ∈ X U := by
  let Y := (F.gen.act U (U+D) f.s).comap (X (U+D)) ⊓
    (F.gen.act U (U+D) f.t).comap (X (U+D))
  have hd := h.mono S.u_sub
  have v := hu.add hd.good
  have incl : X U ≤ Y := fun _ hy =>
    ⟨hx.steady.mem hu v f.s_mem (add_sub_cancel_left ..) hy,
      hx.steady.mem hu v f.t_mem (add_sub_cancel_left ..) hy⟩
  have low : len Y ≤ len (X (U+D)) :=
    k.stepLe f hu hd (Obj.Hom.map_le.mpr fun _ hy => hy.1) (Obj.Hom.map_le.mpr fun _ hy => hy.2)
  have mm : S.mm (U+D) = S.mm U := by rw [map_add, S.mm_of_u h.good.2, add_zero]
  rw [eq_of_len_eq incl ((len_mono incl).antisymm (low.trans_eq (hx.blind v hu mm)))]
  exact ⟨hs,ht⟩

variable (n : F.RCut) {H : Width} (h : MarkPair E H)

lemma fair_lifts (hh : EStep I H) : Fair S F (lifts F n h) := by
  refine ⟨clear_lifts F n h, steady_span k.mul (k.fair n).steady hh.good h, ?_⟩
  intro U V hu hv eq
  have sub {W} (hw : GoodWidthIn I W) := hw.sub hh.good
  have e1 : S.mm (U-H) = S.mm (V-H) := by rw [map_sub, map_sub, eq]
  have e2 : S.mm (U-H-H) = S.mm (V-H-H) := by simp only [map_sub, eq]
  rw [breadth, breadth, k.formula n h hh hu, k.formula n h hh hv,
      k.blind n (sub hu) (sub hv) e1, k.blind n (sub (sub hu)) (sub (sub hv)) e2]

/-- Blindness by a secant comparison. -/
lemma fair_liftable [MarkAPI] (hh : EStep I H) {J e} (hj : EStep I J)
    (he : e ∈ marks E J) : Fair S F (liftable F n h J e) := by
  have sn := (k.fair n).steady
  have su := (k.fair_lifts n h hh).steady
  have sx := steady_room k.mul sn su hj.good he
  refine ⟨clear_liftable F n h J e, sx, ?_⟩
  let y := wing F.gen n.eval (lifts F n h) J e
  let g (W : Width) := n.len (W+J-H)
  have valid {W} (hw : GoodWidthIn I W) := (hw.add hj.good).sub hh.good
  have cv : WideConvex I g := by
    intro W D hw hd
    unfold g
    rw [show W+D+J-H = W+J-H+D by abel, show W+D+D+J-H = W+J-H+D+D by abel]
    exact k.convex n (valid hw) hd
  have bl : S.Blind g := by
    intro U V hu hv eq
    exact k.blind n (valid hu) (valid hv) (by simp only [map_sub, map_add, eq])
  apply k.secant ((k.convex n).add (cv.add cv)) ((k.blind n).add (bl.add bl)) (k.mono sx)
  have cost {W} (hw : GoodWidthIn I W) :
      n.len W + (g W + g W) - breadth F (room F.gen n.eval (lifts F n h) J e) W =
        breadth F y (W+J) + n.len (W+J-H-H) := by
    rw [add_sub_right_comm]
    change defect F.gen n.eval (lifts F n h) J e W + _ = _
    rw [defect_wing, k.formula n h hh (hw.add hj.good), two_mul]
    change breadth F y (W+J) - ((g W + g W) - _) + _ = _
    abel
  intro U D hu hd
  dsimp only
  rw [cost hu, cost (hu.add hd.good), show U+D+J-H-H = U+J-H-H+D by abel,
      show U+D+J = U+J+D by abel]
  exact add_le_add
    (k.mono (steady_wing k.mul sn su hj.good he) (hu.add hj.good) hd)
    (k.mono sn ((valid hu).sub hh.good) hd)

lemma rankLoss_blind [MarkAPI] (hh : EStep I H) {J e} (hj : EStep I J)
    (he : e ∈ marks E J) : S.Blind (rankLoss F n h J e) :=
  (k.fair n).blind.sub (k.fair_liftable n h hh hj he).blind

end Kit

variable {ι : Type} {P : Pairs S ι} {T : Width} {α γ : ℚ} {ν r : ℝ}
variable (b : Base P T α γ ν r L)
include b
namespace Base

lemma pos {W} (hw : S.inTail T W) : S.pos W :=
  hw.pos_of_nn (base_nonneg b.threshold b.vert b.horiz)

lemma good_tail {W} (hw : S.inTail T W) : F.Good W :=
  b.good W (b.pos hw)

include k

lemma rank_center (a c) (hw : S.inTail T (P.center a c 0)) (t) :
    (F.eval (P.center a c t)).rank = r * S.vol (P.coef a c) := by
  rw [← b.rank _ _ hw]
  have e := k.blind ⊤ (P.good_center a c t) (P.good_center a c 0) (by simp)
  rw [BLex.RCut.len_top, BLex.RCut.len_top] at e
  exact e

lemma rank_pos (a c) (hw : S.inTail T (P.center a c 0)) (t) :
    0 < (F.eval (P.center a c t)).rank := by
  rw [b.rank_center k a c hw t]
  exact mul_pos b.factor (S.pos_diag_iff.mp (by simpa using b.pos hw)).vol_pos

omit k in
lemma energy (s : Step ι ν α γ) (p : ℚ) (i j) :
    (p:ℝ)^2 * s.energy ≤ L.lamp.g ((L.mesh i).point j) (p^2 • s.C P) := by
  rw [map_rat_smul, Rat.smul_def, Rat.cast_pow]
  refine mul_le_mul_of_nonneg_left (s.C_energy P _ ?_ ?_) (sq_nonneg _)
  · rw [b.lam, Lamp.g_outer_lam]
    exact b.lower i j
  · exact L.lamp.g_outer_ref _ (b.refs _)

variable {σ : Type} [Fintype σ] (cuts : σ → F.RCut)
variable (hf : ∀ i, Fresh P T (cuts i))

include hf

lemma bounded_cap {H} (hh : EStep I H) (a c) (hw : S.inTail T (P.center a c 0)) :
    ∃ z, ∀ t, cap F cuts H (P.center a c t) ≤ z := by
  refine allowance_bounded (b.call _ _ hw) (b.conserved _ _ hw)
    (fun i _ => (hf i).conserved _ _ hw) hw ?_
  intro i _ X Y xt yt e
  have mix := k.mixed (cuts i) T (hf i).good
  rw [mix.degree_second (b.pos xt) xt hh, mix.degree_second (b.pos yt) yt hh, e]

variable (s : Step ι ν α γ) (h : MarkPair E (s.H P))
variable (n : F.RCut)
variable (hne : n = BLex.RCut.meet cuts)
variable (hc : ∀ a c, S.inTail T (P.center a c 0) → P.Conserved a c n.degree)
variable [MarkAPI]

include hne hc

lemma bound :
    ∃ z, ∀ p : ℚ, ∀ e ∈ marks E (s.J P p),
      (p:ℝ)^2 * s.energy * rankLoss F n h (s.J P p) e (s.L P s.x s.w p) ≤ z := by
  have hh := s.step_H P
  refine s.loss_bound b.threshold (priceLoss := priceLoss F n h)
    (call := fun W => (F.eval W).call 0)
    (b.bounded_cap k cuts hf hh) hc b.call ?_ ?_ ?_
  · intro J _ e _ W R _ rt eq
    exact price_upper F n h cuts hne (k.exactRow h hh (b.good_tail rt) rfl rfl)
      (fun i => k.onto _ h hh ((hf i).good R rt)) eq e
  · intros; exact price_lower ..
  · intro J hj e he W wt p
    exact k.twist n.eval _ (k.fair n) (k.fair_liftable n h hh hj he)
      (fun _ => room_le ..) (b.pos wt)
      ((s.good_C P).qsmul S.allDiv_u (p^2)) (b.energy s p)

variable [MarkRR]

lemma lifting :
    ∃ f : MarkPair E (s.K P), ∀ e, f.Uses e →
      rankLoss F n h (s.K P) e (s.raw P s.x s.w) ≤ 0 := by
  have hh := s.step_H P
  refine s.loss_small (b.bound k cuts hf s h n hne hc) ?_ ?_
  · intro J hj e he W W' hw hw' eq
    exact k.rankLoss_blind n h hh hj he hw hw' eq
  · intro K D J hk hd hj f g j fac e he W hw
    have fair := k.fair_lifts n h hh
    exact defect_factor k.mul fair.steady hk.good (hd.mono S.u_sub).good hj.good
      fac (k.cancel g hd fair) he hw

lemma binary :
    fee F n (s.raw P s.x s.w) ≤ 2 * fee F n (s.raw P s.y s.z) := by
  have hh := s.step_H P
  have t0 := s.tail_raw b.threshold s.hb s.hz
  have t2 := s.tail_raw b.threshold s.hx s.hz
  have e1 := sub_eq_iff_eq_add.mp (s.raw_y_sub_H P s.z)
  have e2 := sub_eq_iff_eq_add.mp (s.raw_x_sub_H P s.z)
  have eK := (s.raw_add_K P).symm
  obtain ⟨h⟩ := step_pair E hh
  obtain ⟨f, hf⟩ := b.lifting k cuts hf s h n hne hc
  refine fee_le F n h e2 (k.exactRow h hh (b.good_tail t0) e1 e2)
    (b.slopes _ _ t0) (b.slopes _ _ t2) ?_
  exact k.stepCall n f (s.good_raw ..) (s.step_K P) eK
    (clear_lifts F n h _) (span_le n.toCut h _)
    (maps_lifts F n h eK (hf _ (.inl rfl))) (maps_lifts F n h eK (hf _ (.inr rfl)))

theorem core [Fintype ι] {a c a' c' : ℚ} (gain : Gain (Fintype.card ι) ν a c a' c')
    (va : (α:ℝ) < min (a:ℝ) (c/ν)) (vc : γ < c) (t) :
    fee F n (site P a c t) / (F.eval (site P a c t)).rank ≤
      2 * (fee F n (site P a' c' 0) / (F.eval (site P a' c' 0)).rank) := by
  refine gain_center b.threshold (fee := fee F n) (len := fun W => (F.eval W).rank)
    b.vert b.horiz b.freq (fun s => b.binary k cuts hf s n hne hc) ?_
    (fun _ _ ht => fee_nonneg F n (b.slopes _ _ ht))
    b.factor.le (b.rank_center k) gain va vc t
  intro a c ht t
  rw [fee, fee, hc _ _ ht t]
  exact congrArg (· - _) (b.conserved _ _ ht t)

end Base

end OAI.NumberTheory.BSD.C13.Amplify
