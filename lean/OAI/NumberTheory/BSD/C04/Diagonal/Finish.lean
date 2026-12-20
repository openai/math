module

public import OAI.NumberTheory.BSD.C04.Diagonal.Tools
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.LawSpec
public import OAI.NumberTheory.BSD.C04.B.Complete.Interp
import OAI.NumberTheory.BSD.C03.Place.Spec
import OAI.NumberTheory.BSD.C04.Panel.Stable
import OAI.NumberTheory.BSD.C04.Diagonal.Flat
import OAI.NumberTheory.BSD.C14.Dual.Rect
import OAI.NumberTheory.BSD.Cat.Grid.RectStage
import OAI.NumberTheory.BSD.C14.Dual.Sat
import OAI.NumberTheory.BSD.C14.Dual.Segment
import OAI.NumberTheory.HeckeWeil.AR.GapSum
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Diagonal span

* For a finite anchor set `qs` and extra depth `s` with `#qs * s` larger
  than the budget `c*a+w`, take the resulting join `J`. Along any high
  path the product cut (`M`) of the triangle at threshold `t` with a
  sufficiently shallow horizontal packet has limiting gap zero modulo
  `J` (apply `Cheap.anchored` to outer rectangles).
* For a fixed tile to be spanned, compare to several such `M` via
  transfer and interpolation. Collect the excess intersection even
  from a short initial segment. Deduce exact inclusion in `J`.
* Estimate gap of `J` modulo any prefix, then take limits.
-/

noncomputable section
set_option autoImplicit false

open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj
open scoped Topology OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.Diagonal

variable {S : ArithSys} {E : Geo} {a w : ℝ}

/-! ## Prefix charging -/

section
variable (A B : S.A.Bundle)

private lemma specialize_prod (kit : ToolKit S) (v : S.A.Place) {t}
    {x x' : A.DCut} {y y' : B.DCut}
    (l : v.dspec t A x ≤ v.dspec t A x')
    (r : v.dspec t B y ≤ v.dspec t B y') :
    v.dspec t (A ⊗ᵦ B) (x ⊗ᵈ y) ≤ v.dspec t (A ⊗ᵦ B) (x' ⊗ᵈ y') := by
  have h := kit.tensor_span v (le_refl t) A B (u := fun _ : Unit => x') (w := fun _ => y')
    (fun _ => l) ((inf_le_left.trans r).trans (le_iSup_of_le () le_rfl))
  rw [v.drange_shorterL _ (A ⊗ᵦ B), v.first_of_ge le_rfl, inf_top_eq, iSup_const] at h
  exact h

private lemma prefix_charge (v : S.A.Place) {t s : ℝ} (hs : 0 ≤ s) (h : s ≤ t)
    {x J : A.DCut} {k : ℕ} {M : Fin k → A.DCut}
    (span : v.dspec t A x ⊓ (v.shorterL h A.obj).drange ≤ ⨆ i, v.dspec t A (M i)) :
    Charge v A x J (s * gap x J - t * ∑ i, gap (M i) J) := by
  refine ⟨s, ?_⟩
  rw [excess, max_eq_left hs, sub_le_sub_iff_left,
    ← v.dcomap_shorterL_dspec h _ J, ← Hom.gap_dmap, v.dmap_shorterL_dspec]
  refine (gap_mono_left span _).trans ?_
  rw [← Finset.sup_univ_eq_iSup, Finset.mul_sum]
  exact (gap_sup_sum ..).trans (Finset.sum_le_sum fun i _ => by
    simpa only [max_eq_left (hs.trans h)] using v.gap_dspec_le t A (M i) J)

end

/-- A fixed gap vanishes, by collecting interpolation gains.
Here `m` is the high path generating the contacts (with base `m.P`
as fixed label), and `M` gives moving auxiliary cuts. -/
private lemma return_step (kit : ToolKit S) (A : S.A.Bundle)
    (m : March E) {C : Climate E} (hp : C.Holds m.P) (hm : ∀ n, C.Holds (m.pt n))
    {δ D : ℝ} (hd : 0 < δ) (hD : δ ≤ D)
    {x J : A.DCut} (gx : A.DGood x) (gj : A.DGood J) {k : ℕ} (M : ℕ → Fin k → A.DCut)
    (lim : ∀ i, Tendsto (fun n => gap (M n i) J) High.U (𝓝 0))
    (span : ∀ (v : C.Site) n, 0 < v.L (m.pt n) m.P →
      let L := v.L (m.pt n) m.P
      let u := v.place S
      ∀ (h : δ*L ≤ D*L),
        u.dspec (D*L) A x ⊓ (u.shorterL h A.obj).drange ≤
          ⨆ i, u.dspec (D*L) A (M n i)) :
    x ≤ J := by
  let z n := δ * gap x J - D * ∑ i, gap (M n i) J
  have gains (n) (v : C.Site) : Charge (v.place S) A x J (v.L (m.pt n) m.P * z n) := by
    rcases (v.nonneg (m.pt n) m.P).eq_or_lt with e|l
    · exact .nonpos (by rw [← e, zero_mul])
    rw [show v.L (m.pt n) m.P * z n = δ*v.L (m.pt n) m.P * gap x J -
      D*v.L (m.pt n) m.P * ∑ i, gap (M n i) J by cash only]
    exact prefix_charge A (v.place S) (mul_nonneg hd.le l.le)
      (mul_le_mul_of_nonneg_right hD l.le) (span v n l _)
  have tz : Tendsto z High.U (𝓝 (δ * gap x J)) := by
    simpa only [Finset.sum_const_zero, mul_zero, sub_zero] using
      ((tendsto_finsetSum _ (fun i _ => lim i)).const_mul D).const_sub (δ * gap x J)
  have le : m.H * (δ * gap x J) ≤ 0 := by
    refine le_of_tendsto_of_tendsto' ((m.against hm hp).mul tz)
      (negligible (A.fee x + A.fee J - A.fee (x ⊔ J) - A.fee (x ⊓ J))) (fun n => ?_)
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (scale_nonneg n)
    rw [le_sub_iff_add_le, le_sub_iff_add_le]
    exact kit.collect _ _ gx gj (weighted (hm n) hp _) (gains n)
  exact gap_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right le m.H_pos) hd) (gap_nonneg ..))

/-! ## Anchors -/

/-- Extra input for horizontal palette: triangle is packet; interpolation
on every climate (i.e. every good prime; no extra weather needed). -/
private structure Horizontal (Y : Palette S E w 1 1 1) : Prop where
  tri : Y.tri = Y.pkt
  interp {C : Climate E} (v : C.Site)
    {P : Algebraic E} {k : ℕ} {Q : Fin k → Algebraic E}
    (hp : C.Holds P) (hq : ∀ i, C.Holds (Q i))
    {L : ℝ} (hL : 0 < L) (hpq : ∀ i, v.L P (Q i) = L)
    (hqq : Pairwise fun i j => v.L (Q i) (Q j) = L)
    {z D e : ℝ} (hz : z ∈ Set.Ioc 0 w) (he : e ∈ Set.Ioc 0 w)
    (hlt : z < D) (hD : D < k * e) (h : (D-z)*L ≤ D*L) :
    (v.place S).dspec (D*L) Y.bundle (Y.pkt P z) ⊓
      ((v.place S).shorterL h Y.bundle.obj).drange ≤
        ⨆ i, (v.place S).dspec (D*L) Y.bundle (Y.pkt (Q i) e)

variable {b c h : ℝ} {X : Palette S E a b c h} {Y : Palette S E w 1 1 1}

private structure Anchor (X : Palette S E a b c h) (Y : Palette S E w 1 1 1) where
  kit : ToolKit S
  cheap {u} (hu : u ∈ Set.Icc 0 h) (d) :
    Cheap X.bundle (c*a) (fun P => X.age u ⊓ X.pkt P d)
  density {u} (hu : u ∈ Set.Icc 0 h) :
    len (X.age u) = X.bundle.rank * (u / h)
  horizontal : Horizontal Y
  t : ℝ
  qs : Finset (Algebraic E)
  s : ℝ
  e : ℝ
  e_pos : 0 < e
  e_lt : e < s
  s_le : s ≤ w
  many : c*a+w < qs.card * (s-e)

namespace Anchor

variable (o : Anchor X Y) (m : March E)

private def t' := o.t + o.s/b

private lemma s_pos : 0 < o.s := o.e_pos.trans o.e_lt

private def J : (X.bundle ⊗ᵦ Y.bundle).DCut :=
  o.qs.sup fun Q => X.tri Q o.t' ⊗ᵈ Y.pkt Q o.s

private def M (P : Algebraic E) : (X.bundle ⊗ᵦ Y.bundle).DCut :=
  X.tri P o.t ⊗ᵈ Y.pkt P o.e

private lemma gj : (X.bundle ⊗ᵦ Y.bundle).DGood o.J :=
  (X.bundle ⊗ᵦ Y.bundle).dgood_finset_sup fun _ _ =>
    o.kit.good_tensor _ _ (X.good_tri ..) (Y.pkt_good ..)

private def Fades (x : ℕ → X.bundle.DCut) : Prop :=
  Tendsto (fun n => gap (x n ⊗ᵈ Y.pkt (m.pt n) o.e) o.J) High.U (𝓝 0)

private lemma outer {u} (hu : u ∈ Set.Icc 0 h) :
    o.Fades m (fun n => X.age u ⊓ X.pkt (m.pt n) (o.t-(u-o.e/b))) := by
  have hy := (Y.flat_of_equal (Y.paid o.kit) rfl).cheap o.e
  rw [one_mul] at hy
  obtain ⟨C,ok,hm,hq,sep⟩ := m.separated (X.usually.and Y.usually) o.qs
  refine ((o.cheap hu _).tensor o.kit hy).anchored o.kit m _ (sub_pos.mpr o.e_lt)
    o.many o.gj hm hq sep ?_
  intro v P hp Q mem hc
  let inc : X.tri Q o.t' ⊗ᵈ Y.pkt Q o.s ≤ o.J := Finset.le_sup (f := fun Q =>
    X.tri Q o.t' ⊗ᵈ Y.pkt Q o.s) mem
  refine le_trans ?_ ((v.place S).dspec_mono _ _ inc)
  refine specialize_prod _ _ o.kit _ ?_ ?_
  · refine ((v.place S).dspec_mono _ _ (X.into_tri (t := o.t+o.e/b) P hu (by cash only))).trans
      (X.transfer (fun v => (ok v).1) v hp (hq Q mem) hc
        (by unfold t'; exact add_lt_add_right ((div_lt_div_iff_of_pos_right X.b_pos).mpr o.e_lt) _)
        (by unfold t'; field_simp [X.b_pos.ne']; ring))
  · rw [← o.horizontal.tri]
    exact Y.transfer (fun v => (ok v).2) v hp (hq Q mem) hc o.e_lt (mul_one _).symm

private lemma fades_down {x y} (h : x ≤ y) (hy : o.Fades m y) : o.Fades m x :=
  squeeze_zero (fun _ => gap_nonneg ..)
    (fun n => gap_mono_left
      ((X.bundle.fiber.rect Y.bundle.fiber).dual.box_mono (h n) le_rfl) _) hy

private lemma fades_zero : o.Fades m ⊥ := by
  suffices zero : ∀ y : Y.bundle.DCut, (⊥ : X.bundle.DCut) ⊗ᵈ y = ⊥ by
    simp only [Fades, Pi.bot_apply, zero, gap_eq_zero.mpr (bot_le (a := o.J))]
    exact tendsto_const_nhds
  exact (X.bundle.fiber.rect Y.bundle.fiber).dual.box_bot_left

private lemma fades_sup {x y} (hx : o.Fades m x) (hy : o.Fades m y) :
    o.Fades m (x ⊔ y) := by
  unfold Fades at *
  have both := hx.add hy
  rw [add_zero] at both
  refine squeeze_zero (fun _ => gap_nonneg ..) (fun n => ?_) both
  have eq (z : Y.bundle.DCut) : (x n ⊔ y n) ⊗ᵈ z = x n ⊗ᵈ z ⊔ y n ⊗ᵈ z :=
    (X.bundle.fiber.rect Y.bundle.fiber).dual.box_sup_left ..
  rw [Pi.sup_apply, eq]
  exact (gap_mono (le_refl _) (sup_le (le_refl o.J) le_rfl)).trans (gap_sup_le ..)

private lemma high :
    Tendsto (fun n => gap (o.M (m.pt n)) o.J) High.U (𝓝 0) := by
  let : IsModularLattice (ℕ → X.bundle.DCut) := modularPi
  exact of_rect (o.Fades m) (o.fades_down m) (o.fades_sup m) (o.fades_zero m)
    X.h_pos.le (div_pos o.e_pos X.b_pos)
    (f := fun u _ => X.age u) (g := fun u n => X.pkt (m.pt n) (o.t-u))
    (fun _ _ _ _ l _ => X.mono_age l)
    (fun _ _ l n => X.pkt_mono (m.pt n) (sub_le_sub_left l o.t))
    (funext fun _ => X.age_zero) (funext fun _ => X.age_h)
    (τ := fun n => X.tri (m.pt n) o.t)
    (fun _ hu _ => X.tri_le _ _ hu) (fun _ hu => o.outer m hu)

/-! ## Return to a fixed label -/

private lemma fixed {u d z} (hu : u ∈ Set.Icc 0 h) (hz : z ∈ Set.Ioc 0 w)
    (ht : u+d+z/b < o.t) :
    (X.age u ⊓ X.pkt m.P d) ⊗ᵈ Y.pkt m.P z ≤ o.J := by
  let D := (o.t-(u+d))*b
  have hlt : z < D := (div_lt_iff₀ X.b_pos).mp (lt_sub_iff_add_lt'.mpr ht)
  obtain ⟨k,hk⟩ := exists_nat_gt (D/o.e)
  obtain ⟨q,C,ok,hp,hm,hq,pairs⟩ := m.interpolate X.usually k
  have gx := o.kit.good_tensor _ _ ((X.good_age u).inf (X.pkt_good m.P d)) (Y.pkt_good m.P z)
  refine return_step o.kit _ m hp hm (sub_pos.mpr hlt) (sub_le_self D hz.1.le) gx o.gj
    (fun n i => o.M ((q i).pt n)) (fun i => o.high (q i)) ?_
  intro v n hL L _ h
  obtain ⟨pair,pairwise⟩ := pairs v n hL
  unfold M
  refine o.kit.tensor_span _ h _ _ ?_ (o.horizontal.interp v hp (fun i => hq i n) hL pair pairwise
    hz ⟨o.e_pos, o.e_lt.le.trans o.s_le⟩ hlt ((div_lt_iff₀ o.e_pos).mp hk) h)
  intro i
  refine ((v.place S).dspec_mono _ _ (X.into_tri m.P hu le_rfl)).trans
    (X.transfer ok v hp (hq i n) (by rwa [pair i])
      (lt_trans (lt_add_of_pos_right _ (div_pos hz.1 X.b_pos)) ht)
      (by rw [pair i]; cash only))

private lemma span (P) {u d z} (hu : u ∈ Set.Icc 0 h) (ht : u+d+z/b < o.t) :
    (X.age u ⊓ X.pkt P d) ⊗ᵈ Y.pkt P z ≤ o.J := by
  obtain ⟨m,rfl⟩ := March.exists_base P
  rcases le_or_gt z 0 with hz|hz
  · rw [Y.pkt_bot m.P hz]
    exact ((X.bundle.fiber.rect Y.bundle.fiber).dual.box_bot_right _).trans_le bot_le
  rcases le_total z w with h|h
  · exact o.fixed m hu ⟨hz,h⟩ ht
  rw [Y.pkt_top m.P h, ← Y.pkt_top m.P le_rfl]
  exact o.fixed m hu ⟨Y.a_pos, le_rfl⟩
    ((add_le_add le_rfl (div_le_div_of_nonneg_right h X.b_pos.le)).trans_lt ht)

/-! ## Final estimate -/

private lemma estimate {u} (hu : u ∈ Set.Icc 0 h) :
    gap o.J (X.age u ⊗ᵈ (⊤ : Y.bundle.DCut)) ≤
      X.k / h * ((o.t'-u)⁺^2 - (o.t'-h)⁺^2) / 2 * (Y.k * (o.qs.card * o.s)) := by
  rw [mul_left_comm Y.k, mul_left_comm _ (o.qs.card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
  refine (gap_sup_sum ..).trans (Finset.sum_le_sum fun Q _ => ?_)
  let R := (X.bundle.fiber.rect Y.bundle.fiber).dual
  let x := X.tri Q o.t'
  let y := Y.pkt Q o.s
  have g : gap (x ⊗ᵈ y) (X.age u ⊗ᵈ (⊤ : Y.bundle.DCut)) ≤ gap x (X.age u) * len y :=
    (gap_anti_right _ (R.box_mono le_rfl (le_top (a := y)))).trans_eq (R.gap_box_left ..)
  refine g.trans ?_
  rw [← Y.len_pkt Q ⟨o.s_pos.le,o.s_le⟩]
  exact mul_le_mul_of_nonneg_right (X.gap_tri o.density _ _ hu) (DCut.len_nonneg y)

end Anchor

private def rhs (X : Palette S E a b c h) (Y : Palette S E w 1 1 1)
    (t u s r : ℝ) : ℝ :=
  X.k / h * (((t+s/b)-u)⁺^2 - ((t+s/b)-h)⁺^2) / 2 * (Y.k * r)

private lemma last {z t u : ℝ}
    (test : ∀ (n : ℕ) (s e : ℝ), 0 < e → e < s → s ≤ w → c*a+w < n*(s-e) →
      z ≤ rhs X Y t u s (n*s)) :
    z ≤ rhs X Y t u 0 (c*a+w) := by
  let r (n : ℕ) := c*a+w + 2/n
  let s (n : ℕ) := r n / n
  have tr : Tendsto r atTop (𝓝 (c*a+w)) :=
    add_zero (c*a+w) ▸ tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have ts : Tendsto s atTop (𝓝 0) := tr.div_atTop tendsto_natCast_atTop_atTop
  have lim (d : ℝ) : Tendsto (fun n => ((t+s n/b)-d)⁺^2) atTop (𝓝 (((t+0/b)-d)⁺^2)) :=
    ((((ts.div_const b).const_add t).sub_const d).max tendsto_const_nhds).pow 2
  have lim' : Tendsto (fun n => rhs X Y t u (s n) (r n)) atTop (𝓝 (rhs X Y t u 0 (c*a+w))) :=
    ((((lim u).sub (lim h)).const_mul _).div_const 2).mul (tr.const_mul _)
  apply ge_of_tendsto lim'
  filter_upwards [eventually_gt_atTop 0, ts.eventually (gt_mem_nhds Y.a_pos)] with n hn hsmall
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have g := one_div_pos.mpr hn'
  have lt : 1 / (n : ℝ) < r n := by cash only [mul_pos X.c_pos X.a_pos, Y.a_pos, g] unfold [r]
  have eq : n * s n = r n := mul_div_cancel₀ _ hn'.ne'
  rw [← eq]
  refine test n (s n) _ (div_pos g hn') ((div_lt_div_iff_of_pos_right hn').mpr lt) hsmall.le ?_
  rw [mul_sub, eq, mul_div_cancel₀ _ hn'.ne']
  cash only [g] unfold [r]

/-- The diagonal bound for an arbitrary horizontal palette as above. -/
private theorem finish (kit : ToolKit S) (V : Vertical S E a)
    (hor : Horizontal Y) (B : Box) :
    Bound B a w (V.box B).age (V.box B).pkt Y.pkt := by
  intro t u hu ι I q hq
  have eq : rhs (V.box B) Y t u 0 (B.band.upper*a+w) =
      (V.box B).bundle.rank * Y.bundle.rank * bound B a w t u := by
    simp only [rhs, bound, Palette.k, zero_div, add_zero]
    ring
  refine (last ?_).trans_eq eq
  intro n s e he hlt hs many
  let := alg_infinite E
  obtain ⟨qs,rfl⟩ := Infinite.exists_subset_card_eq (Algebraic E) n
  let o : Anchor (V.box B) Y :=
    ⟨kit, V.cheap kit B, V.len_age B, hor, t, qs, s, e, he, hlt, hs, many⟩
  exact (gap_mono_left (Finset.sup_le fun i hi =>
    o.span _ (hq i hi).1 (hq i hi).2.2.2) _).trans (o.estimate hu)

end OAI.NumberTheory.BSD.Diagonal

/-! ## Horizontal palette and conclusion -/

namespace OAI.NumberTheory.BSD.Diagonal

section
open Horiz
variable (S : ArithSys) (E : Geo) {w : ℚ} (hw : 0 < w)

private abbrev jetPkt (w : ℚ) (P : Algebraic E) := pkt S.coord E w P

private def dummy (B : S.A.Bundle) (u : ℝ) : B.DCut := if 0 < u then ⊤ else ⊥

variable [PktAPI]

include hw in
private lemma spec_jet (v : S.A.Place) (t : ℝ) (P : Algebraic E) (d) :
    v.dspec t (Z S.coord w) (jetPkt S E w P d) =
      v.dsp t (Z S.coord w) (jetPkt S E w P d) := by
  unfold AC.Place.dspec AC.Place.specL
  rw [v.spec_eq_sp t (pkt_dgood S.coord hw P.2 d).good]
  rfl

variable [InterpAPI]

include hw in
private lemma jet_local {F : Amb} [NumberField F] {p : Nat.Primes}
    (good : E.Good p) (v : Spot F (some p)) :
    LocalInfo S v 1 (Z S.coord w) (dummy S _) (jetPkt S E w) (jetPkt S E w) where
  rigid _ _ _ _ := by unfold dummy; split <;> simp
  transfer {_ _} hp hq hc {t t'} _ ht := by
    dsimp only
    rw [mul_one, spec_jet S E hw, spec_jet S E hw]
    have h := pkt_contact S.coord hw good v hp hq hc rfl t (sub_pos.mpr ht)
    rw [add_sub_cancel] at h
    exact h

variable [PktLawAPI]

private def jetPalette : Palette S E w 1 1 1 where
  b_pos := zero_lt_one
  b_le_c := le_rfl
  h_pos := zero_lt_one
  bundle := Z S.coord w
  panel := algPanel S.coord E hw
  width := rfl
  age := dummy S _
  tri := jetPkt S E w
  good_age u := by unfold dummy; split <;> simp
  good_pkt P := pkt_dgood S.coord hw P.2
  good_tri P := pkt_dgood S.coord hw P.2
  mono_age := by
    intro u v h
    unfold dummy
    split
    · rename_i hu; rw [ite_eq_left (hu.trans_le h)]
    · exact bot_le
  age_zero := by simp [dummy]
  age_h := by simp [dummy]
  stable u := by unfold dummy; split <;> simp
  mono_tri P := pkt_mono S.coord hw P.2
  le_tri P _ {_} hu := inf_le_right.trans (pkt_mono S.coord hw P.2 (sub_le_self _ hu.1))
  tri_le P t {u} hu := by
    rcases hu.1.eq_or_lt with e|h
    · subst u; rw [sub_zero]; exact le_sup_right
    · rw [dummy, ite_eq_left h, top_sup_eq]; exact le_top
  locals _ _ _ := (cofinite_good E).mono fun _ h => jet_local S E hw h
  fee _ _ _ {d} hd := by
    refine ⟨d * (AG.jetCost E * logBall w d), fun P _ => ?_⟩
    refine (pkt_fee_le S.coord hw P.2 hd.1.le hd.2.le).trans_eq ?_
    change _ = _ * len (pkt S.coord E w P d) + _
    rw [pkt_len S.coord hw P.2 d, min_eq_left hd.2.le, max_eq_left hd.1.le]
    cash only

private lemma horizontal : Horizontal (jetPalette S E hw) where
  tri := rfl
  interp {_} v {P _ Q} hp hq {_} hl hpq hqq {z D e} hz he hlt hD h := by
    change (v.place S).dspec _ (Z S.coord w) (jetPkt S E w P z) ⊓ _ ≤
      ⨆ i, (v.place S).dspec _ (Z S.coord w) (jetPkt S E w (Q i) e)
    simp_rw [spec_jet S E hw, ← Finset.sup_univ_eq_iSup]
    exact pkt_interp S.coord hw v.good v.2 _ hp hq hl hpq hqq hz.1 he.1 hz.2 he.2 hlt hD h

end

public theorem criterion [Foundations] [Horiz.PktAPI] [Horiz.PktLawAPI] [Horiz.InterpAPI] :
    Criterion where
  bound {_ _ _} V {_} hw := by
    have h := finish (Foundations.tools _) V (horizontal _ _ hw)
    exact h

end OAI.NumberTheory.BSD.Diagonal
