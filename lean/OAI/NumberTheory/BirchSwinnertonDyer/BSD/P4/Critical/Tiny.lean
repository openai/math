module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Critical.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonMist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.PaneRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Record
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Capture

/-!
# Tiny rectangles

In the critical calculations we can ignore rectangles (even, later,
with one activated leaf) when an off-root width is tiny enough. We
only need high root widths here.

Importantly, for rectangles without activated leaves the estimate
uses only the archimedean rank calculation for panes, which precedes
critical activation.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Critical

open _root_.CategoryTheory CategoryTheory Log BSD.Bound P2 SharedCat WX

variable {C : Context} {W : WX C} (S : Stage W)

/-- Auxiliary hypothesis, discharged after critical activation. -/
@[expose] public def Arch (C : Context) : Prop :=
  ∀ X : Ribbon, X.Valid C → ∀ k l,
    (X.wide C).dimB (.infinite ratInf) k l = X.density C * max (l-k) 0

namespace Stage

/-- Full complex diagram. -/
public abbrev full := RΓ (W.XG (.clear _) S.w)

/-- Complex diagram ignoring exponentially small errors. -/
public abbrev fog (m : W.Mist) := cpost m.change S.full

private def n (a : W.α) : ℝ := Fintype.card (S.X a).coeff.ι


private lemma n_nonneg (a) : 0 ≤ S.n a := Nat.cast_nonneg _

private lemma n_ctrl : ExpLin W.b.u S.n := by
  obtain ⟨k,hk⟩ := (S.h.geo.coeff.shapes.image (fun s : Shape => (Fintype.card s : ℝ))).bddAbove
  apply (ExpLin.const _ k).of_le'
  intro a
  rw [abs_of_nonneg (S.n_nonneg a)]
  exact hk ⟨_,⟨a,rfl⟩,rfl⟩


section
variable (j : W.I) (M : W.I → W.Depth)

private def price (a : W.α) : ℝ :=
  max 1 (2 * S.n a / C.R.b * ∏ i ∈ Finset.univ.erase j, M i a / C.R.b)

private lemma price_pos (a) : 0 < S.price j M a :=
  one_pos.trans_le (le_max_left ..)

private lemma price_ctrl : ExpLin W.b.u (S.price j M) := by
  unfold price
  simp only [div_eq_mul_inv]
  apply (ExpLin.const _ _).max
  apply (((ExpLin.const _ 2).mul S.n_ctrl).mul (ExpLin.const _ C.R.b⁻¹)).mul
  induction Finset.univ.erase j using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]; exact ExpLin.const ..
  | @insert i t h ih =>
    simp only [Finset.prod_insert h]
    exact ((M i).expLin.mul (ExpLin.const _ _)).mul ih


/-- A positive tiny size chosen before seeing the actual widths,
given ceilings on the other widths. -/
public noncomputable def speck : W.Depth :=
  ⟨fun a => Real.exp (-W.b.u a) / S.price j M a, by
    apply (Lin.refl W.b.u).neg.exp.of_le'
    intro a
    rw [abs_of_pos (div_pos (Real.exp_pos _) (S.price_pos j M a))]
    exact div_le_self (Real.exp_pos _).le (le_max_left ..)⟩

public lemma speck_pos (a) : 0 < S.speck j M a :=
  div_pos (Real.exp_pos _) (S.price_pos j M a)

public lemma speck_nonneg : 0 ≤ S.speck j M :=
  fun a => (S.speck_pos j M a).le

public lemma speck_inv : ExpLin W.b.u (fun a => (S.speck j M a)⁻¹) := by
  apply ((S.price_ctrl j M).mul (Lin.refl W.b.u).exp).congr
  intro a
  change _ = (_ / _)⁻¹
  rw [inv_div,div_eq_mul_inv,← Real.exp_neg,neg_neg]

end


/-- High rectangle, with a tiny width at j. -/
public structure Thin (d : W.T) (j : W.I) (M : W.I → W.Depth) : Prop where
  flat : Flat d
  high : S.need ≤ width d S.r
  pos : ∀ i, i ≠ S.r → 0 ≤ width d i
  small : width d j ≤ S.speck j M
  caps : ∀ i, i ≠ j → width d i ≤ M i

public lemma Thin.nonneg {S : Stage W} {d j M} (h : S.Thin d j M) (i) : 0 ≤ width d i := by
  by_cases hi : i = S.r
  · exact hi ▸ S.need_nonneg.trans h.high
  · exact h.pos i hi


private lemma cheap {d j M} (h : S.Thin d j M) (a) :
    2 * S.n a * ∏ i, width d i a / C.R.b ≤ Real.exp (-W.b.u a) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  let K := 2 * S.n a / C.R.b
  have hk : 0 ≤ K := div_nonneg (by have := S.n_nonneg a; positivity) C.R.b_pos.le
  calc
    _ = width d j a * (K * ∏ i ∈ Finset.univ.erase j, width d i a / C.R.b) := by dsimp [K]; ring
    _ ≤ width d j a * S.price j M a := mul_le_mul_of_nonneg_left (le_max_of_le_right
      (mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀
          (fun i _ => div_nonneg (h.nonneg i a) C.R.b_pos.le)
          (fun i hi => div_le_div_of_nonneg_right
            (h.caps i (Finset.mem_erase.mp hi).1 a) C.R.b_pos.le)) hk))
      (h.nonneg j a)
    _ ≤ _ := (le_div_iff₀ (S.price_pos ..)).mp (h.small a)


private lemma factor (a) {i} (hi : i ≠ S.r) :
    (S.X a).factor C (W.k a i) = width S.base i a / C.R.b := by
  rw [S.width_base_apply]
  by_cases hm : W.k a i ∈ (S.X a).star.face
  · have hl : W.k a i ∈ (S.X a).leaves :=
      (S.X a).mem_leaves.mpr ⟨hm, by rw [← S.h.root]; exact (W.k a).injective.ne hi⟩
    rw [(S.X a).factor_leaf C hl,S.crit a _ hl]
  · exact (S.X a).factor_spectator C hm


private lemma volume (a) :
    (S.X a).density C * (2 * width S.base S.r a) =
      2 * S.n a * ∏ i, width S.base i a / C.R.b := by
  have sub : (S.X a).axes C ⊆ (Finset.univ.map (W.k a) : Set ℝ) := by
    intro y hy
    obtain ⟨i,rfl⟩ := S.h.axes a hy
    exact Finset.mem_map.mpr ⟨_,Finset.mem_univ i,rfl⟩
  rw [(S.X a).density_eq_prod C sub,Finset.prod_map,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ S.r),
    S.h.root,Ribbon.factor_root,one_mul,
    Finset.prod_congr rfl (fun i hi => S.factor a (Finset.mem_erase.mp hi).1),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ S.r)]
  dsimp [n]; ring


private def Priced : Prop :=
  ∀ a k l, ((S.X a).wide C).dimB (.infinite ratInf) k l =
    (S.X a).density C * max (l-k) 0


private lemma tiny_dim {j M} (h : S.Thin S.base j M) (hp : S.Priced)
    (a) (ha : ((S.X a).wide C).High 0) :
    ((S.X a).wide C).dimE 0 ≤ Real.exp (-W.b.u a) := by
  refine (Wide.dimE_le (Ribbon.isSplit _ _) (hp a) ((S.X a).floor_le_ceil _) ha).trans ?_
  apply le_trans _ (S.cheap h a)
  rw [← S.volume]
  apply mul_le_mul_of_nonneg_left _ (S.h.valid a).density_nonneg
  rw [Wide.deg_zero,Ribbon.wide_floor,Ribbon.floor]
  have hb := h.high a
  rw [need_apply,width_base_apply,S.h.root] at hb
  rw [width_base_apply,S.h.root]
  linarith


private lemma tiny_base (m : W.Mist) {j M} (h : S.Thin S.base j M)
    (hp : S.Priced) :
    Vanish (S.fog m) S.h.box.ps S.base := by
  have ha : S.h.wireBox.High 0 := by
    rw [S.high,Ctrl.deg_zero]; exact sub_nonpos.mpr h.high
  let c := S.h.records.capturesE 0 ha
  have z := m.tiny c (fun a => S.tiny_dim h hp a ((S.h.shows.high 0).mp ha a))
  have hv := Vanish.of_sections c.sound.blank.regular c.sound.conc z
  rw [WireBox.boxE_d,map_zero,add_zero] at hv
  exact hv

private lemma tiny_move (m : W.Mist) {j M d} (h : S.Thin d j M)
    (g : S.Strip d) (hp : g.move.Priced) :
    Vanish (S.fog m) S.h.box.ps d := by
  have hm : g.move.Thin g.move.base j M := by
    rw [g.base]
    exact ⟨h.flat,by rw [g.need]; exact h.high,h.pos,h.small,h.caps⟩
  have hv := g.move.tiny_base m hm hp
  rw [g.base] at hv
  exact hv


variable {S} {j : W.I} {M : W.I → W.Depth} {d : W.T}

/-- Tiny vanishing on a rectangle. -/
public lemma Thin.vanish (h : S.Thin d j M) (m : W.Mist) :
    Vanish (S.fog m) [] d :=
  let g : S.pane.Strip d := ⟨h.flat,fun _ hi => (List.not_mem_nil hi).elim,h.pos⟩
  S.pane.tiny_move m (j:=j) (M:=M)
    ⟨h.flat,S.need_pane.trans h.high,h.pos,h.small,h.caps⟩ g
    (fun a => (g.move.h.valid a).pane_arch_rank rfl)


/-- Tiny vanishing with one edge imposed (uses general archimedean
rank; for the return lemma *after* activation). -/
public lemma Thin.vanish_edge (A : Arch C) (h : S.Thin d j M) (m : W.Mist)
    {i} (hi : i ∈ S.l) (wi : width d i = S.len i) :
    Vanish (S.fog m) [S.cut i] d := by
  let p := S.singleton hi
  have g : (S.trim p).Strip d := by
    refine ⟨h.flat,fun k hk => ?_,h.pos⟩
    rw [S.trim_len p hk,List.mem_singleton.mp hk]
    exact wi
  have hm : (S.trim p).Thin d j M :=
    ⟨h.flat,(S.need_trim p).trans h.high,h.pos,h.small,h.caps⟩
  have hv := (S.trim p).tiny_move m hm g (fun a => A _ (g.move.h.valid a))
  rw [S.trim_ps] at hv
  exact hv

end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Critical
