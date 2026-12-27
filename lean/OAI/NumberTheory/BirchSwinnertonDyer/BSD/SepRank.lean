module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Slack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LegUnpin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.SoundG.Repr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RankProof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Solid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.QuoteCalc

/-!
# Rank bound for a single leg or pin

Detect by further pin slots on every remaining axis. With large
enough mass, lower_slack gives injectivity. On the resulting
full box we can use the rank *formula*, after restricting to
one point where the budget is bounded and there is an integral
box to compare with sensors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD
open Log

namespace P2.Realization
open P3.Vol

variable (R : Realization)

abbrev rankAQ : Rank R.AQ :=
  Lat.rankOf R.W.actAQ R.W_dim R.W.actAQ_injective

variable {m n : Type} [Fintype m] [Fintype n]

lemma rankAQ_aAQ (x : Matrix m n R.A) :
    R.rankAQ.mat (x.map R.W.aAQ) = R.rankA.mat x := by
  rw [rankAQ, Lat.rankOf_mat, rankA_mat]
  rfl

lemma rankAQ_raw {x y : Raw R.A} (f : x ⟶ y) :
    R.rankAQ.raw ((Raw.baseChange R.W.aAQ).map f) = R.rankA.raw f :=
  R.rankAQ_aAQ f.matrix

lemma rankAQ_id (x : Raw R.A) :
    R.rankAQ.raw (𝟙 ((Raw.baseChange R.W.aAQ).obj x)) = R.rankA.raw (𝟙 x) :=
  R.rankAQ_aAQ x.proj

end P2.Realization

namespace P4.WX
open P2 SharedCat LegTwist _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

private lemma sz_le {R : Type*} [Ring R] (r : Rank R)
    {x y : Raw R} {f : x ⟶ y} (s : SplitMono f) :
    r.raw (𝟙 x) ≤ r.raw (𝟙 y) := by
  rw [← s.id]
  refine (r.raw_comp_le_left ..).trans ?_
  simpa using r.raw_comp_le_right f (𝟙 y)

private lemma sz_iso {R : Type*} [Ring R] (r : Rank R)
    {x y : Raw R} (e : x ≅ y) : r.raw (𝟙 x) = r.raw (𝟙 y) :=
  le_antisymm (sz_le r (f := e.hom) ⟨e.inv, e.hom_inv_id⟩)
    (sz_le r (f := e.inv) ⟨e.hom, e.inv_hom_id⟩)

variable {C : Context} {W : WX C}
local notation "g" => Glass.rat C.R

private lemma rank_solid {x : W.Box} (hs : x.Solid) (hx : x.Sound)
    (s : W.Probe) (hn : s.n ≠ 0)
    {c : ℝ} (hp : Sense.Pruning (s.cuts W.dial x.ps) ∅ c)
    {u : W.vpG g} (r : RepBy (x.secG g) u) :
    C.R.rankAQ.vp (𝟙 u) s.i = Fintype.card (x.w s.i).ι * c / C.R.b ^ Fintype.card W.I := by
  obtain ⟨v, ⟨t⟩⟩ := RepBy.exists_repBy hx.repr
  have e := (VP.eval s.i).mapIso (r.cmp ((t.change ((g).pushVP W)).pre (x.pushSec g).symm))
  exact (sz_iso _ e).trans ((C.R.rankAQ_id _).trans
      (Box.rank_full hs s hn hp (t.change (VP.eval s.i))))

/-- Full-box AQ rank by pruning. -/
lemma Box.rank_full_rat {x : W.Box} (hw : W.Valid x.w) (hf : W.Forest true x.ps)
    (hl : x.ps.length = Nat.card W.I)
    (s : W.Probe) (hn : s.n ≠ 0)
    {c : ℝ} (hp : Sense.Pruning (s.cuts W.dial x.ps) ∅ c)
    {u : W.vpG g} (r : RepBy (x.secG g) u) :
    C.R.rankAQ.vp (𝟙 u) s.i = Fintype.card (x.w s.i).ι * c / C.R.b ^ Fintype.card W.I := by
  let V := W.spot s.i
  let t : W.Step V := W.spotStep s.i
  let y := t.box x
  let z : V.Probe := Sonde.mk () s.p s.n
  have hw' : V.Valid y.w := t.valid hw
  have hf' : V.Forest true y.ps := Forest.step t hf
  have hl' : y.ps.length = Nat.card V.I := (List.length_map _).trans hl
  have a := V.loose_bounded (.clear _) (Budget.bounded_finite (ι := Unit) _)
  have hq := rank_solid (x := y) (a.solid hw' hf') (a.soundG_of_length hw' hf' hl')
    z hn (c := c)
  have hcard : y.w z.i = x.w s.i := WW.reaxis_id _
  have hcuts : z.cuts V.dial y.ps = s.cuts W.dial x.ps := by
    change List.map _ (x.ps.map _) = _
    rw [List.map_map]
    have h (d) : (t.tm d).eval z.i = d.eval s.i := (t.tm_eval d z.i).trans (inflate_refl ..)
    refine List.map_congr_left fun p _ => Subtype.ext (congrArg (STw.ofTT s.p) ?_)
    change (t.tm.lin p.val).eval z.i = p.val.eval s.i
    have e := congrArg (fun d => d.eval z.i) (t.tm.add 0 p.val)
    simpa only [zero_add, eval_add, h, eval_zero] using e.symm
  exact (hq (hcuts.symm ▸ hp) ((r.change (t.pullG g)).pre
      (t.secIso (W.loose_rat.blankG hw hf) (V.loose_rat.blankG hw' hf') (t.match_box x)).symm)).trans
    (by rw [hcard]; rfl)

namespace Catch

variable {w : W.α → Wrd W.I} (hw : W.Valid w)
    (d : W.T) (i : W.I) (m : Cut W.T) (hm : Mark true i m) (p : W.I → Cut W.P)

private def Paid : Prop :=
  ∀ j : W.I, Loose.Slack (W.margins hw d.leg j) (mass (p j).val - d.twist.width j)

private theorem buy : ∃ p, Paid hw d p := by
  refine (@Classical.skolem _ (fun _ : W.I => Cut W.P) (fun j q => Loose.Slack (W.margins hw d.leg j) (mass q.val - d.twist.width j))).mp ?_
  intro j
  obtain ⟨x, hx, h⟩ := exists_ge_ge (0 : Ctrl W.b.u ℝ)
    (W.margins hw d.leg j + Ctrl.const _ 1 + d.twist.width j)
  let q : Cut W.P := ⟨x • Ctrl.const W.b.u Pole.H,
    fun t _ => mul_nonneg (hx t) (Pole.H_nonneg _)⟩
  have e : mass q.val = x := by
    ext t
    change (x t • Pole.H).width = _
    rw [Pole.width_smul, Pole.width_H, mul_one]
  exact ⟨q, by rw [e]; exact ⟨1, one_pos, le_sub_iff_add_le.mpr h⟩⟩

private def net (j : W.I) : Cut W.T :=
  if j = i then m else pinCut j (p j)

include hm
private theorem tag (j : W.I) : Mark true j (net i m p j) := by
  unfold net
  split
  · subst j; exact hm
  · exact .pin _

private theorem rooted {js : List W.I} (hn : js.Nodup) :
    W.Rooted true (js.map (net i m p)) js := by
  refine ⟨0, ?_⟩
  conv_rhs => rw [← List.map_id js]
  exact .of_map _ id _ (by simpa) (fun _ _ => .mark (tag _ _ hm ..))

private theorem away (js : List W.I) (j : W.I) (h : j ∉ js) :
    Away (js.map (net i m p)) j := by
  induction js with
  | nil => exact .nil
  | cons k js ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.map_cons, net]
    split
    · subst k
      cases hm
      · exact (ih h.2).pin h.1 _
      · exact (ih h.2).legCut h.1 _
    · exact (ih h.2).pin h.1 _

private abbrev box (w : W.α → Wrd W.I) (js : List W.I) : W.Box :=
  ⟨⟨w, js.map (net i m p)⟩, d⟩

private theorem detect (hp : Paid hw d p) (js : List W.I) (hn : (js ++ [i]).Nodup) :
    ∃ f : (Γ (QSlot (W.XG g w) [m])).obj d ⟶
      (box d i m p w (js ++ [i])).secG g, Mono f := by
  induction js with
  | nil =>
    change ∃ f : _ ⟶ (Γ (QSlot (W.XG g w) [net i m p i])).obj d, Mono f
    rw [net, ite_eq_left rfl]
    exact ⟨𝟙 _, inferInstance⟩
  | cons j js ih =>
    rw [List.cons_append] at hn
    obtain ⟨hne, hn'⟩ := List.nodup_cons.mp hn
    have r := rooted i m hm p hn'
    have r' := rooted i m hm p hn
    have reg := W.loose_rat.regular hw r'.forest
    rw [List.map_cons] at reg
    let hd := reg.head.exact_sections d
    have mm := hd.mono_iff.mpr

    have low := Γ_zero_iff.mpr (W.loose_rat.lower_slack hw r
      (d - (net i m p j).val) (away i m hm p _ j hne) hne (by
        have h : j ≠ i := by rintro rfl; exact hne (by simp)
        rw [net, ite_eq_right h]
        simpa using hp j))
    obtain ⟨f, hf⟩ := ih hn'
    exact ⟨_, mono_comp' hf (mm (low.eq_of_src _ _))⟩

omit hm

private def fee (s : W.Probe) := Sense.Pruning.charge i ((s.tw W.dial).cut m)

private theorem fee_pin (s : W.Probe) (q : Cut W.P) :
    fee i (pinCut i q) s = mass q.val s.i := by
  rw [fee, tw_pinCut, STw.ordPin_apply, Sense.Pruning.charge_pin]
  simp

private theorem mark_charge (s : W.Probe) (j : W.I) :
    Sense.Pruning.charge j ((s.tw W.dial).cut (net i m p j)) =
      if j = i then fee i m s else (mass (p j).val) s.i := by
  unfold net
  split
  · subst j; rfl
  · exact fee_pin ..

private def mult (a : W.α) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, mass (p j).val a

include hm in
private theorem pruning (s : W.Probe) (js : List W.I) (hn : js.Nodup)
    (hf : ∀ j, j ∈ js) :
    Sense.Pruning (s.cuts W.dial (js.map (net i m p))) ∅
      (mult i p s.i * fee i m s) := by
  have h := Sense.Pruning.box js hn (s := ∅) (by simp [hf])
    ((s.tw W.dial).cut ∘ net i m p)
    (fun _ _ => (W.tw_forestMap s true).mark (tag _ _ hm ..))
  rw [Sonde.cuts, List.map_map]
  rw [Finset.compl_empty, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)] at h
  simp only [Function.comp_apply, mark_charge, ↓reduceIte] at h
  rw [mult, ← Finset.prod_congr rfl (fun j h => ite_eq_right (Finset.mem_erase.mp h).1)]
  exact h

private theorem expense : ExpLin W.b.u (mult i p) := by
  unfold mult
  generalize Finset.univ.erase i = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const ..
  | @insert j s h ih =>
    simp only [Finset.prod_insert h]
    exact .mul (mass (p j).val).controlled ih

include hw in
private theorem card_cost :
    ExpLin W.b.u (fun a => (Fintype.card (w a).ι : ℝ)) := by
  obtain ⟨N, h⟩ := hw.ctrl.card_le
  exact (ExpLin.const _ (N : ℝ)).of_le' (fun a => by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast h a)

include hw in
private theorem uniform :
    ∃ z, ExpLin W.b.u z ∧ ∀ m : Cut W.T, Mark true i m → ∀ {u : W.vpG g},
      RepBy ((Γ (QSlot (W.XG g w) [m])).obj d) u → ∀ s : W.Probe, s.n ≠ 0 →
      C.R.rankAQ.vp (𝟙 u) s.i ≤ z s.i * fee i m s := by
  obtain ⟨p, hp⟩ := buy hw d
  refine ⟨_, ((card_cost hw).mul (expense i p)).div_const (C.R.b ^ Fintype.card W.I), ?_⟩
  intro m hm u r
  let js := (Finset.univ.erase i).toList
  have hf (j) : j ∈ js ++ [i] := by simp [js, em']
  have hn : (js ++ [i]).Nodup := by simp [js, List.nodup_append, Finset.nodup_toList]

  let x := box d i m p w (js ++ [i])
  have fx : W.Forest true x.ps := (rooted i m hm p hn).forest
  have lx : x.ps.length = Nat.card W.I := (List.length_map _).trans (by
    rw [← List.toFinset_card_of_nodup hn,
      show (js ++ [i]).toFinset = Finset.univ by ext; simp only [List.mem_toFinset, hf, Finset.mem_univ],
      Finset.card_univ, Nat.card_eq_fintype_card])
  have sx : x.SoundG g := W.loose_rat.soundG_of_length hw fx lx
  obtain ⟨v, ⟨t⟩⟩ := RepBy.exists_repBy sx.repr
  obtain ⟨f, hf'⟩ := detect hw d i m hm p hp js hn
  obtain ⟨⟨k⟩⟩ := (r.rel_send t f).mono.mp hf'
  intro s hs
  let a := s.i
  have h : C.R.rankAQ.vp (𝟙 u) a ≤ C.R.rankAQ.vp (𝟙 v) a :=
    sz_le _ (k.map (VP.eval a))
  rw [div_mul_eq_mul_div, mul_assoc]
  exact h.trans_eq (Box.rank_full_rat hw fx lx s hs
    (pruning i m hm p s _ hn hf) t)

private def test (a : W.α) : W.Probe := Sonde.mk a ⟨2, Nat.prime_two⟩ 1

variable (leg : Cut W.L)
include hw in
/-- Single leg width gives section-rank upper bound, at any twist
where the sections are represented. -/
theorem bound {u : W.vpG g}
    (r : RepBy ((Γ (QSlot (W.XG g w) [legCut i leg])).obj d) u) :
    ∃ z, ExpLin W.b.u z ∧ ∀ a,
      C.R.rankAQ.vp (𝟙 u) a ≤ z a * (leg.val a).charge := by
  obtain ⟨z,hz,b⟩ := uniform hw d i
  refine ⟨z,hz,fun a => ?_⟩
  have k := b _ (.leg _ rfl) r (test a) (one_ne_zero' ℕ)
  rw [fee, tw_legCut, Sense.Pruning.charge_leg] at k
  exact k

include hw in
/-- Single pin width bound analogous to `bound`,
with factor uniform in the pin. -/
theorem bound_pin :
    ∃ z, ExpLin W.b.u z ∧ ∀ p : Cut W.P, ∀ {u : W.vpG g},
      RepBy ((Γ (QSlot (W.XG g w) [pinCut i p])).obj d) u → ∀ a,
      C.R.rankAQ.vp (𝟙 u) a ≤ z a * mass p.val a := by
  obtain ⟨z,hz,b⟩ := uniform hw d i
  refine ⟨z,hz,fun p _ r a => ?_⟩
  have k := b _ (.pin _) r (test a) (one_ne_zero' ℕ)
  rw [fee_pin] at k
  exact k

end Catch

end P4.WX
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
