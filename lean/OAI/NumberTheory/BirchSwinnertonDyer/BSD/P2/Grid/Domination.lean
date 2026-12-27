module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Winter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Transfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Upgrade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Pack

/-!
# Local domination by counting positions

Also valid after intertwining, when wires map onto wires. This
gives exact image on all expressions.

Use literal lists of full charge at a reference level, certified
at every strictly weaker threshold. Single out a class of rows on
which this applies to all pair differences. For rational w near 1,
take shares w/n (n the factorial). They map very small input wires
into an expression level close to the reference threshold.
The auxiliary-place packing bound with width w²/n now gives the result.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Subobject Filter Topology

namespace BSD.P2.Grid

open SharedCat Ops _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Homogeneous
open scoped NNRat

section

private lemma pigeon {I A C : Type} [Fintype I] (x : I → A) (z : I → C) :
    ∃ u : Finset I, Set.InjOn x u ∧ (∀ i ∈ u, ∀ j ∈ u, z i = z j) ∧
      (Set.range x).ncard ≤ (Set.range z).ncard * u.card := by
  classical
  obtain h|h := isEmpty_or_nonempty I
  · exact ⟨∅, by simp [show Set.range x = ∅ by ext; simp]⟩
  choose f hf using (fun a : Set.range x ↦ a.prop)
  let v := Finset.univ.image f
  have hv : Set.InjOn x v := by
    intro i hi j hj he
    obtain ⟨a,-,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b,-,rfl⟩ := Finset.mem_image.mp hj
    rw [hf,hf] at he
    exact congrArg f (Subtype.ext he)
  have ev : x '' v = Set.range x := Set.Subset.antisymm (Set.image_subset_range ..)
    (fun a ha ↦ ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ _),hf ⟨a,ha⟩⟩)
  let u k := v.filter (fun i ↦ z i = k)
  let s := (Set.finite_range z).toFinset
  obtain ⟨k,-,hk⟩ := s.exists_max_image (fun k ↦ (u k).card) (by simp [s])
  refine ⟨u k,hv.mono (Finset.filter_subset ..),
    fun _ hi _ hj ↦ (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm, ?_⟩
  rw [← ev,hv.ncard_image,Set.ncard_coe_finset,Set.ncard_eq_toFinset_card _ (Set.finite_range z)]
  have sum := Finset.sum_card_fiberwise_eq_card_filter v s z
  rw [Finset.filter_true_of_mem (fun i _ ↦ by simp [s])] at sum
  change v.card ≤ s.card * _
  rw [← sum]
  simpa using Finset.sum_le_sum hk

private lemma harvest {σ : Scale} {J : Index} {A : ℕ → Type}
    (x : ∀ n, J n → A n)
    {P : Pair J → Prop} (h : ∀ᶠ r in pairs σ J, P r) :
    ∃ u : ∀ n, Finset (J n), rate σ (fun n ↦ (u n).card) = cost σ x ∧
      ∀ᶠ n in σ.f, Set.InjOn (x n) ↑(u n) ∧
        ∀ i ∈ u n, ∀ j ∈ u n, P ⟨n,i,j⟩ := by
  obtain ⟨_,z,hz,h⟩ := eventually_pairs.mp h
  choose u inj eq hc using fun n ↦ pigeon (x n) (z n)
  refine ⟨u,le_antisymm (rate_mono (Eventually.of_forall ?_)) ?_,
    h.mono (fun n hn ↦ ⟨inj n,fun i hi j hj ↦ hn i j (eq n i hi j hj)⟩)⟩
  · intro n
    dsimp only
    rw [← Set.ncard_coe_finset,← (inj n).ncard_image]
    exact Set.ncard_le_ncard (Set.image_subset_range ..) (Set.finite_range _)
  · refine (rate_mono (Eventually.of_forall hc)).trans ((rate_mul_le σ _ _).trans ?_)
    change cost σ z + _ ≤ _
    rw [hz,zero_add]

end

namespace Engine

variable {K : Type} [Fintype K] {F : Level} {pens : K → Pencil}
  {B : Scene F pens} {p : Pole}

universe v u

open Chassis

variable {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C] {X : C} (G : Engine pens X)

section
variable [SubobjectComplete C] {Y : C}

/-- Length of projected cut is continuous. -/
lemma continuous_weight (R : Roof X) (f : X ⟶ Y) :
    Continuous (fun U : UnderRoof R ↦ rsize (push f U.cut)) := by
  let S : Roof Y := ⟨push f R.cut,roof_push f R.finite⟩
  have h : MapsTo f R.cut S.cut := by exact le_rfl
  refine (continuous_size.comp ((continuous_push (R.restrict S h)).comp
    R.isometryEquiv.continuous)).congr ?_
  intro U
  change size (push (R.restrict S h) (R.equiv U)) = _
  rw [← S.size_equiv_symm,UnderRoof.size_eq,R.cut_push,R.equiv.symm_apply_apply]
end

variable [DecidableEq K] [SubobjectComplete C] [SubobjectUpper C]
  [Length.Complete (LengthInf.Fin C)]

variable (l : Low p) {G} {w : ℚ} {c z : ℝ} {e : Term (Atom F pens p)}

private lemma target {n} {x : B.Row n} (h : G.Stamp e x c z)
    (hw : w ∈ Set.Ioo 0 1) :
    (G.T (B.sec n x) (w / mag n)).act
      (G.W (p + (-(w*c)) • Pole.H) ((1-w) • B.a)) ≤
      ((e.eval (G.view l B.a)).level ((1-(w:ℝ)) * low e + w*z)).cut := by
  let m : ℚ≥0 := ⟨w,hw.1.le⟩
  have eq : (w:ℝ) = m := Rat.cast_nnratCast m
  rw [eq]
  exact redeem l (m := m) B.wide hw.2.le le_rfl (h m)

section
variable {Y : C} {G' : Engine pens Y} {f : X ⟶ Y}
  (hf : G.Link G' f 0 0) (epi : ∀ q a, push f (G.W q a) = G'.W q a)
include hf epi

private lemma count {n} {α : Type} [Finite α] {x : α → B.Row n}
    (hw : w ∈ Set.Ioo 0 1) (inj : Function.Injective x)
    (hn : ∀ i j, B.Natural (x i - x j) ∧ G.Stamp e (x i - x j) c z)
    {L : Site F pens} (ht : L.S.Touch p 0) (hd : ∀ k, (L.A k).d ∣ B.deg n k)
    (hwid : L.S.mass * (((w^2 / mag n : ℚ) : ℝ) * L.S.step)
      ≤ (p + (-(w*c)) • Pole.H).width)
    (ha : ∀ k, w^2 / mag n ≤ ((1-w) • B.a) k) :
    G'.density * ((w:ℝ)^2)^(Fintype.card K + 1) * (Real.log (Nat.card α) / B.σ.s n)
      ≤ rsize (push f (((e.eval (G.view l B.a)).level ((1-(w:ℝ)) * low e + w*z)).cut)) := by
  have hm := mag_pos n
  have hr : w^2 / mag n < w / mag n :=
    (div_lt_div_iff_of_pos_right hm).mpr (by nlinarith [hw.1,hw.2])
  refine le_trans ?_ (G'.pack L inj hd
    (fun i j ↦ (hn i j).1.entire)
    (fun i j ↦ (hn i j).1.level)
    (by positivity) hr (l.add (.arch _)) (ht.add_H _) hwid ha
    (roof_push f ((e.eval (G.view l B.a)).level _).finite)
    (fun i j ↦ by
      have valid := Valid.of (Canvas.pure_inflate _ _ _) (hn i j).1.entire
      rw [Op.act, ← epi, ← push_comp, ← hf.comm valid (div_nonneg hw.1.le hm.le), push_comp]
      exact push_mono f (target l (hn i j).2 hw)))
  rw [Scene.σ,Canvas.scale_s,show B.canvas.c = 1 by rfl,mul_one,
    show B.canvas.F = F by rfl,Nat.card_eq_fintype_card (α := K),
    Rat.cast_div,Rat.cast_pow,cast_mag,div_pow]
  exact le_of_eq (by ring)

omit hf epi in
private lemma shares (u : Factorial) :
    ∃ v : ℕ → ℚ, Tendsto (fun n ↦ (v n:ℝ)) u.f (𝓝 1) ∧
      ∀ᶠ n in u.f, v n ∈ Set.Ioo 0 1 ∧ root n ≤ (1 - (v n:ℝ)) * mag n ∧
        (1 - (v n:ℝ)) * mag n ≤ 2 * root n := by
  choose v hv using fun n ↦ exists_rat_btwn
    (show 1 - 2 / root n < 1 - 1 / root n by gcongr; exact root_pos n; norm_num)
  have h (c : ℝ) : Tendsto (fun n ↦ 1-c/root n) u.f (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := 1)).sub
      ((tendsto_const_nhds (x := c)).div_atTop (root_top u))
  have lim := tendsto_of_tendsto_of_tendsto_of_le_of_le (h 2) (h 1)
    (fun n ↦ (hv n).1.le) (fun n ↦ (hv n).2.le)
  refine ⟨v, lim, ?_⟩
  filter_upwards [lim.eventually (lt_mem_nhds zero_lt_one)] with n hn
  have hp := root_pos n
  rw [← Real.mul_self_sqrt (Rat.cast_nonneg.mpr (mag_pos n).le), ← root, ← mul_assoc]
  refine ⟨⟨by exact_mod_cast hn, ?_⟩, ?_, ?_⟩
  · exact_mod_cast (hv n).2.trans (sub_lt_self _ (by positivity))
  · exact le_mul_of_one_le_left hp.le ((div_le_iff₀ hp).mp (by linarith [(hv n).2]))
  · exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp (by linarith [(hv n).1])) hp.le

/-- Local domination after projection. -/
theorem domination_push (hp : 0 < p.width) (e : Term (Atom F pens p)) (t : ℝ) :
    G'.density * size ((e.eval B.pattern).level t) ≤
      rsize (push f ((e.eval (G.view l B.a)).level t).cut) := by
  let v := e.eval (G.view l B.a)
  have hv : Tendsto (fun s : Set.Iio t ↦ v.level s.val) atTop (𝓝 (v.level t)) := by
    rw [v.left]
    rw [iInf_subtype' (p := (· < t))]
    exact tendsto_atTop_iInf fun _ _ h ↦ v.antitone h
  apply ge_of_tendsto' (((continuous_weight _ f).tendsto _).comp hv)
  intro s
  obtain ⟨z,hs,hz⟩ := exists_between (show s.val < t from s.prop)

  obtain ⟨w,hw,win⟩ := shares B.u
  have hr := ((((tendsto_const_nhds (x := 1)).sub hw).mul_const (low e)).add (hw.mul_const z))
  rw [sub_self,zero_mul,one_mul,zero_add] at hr
  obtain ⟨L,hL⟩ := B.auxiliary p
  obtain ⟨J,v,hin,hcharge⟩ := exists_charge ((e.eval B.pattern).level t)
  obtain ⟨x,hx,rfl⟩ := B.surj v
  obtain ⟨u,hu,hn⟩ := harvest x (hx.exact.and (G.transfer hp.le e hz (half_pos hp) hx hin))
  have eq := (hu.trans hx.charge.symm).trans hcharge
  have lim := tendsto_rate_real (eq.trans_ne ENNReal.ofReal_ne_top)
  rw [eq,ENNReal.toReal_ofReal (size_nonneg _)] at lim

  have hl := ((((hw.pow 2).pow (Fintype.card K+1)).const_mul G'.density).mul lim)
  rw [one_pow,one_pow,mul_one] at hl
  have pay := (root_top B.u).atTop_mul_const' (half_pos hp)
  have side : ∀ᶠ n in B.u.f, ∀ k, 1 ≤ root n * B.a k :=
    eventually_all.mpr fun k ↦
      ((root_top B.u).atTop_mul_const' (B.wide.side_pos k)).eventually (eventually_ge_atTop 1)
  refine le_of_tendsto hl ?_
  filter_upwards [hr.eventually_const_le hs,win,B.eventually_dvd L,hn,side,
    pay.eventually (eventually_ge_atTop (L.S.mass * L.S.step))]
    with n hn ⟨win,wid,_⟩ dvd he side pay
  rw [show (u n).card = Nat.card ↥(u n) by simp]
  have hi : (w n:ℝ) ≤ 1 := by exact_mod_cast win.2.le
  have ws := pow_le_one₀ (Rat.cast_nonneg.mpr win.1.le) hi (n := 2)
  have mpos : 0 < (mag n:ℝ) := by exact_mod_cast mag_pos n
  refine (count (x := fun i : u n ↦ x n i) l hf epi win he.1.injective
    (fun i j ↦ ⟨B.natural (he.2 _ i.prop _ j.prop).1, (he.2 _ i.prop _ j.prop).2⟩)
    hL dvd ?_ ?_).trans
    (rsize_mono (push_mono _ (UnderRoof.le_iff.mp (v.antitone hn))) (roof_push f (v.level s.val).finite))
  · rw [Pole.width_add, Pole.width_smul, Pole.width_H, mul_one]
    push_cast
    rw [mul_left_comm L.S.mass, div_mul_eq_mul_div, div_le_iff₀ mpos]
    rw [add_mul, neg_mul, mul_assoc (w n:ℝ), add_mul, div_mul_cancel₀ _ mpos.ne']
    have cost : 0 ≤ p.width / 2 * root n := mul_nonneg (by positivity) (root_pos n).le
    calc
      _ ≤ 1 * (root n * (p.width/2)) := mul_le_mul ws pay
        (mul_nonneg L.S.mass_pos.le L.S.digits.pos.le) zero_le_one
      _ ≤ _ := by
        linear_combination p.width * wid + (mul_le_of_le_one_left cost hi)
  · intro k
    rw [div_le_iff₀ (mag_pos n), Pi.smul_apply, smul_eq_mul, mul_right_comm]
    exact_mod_cast ws.trans ((side k).trans
      (mul_le_mul_of_nonneg_right wid (B.wide.side_pos k).le))

end

variable (G)

/-- Local domination. -/
theorem domination (hp : 0 < p.width) (e : Term (Atom F pens p)) (t : ℝ) :
    G.density * size ((e.eval B.pattern).level t) ≤ size ((e.eval (G.view l B.a)).level t) := by
  rw [UnderRoof.size_eq]
  simpa only [push_id] using domination_push (B := B) l G.link_id (fun _ _ ↦ push_id _) hp e t

/-- Local rigidity: full marginal equality on expressions. -/
theorem local_law (hp : 0 < p.width) (e : Term (Atom F pens p)) (t : ℝ) :
    G.density * size ((e.eval B.pattern).level t) = size ((e.eval (G.view l B.a)).level t) := by
  have total : G.density * size (⊤ : Subobject (B.room p)) =
      size (⊤ : UnderRoof (G.roof p B.a)) := by
    rw [size_top,B.len,UnderRoof.size_eq,UnderRoof.cut_top,roof_cut,G.W_rsize l,← mul_assoc]
  refine upgrade G.density_nonneg total B.bounded_pattern (G.bounded_view l)
    (G.domination l hp) ?_ e t
  intro a t
  cases a with
  | pin d hd h =>
    rw [UnderRoof.size_eq]
    change rsize (G.W (p - t⁺ • d) B.a) ≤ _
    have low := l.mono (sub_le_self _ (smul_nonneg (posPart_nonneg t) h.le))
    rw [G.W_rsize low, Scene.pattern,
      pinScore_level (base_valid F p) hd h,
      size_roomCut (base_valid F p) ((base_valid F p).sub (hd.smul _)) (depress_le _ h.le _),
      B.volume_coords,Pole.width_sub,Pole.width_sub,width_base,← mul_assoc]
  | spot L k ad =>
    exact ((B.table L k ad).match_law _ total (by ring) t).ge

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Engine
