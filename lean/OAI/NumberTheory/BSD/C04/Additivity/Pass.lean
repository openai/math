module
public import OAI.NumberTheory.BSD.C04.Additivity.MainTerm
public import OAI.NumberTheory.BSD.C04.Additivity.DownProof
public import OAI.NumberTheory.BSD.C04.Cells.TapeLim
public import OAI.NumberTheory.BSD.C04.Down.Limit
public import OAI.NumberTheory.BSD.C04.D.Cost
import OAI.NumberTheory.BSD.C02.Tape.HubRad

noncomputable section

open Filter Topology OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C04.Additivity

open C02 Capacity

variable {α : Type} [Fintype α] {a : α → ℝ}
variable {C : ℝ} {B : Box} {c : Tint}
variable {w t : ℝ} {step : Probe α → ℝ}

private theorem cut_mono {L : Type*} [RankLat L] {h : ℝ} (d : DownRep h a L) :
    Monotone d.cut := fun _ _ he => sup_eq_right.mp (by rw [← d.cut_sup, sup_eq_right.mpr he])

section Component

open Matrix

variable {s : Scale} {X : Coord s} {K : NF} (H : Hub C s K)
  {l : Layout X a} {J : Tbl X X ℂ}

/-- Conditions on the jet matrix. Splitting: for each coordinate
prefix P (proper rational threshold in relative units) and any other
downset D, write the radix arrow of shift `step` as a sum of priced
matrices sending the row space for P ∪ D into those for P, D respectively
at each u. Here we state the row space image condition dually. -/
public structure Works (K : NF) (l : Layout X a)
    (J : Tbl X X ℂ) (t : ℝ) (step : Probe α → ℝ) : Prop where
  price : J.Price K t
  inj : ∀ᶠ n in divF, Function.Injective (J n).mulVec
  split (z : Probe α) (p : Nat.Primes) (D : LowerSet (Age α)) :
    let P := splitSet a z
    ∃ A : Tbl X X ℂ, A.Price K (step z) ∧
      ∀ᶠ n in divF, ∀ u x,
        (l.ann J P u n x → l.ann J (P ⊔ D) u n (A n *ᵥ x)) ∧
        (l.ann J D u n x → l.ann J (P ⊔ D) u n
          ((Tbl.radix X ℂ p (step z) - A) n *ᵥ x))

variable [Hub.DownAPI] [Hub.RepAPI] [Hub.CellAPI]
  (good : Works K l J t step)
  (hw : B.m ≤ w) (hc : c.F ≤ K)

include hw hc

private theorem length (l : Layout X a) {J : Tbl X X ℂ}
    (hj : ∀ᶠ n in divF, Function.Injective (J n).mulVec)
    (hp : J.Price K t)
    (D : LowerSet (Age α)) :
    len ((H.down l w B c J).cut D) = X.mass K B c * vol B.h a D := by
  rw [DownRep.len_cut, H.down_cut_top l hw hc hj ⟨_,hp⟩, H.len_cell X hc hw]
  rfl

include good

private theorem delta (m : ℕ) :
    Monotone (fun D => H.reg m ((H.down l (w+t) B c (Tbl.ident X ℂ)).cut D) -
      H.reg m ((H.down l w B c J).cut D)) := by
  have ht := hw.trans (le_add_of_nonneg_right good.price.nonneg)
  have e (D) : (H.act (w+t) w J).map ((H.down l (w+t) B c (Tbl.ident X ℂ)).cut D) =
      (H.down l w B c J).cut D := by
    have r := H.down_repr l ht hc (Hub.ident_inj X) ⟨_,Tbl.price_ident ..⟩ D
    exact ((r.map hw (good.price.mono (add_sub_cancel_left w t).ge)).congr (by
      classical
      intro _ _
      exact .of_forall fun n x => by simp [Layout.ann, Tbl.ident_apply])).eq
        (H.down_repr l hw hc good.inj ⟨_,good.price⟩ D)
  have lEq (D) : len ((H.down l w B c J).cut D) =
      len ((H.down l (w+t) B c (Tbl.ident X ℂ)).cut D) := by
    rw [length H hw hc l good.inj good.price,
      length H ht hc l (Hub.ident_inj X) (Tbl.price_ident ..)]
  intro D E le
  exact H.reg_delta m _ (cut_mono _ le) (e D) (e E) (lEq D) (lEq E)

private theorem koszul (m : ℕ) (z : Probe α) (hs : 0 ≤ step z)
    (D : LowerSet (Age α)) :
    let P := splitSet a z
    let r v := H.down l v B c J
    H.reg m ((r w).cut P) + H.reg m ((r w).cut D) +
      H.reg m ((r (w+step z+step z)).cut (P ⊔ D)) ≤
      2 * H.reg m ((r (w+step z)).cut (P ⊔ D)) + H.reg m ((r w).cut (P ⊓ D)) := by
  intro P r
  let v := w + step z
  let u := v + step z
  have hv : w ≤ v := le_add_of_nonneg_right hs
  have hu : v ≤ u := le_add_of_nonneg_right hs
  have r0 := H.down_repr l hw hc good.inj ⟨_,good.price⟩
  have r1 := H.down_repr l (hw.trans hv) hc good.inj ⟨_,good.price⟩ (P ⊔ D)
  have r2 := H.down_repr l (hw.trans (hv.trans hu)) hc good.inj ⟨_,good.price⟩ (P ⊔ D)
  have h1 p : (H.rad X v w p).map ((r v).cut (P ⊔ D)) = (r w).cut P ⊔ (r w).cut D := by
    rw [← DownRep.cut_sup]
    exact (r1.rad p hw hv).eq (r0 _)
  have h2 p := (r2.rad p (hw.trans hv) hu).eq r1
  have step_v : v - w = step z := add_sub_cancel_left ..
  have step_u : u - v = step z := add_sub_cancel_left ..
  have decomp (p) : ∃ A : Tbl X X ℂ,
      (H.act v w A).map ((r v).cut (P ⊔ D)) ≤ (r w).cut P ∧
      (H.rad X v w p - H.act v w A).map ((r v).cut (P ⊔ D)) ≤ (r w).cut D := by
    obtain ⟨A,ha,hm⟩ := good.split z p D
    refine ⟨A,(r1.map hw (ha.mono step_v.ge)).le (r0 P)
      (fun _ _ => hm.mono fun _ h x => (h _ x).1),?_⟩
    have hp := Tbl.price_radix K X p hs
    rw [Faceplate.rad, step_v, ← H.act_sub v w hp.intg ha.intg]
    exact (r1.map hw ((hp.sub ha).mono step_v.ge)).le (r0 D)
      (fun _ _ => hm.mono fun _ h x => (h _ x).2)
  obtain ⟨p,q,hpq⟩ := exists_pair_ne Nat.Primes
  obtain ⟨A,x₁,y₁⟩ := decomp p
  obtain ⟨B',x₂,y₂⟩ := decomp q
  have dis : (H.rad X u v p).ker ⊓ (H.rad X u v q).ker = ⊥ := by
    rw [H.ker_rad X p hu, H.ker_rad X q hu]
    apply (H.prim_disjoint X hpq _).eq_bot
    linarith only [B.m_pos, hw, step_u, step_v]
  have len' {z} (hz : B.m ≤ z) := length H hz hc l good.inj good.price (P ⊔ D)
  rw [DownRep.cut_inf]
  refine H.reg_koszul m (H.quasi_write ..) (H.quasi_write ..) (H.quasi_write v w A)
    (H.quasi_write v w B') (H.quasi_write ..) (H.quasi_write ..)
    (H.rad_comm X p q hu hu (step_u.trans step_v.symm)) dis _ _ _ _
    (h2 p) (h2 q) (h1 p) (h1 q) ?_ ?_ x₁ x₂ y₁ y₂
  · rw [← DownRep.cut_sup]
    exact (len' (hw.trans hv)).trans (len' hw).symm
  · exact (len' (hw.trans (hv.trans hu))).trans (len' (hw.trans hv)).symm

end Component

variable {ι : Type} {u : Ultrafilter ι} {k : ι → ℝ} {K : ι → NF}

section Regularization

variable {A : ∀ i, CA (K i)} (M : FirstModel u A k)

private theorem start_cost (i) : BasicCost (A i).ht :=
  ⟨(A i).ht_nonneg, (A i).ht_bot⟩

private theorem end_cost : BasicCost M.a.ht :=
  ⟨M.a.ht_nonneg, M.a.ht_bot⟩

/-- Relaxed ultralimit commutes with regularization. -/
private theorem tendsto_reg (m : ℕ) (x : ∀ i, (A i).L) :
    Tendsto (fun i => k i * regCost (A i).ht m (x i)) u
      (𝓝 (regCost M.a.ht m (M.r₁.lim x))) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨b',bb,hb'⟩ := exists_between hb
    choose y c hy hc using fun i => (start_cost (A:=A) i).approx
      (x:=x i) (n:=m)
      (lt_add_of_pos_right _ (div_pos (sub_pos.mpr bb) (M.k_pos i)))
    by_contra! hn
    refine hb'.not_ge ?_
    rw [← sub_add_cancel b' ((m:ℝ) * dist (M.r₁.lim x) (M.r₁.lim y))]
    refine (end_cost M).reg_le m _ (M.ht_le_of₁
      (tendsto_const_nhds.sub ((M.r₁.tendsto_d1_dist x y).const_mul (m:ℝ))).wt ?_)
    filter_upwards [hn] with i hi
    refine (WT.mul_le (M.k_pos i).le (hy i)).trans ?_
    rw [← WithTop.coe_mul, WithTop.coe_le_coe, le_sub_iff_add_le,
      mul_left_comm (m:ℝ), ← mul_add, ← dist_eq_d1]
    refine (mul_le_mul_of_nonneg_left (hc i).le (M.k_pos i).le).trans ?_
    rw [mul_add, mul_div_cancel₀ _ (M.k_pos i).ne']
    exact (add_le_add hi le_rfl).trans_eq (add_sub_cancel ..)
  · obtain ⟨z,c,hc,hz⟩ := (end_cost M).approx hb
    obtain ⟨y,rfl,hy⟩ := M.ht_opt₁ z
    have t := hy.add ((M.r₁.tendsto_d1_dist x y).const_mul (m:ℝ)).wt
    filter_upwards [t.eventually (gt_mem_nhds
      ((add_le_add hc le_rfl).trans_lt (WithTop.coe_lt_coe.mpr hz)))] with i hi
    rw [← WithTop.coe_lt_coe, WithTop.coe_mul]
    refine (WT.mul_le (M.k_pos i).le ((start_cost i).reg_le' _ _ (y i))).trans_lt ?_
    rwa [WT.mul_add, ← WithTop.coe_mul, mul_left_comm, dist_eq_d1]

private abbrev double (u : Ultrafilter ι) := (atTop : Filter ℕ).curry (u : Filter ι)

private theorem tendsto_double (x : ∀ i, (A i).L) (hx : M.a.ht (M.r₁.lim x) ≠ ⊤) :
    Tendsto (fun j => k j.2 * regCost (A j.2).ht j.1 (x j.2)) (double u)
      (𝓝 ((M.a.ht (M.r₁.lim x)).untopD 0)) := by
  have g := (end_cost M).tendsto_reg_real M.a.ht_lsc hx
  refine tendsto_nhds.mpr fun S ho hs =>
    (g.eventually (ho.mem_nhds hs)).mono fun m hm =>
      (tendsto_reg M m x).eventually (ho.mem_nhds hm)

end Regularization

/-- Models of all tape widths over a common family of components. -/
private structure Family (u : Ultrafilter ι) (k : ι → ℝ)
    (a : α → ℝ) (B : Box) (c : Tint) (C V : ℝ) where
  s : ι → Scale
  K : ι → NF
  H : ∀ i, Hub C (s i) (K i)
  X : ∀ i, Coord (s i)
  l : ∀ i, Layout (X i) a
  M : ∀ w, TapeLim u H X w k
  scaleVol : Tendsto (fun i => k i * (X i).vol (K i)) u (𝓝 V)
  hC : 0 ≤ C

namespace Family

variable {V : ℝ} (F : Family u k a B c C V)

private abbrev Basis := ∀ i, Tbl (F.X i) (F.X i) ℂ
private abbrev eye : F.Basis := fun i => Tbl.ident (F.X i) ℂ

private def Good (J : F.Basis) (t : ℝ) :=
  ∀ᶠ i in u, (∀ᶠ n in divF, Function.Injective (J i n).mulVec) ∧ (J i).Price (F.K i) t

private def Split (J : F.Basis) (t : ℝ) (step : Probe α → ℝ) :=
  ∀ᶠ i in u, Works (F.K i) (F.l i) (J i) t step

private abbrev cuts (J : F.Basis) (w : ℝ) (D : LowerSet (Age α)) :=
  fun i => ((F.H i).down (F.l i) w B c (J i)).cut D

private abbrev rep (J : F.Basis) (w : ℝ) :=
  (F.M w).r₁.down fun i => (F.H i).down (F.l i) w B c (J i)

private def cost (J : F.Basis) (w : ℝ) (D : LowerSet (Age α)) :=
  ((F.M w).a.ht ((F.rep J w).cut D)).untopD 0

include F
variable {J : F.Basis}

section
omit [Fintype α]

private theorem positive (i) : 0 < k i := (F.M 0).k_pos i

private theorem field : ∀ᶠ i in u, c.F ≤ F.K i := (F.M 0).exhausts c.F

private theorem identity : F.Good F.eye 0 :=
  .of_forall fun _ => ⟨Hub.ident_inj _, Tbl.price_ident ..⟩

private theorem split_good (h : F.Split J t step) : F.Good J t :=
  h.mono fun _ hi => ⟨hi.inj, hi.price⟩

end

variable [Hub.DownAPI] (hw : B.m ≤ w)
include hw

private theorem up (hj : F.Good J t) (D) :
    (F.M w).a.ht ((F.rep J w).cut D) ≤
      ↑(len ((F.rep J w).cut D) * (B.band.avg * (w + t + B.tax C c.F)) : ℝ) := by
  refine (F.M w).ht_le_of₁
    (((F.M w).r₁.tendsto_len (F.cuts J w D)).mul_const _).wt ?_
  filter_upwards [F.field, hj] with i hc hi
  rw [mul_assoc, WithTop.coe_mul]
  refine WT.mul_le (F.positive i).le ?_
  rw [(F.H i).ht_ca]
  exact (F.H i).cost_down' (F.l i) hw hc hi.1 F.hC hi.2 D

private theorem finite (hj : F.Good J t) (D) :
    (F.M w).a.ht ((F.rep J w).cut D) ≠ ⊤ :=
  ne_top_of_le_ne_top (WithTop.coe_ne_top) (F.up hw hj D)

private theorem cost_eq (hj : F.Good J t) (D) :
    ↑(F.cost J w D) = (F.M w).a.ht ((F.rep J w).cut D) :=
  by
    have h := F.finite hw hj D
    unfold cost
    cases h' : (F.M w).a.ht ((F.rep J w).cut D)
    · contradiction
    · rfl

omit hw [Hub.DownAPI] in
private theorem regular_eq (D) (i m) :
    regCost ((F.H i).tapeCA (F.X i) w).ht m (F.cuts J w D i) =
      (F.H i).reg m (F.cuts J w D i) := by
  rw [funext (F.H i).ht_ca]
  rfl

private theorem tendsto (hj : F.Good J t) (D) :
    Tendsto (fun j => k j.2 * (F.H j.2).reg j.1 (F.cuts J w D j.2)) (double u)
      (𝓝 (F.cost J w D)) :=
  (tendsto_double (F.M w) _ (F.finite hw hj D)).congr
    (fun _ => congrArg (_ * ·) (F.regular_eq ..))

variable [Hub.RepAPI] [Hub.CellAPI]

private theorem mass (hj : F.Good J t) :
    len ((F.rep J w).cut ⊤) = V / c.F.deg * B.m := by
  refine tendsto_nhds_unique ((F.M w).r₁.tendsto_len _) ?_
  refine ((F.scaleVol.div_const _).mul_const _).congr' ?_
  filter_upwards [F.field, hj] with i hc hi
  rw [(F.H i).down_cut_top (F.l i) hw hc hi.1 ⟨_,hi.2⟩, (F.H i).len_cell _ hc hw,
    Coord.mass, mul_div_assoc, mul_assoc]

omit [Hub.CellAPI] in
private theorem on (hj : F.Good J t) : OnBox (F.cost J w) (ageBox B.h a) := by
  intro D E h
  unfold cost
  congr 2
  refine (F.M w).r₁.lim_congr ?_
  filter_upwards [F.field, hj] with i hc hi
  have r := (F.H i).down_repr (F.l i) hw hc hi.1 ⟨_,hi.2⟩
  refine (r D).eq ((r E).congr fun u hu => .of_forall fun n x => ?_)
  exact forall_congr' fun j => imp_congr
    (h _ (mem_ageBox.mpr ⟨hu,(F.l i).y_mem n j⟩)).symm Iff.rfl

omit [Hub.CellAPI] [Hub.RepAPI] [Hub.DownAPI] hw in
private theorem bot : (F.rep J w).cut ⊥ = ⊥ :=
  len_eq_zero.mp (by rw [DownRep.len_cut]; simp)

private theorem recovery : ∃ p, Recovery (F.cost F.eye w) B.h a p := by
  have basic := end_cost (F.M w)
  let p n D := regCost (F.M w).a.ht n ((F.rep F.eye w).cut D)
  have tp n D : Tendsto (fun i => k i * (F.H i).reg n (F.cuts F.eye w D i)) u (𝓝 (p n D)) :=
    (tendsto_reg (F.M w) n (F.cuts F.eye w D)).congr
      (fun _ => congrArg (_ * ·) (F.regular_eq ..))
  refine ⟨p, ?_, ?_,
    fun D => basic.tendsto_reg_real (F.M w).a.ht_lsc (F.finite hw F.identity D), ?_, ?_⟩
  · intro n; unfold p; rw [F.bot]; apply basic.reg_bot
  · let z := B.band.avg * (w + 0 + B.tax C c.F)
    refine ⟨len ((F.rep F.eye w).cut ⊤) * |z|, fun n D => ⟨basic.reg_nonneg .., ?_⟩⟩
    have h := WithTop.coe_le_coe.mp ((basic.reg_le_self n _).trans (F.up hw F.identity D))
    exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self z) (len_nonneg _) |>.trans
      (mul_le_mul_of_nonneg_right (len_mono (cut_mono _ le_top)) (abs_nonneg z)))
  · intro n x y
    refine tendsto_nhds_unique (((tp n _).add (tp n _)).congr' ?_) ((tp n _).add (tp n _))
    filter_upwards [F.field] with i hc
    rw [← mul_add, ← mul_add]
    exact congrArg (k i * ·) ((F.H i).reg_coord_modular n (F.l i) hw hc x y)
  · intro n
    refine ⟨n * len ((F.rep F.eye w).cut ⊤), fun x y h => ?_⟩
    have le := cut_mono (F.rep F.eye w) h
    rw [← Real.dist_eq]
    refine ((basic.reg_lip n).dist_le_mul ..).trans_eq ?_
    rw [NNReal.coe_natCast, dist_eq_d1, d1_eq_sub, sup_of_le_left le,
      inf_of_le_right le, DownRep.len_cut, DownRep.len_cut _ x, ← mul_sub, ← mul_assoc]
    rfl

end Family

/-- Uniform regularized lower bound on cells from the loss inequality. -/
@[expose] public def FloorAt (B : Box) (lo : ℝ) :=
  B.m ≤ lo ∧ ∀ w, lo ≤ w → ∀ᶠ n in (atTop : Filter ℕ),
    ∀ {C s K} (H : Hub C s K) {c : Tint}, c.F ≤ K →
      ∀ (X : Coord s) (B' : Box), B'.band = B.band → B'.h ≤ B.h →
        X.mass K B' c * (B.band.avg * (w-lo)) ≤ H.reg n (H.cell X w B' c)

namespace Family

variable [Hub.RepAPI] [Hub.CellAPI] [Hub.DownAPI] {V lo : ℝ} (F : Family u k a B c C V)

omit [Hub.RepAPI] [Hub.CellAPI] [Hub.DownAPI] in
private lemma double_ne : (double u).NeBot := by
  constructor
  intro h
  have hn : ∀ᶠ _ in double u, False := by simp [h]
  exact (eventually_curry_iff.mp hn).exists.choose_spec.exists.choose_spec

attribute [local instance] double_ne

private theorem lower (h : FloorAt B lo) (hw : lo ≤ w) (D) :
    len ((F.rep F.eye w).cut D) * (B.band.avg * (w-lo)) ≤ F.cost F.eye w D := by
  have he := h.1.trans hw
  have ht : Tendsto (fun j => k j.2 * len (F.cuts F.eye w D j.2)) (double u)
      (𝓝 (len ((F.rep F.eye w).cut D))) :=
    tendsto_iff_forall_eventually_mem.mpr fun _ hs => eventually_curry_iff.mpr
      (.of_forall fun _ => (F.M w).r₁.tendsto_len (F.cuts F.eye w D) hs)
  refine le_of_tendsto_of_tendsto (ht.mul_const _) (F.tendsto he F.identity D) ?_
  apply eventually_curry_iff.mpr
  filter_upwards [h.2 w hw] with n hn
  filter_upwards [F.field] with i hi
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((F.H i).reg_coord_lower n (F.l i) he hi _
    (hn (F.H i) hi) D) (F.positive i).le

private def Q (B : Box) (C : ℝ) (F : NF) (lo t : ℝ) :=
  |B.band.avg * (t + B.tax C F)| + |B.band.avg * lo|

private abbrev area (B : Box) (c : Tint) (V : ℝ) := V / c.F.deg * B.m

private abbrev slope (B : Box) (c : Tint) (V : ℝ) (a : α → ℝ) (D : LowerSet (Age α)) :=
  area B c V * vol B.h a D * B.band.avg

private theorem affine (h : FloorAt B lo) (hw : lo ≤ w)
    {v : ℝ} (hv : w ≤ v) (ht : v ≤ w+t) (D) :
    |F.cost F.eye v D - slope B c V a D * w| ≤ Q B C c.F lo t * area B c V := by
  have hv' := hw.trans hv
  have e := h.1.trans hv'
  have low := F.lower h hv' D
  have high := WithTop.coe_le_coe.mp
    ((F.cost_eq e F.identity D).le.trans (F.up e F.identity D))
  let l := len ((F.rep F.eye v).cut D)
  have sl : slope B c V a D = l * B.band.avg := by
    unfold l
    rw [DownRep.len_cut, F.mass e F.identity]
    rfl
  rw [sl]
  have q0 : 0 ≤ Q B C c.F lo t := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have la : l ≤ area B c V := (len_mono (cut_mono _ le_top)).trans_eq (F.mass e F.identity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left la q0)
  rw [mul_comm (Q ..), mul_assoc l, abs_le]
  constructor
  · rw [le_sub_iff_add_le, ← mul_neg, ← mul_add]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (len_nonneg _)) low
    rw [mul_sub, sub_eq_neg_add]
    exact add_le_add (neg_le_neg ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))))
      (mul_le_mul_of_nonneg_left hv B.band.avg_pos.le)
  · rw [sub_le_iff_le_add', ← mul_add]
    refine high.trans (mul_le_mul_of_nonneg_left ?_ (len_nonneg _))
    rw [add_zero]
    refine (mul_le_mul_of_nonneg_left (add_le_add ht le_rfl) B.band.avg_pos.le).trans ?_
    rw [add_assoc w, mul_add]
    exact add_le_add le_rfl ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))

private theorem window (h : FloorAt B lo)
    (hs : ∀ z, 0 ≤ step z) (ht : 0 ≤ t)
    (J : F.Basis) (hj : F.Split J t step)
    (hw : lo ≤ w) :
    Window B.h a step (3 * Q B C c.F lo t) (area B c V) (slope B c V a)
      (F.cost J) w (F.cost F.eye (w+t)) := by
  have g := F.split_good hj
  have e := h.1.trans hw
  have le := le_add_of_nonneg_right (a:=w) ht
  have rw' := e.trans le
  have aff := F.affine h hw le le_rfl
  have mono : Monotone (fun D => F.cost F.eye (w+t) D - F.cost J w D) := by
    intro x y hxy
    have both D := (F.tendsto rw' F.identity D).sub (F.tendsto e g D)
    refine le_of_tendsto_of_tendsto (both x) (both y)
      (eventually_curry_iff.mpr (.of_forall fun m => ?_))
    filter_upwards [F.field, hj] with i hc hi
    rw [← mul_sub, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (delta (F.H i) hi e hc m hxy) (F.positive i).le
  refine ⟨F.on e g, by simp [cost, F.bot, Ambient.ht_bot],
    ?_, ?_, F.recovery rw', mono, ?_, ?_⟩
  · intro x y
    rw [← WithTop.coe_le_coe, WithTop.coe_add, WithTop.coe_add]
    simp only [F.cost_eq e g, DownRep.cut_inf, DownRep.cut_sup]
    exact (F.M w).a.ht_submod _ _
  · intro z x y s
    have e1 : B.m ≤ w+s := e.trans (le_add_of_nonneg_right (hs z))
    have e2 : B.m ≤ w+s+s := e1.trans (le_add_of_nonneg_right (hs z))
    refine le_of_tendsto_of_tendsto
      (((F.tendsto e g y).add (F.tendsto e g x)).add (F.tendsto e2 g (y ⊔ x)))
      (((F.tendsto e1 g (y ⊔ x)).const_mul 2).add (F.tendsto e g (y ⊓ x)))
      (eventually_curry_iff.mpr (.of_forall fun m => ?_))
    filter_upwards [F.field, hj] with i hc hi
    rw [mul_left_comm 2, ← mul_add, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (koszul (F.H i) hi e hc m z (hs z) x) (F.positive i).le
  · intro x
    have top : F.cost J w ⊤ = F.cost F.eye w ⊤ := by
      unfold cost
      congr 2
      refine (F.M w).r₁.lim_congr ?_
      filter_upwards [F.field, g] with i hc hi
      rw [(F.H i).down_cut_top (F.l i) e hc hi.1 ⟨_,hi.2⟩,
        (F.H i).down_cut_top (F.l i) e hc (Hub.ident_inj _) ⟨_,Tbl.price_ident ..⟩]
    linarith only [top, mono (le_top (a:=x)), (abs_le.mp (aff x)).1,
      (abs_le.mp (aff ⊤)).2, (abs_le.mp (F.affine h hw le_rfl le ⊤)).1]
  · intro x
    linarith only [(abs_le.mp (aff x)).1, (abs_le.mp (aff x)).2]

end Family

open Family

/-- Uniform asymptotic additivity for any jet matrices satisfying
the price and one-axis splitting conditions of `Works`. -/
public theorem costAdd [Hub.RepAPI] [Hub.CellAPI] [Hub.DownAPI]
    (F : NF) (ha : ∀ i, 0 < a i) (hC : 0 ≤ C)
    {lo} (h : FloorAt B lo) (ht : 0 ≤ t) (hs : ∀ z, 0 ≤ step z) :
    ∃ T, ∀ {ι : Type} {u : Ultrafilter ι} [UFree u] {k : ι → ℝ} {K : ι → NF}
      {s : ι → Scale} {H : ∀ i, Hub C (s i) (K i)} {X : ∀ i, Coord (s i)} {w}
      (M : TapeLim u H X w k) (l : ∀ i, Layout (X i) a)
      (J : ∀ i, Tbl (X i) (X i) ℂ)
      (_hj : ∀ᶠ i in u, Works (K i) (l i) (J i) t step)
      {V} (_hv : Tendsto (fun i => k i * (X i).vol (K i)) u (𝓝 V))
      {c : Tint} (_hc : c.F = F),
        (M.r₁.down (fun i => (H i).down (l i) w B c (J i))).CostAdd M.a.ht (V * B.m) w T := by
  classical
  have hQ : 0 ≤ 3 * Q B C F lo t := by unfold Q; positivity
  choose! T hT using fun (f g : Age α → ℝ) (δ : ℝ) cf hf nf cg hg ng hd =>
    eventually_atTop.1
      (criterion (h:=B.h) (f:=f) (g:=g) (δ:=δ) ha hs hQ lo cf hf nf cg hg ng hd)
  refine ⟨T, ?_⟩
  intro ι u _ k K s H X w M l J hj V hv c hc f g δ cf hf nf cg hg ng hd hw
  specialize hT f g δ cf hf nf cg hg ng hd w hw
  subst F
  let D : Family u k a B c C V :=
    ⟨s,K,H,X,l,Function.update (fun v => tapeLim H X v M.exhausts M.k_pos hv) w M,hv,hC⟩
  have n : 0 ≤ area B c V :=
    (len_nonneg _).trans_eq (D.mass h.1 D.identity)
  specialize hT (area B c V) n (slope B c V a) (D.cost J)
    (fun v hv => ⟨_,D.window h hs ht J hj hv⟩)
  have e : D.M w = M := by simp [D]
  have le : area B c V ≤ V * B.m := by
    calc _ ≤ area B c V * c.F.deg := le_mul_of_one_le_right n (by exact_mod_cast c.F.deg_pos)
         _ = _ := by
           have ne : (c.F.deg : ℝ) ≠ 0 := by exact_mod_cast c.F.deg_pos.ne'
           unfold Family.area
           rw [mul_right_comm, div_mul_cancel₀ _ ne]
  rw [← e]
  exact hT.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left le hd.le))

end OAI.NumberTheory.BSD.C04.Additivity
