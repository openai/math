module
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Static
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Ultra
import OAI.NumberTheory.BSD.C05.Energy.Limit.Prox
import OAI.NumberTheory.BSD.C05.Energy.Limit.TailEnergy

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Paints
open HeckeWeil.AR Filter Topology

variable {P : Paint} {ι : Type*} {U : Ultrafilter ι}
    {L K : ι → Type*} [∀ i, RankLat (L i)] [∀ i, Lattice (K i)] [∀ i, BoundedOrder (K i)]
    {A : ∀ i, MDraft P (L i) (K i)} {M : Type*} [RankLat M]

local notation "F(" U ")" => (U : Filter ι)

/-- Convergence of cuts along U; and uniform bounds. -/
structure Screen (U : Ultrafilter ι) (A : ∀ i, MDraft P (L i) (K i))
    (M : Type*) [RankLat M] where
  rel : (∀ i, L i) → M → Prop
  bot : rel ⊥ ⊥
  top : rel ⊤ ⊤
  inf {a b x y} : rel a x → rel b y → rel (a ⊓ b) (x ⊓ y)
  sup {a b x y} : rel a x → rel b y → rel (a ⊔ b) (x ⊔ y)
  conv {a b x y} : rel a x → rel b y → Tendsto (fun i => dist (a i) (b i)) U (𝓝 (dist x y))
  rep : M → ∀ i, L i
  iff {a x} : rel a x ↔ Tendsto (fun i => dist (a i) (rep x i)) U (𝓝 0)
  free : UFree U
  e : ι → P.Euler
  good : ∀ᶠ i in F(U), (A i).Good (e i)
  B : P.Swatch
  bdd : ∀ᶠ i in F(U), ∀ p, (A i).d p ≤ B
  H : ℝ
  energy : ∀ᶠ i in F(U), ((A i).view 1).energy ≤ H
  e_bdd : ∃ C, ∀ᶠ i in F(U), ‖e i‖ ≤ C

namespace Screen
variable (S : Screen U A M) {x y : M} {t : ℝ} {p : ∀ i, K i}

lemma rel_rep (x : M) : S.rel (S.rep x) x := S.iff.mpr (by simp)

def presents (p : ∀ i, K i) (x : M) : Prop := S.rel (fun i => (A i).cut (p i)) x

lemma presents_bot : S.presents ⊥ ⊥ := by simp [presents]; exact S.bot

lemma presents_top : S.presents ⊤ ⊤ := by simp [presents]; exact S.top

/-- Can present x with trace at least t to within any tolerance. -/
def Can (x : M) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ r, r < t → ∀ᶠ i in F(U), ∃ q,
    dist ((A i).cut q) (S.rep x i) < ε ∧ r ≤ 1 ⬝ₘ (A i).d q

def reg (x : M) := ∃ t, S.Can x t

def best (x : M) := sSup {t | S.Can x t}

lemma can_of_lower (hp : S.presents p x)
    (ht : ∀ r, r < t → ∀ᶠ i in F(U), r ≤ 1 ⬝ₘ (A i).d (p i)) :
    S.Can x t := by
  intro ε he r hr
  filter_upwards [(S.iff.mp hp).eventually (gt_mem_nhds he), ht r hr] with i a b
  exact ⟨p i,a,b⟩

lemma can_of_limit (hp : S.presents p x) {D : P.Swatch}
    (hd : Tendsto (fun i => (A i).d (p i)) U (𝓝 D)) :
    S.Can x (1 ⬝ₘ D) :=
  S.can_of_lower hp fun _ hr =>
    (P.tendsto_dot tendsto_const_nhds hd).eventually (le_mem_nhds hr)

lemma can_best (hx : S.reg x) : S.Can x (S.best x) := by
  intro ε he r hr
  obtain ⟨t,ht,h⟩ := exists_lt_of_lt_csSup (show {t | S.Can x t}.Nonempty from hx) hr
  exact ht ε he r h

lemma le_best (ht : S.Can x t) : t ≤ S.best x := by
  apply le_csSup _ ht
  refine ⟨1 ⬝ₘ S.B, fun s hs => le_of_forall_lt_imp_le_of_dense fun r hr => ?_⟩
  obtain ⟨i,g,q,-,hq⟩ := (S.bdd.and (hs 1 zero_lt_one r hr)).exists
  exact hq.trans (P.dot_mono_right P.one_nonneg (g q))

lemma trace_bound (ht : ¬ S.Can x t) :
    ∃ δ, 0 < δ ∧ ∃ s, s < t ∧ ∀ᶠ i in F(U), ∀ q,
      dist ((A i).cut q) (S.rep x i) < δ → 1 ⬝ₘ (A i).d q < s := by
  unfold Can at ht
  push Not at ht
  exact ht

lemma pick {T : ∀ i, K i → Prop} (h : ∀ᶠ i in F(U), ∃ q, T i q) :
    ∃ p : ∀ i, K i, ∀ᶠ i in F(U), T i (p i) := by
  have : ∀ i, Nonempty (K i) := fun _ => ⟨⊥⟩
  exact ⟨fun i => Classical.epsilon (T i), h.mono fun _ => Classical.epsilon_spec⟩

def Wins (x : M) (D : P.Swatch) : Prop :=
  S.best x = 1 ⬝ₘ D ∧ ∃ p, S.presents p x ∧ Tendsto (fun i => (A i).d (p i)) U (𝓝 D)

lemma wins_exists (hx : S.reg x) : ∃ D, S.Wins x D := by
  have := S.free
  obtain ⟨a,-,apos,atnd⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨b,-,blo,btnd⟩ := exists_seq_strictMono_tendsto (S.best x)
  obtain ⟨d,dto,h⟩ := UFree.diagonal fun n => S.can_best hx _ (apos n) _ (blo n)
  obtain ⟨p,hp⟩ := pick h
  have hx' : S.presents p x :=
    S.iff.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (hp.mono fun _ hi => hi.1.le) (atnd.comp dto))
  have ht := btnd.comp dto
  obtain ⟨r,hr⟩ := exists_lt (S.best x)
  have ev : ∀ᶠ i in F(U), r ≤ 1 ⬝ₘ (A i).d (p i) :=
    ((ht.eventually (le_mem_nhds hr)).and hp).mono fun _ k => le_trans k.1 k.2.2
  obtain ⟨D,hD⟩ := P.pd_one.ultra_compact tendsto_const_nhds
    (S.bdd.mono fun _ hi => hi _) ev
  refine ⟨D, le_antisymm ?_ (S.le_best (S.can_of_limit hx' hD)), p, hx', hD⟩
  exact le_of_tendsto_of_tendsto ht (P.tendsto_dot tendsto_const_nhds hD)
    (hp.mono fun _ => And.right)

open Classical in
def d (x : M) := if hx : S.reg x then (S.wins_exists hx).choose else 0

lemma wins (hx : S.reg x) : S.Wins x (S.d x) := by
  rw [d,dite_eq_left hx]
  exact (S.wins_exists hx).choose_spec

lemma recover (hx : S.reg x) :
    ∃ p, S.presents p x ∧ Tendsto (fun i => (A i).d (p i)) U (𝓝 (S.d x)) :=
  (S.wins hx).2

lemma le_B (hx : S.reg x) : S.d x ≤ S.B := by
  obtain ⟨p,-,hp⟩ := S.recover hx
  exact tendsto_const_nhds.swatch_cap.limit_le hp (S.bdd.mono fun _ h => h _)

include S in
lemma bdd_total : ∃ m, ∀ᶠ i in F(U), total (L i) ≤ m := by
  have h : Tendsto (fun i => total (L i)) U (𝓝 (total M)) := by
    simpa using S.conv S.bot S.top
  obtain ⟨m,hm⟩ := exists_gt (total M)
  exact ⟨m, h.eventually (ge_mem_nhds hm)⟩

/-! ## Matrix cap -/

variable {ε : ℝ}

lemma lip_trace (he : 0 < ε) (x : M) :
    ∃ δ, 0 < δ ∧ ∃ C, 0 ≤ C ∧ ∀ᶠ i in F(U), ∀ p,
      dist ((A i).cut p) (S.rep x i) < δ → ∀ r,
      1 ⬝ₘ (A i).d r ≤ S.best x + ε + C * dist ((A i).cut r) ((A i).cut p) := by
  have n : ¬ S.Can x (S.best x + ε) :=
    fun h => (lt_add_of_pos_right _ he).not_ge (S.le_best h)
  obtain ⟨δ,hδ,s,hs,h⟩ := S.trace_bound n
  have hd := half_pos hδ
  let C := max ((1 ⬝ₘ S.B - s)/(δ/2)) 0
  have hC : 0 ≤ C := le_max_right ..
  refine ⟨δ/2,hd,C,hC,?_⟩
  filter_upwards [h,S.bdd] with i hi bi p hp r
  rcases le_total (dist ((A i).cut r) ((A i).cut p)) (δ/2) with k|k
  · apply le_add_of_le_of_nonneg _ (mul_nonneg hC dist_nonneg)
    apply le_trans _ hs.le
    exact (hi r ((dist_triangle ..).trans_lt
      ((add_lt_add_of_le_of_lt k hp).trans_eq (add_halves _)))).le
  · apply (P.dot_mono_right P.one_nonneg (bi r)).trans
    apply le_trans _ (add_le_add hs.le (mul_le_mul_of_nonneg_left k hC))
    rw [← sub_le_iff_le_add', ← div_le_iff₀ hd]
    exact le_max_left ..

lemma small_pos (he : 0 < ε) (c : ℝ) : ∃ t, 0 < t ∧ t * c ≤ ε := by
  have hc : 0 < max c 1 := lt_max_of_lt_right zero_lt_one
  refine ⟨_, div_pos he hc, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hc]
  exact mul_le_mul_of_nonneg_left (le_max_left ..) he.le

lemma cap_uniform (hx : S.reg x) (he : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ᶠ i in F(U), ∀ p,
      dist ((A i).cut p) (S.rep x i) < δ → (A i).d p ≤ S.d x + ε • 1 := by
  let η := ε/6
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,C,hC,h⟩ := S.lip_trace (half_pos hη) x
  obtain ⟨m,hm⟩ := S.bdd_total
  obtain ⟨E,hE⟩ := S.e_bdd
  obtain ⟨t,ht,hs⟩ := small_pos hη (2*S.H + C^2 * m + E*(‖(1 : P.Swatch)‖+1))
  obtain ⟨be,q,hq,hd⟩ := S.wins hx
  have tr : Tendsto (fun i => 1 ⬝ₘ (A i).d (q i)) U (𝓝 (S.best x)) :=
    be.symm ▸ P.tendsto_dot tendsto_const_nhds hd
  have hpos := half_pos (mul_pos ht hη)
  refine ⟨_, lt_min hδ hpos, ?_⟩
  filter_upwards [h,hm,hE,S.energy,S.good,
    (S.iff.mp hq).eventually (ge_mem_nhds hpos),
    tr.eventually (le_mem_nhds (sub_lt_self _ (half_pos hη))),
    hd.eventually_swatch_le hη]
    with i hi mi ei Hi gi qi ti di p hp
  obtain ⟨hp,hp'⟩ := lt_min_iff.mp hp
  have d : dist ((A i).cut p) ((A i).cut (q i)) ≤ t * η :=
    (dist_triangle_right ..).trans ((add_le_add hp'.le qi).trans_eq (add_halves _))
  have a : t * (2*((A i).view 1).energy + C^2 * total (L i) +
      ‖S.e i‖ * (‖(1 : P.Swatch)‖+1)) ≤ η := by
    apply le_trans _ hs
    gcongr
  have b : S.best x + η/2 ≤ 1 ⬝ₘ (A i).d (q i) + η := by
    change S.best x - η/2 ≤ _ at ti
    linarith only [ti]
  apply (gi.stable hC ht p (q i) a d (fun r =>
    (hi p hp r).trans (add_le_add b le_rfl))).trans
  apply (add_le_add di le_rfl).trans_eq
  rw [add_assoc, ← add_smul, show η + 5*η = ε by unfold η; ring]

lemma cap (hx : S.reg x) (hp : S.presents p x) :
    Paint.Cap (fun i => (A i).d (p i)) U (S.d x) := by
  intro ε he
  obtain ⟨δ,hδ,h⟩ := S.cap_uniform hx he
  filter_upwards [h,(S.iff.mp hp).eventually (gt_mem_nhds hδ)] with i k hi
  exact k _ hi

lemma limit (hp : S.presents p x) {D : P.Swatch}
    (hd : Tendsto (fun i => (A i).d (p i)) U (𝓝 D)) :
    S.reg x ∧ D ≤ S.d x :=
  have hx : S.reg x := ⟨_, S.can_of_limit hp hd⟩
  ⟨hx,(S.cap hx hp).limit_le hd (.of_forall fun _ => le_rfl)⟩

lemma rusc (hx : S.reg x) (he : 0 < ε) :
    ∀ᶠ y in 𝓝 x, S.reg y → S.d y ≤ S.d x + ε • 1 := by
  obtain ⟨δ,hδ,h⟩ := S.cap_uniform hx he
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ,hδ, fun y hy ry => ?_⟩
  obtain ⟨p,hp,hd⟩ := S.recover ry
  apply tendsto_const_nhds.swatch_cap.limit_le hd
  filter_upwards [h,(S.conv hp (S.rel_rep x)).eventually (gt_mem_nhds hy)] with i k hi
  exact k _ hi

lemma reg_lower (hp : S.presents p x) {T : ι → P.Swatch} {D : P.Swatch}
    (ht : Tendsto T U (𝓝 D)) (h : ∀ᶠ i in F(U), T i ≤ (A i).d (p i)) :
    S.reg x := by
  refine ⟨1 ⬝ₘ D,S.can_of_lower hp fun r hr => ?_⟩
  filter_upwards [h,(P.tendsto_dot tendsto_const_nhds ht).eventually (le_mem_nhds hr)]
    with i hi k
  exact le_trans k (P.dot_mono_right P.one_nonneg hi)

lemma sort (hx : S.reg x) (hy : S.reg y) :
    S.reg (x ⊓ y) ∧ S.reg (x ⊔ y) ∧ S.d x + S.d y ≤ S.d (x ⊓ y) + S.d (x ⊔ y) := by
  obtain ⟨p,hp,dp⟩ := S.recover hx
  obtain ⟨q,hq,dq⟩ := S.recover hy
  have pl : S.presents (p ⊓ q) (x ⊓ y) := by
    simp [presents]; exact S.inf hp hq
  have ph : S.presents (p ⊔ q) (x ⊔ y) := by
    simp [presents]; exact S.sup hp hq
  have add := dp.add dq
  have lower := add.sub (tendsto_const_nhds (x := S.B))
  have rl : S.reg (x ⊓ y) := S.reg_lower pl lower (S.bdd.mono fun i h =>
    sub_le_iff_le_add.mpr (((A i).supermod (p i) (q i)).trans (add_le_add le_rfl (h _))))
  have rh : S.reg (x ⊔ y) := S.reg_lower ph lower (S.bdd.mono fun i h =>
    sub_le_iff_le_add'.mpr (((A i).supermod (p i) (q i)).trans (add_le_add (h _) le_rfl)))
  exact ⟨rl,rh,((S.cap rl pl).add (S.cap rh ph)).limit_le add
    (.of_forall fun i => (A i).supermod (p i) (q i))⟩

/-! ## Literal endpoint recovery -/

lemma end_bound (ht : 0 < t) {q : ∀ i, K i} (hq : q = ⊥ ∨ q = ⊤) :
    ∀ᶠ i in F(U), ∀ r, 1 ⬝ₘ (A i).d r - 1 ⬝ₘ (A i).d (q i) -
      t * dist ((A i).cut r) ((A i).cut (q i)) ≤ S.H/t := by
  filter_upwards [S.good,S.energy] with i gi hi r
  have h := ((gi.finite P.one_nonneg).tailDensity_le ht.le).trans hi
  apply le_trans _ ((le_div_iff₀' ht).mpr h)
  rw [Degree.tailDensity]
  rcases hq with rfl|rfl
  · apply le_add_of_le_of_nonneg _ (Degree.put_nonneg ..)
    simpa using (A i).le_call P.one_nonneg r t
  · apply le_add_of_nonneg_of_le (Degree.call_nonneg ..)
    rw [Pi.top_apply, TopHomClass.map_top, dist_rank_of_le le_top, Degree.put_eq,
      (A i).view_top P.one_nonneg, total]
    linear_combination (A i).le_call P.one_nonneg r (-t)

lemma end_lower (ht : 0 < t) {q : ∀ i, K i} (hq : q = ⊥ ∨ q = ⊤)
    (hq' : S.presents q y) (hp : S.presents p x) {D : P.Swatch}
    (hd : Tendsto (fun i => (A i).d (p i)) U (𝓝 D))
    {r : ℝ} (hr : r < 1 ⬝ₘ D - t * dist x y - S.H/t) :
    ∀ᶠ i in F(U), r ≤ 1 ⬝ₘ (A i).d (q i) := by
  have k := ((P.tendsto_dot (tendsto_const_nhds (x := 1)) hd).sub
    ((S.conv hp hq').const_mul t)).sub_const (S.H/t)
  filter_upwards [k.eventually (le_mem_nhds hr), S.end_bound ht hq] with i ki hi
  apply le_trans ki
  linarith only [hi (p i)]

lemma endpoint (hend : p = ⊥ ∨ p = ⊤) (hp : S.presents p x) :
    S.reg x ∧ Tendsto (fun i => (A i).d (p i)) U (𝓝 (S.d x)) := by
  have hd : Tendsto (fun i => (A i).d ⊥) U (𝓝 0) := by simp
  have hx : S.reg x := ⟨_, S.can_of_lower hp fun _ =>
    S.end_lower zero_lt_one hend hp S.presents_bot hd⟩
  obtain ⟨q,hq,dq⟩ := S.recover hx
  refine ⟨hx, (S.cap hx hp).tendsto_pd P.pd_one tendsto_const_nhds fun r hr => ?_⟩
  have k := tendsto_const_div_atTop_nhds_zero_nat S.H
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (k.eventually (gt_mem_nhds (sub_pos.mpr hr)))).exists
  apply S.end_lower (show (0:ℝ) < n by exact_mod_cast hn) hend hp hq dq
  rw [dist_self,mul_zero,sub_zero,lt_sub_comm]
  exact h

def degree : MatrixDegree P M where
  reg := S.reg
  d := S.d
  reg_bot := (S.endpoint (.inl rfl) S.presents_bot).1
  reg_top := (S.endpoint (.inr rfl) S.presents_top).1
  reg_inf hx hy := (S.sort hx hy).1
  reg_sup hx hy := (S.sort hx hy).2.1
  d_bot := tendsto_nhds_unique (S.endpoint (.inl rfl) S.presents_bot).2 (by simp)
  supermod hx hy := (S.sort hx hy).2.2
  bdd := ⟨_,fun _ => S.le_B⟩
  d_eq_zero h := by rw [d,dite_eq_right h]

lemma degree_rusc : S.degree.RUSC :=
  fun _ hx _ he => S.rusc hx he

lemma closed : S.degree.Closed := by
  apply isClosed_iff_forall_filter.mpr
  rintro ⟨x,D⟩ l hl hreg h
  have conv := tendsto_id'.mpr h
  rw [nhds_prod_eq] at conv
  have c : Tendsto Prod.fst l (𝓝 x) := conv.fst
  have d : Tendsto Prod.snd l (𝓝 D) := conv.snd
  have hyp : ∀ᶠ z in l, S.reg z.1 ∧ z.2 ≤ S.d z.1 := le_principal_iff.mp hreg
  have can : S.Can x (1 ⬝ₘ D) := by
    intro ε he r hr
    obtain ⟨z,⟨rz,lz⟩,cz,dz⟩ := (hyp.and ((Metric.tendsto_nhds.mp c ε he).and
      ((P.tendsto_dot tendsto_const_nhds d).eventually (lt_mem_nhds hr)))).exists
    obtain ⟨p,hp,dp⟩ := S.recover rz
    have k : r < 1 ⬝ₘ S.d z.1 := lt_of_lt_of_le dz (P.dot_mono_right P.one_nonneg lz)
    filter_upwards [(S.conv hp (S.rel_rep x)).eventually (gt_mem_nhds cz),
      (P.tendsto_dot tendsto_const_nhds dp).eventually (le_mem_nhds k)] with i a b
    exact ⟨p i,a,b⟩
  have hx : S.reg x := ⟨_,can⟩
  exact ⟨hx,(S.degree_rusc.cap hx c (hyp.mono fun _ => And.left)).limit_le d
    (hyp.mono fun _ => And.right)⟩

end Screen

/-! ## Static closure -/

public theorem MDraft.Good.closure {K : Type*} [Lattice K] [BoundedOrder K]
    {A : MDraft P M K} {e : P.Euler} (g : A.Good e) :
    A.IsClose A.close := by
  obtain ⟨B,hB⟩ := A.bdd
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let S : Screen u (fun _ => A) M := {
    rel := fun a x => Tendsto a u (𝓝 x)
    bot := tendsto_const_nhds
    top := tendsto_const_nhds
    inf := fun h k => h.inf_nhds k
    sup := fun h k => h.sup_nhds k
    conv := fun h k => h.dist k
    rep := fun x _ => x
    iff := tendsto_iff_dist_tendsto_zero
    free := UFree.of_nat hu
    e := fun _ => e
    good := .of_forall fun _ => g
    B := B
    bdd := .of_forall fun _ => hB
    H := _
    energy := .of_forall fun _ => le_rfl
    e_bdd := ⟨_,.of_forall fun _ => le_rfl⟩
  }
  have literal (p : K) := S.limit (p := fun _ => p) tendsto_const_nhds tendsto_const_nhds
  apply MDraft.isClose_of_exists
  refine ⟨S.degree,S.closed,S.degree_rusc,fun p => (literal p).1,fun p => (literal p).2,
    tendsto_nhds_unique tendsto_const_nhds (S.endpoint (.inr rfl) S.presents_top).2, ?_⟩
  intro x hx
  obtain ⟨p,hp,hd⟩ := S.recover hx
  change Tendsto (fun i => A.cut (p i)) u (𝓝 x) at hp
  obtain ⟨ψ,-,hψ⟩ := ((hp.prodMk_nhds hd).mapClusterPt.mono hu).tendsto_subseq
  rw [nhds_prod_eq] at hψ
  obtain ⟨c,d⟩ := tendsto_prod_iff'.mp hψ
  exact ⟨fun i => p (ψ i), hx, c, d⟩

public theorem draftAPI : DraftAPI where
  close := MDraft.Good.closure

/-! ## Ultralimit -/

namespace MatrixDegree
variable {D : ∀ i, MatrixDegree P (L i)}

lemma to_pres (a : ∀ i, L i) (ha : ∀ᶠ i in F(U), (D i).reg (a i)) :
    ∃ p : ∀ i, (D i).Presentation, ∀ᶠ i in F(U), (p i).1 = a i :=
  Screen.pick (T := fun i (p : (D i).Presentation) => p.1 = a i)
     (ha.mono fun _ hi => ⟨⟨_,hi⟩,rfl⟩)

/-- Existence of the geometric (degree) limit, given uniform bounds. -/
public theorem rankLimit_exists (R : RLim U 1 L M) (uf : UFree U)
    {e : ι → P.Euler}
    (g : ∀ᶠ i in (U : Filter ι), (D i).draft.Good (e i))
    (he : ∃ C, ∀ᶠ i in (U : Filter ι), ‖e i‖ ≤ C)
    (hb : ∃ B, ∀ᶠ i in (U : Filter ι), ∀ x, (D i).reg x → (D i).d x ≤ B)
    (h : ∃ H, ∀ᶠ i in (U : Filter ι), ((D i).view 1).energy ≤ H) :
    ∃ E, RankLimit R D E := by
  obtain ⟨B,b⟩ := hb
  obtain ⟨H,hH⟩ := h
  have dist' (a b) : Tendsto (fun i => dist (a i) (b i)) U (𝓝 (dist (R.lim a) (R.lim b))) := by
    simpa [dist_eq_d1] using R.tendsto_d1 a b
  let S : Screen U (fun i => (D i).draft) M := {
    rel := fun a x => R.lim a = x
    bot := R.lim_bot
    top := R.lim_top
    inf := by rintro _ _ _ _ rfl rfl; exact R.lim_inf _ _
    sup := by rintro _ _ _ _ rfl rfl; exact R.lim_sup _ _
    conv := by rintro _ _ _ _ rfl rfl; exact dist' _ _
    rep := R.rep
    iff := by
      intro a x
      simpa [R.lim_rep,dist_eq_d1] using R.lim_eq_iff (x := a) (y := R.rep x)
    free := uf
    e := e
    good := g
    B := B
    bdd := b.mono fun _ hi p => hi _ p.2
    H := H
    energy := by simpa
    e_bdd := he
  }
  refine ⟨S.degree,S.closed,S.degree_rusc,⟨_,b⟩,?_,?_,?_,?_⟩
  · intro a t ha ht
    obtain ⟨p,hp⟩ := to_pres a ha
    exact (S.limit (p := p) (R.lim_congr hp)
      (ht.congr' (hp.mono fun i hi => congrArg (D i).d hi.symm))).1
  · intro a ha hr
    obtain ⟨p,hp⟩ := to_pres a ha
    exact (S.cap (p := p) hr (R.lim_congr hp)).mono
      (hp.mono fun _ hi => (congrArg _ hi.symm).le)
  · intro x hx
    obtain ⟨p,hp,hd⟩ := S.recover hx
    exact ⟨fun i => (p i).1, hp,hx,.of_forall fun i => (p i).2,hd⟩
  · exact ⟨R.lim_top,S.degree.reg_top,.of_forall fun i => (D i).reg_top,
      (S.endpoint (.inr rfl) S.presents_top).2⟩

end MatrixDegree
end OAI.NumberTheory.BSD.Paints
