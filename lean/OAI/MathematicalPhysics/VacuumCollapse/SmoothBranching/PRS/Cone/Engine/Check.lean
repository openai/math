module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Endpoint

/-!
# Perturbation checklist through change of page

A frame-change drifts the generator by an operator of order zero,
with the difference in drift between actual and nominal infinitesimal
in that class. The tiny static corrections in the checklist therefore
work in both frames (with a change in price).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Engine

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Render Render.High Ultra Micro Cyl Filter
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Micro.FastC
sb_fix_matrix

section
variable {s τ ε m n b : ℝ} {g g₀ F G A : Endo}

private lemma eb_add (f g A : Endo) (u : Wave) :
    eb (f+g) A u = eb f A u + eb g A u := by
  simp only [eb, LinearMap.add_apply, map_add, pair_add_left, pair_add_right, Complex.add_re]
  abel

private lemma eb_plus (g A B : Endo) (u : Wave) :
    eb g (A+B) u = eb g A u + eb g B u := by
  simp only [eb, LinearMap.add_apply, pair_add_right, Complex.add_re]
  abel

private lemma ball_eb {u : Wave} {R : ℝ}
    (hg : Bd (vsob s) (vsob s) g m)
    (ha : Bd (vsob s) (vsob (-s)) A b)
    (hx : Ball (vsob s) u R) :
    |eb g A u| ≤ 2 * m * b * R^2 := by
  rw [show 2*m*b*R^2 = m*R*(b*R)+R*(b*(m*R)) by ring]
  have j := hg.ap hx
  refine (abs_add_le ..).trans (add_le_add ((Complex.abs_re_le_norm _).trans ?_)
    ((Complex.abs_re_le_norm _).trans ?_))
  · exact Ball.pair_le (by simpa only [vsob_neg, inv_inv]) (ha.ap hx)
  · exact Ball.pair_le (by simpa only [vsob_neg, inv_inv]) (ha.ap j)

private lemma corrects
    (h : Corrects s τ g₀ g A)
    (hF : Bd (vsob s) (vsob s) F m)
    (hG : Bd (vsob s) (vsob s) G n)
    (hA : Bd (vsob s) (vsob (-s)) A b)
    (hτ : τ ≤ ε)
    (he : τ + 2*m*τ + 2*n*(b+τ) ≤ ε) :
    Corrects s ε (g₀ + F) (g + (F + G)) A := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨C,hc.mono hτ,fun u hu R hr => ?_⟩
  rw [eb_add,eb_add,eb_add,eb_plus F, ← add_assoc, add_sub_right_comm,
    add_sub_add_comm, add_sub_cancel_left]
  refine (abs_add_le ..).trans ((add_le_add
    ((abs_add_le ..).trans (add_le_add (h u hu R hr) (ball_eb hF hc hr)))
    (ball_eb hG (hA.add hc) hr)).trans ?_)
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

end

local notation "ℬ" => Budget.base

variable {k : ℕ} {s ε : ℝ} {τ : Hy ℝ}

private lemma small_le (hx : τ ≺₀ 1) (h : 0 < ε) : Ev (τ ≤ ε) :=
  ((hx.strict (.of_forall one_ne_zero)).lt_mul h).mono fun h =>
    (le_abs_self τ).trans (by simpa using h.le)

private lemma ev_corrects {g g₀ F G A : Hy Endo}
    (h : Ev (Corrects s τ g₀ g A))
    (hF : BOp s s F)
    (hG : RBd (ℬ).Little (vsob s) (vsob s) G 1)
    (hA : BOp s (-s) A)
    (ht : τ ≺₀ 1) (he : 0 < ε) :
    Ev (Corrects s ε (g₀ + F) (g + (F + G)) A) := by
  obtain ⟨m,hf,hm⟩ := hF
  obtain ⟨n,hg,hn⟩ := hG
  obtain ⟨b,ha,hb⟩ := hA
  rw [Budget.bound_base] at hm hb
  rw [Budget.little_base] at hn
  have hcost : τ + 2*m*τ + 2*n*(b+τ) ≺₀ 1 := by
    refine (ht.add ?_).add ?_
    · simpa using ((Bound.const 2).mul hm).mul_little ht
    · simpa using ((Bound.const 2).mul_little hn).mul_bound (hb.add ht.bound)
  exact filter_all _ => corrects ¡h ¡hf ¡hg ¡ha ¡(small_le ht he) ¡(small_le hcost he)

private lemma rq [QuantAPI] {a : Hy Sym}
    (h : Ev (HClass k (2*s) a)) (hb : Ev (UnitBound k a ε)) :
    BOp s (-s) (requant a) := by
  have hc : Ev (HClass 0 (2*s) a) := h.mono fun h => h.of_le (Nat.zero_le _)
  refine BOp.of_ord (ps_requant (UnitGrade.exterior ⟨hc, fun z hz => ?_⟩)).ord
  refine ⟨?_, ?_⟩
  · filter_upwards [hc,hz] with _ h hz using h.cd (rad_pos_iff.mp (hz ▸ zero_lt_one))
  simp only [jnorm_zero, Budget.bound_base, bound_one_iff]
  refine ⟨ε, ?_⟩
  filter_upwards [hb,hz] with _ hb hz
  simpa using hb _ hz 0 (Nat.zero_le _)

private lemma meter_cost : BOp s (-s) (meter s) := by
  have h := bd_weightOp (vsob (I := Pol) (n := 4) (2*s)) (vsob (-s))
  rw [← vsob_add, show -s+2*s=s by ring] at h
  exact ⟨1,.of_forall h,.const _⟩

private lemma ev_offsets {n : ℤ} {P : Hy (ℤ → Prop)}
    (h : ∀ j, |j| ≤ n → Ev (P j)) :
    Ev (∀ j, |j| ≤ n → P j) :=
  (eventually_all_finite (I := {j | |j| ≤ n})
    (by simp_rw [abs_le]; exact Set.finite_Icc ..)).mpr h

private lemma tests [QuantAPI] {g g₀ F G : Hy Endo}
    (h : Ev (Tests k s τ g₀ g))
    (hF : ∀ r : ℝ, BOp r r F)
    (hG : ∀ j : ℤ, |j| ≤ 4 → RBd (ℬ).Little (vsob (s+j)) (vsob (s+j)) G 1)
    (ht : τ ≺₀ 1) (hp : Ev (0 < τ)) (he : 0 < ε) :
    Ev (Tests k s ε (g₀ + F) (g + (F + G))) := by
  refine ev_imp.mp (ev_imp.mp (ev_imp.mp
    (.of_forall (Tests.mk (k := k) (s := s) (τ := ε) (nominal := g₀+F)
      (actual := g+(F+G)))) ?p) ?b) ?t
  case p =>
    refine ev_offsets fun j hj => ?_
    obtain ⟨_,hb,_⟩ := (hF _).add (hG j hj).bound
    filter_upwards [h,hb] with _ h hb
    obtain ⟨_,hp,h⟩ := h.price j hj
    exact ⟨_, add_nonneg hp hb.nonneg, EnergyLE.add h (.of_bound hb)⟩
  case b =>
    exact ev_offsets fun j hj => ev_corrects (h.mono fun h => h.basic j hj)
      (hF _) (hG j (by omega)) meter_cost ht he
  case t =>
    refine ev_forall.mpr fun a => ev_imp.mpr fun ha => ev_imp.mpr fun hb => ?_
    have hg := hG 0 (by decide)
    rw [Int.cast_zero,add_zero] at hg
    refine ev_corrects ?_ (hF _) hg (rq ha hb) ht he
    filter_upwards [h,hp,ha,hb,small_le ht he] with _ h hp ha hb le
    exact h.transport a ha (hb.mono (antitoneOn_inv_pos hp he le))

/-- Change in first-order part. -/
def shift (Q P : Page) (c : Config) : Endo :=
  (Q.diff c).op c.para - (P.diff c).op c.para

lemma l_shift (Q P : Page) (c : Config) (Δ : Change) :
    Q.L c Δ = P.L c Δ + shift Q P c := by
  unfold Page.L shift
  abel

variable {Q P : Hy Page} {c : Config} {Δ : Hy Change}

/-- Two pages with comparable first-order parts (and identical
residue). Nominal control is needed on the *target* only. -/
structure Tilts (c : Config) (P Q : Hy Page) : Prop where
  same : Ev (P.v c = Q.v c)
  cost (s : ℝ) : BOp (s+1) s (shift Q P c)
  target : Nominal Q c

private def drift (Q P : Page) (c : Config) (e : Bool) : Endo :=
  (-Complex.I * c.time e) • (shift Q P c ∘ₗ cutOp (Chart.η c.w))

private lemma gen_shift {Q P : Page} (h : P.v c = Q.v c)
    (Δ : Change) (e : Bool) :
    Q.gen c Δ e = P.gen c Δ e + drift Q P c e ∘ₗ (requant (Q.v c) + Δ.2) := by
  simp only [Page.gen, Page.Vop, Page.core, h, drift]
  rw [l_shift Q P, LinearMap.add_comp, smul_add, LinearMap.smul_comp,
    LinearMap.comp_assoc]

lemma Tilts.check [QuantAPI] (h : Tilts c P Q) (he : 0 < ε)
    (hΔ : Tested P c k s Δ) :
    Ev (Check Q c k s ε Δ) := by
  obtain ⟨τ,ht,hp,hc⟩ := hΔ
  suffices hh : Ev (∀ e, Tests k s ε (Q.gen c 0 e) (Q.gen c Δ e)) by
    filter_upwards [hc,hh,small_le ht.little he] with _ hc hh hl
    exact ⟨hc.small.mono hl,hc.real,hh⟩
  refine eventually_all.mpr fun e => ?_
  have hd (r : ℝ) : BOp (r+1) r (drift Q P c e) :=
    ((h.cost r).chain (.of_ord h.target.crop)).scale _
  have hd' (j : ℤ) (hj : |j| ≤ 4) :
      RBd (ℬ).Little (vsob (s+j)) (vsob (s+j)) (drift Q P c e ∘ₗ Δ.2) 1 := by
    have hΔ : Tested P c k s Δ := ⟨τ,ht,hp,hc⟩
    simpa using RBd.comp_right (hd _) (hΔ.second j (by omega))
  have hs := tests (hc.mono fun h => h.tests e)
    (fun r => (hd r).chain (.of_ord h.target.v))
    hd' ht.little hp he
  filter_upwards [hs,h.same] with _ hs he
  rwa [gen_shift he,gen_shift he, Prod.snd_zero, add_zero, LinearMap.comp_add]

private def first (P : Page) (c : Config) : Endo :=
  ∑ i, c.para.pmul (fun x => cpx ((P.diff c).b i x)) ∘ₗ (-vdiffOp i)

def Ink (c : Config) (P : Hy Page) : Prop :=
  ∀ i, (P.diff c).b i ≲g[torGauge (sob 50000)] 1

section
variable [QuantAPI] [SignCompareAPI] [SignSymbolAPI]

private lemma first_op (h : Ink c P) : BOp (s+1) s (first P c) :=
  RBd.sum fun i _ => BOp.chain (b := s)
    (.of_ord (quant_pmul (.standard c.para _) le_rfl (cpx_tor (h i))).ord)
    (.of_ord (Quant.vdiff (g := 0) i).neg.ord)

lemma tilts (hp : Ink c P) (hq : Ink c Q)
    (ha : Ev ((P.diff c).a = (Q.diff c).a))
    (hv : Ev (P.v c = Q.v c)) (hn : Nominal Q c) :
    Tilts c P Q := by
  refine ⟨hv,fun _ => ((first_op hq).sub (first_op hp)).congr ?_,hn⟩
  filter_upwards [ha] with _ ha
  rw [shift, DiffOp.op_def, DiffOp.op_def, ha, add_sub_add_left_eq_sub]
  rfl

end

open scoped Render.ModuleShortcut

private def gap (c : Config) (Y : SceneCard) (d : Data) : Tiles →ₗ[ℝ] Tiles :=
  LinearMap.pi fun i =>
    (-(shift (Y.focus i) (page d 0 i) c).restrictScalars ℝ) ∘ₗ LinearMap.proj i

private lemma g_gap {Y : Hy SceneCard} {d : Hy Data} {z : Hy Tiles} {r : Hy ℝ}
    (h : ∀ i : Hy ℤ, Tilts c (page d 0 i) (Y.focus i))
    (hz : z ≲g[tilesH (s+1)] r) : gap c Y d z ≲g[tilesH s] r :=
  g_tiles.mpr fun i => (((h i).cost s).apply (g_tiles.mp hz i)).neg

variable [QuantAPI]

private lemma tilt_allowed {Y : Hy SceneCard} {d : Hy Data} {Δ : Hy Changes}
    (h : ∀ i : Hy ℤ, Tilts c (page d 0 i) (Y.focus i))
    (hl : ∀ i : Hy ℤ, Tested (page d 0 i) c k 20 (Δ i))
    (ht : ∀ i : Hy ℤ, Tested (page d 0 i) c k s (Δ i)) :
    Allowed c k s Y Δ := by
  have one (n : ℕ) : Ev (PassHere c k s (1 / (n+1 : ℝ)) Y Δ) :=
    ev_forall.mpr fun i => ev_and.mpr
      ⟨(h i).check (by positivity) (hl i), (h i).check (by positivity) (ht i)⟩
  obtain ⟨n,hn,hp⟩ := overspill _ one
  refine ⟨1 / (n+1 : ℝ), ?_, .of_forall (by intro; positivity), hp.mono Or.inr⟩
  rw [← little_one_iff, little_iff_isLittleO, Asymptotics.isLittleO_one_iff]
  exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hn.tendsto

lemma trial {M : Mode} {m : ℕ} {W : Theatre} {S : Finset ℝ}
    {L : Loom} {low : Hy (Force →ₗ[ℝ] Ctrl)} {d₀ : Data} {op : Ctrl → Force}
    (h : Ready M k m W S ε L (fun _ => low))
    (hk : 1000000 ≤ k) (hi : (20:ℝ) ∈ S)
    (near : ∀ d : Hy Data, W.near d)
    (fair : ∀ s ∈ S, ∀ d : Hy Data, Tier M k W d 0 1 20 (max 20 s))
    (hop : ∀ d : Hy Data, Ev ((W.castMap d 0).op = op))
    (ht : ∀ (d : Hy Data) (i : Hy ℤ), Tilts L.cfg (page d₀ 0 i) ((W.castMap d 0).focus i)) :
    ∃ τ C, Trial (fun _ => op) M 0 k m {d₀} W S ε L (fun _ => low) τ C := by
  obtain ⟨τ,C,hτ,hp,hc⟩ := trial_parameters
  refine ⟨τ,C,h,hk,hi,hτ,hp,hc,fun _ => near _,fun hs _ _ => fair _ hs _,?_,?_,
    fun _ => hop _,?_,?_,?_⟩
  · intros
    simp only [sub_self]
    exact ctrlC_solid.valid.evValid.zero
  · intro s hs d hd Δ ha
    change Ev (d = d₀) at hd
    have aux (v : ℝ) (hv : v ∈ S) (i : Hy ℤ) : Tested (page d₀ 0 i) L.cfg m v (Δ i) := by
      refine ⟨τ,hτ,hp,?_⟩
      filter_upwards [ha,hd] with _ ha hd
      rw [← hd]; exact ha _ _ hv
    exact tilt_allowed (ht d) (aux _ hi) (aux _ hs)
  · intro s _
    refine ⟨_,.of_forall ?_, fun {_ _} => g_gap (ht d₀)⟩
    intro _ _ hd Δ f
    obtain rfl := Set.mem_singleton_iff.mp hd
    funext i
    rw [Pi.add_apply,Machine.warped_apply,
      l_shift ((W.castMap _ _).focus i) (page _ 0 i), LinearMap.add_apply]
    exact (add_neg_cancel_right ..).symm
  · refine .of_forall fun n hn d _ f _ => ?_
    obtain rfl := zero_dvd_iff.mp hn
    simp [Loops]
  · refine .of_forall fun n hn d _ Δ _ f _ => ?_
    obtain rfl := zero_dvd_iff.mp hn
    simp [Function.Periodic]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Engine
