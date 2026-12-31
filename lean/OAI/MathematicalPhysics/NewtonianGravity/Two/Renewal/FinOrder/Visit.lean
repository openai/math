module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.FinOrder.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Read
public import OAI.MathematicalPhysics.NewtonianGravity.Convergence
import OAI.MathematicalPhysics.NewtonianGravity.IntegralConv
import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.FinOrder

set_option maxSynthPendingDepth 3

open Filter Function Metric Set Symp
open scoped Topology ContDiff

open scoped FastNormed

section

/-! ## Trials -/

structure Trial (ι : Type) where
  k : ℕ
  pos : 1 ≤ k
  l : Filter ι
  weight : ι → ℝ
  /-- Require a zero limit in the weighted difference? -/
  zero : Prop

variable {ι : Type}
abbrev Node (ι : Type) := Option (ι × Bool)
def sample (b : Bool) (i : ι) : Node ι := some (i, b)

variable (q : Trial ι)

/-- Filter including the base point as well as both sides of the pair. -/
def Trial.total : Filter (Node ι) :=
  pure none ⊔ (map (sample false) q.l ⊔ map (sample true) q.l)

theorem total_iff {P : Node ι → Prop} :
    (∀ᶠ n in q.total, P n) ↔ P none ∧ ∀ b, ∀ᶠ i in q.l, P (sample b i) := by
  rw [Trial.total, eventually_sup, eventually_pure, eventually_sup, eventually_map,
    eventually_map, Bool.forall_bool]

theorem total_prod {X : Type} {l : Filter X} {P : Node ι × X → Prop} :
    (∀ᶠ z in q.total ×ˢ l, P z) ↔
      (∀ᶠ x in l, P (none, x)) ∧ ∀ b, ∀ᶠ z in q.l ×ˢ l, P (sample b z.1, z.2) := by
  rw [Trial.total, sup_prod, pure_prod, sup_prod, prod_map_left, prod_map_left,
    eventually_sup, eventually_map, eventually_sup, eventually_map, eventually_map,
    Bool.forall_bool]
  rfl

abbrev Trial.j := q.k - 1

theorem Trial.jet_le : (q.j : ℕ∞ω) + 1 ≤ q.k := by
  exact_mod_cast Nat.le_of_eq (Nat.sub_add_cancel q.pos)
theorem Trial.lower : (q.j : ℕ∞ω) ≤ q.k := by exact_mod_cast Nat.sub_le q.k 1
theorem Trial.ne : (q.k : ℕ∞ω) ≠ 0 := by exact_mod_cast (show 0 < q.k from q.pos).ne'

section
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Fits (x : E) (f : Node ι → E → F) : Prop where
  conv (b) : CConv q.k q.l x (fun i => f (sample b i)) (f none)
  slope : ∃ d, CConv q.j q.l x
      (fun i y => q.weight i • (f (sample true i) y - f (sample false i) y)) d ∧
    (q.zero → d = 0)

variable {q} {x : E}

namespace Fits
variable {f g : Node ι → E → F}

theorem fixed {f : E → F} (hf : ContDiffAt ℝ q.k f x) :
    Fits q x (fun _ => f) where
  conv _ := cConv_fixed (hf.eventually (by simp))
  slope := ⟨0, by simp only [sub_self, smul_zero]; exact cConv_zero, fun _ => rfl⟩

theorem congr (hf : Fits q x f)
    (he : ∀ᶠ z in q.total ×ˢ 𝓝 x, g z.1 z.2 = f z.1 z.2) : Fits q x g := by
  obtain ⟨e₀, e⟩ := (total_prod q).mp he
  obtain ⟨d, hd, h⟩ := hf.slope
  refine ⟨fun b => (hf.conv b).congr (e b) e₀, d, hd.congr ?_ .rfl, h⟩
  filter_upwards [e true, e false] with z h₁ h₂
  rw [h₁, h₂]

theorem tendsto (hf : Fits q x f) :
    Tendsto (fun z => f z.1 z.2) (q.total ×ˢ 𝓝 x) (𝓝 (f none x)) := by
  intro S hS
  exact (total_prod q).mpr
    ⟨(hf.conv true).contDiffAt.continuousAt hS, fun b => (hf.conv b).tendsto hS⟩

theorem smooth (hf : Fits q x f) :
    ∀ᶠ z in q.total ×ˢ 𝓝 x, ContDiffAt ℝ q.k (f z.1) z.2 :=
  (total_prod q).mpr ⟨(hf.conv true).contDiffAt.eventually (by simp),
    fun b => (hf.conv b).eventually_contDiffAt⟩

theorem deriv (hf : Fits q x f) :
    Tendsto (fun z => fderiv ℝ (f z.1) z.2) (q.total ×ˢ 𝓝 x)
      (𝓝 (fderiv ℝ (f none) x)) := by
  intro S hS
  exact (total_prod q).mpr
    ⟨((hf.conv true).fderiv q.jet_le).contDiffAt.continuousAt hS,
      fun b => ((hf.conv b).fderiv q.jet_le).tendsto hS⟩

theorem pair {g : Node ι → E → G} (hf : Fits q x f) (hg : Fits q x g) :
    Fits q x (fun n y => (f n y, g n y)) := by
  obtain ⟨d, hd, d₀⟩ := hf.slope
  obtain ⟨s, hs, s₀⟩ := hg.slope
  refine ⟨fun b => (hf.conv b).prodMk (hg.conv b), _, hd.prodMk hs, fun h => ?_⟩
  rw [d₀ h, s₀ h]
  rfl

end Fits

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

/-- Passing a weighted input difference through the same moving function. -/
private theorem chain {f : ι → F → G} {g h : ι → E → F} {p : F → G} {r d : E → F}
    (hf : CConv q.k q.l (r x) f p)
    (hg : CConv q.k q.l x g r)
    (hh : CConv q.k q.l x h r)
    (hd : CConv q.j q.l x (fun i y => q.weight i • (g i y - h i y)) d) :
    CConv q.j q.l x
      (fun i y => q.weight i • (f i (g i y) - f i (h i y)))
      (fun y => fderiv ℝ p (r y) (d y)) := by
  have both := hh.prodMk hg
  have lim := (both.of_le q.lower).post (hf.secantL q.jet_le)
  refine (lim.clm_apply hd).congr ?_ ?_
  · filter_upwards [both.tendsto_nhds.eventually (hf.eventually_secantL_apply q.ne)] with z h
    rw [map_smul, h]
  · exact Eventually.of_forall fun _ => by simp only [secantL_self]

theorem Fits.post {f : Node ι → E → F} {g : Node ι → F → G}
    (hf : Fits q x f) (hg : Fits q (f none x) g) :
    Fits q x (fun n y => g n (f n y)) := by
  obtain ⟨d, hd, d₀⟩ := hf.slope
  obtain ⟨s, hs, s₀⟩ := hg.slope
  have h₁ := chain (hg.conv true) (hf.conv true) (hf.conv false) hd
  have h₂ := ((hf.conv false).of_le q.lower).post hs
  refine ⟨fun b => (hf.conv b).post (hg.conv b), _, (h₁.add h₂).congr ?_ .rfl,
    fun h => ?_⟩
  · exact Eventually.of_forall fun _ => by rw [← smul_add, sub_add_sub_cancel]
  · rw [d₀ h, s₀ h]
    funext y
    simp only [Pi.zero_apply, map_zero, add_zero]

theorem inv_cConv {k : ℕ} {l : Filter ι} {f : ι → E ≃ F} {g : E ≃ F}
    (hf : CConv k l x (fun i => ⇑(f i)) g) (hk : 1 ≤ k)
    (hd : (fderiv ℝ g x).IsInvertible) :
    CConv k l (g x) (fun i => ⇑(f i).symm) g.symm := by
  have conv : CConv k l (g x, x)
      (fun i y => f i y.2 - y.1) (fun y => g y.2 - y.1) :=
    (cConv_id.snd.post hf).sub cConv_id.fst
  have h := conv.implicit (by exact_mod_cast hk) (sub_self _)
    (by simpa only [fderiv_sub_const] using hd)
  refine h.conv.congr (h.solves.mono fun _ e => ?_) (h.limit.mono fun _ e => ?_)
  · exact ((f _).eq_symm_apply.mpr (sub_eq_zero.mp e)).symm
  · exact (g.eq_symm_apply.mpr (sub_eq_zero.mp e)).symm

/-- Inversion. For the difference, compose the inverse of one branch into
both forward branches, then postcompose with the other inverse (`chain`). -/
theorem Fits.inv {f : Node ι → E ≃ F} (hf : Fits q x (fun n => ⇑(f n)))
    (hd : (fderiv ℝ (f none) x).IsInvertible) :
    Fits q (f none x) (fun n => ⇑(f n).symm) := by
  have inv b := inv_cConv (hf.conv b) q.pos hd
  obtain ⟨d, h, d₀⟩ := hf.slope
  rw [← (f none).symm_apply_apply x] at hf h
  have h₁ := (inv false).post (hf.conv true)
  have h₂ := (inv false).post (hf.conv false)
  have h₃ := chain (f := fun i => ⇑(f (sample true i)).symm)
    (p := ⇑(f none).symm) (by
      rw [Equiv.symm_apply_apply]
      exact inv true)
    h₁ h₂ (((inv false).of_le q.lower).post h)
  refine ⟨inv, _, h₃.neg.congr ?_ .rfl, fun hz => ?_⟩
  · exact Eventually.of_forall fun _ => by
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, ← smul_neg, neg_sub]
  · rw [d₀ hz]
    funext y
    simp only [Pi.zero_apply, map_zero, neg_zero]

end

/-! ## Also running symplectic checks -/

variable {d : ℕ}

structure Shot (x : PC d) (f : Node ι → Map d) (r : Node ι → ℝ) : Prop
    extends Fits q x (fun n => ⇑(f n)) where
  sound : ∀ᶠ z in q.total ×ˢ 𝓝 x, r z.1 ≠ 0 ∧
    Preserves (r z.1 • std d) (std d) (fderiv ℝ (f z.1) z.2)

variable {q} {x : PC d}

namespace Shot

variable {f g : Node ι → Map d} {r s : Node ι → ℝ}

theorem fixed {f : Map d} {a : ℝ} (hf : Ratio f a) :
    Shot q x (fun _ => f) (fun _ => a) :=
  ⟨.fixed hf.contDiff.contDiffAt, Eventually.of_forall fun _ => ⟨hf.ne, hf.preserves _⟩⟩

theorem trans (hf : Shot q x f r) (hg : Shot q (f none x) g s) :
    Shot q x (fun n => (f n).trans (g n)) (fun n => r n * s n) := by
  have t := tendsto_fst.prodMk hf.tendsto
  refine ⟨hf.toFits.post hg.toFits, ?_⟩
  filter_upwards [hf.sound, t.eventually hg.sound, hf.smooth, t.eventually hg.smooth]
    with z F G hf hg
  refine ⟨mul_ne_zero F.1 G.1, ?_⟩
  rw [Equiv.coe_trans, fderiv_comp z.2 (hg.differentiableAt q.ne) (hf.differentiableAt q.ne),
    mul_comm]
  exact G.2.comp_scaled F.2

theorem symm (hf : Shot q x f r) :
    Shot q (f none x) (fun n => (f n).symm) (fun n => (r n)⁻¹) := by
  obtain ⟨hne, hp⟩ := ((total_prod q).mp hf.sound).1.self_of_nhds
  have inv := hf.toFits.inv (hp.isInvertible ((isSymp_std d).smul hne))
  refine ⟨inv, ?_⟩
  have t := tendsto_fst.prodMk inv.tendsto
  rw [Equiv.symm_apply_apply] at t
  filter_upwards [inv.smooth, t.eventually hf.smooth, t.eventually hf.sound] with z hg hf hp
  have h := fderiv_comp z.2 (hf.differentiableAt q.ne) (hg.differentiableAt q.ne)
  rw [show f z.1 ∘ (f z.1).symm = id from funext (f z.1).right_inv, fderiv_id] at h
  refine ⟨inv_ne_zero hp.1, ?_⟩
  have h' := (hp.2.rightInverse (C := fderiv ℝ (f z.1).symm z.2)
    (fun x => congrArg (fun A => A x) h.symm)).smul (r z.1)⁻¹
  rwa [inv_smul_smul₀ hp.1] at h'

theorem rate (hf : Shot q x f r) (eq : ∀ᶠ n in q.total, r n = s n) :
    Shot q x f s := by
  refine ⟨hf.toFits, ?_⟩
  filter_upwards [hf.sound, tendsto_fst.eventually eq] with z h e
  rwa [← e]

theorem trans_one (hf : Shot q x f r) (hg : Shot q (f none x) g (fun _ => 1)) :
    Shot q x (fun n => (f n).trans (g n)) r := by simpa only [mul_one] using hf.trans hg

theorem scale (hr : Fits q x (fun n _ => r n)) (hne : r none ≠ 0) :
    Shot q x (fun n => dil (r n)) (fun n => (r n)^2) := by
  have hy := hr.pair (Fits.fixed contDiffAt_id)
  have h := hy.post (Fits.fixed (contDiffAt_fst.smul contDiffAt_snd))
  have e := hr.tendsto.eventually (eventually_ne_nhds hne)
  refine ⟨h.congr (e.mono fun _ hz => dil_apply hz _),
    e.mono fun z hz => ⟨pow_ne_zero _ hz, (ratio_dil hz).preserves _⟩⟩

end Shot

/-! ### Open conditions -/

variable {K S : Set (PC d)} {f g : Node ι → Map d} {r s : Node ι → ℝ}

/-- Passing trials on an entire patch. -/
def Shots (q : Trial ι) (K : Set (PC d)) (f : Node ι → Map d) (r : Node ι → ℝ) : Prop :=
  ∀ x ∈ K, Shot q x f r

namespace Shots

theorem regular (hf : Shots q K f r) (hK : IsCompact K) :
    ∀ᶠ n in q.total, CSym q.k (f n) K (r n) := by
  have h : ∀ᶠ z in q.total ×ˢ 𝓝ˢ K, ContDiffAt ℝ q.k (f z.1) z.2 ∧
      Preserves (r z.1 • std d) (std d) (fderiv ℝ (f z.1) z.2) :=
    hK.mem_prod_nhdsSet_of_forall (fun x hx =>
      (hf x hx).smooth.and ((hf x hx).sound.mono fun _ h => h.2))
  exact h.curry.mono fun _ h => ⟨fun _ hx => (h.self_of_nhdsSet _ hx).1,
    fun _ hx => (h.filter_mono (nhds_le_nhdsSet hx)).mono fun _ hy => hy.2⟩

theorem inside (hf : Shots q K f r) (hK : IsCompact K)
    (h : MapsTo (f none) K (interior S)) :
    ∀ᶠ n in q.total, MapsTo (f n) K (interior S) :=
  (IsCompact.ng_eventually_forall (P := fun n x => f n x ∈ interior S) hK (fun x hx =>
    (hf x hx).tendsto.eventually (isOpen_interior.eventually_mem (h hx)))).mono
    fun _ h _ hx => h _ hx

theorem bound (hf : Shots q K f r) (hK : IsCompact K)
    {θ : ℝ} (h : Contracts (f none) K θ) :
    ∀ᶠ n in q.total, Contracts (f n) K θ :=
  IsCompact.ng_eventually_forall hK fun x hx => (hf x hx).deriv.norm.eventually (gt_mem_nhds (h x hx))

theorem separate (hf : Shots q K f r) (hg : Shots q K g s) (hK : IsCompact K)
    (h : Disjoint (f none '' K) (g none '' K)) :
    ∀ᶠ n in q.total, Disjoint (f n '' K) (g n '' K) := by
  suffices ∀ᶠ n in q.total, ∀ z ∈ K ×ˢ K, f n z.1 ≠ g n z.2 from
    this.mono fun _ h => disjoint_left.mpr (by
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, eq⟩
      exact h (x,y) ⟨hx,hy⟩ eq.symm)
  apply IsCompact.ng_eventually_forall (hK.prod hK)
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  rw [nhds_prod_eq]
  have hne : f none x - g none y ≠ 0 := sub_ne_zero.mpr
    (fun e => disjoint_left.mp h (mem_image_of_mem _ hx) ⟨y, hy, e.symm⟩)
  exact ((((hf x hx).tendsto.comp (tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd))).sub
    ((hg y hy).tendsto.comp (tendsto_fst.prodMk (tendsto_snd.comp tendsto_snd)))).eventually_ne
      hne).mono fun _ h => sub_ne_zero.mp h

end Shots

end

/-!
## Sending trials through a substitution

Suppose we're testing a family of tables against some trial (see `Trial`),
on the **interiors** of all edge patches, and have security at the base node.
Then the child tables pass the trial up to and including patch boundaries.
In fact the same is true of all observations (except of course the table
observations of the parent).

We also obtain stability: all the geometric checks, other than at input
tables themselves, go through for sufficiently late samples.
-/

variable {d : ℕ} {m : Machine d} {ι : Type}

structure Plan (s : Scheme m) (p : Problem d) (a : Door d) (M : ℝ) : Prop
    extends s.Planned p.q M p.patch p.holes (a.model M) where
  valid : p.Valid
  door : a ∈ p.doors

def Lands (T : Table m) : Prop :=
  ∀ e : m.Edge, MapsTo (T.act e) e.K (interior m.disk)

/-- One more lookup margin: the child through returns also land in the disk. -/
structure Secure (s : Scheme m) (a : Door d) (M θ : ℝ) (T : Table m) (k : ℕ) : Prop
    extends Safe s a M θ T k where
  child : Lands (s.step T)

def Checks (q : Trial ι) (T : Node ι → Table m) : Prop :=
  ∀ e : m.Edge, Shots q (interior e.K) (fun n => T n e) (fun _ => 1)

variable {s : Scheme m} {p : Problem d} {a : Door d} {M θ : ℝ} {k : ℕ}
variable {q : Trial ι} {T : Node ι → Table m}

theorem disk_compact (m : Machine d) : IsCompact m.disk :=
  isCompact_closedBall ..

theorem word_ratio (e : m.Edge) : Ratio e.G 1 := e.word.isChart

namespace Plan

variable (hp : Plan s p a M)
include hp

theorem pos : 0 < M := two_pos.trans_le hp.radix

theorem band_compact (b : Bool) : IsCompact (a.band M b) :=
  (hp.valid.door a hp.door).band_compact hp.pos b

theorem patch (e : m.Edge) : IsPatch e.K :=
  hp.valid.patch (hp.enlarges.edge e).compact (hp.enlarges.edge e).convex

theorem band_sub (b : Bool) : a.band M b ⊆ m.disk := by
  intro x hx
  have box := (hp.valid.door a hp.door).band_box (one_le_two.trans hp.radix) b hx
  exact closedBall_subset_closedBall hp.enlarges.radius.le (hp.valid.room ⟨a, hp.door, b, box⟩)

theorem obs {f K entry} (hf : Obs s a M f K entry) : IsCompact K := by
  cases hf with
  | entry e | place e => exact (hp.patch e).compact
  | emb => exact disk_compact m
  | link b | linkPlace b => exact hp.band_compact b

end Plan

namespace Plan

variable (hp : Plan s p a M) (hs : Secure s a M θ (T none) k) (ht : Checks q T)

include hp ht in
theorem factor (x : PC d) : Fits q x (fun n _ => s.factor (T n)) := by
  let Q := s.cal.q
  let P := s.cal.p
  let f (z : PC d × PC d) := 1 + (1 / 2) * (s.cal.coeff *
    ((z.1 - Q.site).1 s.cal.axis + (z.2 - P.site).2 s.cal.axis))
  have hf : ContDiff ℝ q.k f := by unfold f; cd
  have read (r : Probe m) (hr : r.site ∈ interior r.edge.K) :
      Fits q x (fun n _ => T n r.edge r.site) :=
    (Fits.fixed (f := fun _ => r.site) contDiffAt_const).post (ht r.edge _ hr).toFits
  exact ((read Q hp.cal_q.2).pair (read P hp.cal_p.2)).post (.fixed hf.contDiffAt)

include hs in
theorem pivot_ne : s.factor (T none) ≠ 0 := ((half_pos one_pos).trans hs.factor.1).ne'

include hp hs ht
private theorem correction_aux (i : m.Phase) (x : PC d) (hx : x ∈ m.disk)
    (u : List (Move m)) (hu : u <+: insertions (s.chart i)) :
    Shot q x (fun n => run (s.move (T n)) (.inflate (.refl _) false :: u))
      (fun n => s.factor (T n) ^ 2) := by
  induction u using List.reverseRecOn with
  | nil =>
    exact Shot.scale (hp.factor ht x) (pivot_ne hs)
  | append_singleton u v ih =>
    have prev := ih ((List.prefix_append ..).trans hu)
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp
      (hu.subset (List.mem_append_right u (List.mem_singleton_self v)))
    have hu' : (.inflate (.refl _) false :: u) ++ [.read r false] <+: s.correct i :=
      List.cons_prefix_cons.mpr ⟨rfl, hu⟩
    have chart := (hp.chart _ _ hr).ratio hp.pos.ne'
    have entry := prev.trans (.fixed chart)
    have exit := entry.trans_one (ht r.edge _ ((hs.correct _ _ _ hu').1 hx))
    simp only [← List.cons_append, run_append, run_cons]
    refine (exit.trans (.fixed (chart.symm (isSymp_std _)))).rate
      (Eventually.of_forall fun _ => ?_)
    rw [mul_assoc, mul_inv_cancel₀ chart.ne, mul_one]

theorem correction (i : m.Phase) (u : List (Move m)) (r : Read m)
    (hu : u ++ [.read r false] <+: s.correct i) :
    Shots q m.disk (fun n => (run (s.move (T n)) u).trans r.before)
      (fun n => s.ratio M (T n)) := by
  intro x hx
  cases u with
  | nil => cases (List.cons_prefix_cons.mp hu).1
  | cons v u =>
    obtain ⟨rfl, hu'⟩ := List.cons_prefix_cons.mp hu
    have chart := (hp.correct_standard i _ (hu.subset
      (List.mem_append_right _ (List.mem_singleton_self _))) :
      IsPlacement M r.before)
    have h := correction_aux hp hs ht i x hx u ((List.prefix_append ..).trans hu')
    exact (h.trans (.fixed (chart.ratio hp.pos.ne'))).rate
      (Eventually.of_forall fun _ => by rw [Scheme.ratio, inv_pow, mul_comm])

theorem embedding (i : m.Phase) :
    Shots q m.disk (fun n => s.emb (T n) i) (fun n => s.ratio M (T n)) := by
  intro x hx
  have h := correction_aux hp hs ht i x hx _ (List.prefix_refl _)
  exact (h.trans (.fixed ((hp.base i).ratio hp.pos.ne'))).rate
    (Eventually.of_forall fun _ => by rw [Scheme.ratio, inv_pow, mul_comm])

omit hp hs in
private theorem path (x : PC d) (l : List m.Edge)
    (h : ∀ u e, u ++ [e] <+: l → run (T none).act u x ∈ interior e.K) :
    Shot q x (fun n => run (T n).act l) (fun _ => 1) := by
  induction l using List.reverseRecOn with
  | nil => exact Shot.fixed (IsChart.refl _)
  | append_singleton l e ih =>
    have prev := ih (fun u g hu => h u g (hu.trans (List.prefix_append ..)))
    have at_e := prev.trans_one (ht e _ (h l e (List.prefix_refl _)))
    simp only [run_append]
    exact at_e.trans_one (.fixed (word_ratio e))

theorem place (e : m.Edge) (u : List m.Edge) (hu : u <+: s.sub e) :
    Shots q e.K (fun n => s.place (T n) e u) (fun n => s.ratio M (T n)) := by
  intro x hx
  have hx' : x ∈ m.disk := ball_subset_closedBall (hp.enlarges.input e hx)
  exact (hp.embedding hs ht e.src x hx').trans_one (path ht _ u
    (fun v g h => (hs.through _ v g (h.trans hu)).1 hx))

/-- Child tables. To invert the target-phase embedding, we need the resulting
child return in the disk; that's why we included this condition in security. -/
theorem step (e : m.Edge) :
    Shots q e.K (fun n => s.step (T n) e) (fun _ => 1) := by
  intro x hx
  have y := interior_subset (hs.child e hx)
  have inv := (hp.embedding hs ht e.tgt _ y).symm
  rw [← Equiv.trans_apply, ← s.place_sub] at inv
  have root := hp.place hs ht e _ (List.prefix_refl _) x hx
  refine ((root.trans inv).rate (s := fun _ => 1) ?_).trans_one (.fixed ?_)
  · exact root.sound.curry.mono fun _ h => mul_inv_cancel₀ h.self_of_nhds.1
  · exact (word_ratio e).symm_one (isSymp_std _)

omit hp in
private theorem link_path (b : Bool) {x : PC d} (hx : x ∈ a.band M b)
    (u : List m.Edge) (hu : u <+: s.linkPath b) :
    Shot q (s.linkStart (T none) b x) (fun n => run (T n).act u) (fun _ => 1) :=
  path ht _ u fun v g h => (hs.link_read b v g (h.trans hu)).1 hx

theorem link (b : Bool) :
    Shots q (a.band M b) (fun n => s.link (T n) b) (fun n => s.ratio M (T n)) := by
  intro x hx
  have source := hp.embedding hs ht (m.port b) x (hp.band_sub b hx)
  have act := link_path hs ht b hx _ (List.prefix_refl _)
  cases b
  · exact source.trans_one act
  · have inv := act.symm
    rw [← Equiv.trans_apply, ← Scheme.linkPlace, s.linkPlace_full] at inv
    simp only [inv_one, ↓reduceIte] at inv
    exact source.trans_one inv

theorem linkPlace (b : Bool) (u : List m.Edge) (hu : u <+: s.linkPath b) :
    Shots q (a.band M b) (fun n => s.linkPlace (T n) b u) (fun n => s.ratio M (T n)) := by
  intro x hx
  have h : Shot q x (fun n => s.linkStart (T n) b) (fun n => s.ratio M (T n)) := by
    cases b
    · exact hp.embedding hs ht _ x (hp.band_sub _ hx)
    · exact hp.link hs ht _ x hx
  exact h.trans_one (link_path hs ht b hx u hu)

/-- Observation through a trial. The exception at left is for
direct table observations (hypotheses needn't hold up to the boundary). -/
theorem observe {f K entry} (hf : Obs s a M f K entry) :
    (entry ∧ ∃ e : m.Edge, f = (fun t => t e) ∧ K = e.K) ∨
    Shots q K (fun n => f (T n)) (fun n => s.ratio M (T n)) := by
  cases hf with
  | entry => exact Or.inl ⟨trivial, _, rfl, rfl⟩
  | emb => exact Or.inr (hp.embedding hs ht _)
  | link => exact Or.inr (hp.link hs ht _)
  | place _ _ _ h =>
    exact Or.inr (hp.place hs ht _ _ ((List.prefix_append ..).trans h))
  | linkPlace _ _ _ h =>
    exact Or.inr (hp.linkPlace hs ht _ _ ((List.prefix_append ..).trans h))

end Plan

theorem eventually_prefix {A B : Type} {l : Filter ι} {g : B → A}
    (hg : Injective g) {w : List A} {P : ι → List A → B → Prop}
    (h : ∀ u b, u ++ [g b] <+: w → ∀ᶠ i in l, P i u b) :
    ∀ᶠ i in l, ∀ u b, u ++ [g b] <+: w → P i u b := by
  have inner (u) : ∀ᶠ i in l, ∀ b, u ++ [g b] <+: w → P i u b := by
    have finite : {b | u ++ [g b] <+: w}.Finite :=
      (w.finite_toSet.preimage hg.injOn).subset fun _ hb =>
        List.IsPrefix.subset hb (List.mem_append_right _ (List.mem_singleton_self _))
    exact (eventually_all_finite finite).mpr (h u)
  refine ((eventually_all_finite w.inits.finite_toSet).mpr (fun u _ => inner u)).mono
    fun i hi u b h => hi u ?_ b h
  exact (List.mem_inits ..).mpr ((List.prefix_append ..).trans h)

private theorem then_apply {P Q R : ι → Prop} {l : Filter ι}
    (h : ∀ᶠ i in l, R i → P i → Q i) (hp : ∀ᶠ i in l, P i) :
    ∀ᶠ i in l, R i → Q i :=
  (h.and hp).mono fun _ g h => g.1 h g.2

/-- Stability: given a trial and security at the base node,
for the other nodes it suffices to check the hypotheses on the
tables themselves, eventually. -/
theorem Plan.stable (hp : Plan s p a M) (hs : Secure s a M θ (T none) k)
    (ht : Checks q T) :
    ∀ᶠ n in q.total, (FRegular (T n) q.k ∧ Lands (T n)) →
      Secure s a M θ (T n) q.k := by
  have := hp.enlarges.finite
  have := hp.enlarges.finite_edge
  have hc := disk_compact m
  have em := hp.embedding hs ht
  have lk := hp.link hs ht
  -- Split off the fields of the conclusion, proving each eventually.
  iterate 11 apply then_apply
  · exact Eventually.of_forall fun _ h f e i c d l m t b g w =>
      ⟨⟨h.1, h.2, f, e, i, c, d, l, m, t, b, g⟩, w⟩
  · exact ((hp.factor ht 0).tendsto.eventually (Ioo_mem_nhds hs.factor.1 hs.factor.2)).curry.mono
      fun _ h => h.self_of_nhds
  · exact eventually_all.mpr fun i => (em i).regular hc
  · exact eventually_all.mpr fun i => (em i).inside hc (hs.emb_in i)
  · exact eventually_all.mpr fun i => (em i).bound hc (hs.emb_contracts i)
  · exact eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr
      fun h => (em i).separate (em j) hc (hs.separated i j h)
  · exact eventually_all.mpr fun b => (lk b).regular (hp.band_compact b)
  · exact eventually_all.mpr fun b => (lk b).inside (hp.band_compact b) (hs.link_in b)
  · refine eventually_all.mpr fun e => eventually_prefix injective_id fun u g hu => ?_
    have h := hp.place hs ht e u ((List.prefix_append ..).trans hu)
    have lim := hs.through e u g hu
    have c := (hp.patch e).compact
    exact (h.inside c lim.1).and ((h.regular c).and (h.bound c lim.2.2))
  · refine eventually_all.mpr fun b => eventually_prefix injective_id fun u g hu => ?_
    have h := hp.linkPlace hs ht b u ((List.prefix_append ..).trans hu)
    have lim := hs.link_read b u g hu
    have c := hp.band_compact b
    exact (h.inside c lim.1).and (h.regular c)
  · refine eventually_all.mpr fun i => eventually_prefix
      (g := fun r => Move.read r false) (fun _ _ h => (Move.read.inj h).1) fun u r hu => ?_
    have h := hp.correction hs ht i u r hu
    have lim := hs.correct i u r hu
    exact (h.inside hc lim.1).and
      (((h.regular hc).mono fun _ h => h.smooth).and (h.bound hc lim.2.2))
  · refine eventually_all.mpr fun e => ?_
    have h : Shots q e.K (fun n => (s.step (T n)).act e) (fun _ => 1) :=
      fun x hx => (hp.step hs ht e x hx).trans_one (.fixed (word_ratio e))
    exact h.inside (hp.patch e).compact (hs.child e)

theorem checks_of
    (hr : ∀ᶠ n in q.total, FRegular (T n) q.k)
    (h : ∀ e : m.Edge, ∀ x ∈ interior e.K, Fits q x (fun n => ⇑(T n e))) :
    Checks q T := by
  refine fun e x hx => ⟨h e x hx, ?_⟩
  filter_upwards [tendsto_fst.eventually hr,
    tendsto_snd.eventually (isOpen_interior.eventually_mem hx)] with z hr hz
  exact ⟨one_ne_zero, ((hr e).preserves _ (interior_subset hz)).self_of_nhds⟩

theorem Plan.check_step (hp : Plan s p a M) (hs : Secure s a M θ (T none) k)
    (ht : Checks q T) :
    Checks q (fun n => s.step (T n)) :=
  fun e x hx => hp.step hs ht e x (interior_subset hx)

/-- Security persists as one varies the regularity index
(and this regularity passes to the child table). -/
theorem Plan.raise (hp : Plan s p a M) {T : Table m} (hs : Secure s a M θ T k)
    {j : ℕ} (hj : 1 ≤ j) (ht : FRegular T j) :
    Secure s a M θ T j ∧ FRegular (s.step T) j := by
  let u : Trial Unit := ⟨j, hj, ⊤, fun _ => 0, True⟩
  have chk : Checks u (fun _ => T) :=
    checks_of (Eventually.of_forall fun _ => ht) fun e _ hx =>
      .fixed ((ht e).smooth _ (interior_subset hx))
  exact ⟨((total_iff u).mp (hp.stable hs chk)).1 ⟨ht, hs.actual_in⟩,
    fun e => ((total_iff u).mp ((hp.step hs chk e).regular (hp.patch e).compact)).1⟩

/-! ## Trials at the nominal table -/

/-- Package paired data. -/
def duo {A : Type} (a : A) (f g : ι → A) : Node ι → A
  | none => a
  | some (i, true) => f i
  | some (i, false) => g i

/-- Tending to the nominal in finite-order root norm. -/
def FSmall (k : ℕ) (l : Filter ι) (t : ι → Table m) : Prop :=
  ∀ ε > 0, ∀ᶠ i in l, FRoot (t i) k ε

variable {l : Filter ι} {t u : ι → Table m}

theorem FSmall.regular (h : FSmall k l t) :
    ∀ᶠ i in l, FRegular (t i) k :=
  (h _ one_pos).mono fun _ hi => hi.regular

theorem FSmall.conv (h : FSmall k l t) (e : m.Edge) (x) (hx : x ∈ interior e.K) :
    CConv k l x (fun i => ⇑(t i e)) id :=
  cConv_nat.mpr ⟨contDiffAt_id, _, mem_interior_iff_mem_nhds.mp hx,
    fun ε hε => (h ε hε).mono fun _ hi => hi.small e⟩

theorem Plan.lands (hp : Plan s p a M) (h : FSmall k l t) :
    ∀ᶠ i in l, Lands (t i) := by
  have := hp.enlarges.finite_edge
  refine eventually_all.mpr fun e => ?_
  have pre : e.G ⁻¹' interior m.disk ∈ 𝓝ˢ e.K := by
    refine mem_nhdsSet_iff_forall.mpr fun x hx => e.word.continuous_act.continuousAt ?_
    exact isOpen_interior.mem_nhds (ball_subset_interior_closedBall
      (hp.enlarges.output e (mem_image_of_mem _ hx)))
  obtain ⟨δ, hd, hpre⟩ := (hasBasis_nhdsSet_cthickening (hp.patch e).compact).mem_iff.mp pre
  refine (h δ hd).mono fun i hi x hx => hpre
    (mem_cthickening_of_dist_le (t i e x) x δ e.K hx ?_)
  rw [dist_eq_norm]
  exact (hi.small e x hx).norm_le

theorem regular_nominal : FRegular (m := m) nominal k := by
  refine fun e => ⟨fun _ _ => contDiffAt_id, fun _ _ => Eventually.of_forall ?_⟩
  intro y
  change Preserves _ _ (fderiv ℝ id y)
  rw [one_smul, fderiv_id]
  exact preserves_id _

theorem check_small (ht : FSmall q.k q.l t) (hu : FSmall q.k q.l u)
    (hΔ : ∀ e : m.Edge, ∀ x ∈ interior e.K, CConv q.j q.l x
      (fun i y => q.weight i • (t i e y - u i e y)) 0) :
    Checks q (duo nominal t u) := by
  refine checks_of ((total_iff q).mpr ⟨regular_nominal, Bool.forall_bool.mpr
    ⟨hu.regular, ht.regular⟩⟩) ?_
  intro e x hx
  exact ⟨Bool.forall_bool.mpr ⟨hu.conv e x hx, ht.conv e x hx⟩,
    0, hΔ e x hx, fun _ => rfl⟩

theorem check_repeated (h : FSmall q.k q.l t) :
    Checks q (duo nominal t t) :=
  check_small h h fun _ _ _ => by simp only [sub_self, smul_zero]; exact cConv_zero

theorem FRoot.mono {T : Table m} {j : ℕ} {ε δ : ℝ} (h : FRoot T k δ)
    (hj : j ≤ k) (hε : δ ≤ ε) : FRoot T j ε where
  regular e :=
    ⟨fun _ hx => ((h.regular e).smooth _ hx).of_le (by exact_mod_cast hj),
      (h.regular e).preserves⟩
  small e x hx := ((h.small e x hx).of_le hj).mono hε

theorem fSmall_of {δ : ι → ℝ} (hδ : Tendsto δ l (𝓝 0))
    (h : ∀ i, FRoot (t i) k (δ i)) : FSmall k l t :=
  fun _ hε => (hδ.eventually (gt_mem_nhds hε)).mono fun i hi => (h i).mono le_rfl hi.le

theorem tolerance {P : Table m → Prop}
    (h : ∀ {f : ℕ → Table m}, FSmall k atTop f → ∀ᶠ n in atTop, P (f n)) :
    ∃ ε > 0, ∀ T, FRoot T k ε → P T := by
  by_contra! bad
  obtain ⟨_, -, pos, lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose f hf hnot using fun n => bad _ (pos n)
  obtain ⟨n, hn⟩ := (h (fSmall_of lim hf)).exists
  exact hnot n hn

variable {k₀ : ℕ}

/-- One-level stability. Smallness in first order suffices. -/
theorem Plan.security (hp : Plan s p a M) (hs : Secure s a M θ nominal k₀) :
    ∃ ε > 0, ∀ T, FRoot T 1 ε → Secure s a M θ T 1 := by
  refine tolerance fun {t} ht => ?_
  let q : Trial ℕ := ⟨1, le_rfl, atTop, fun _ => 0, True⟩
  have ok := hp.stable hs (check_repeated (q := q) ht)
  exact (ht.regular.and (hp.lands ht)).mp (((total_iff q).mp ok).2 true)

/-- We need convergence/estimates in both directions in child errors.
Trying against the nominal means we can also invert the trial on
the same patch: the nominal child error is identity. -/
theorem Plan.step_oriented (hp : Plan s p a M)
    (hs : Secure s a M θ nominal k₀) (ht : Checks q (duo nominal t u))
    (e : m.Edge) (b : Bool) :
    Shots q e.K (fun n => orient b (s.step (duo nominal t u n) e)) (fun _ => 1) := by
  intro x hx
  have direct := hp.step hs ht e x hx
  cases b
  · exact direct
  · have h := direct.symm
    change Shot q (s.step nominal e x) _ _ at h
    rw [hp.step_nominal] at h
    exact h.rate (Eventually.of_forall fun _ => inv_one)

/-- When a trial uses the vanishing-slope test, extract a quantitative estimate. -/
theorem Fits.save {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : E} {f : Node ι → E → F} {δ : ι → ℝ}
    (h : Fits q x f) (hz : q.zero) (hδ : ∀ i, 0 < δ i)
    (hw : ∀ i, q.weight i = (δ i)⁻¹) :
    ∀ᶠ z in q.l ×ˢ 𝓝 x,
      CBound q.j (f (sample true z.1) - f (sample false z.1)) z.2 (δ z.1) := by
  obtain ⟨d, hd, hd₀⟩ := h.slope
  rw [hd₀ hz] at hd
  filter_upwards [hd.eventually_sub q.j le_rfl one_pos] with z h
  rw [sub_zero, hw] at h
  have h := h.const_smul (δ z.1)
  rw [mul_one, abs_of_pos (hδ _)] at h
  exact h.congr (Eventually.of_forall fun _ => (smul_inv_smul₀ (hδ _).ne' _).symm)

theorem eventually_obs [Finite m.Phase] [Finite m.Edge]
    {P : ι → (Table m → Map d) → Set (PC d) → Prop}
    (h : ∀ {f K entry}, Obs s a M f K entry → ∀ᶠ i in l, P i f K) :
    ∀ᶠ i in l, ∀ {f K entry}, Obs s a M f K entry → P i f K := by
  filter_upwards [
    eventually_all.mpr (fun e => h (.entry e)),
    eventually_all.mpr (fun p => h (.emb p)),
    eventually_all.mpr (fun b => h (.link b)),
    eventually_all.mpr (fun e =>
      eventually_prefix injective_id (fun u g hu => h (.place e u g hu))),
    eventually_all.mpr (fun b =>
      eventually_prefix injective_id (fun u g hu => h (.linkPlace b u g hu)))
  ] with i he hp hb hth hl
  intro f K entry hf
  cases hf with
  | entry => exact he _
  | emb => exact hp _
  | link => exact hb _
  | place _ _ _ h => exact hth _ _ _ h
  | linkPlace _ _ _ h => exact hl _ _ _ h

theorem Plan.save (hp : Plan s p a M) (hs : Secure s a M θ nominal k₀)
    (ht : Checks q (duo nominal t u)) (hz : q.zero)
    {δ : ι → ℝ} (hδ : ∀ i, 0 < δ i) (hw : ∀ i, q.weight i = (δ i)⁻¹)
    (hin : ∀ᶠ i in q.l, FClose (t i) (u i) q.j (δ i)) :
    ∀ᶠ i in q.l, FCompared s a M (t i) (u i) q.j (δ i) ∧
      (s.step (t i)).Close (s.step (u i)) q.j (δ i) := by
  have := hp.enlarges.finite
  have := hp.enlarges.finite_edge
  refine Eventually.and ?_ ?_
  · have bound : ∀ᶠ i in q.l, ∀ {f K entry}, Obs s a M f K entry → ∀ x ∈ K,
        CBound q.j (⇑(f (t i)) - ⇑(f (u i))) x (δ i) := by
      refine eventually_obs fun {f K entry} hf => ?_
      rcases hp.observe hs ht hf with ⟨_, e, rfl, rfl⟩ | h
      · exact hin.mono fun _ hin => hin e
      · exact IsCompact.ng_eventually_forall (hp.obs hf) fun x hx => (h x hx).save hz hδ hw
    filter_upwards [bound, ((hp.factor ht 0).save hz hδ hw).curry] with i bound factor
    exact ⟨factor.self_of_nhds.norm_le, bound⟩
  · exact eventually_all.mpr fun e => eventually_all.mpr fun b =>
      IsCompact.ng_eventually_forall (hp.patch e).compact
        fun x hx => (hp.step_oriented hs ht e b x hx).save hz hδ hw

/-- One-level Lipschitz estimates, including inverse estimates in the output.
Contradiction: an unbounded loss produces a vanishing-slope test which
passes on the input tables but fails at some output. -/
theorem Plan.lipschitz (hp : Plan s p a M) (hs : Secure s a M θ nominal k₀)
    (hk : 1 ≤ k) :
    ∃ η > 0, ∃ C > 0, ∀ t u, FRoot t k η → FRoot u k η →
      ∀ δ > 0, FClose t u (k-1) δ →
      FCompared s a M t u (k-1) (C*δ) ∧ (s.step t).Close (s.step u) (k-1) (C*δ) := by
  by_contra! bad
  obtain ⟨η, -, hη, lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose t u ht hu δ hδ hin bad using
    fun n => bad _ (hη n) _ (inv_pos.mpr (hη n))
  let D n := (η n)⁻¹ * δ n
  have hD n : 0 < D n := mul_pos (inv_pos.mpr (hη n)) (hδ n)
  let q : Trial ℕ := ⟨k, hk, atTop, fun n => (D n)⁻¹, True⟩
  have chk : Checks q (duo nominal t u) := by
    refine check_small (fSmall_of lim ht) (fSmall_of lim hu) ?_
    intro e x hx
    refine cConv_nat.mpr ⟨contDiffAt_const, _, mem_interior_iff_mem_nhds.mp hx, fun ε hε => ?_⟩
    refine (lim.eventually (gt_mem_nhds hε)).mono fun n hn y hy => ?_
    rw [sub_zero]
    refine ((hin n e y hy).const_smul (D n)⁻¹).mono (le_trans ?_ hn.le)
    rw [abs_of_pos (inv_pos.mpr (hD n)), inv_mul_le_iff₀ (hD n)]
    rw [mul_comm (D n)]
    unfold D
    rw [mul_inv_cancel_left₀ (hη n).ne']
  have weak : ∀ᶠ n in atTop, FClose (t n) (u n) q.j (D n) := by
    filter_upwards [lim.eventually (gt_mem_nhds one_pos)] with n hn
    exact fun e x hx => (hin n e x hx).mono (le_mul_of_one_le_left (hδ n).le
      ((one_le_inv₀ (hη n)).mpr hn.le))
  obtain ⟨n, c, h⟩ := (show ∀ᶠ n in atTop, _ from
    hp.save hs chk trivial hD (fun _ => rfl) weak).exists
  exact bad n c h

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.FinOrder
