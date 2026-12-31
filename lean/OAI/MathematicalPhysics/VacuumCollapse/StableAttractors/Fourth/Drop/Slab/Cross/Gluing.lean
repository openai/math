module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.Scales
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.Pull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.CalcEstTame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRadSpectrum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.BandT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcScaleCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Stitching beams with a common displacement trace

For the mild branch of `Drop.Slab.cross`. We
work on boxes with localized (compactly spatially supported) fields. To
glue beams we use uniqueness through a thin layer about a common trace,
on which an equation for the normal derivative can be viewed as a transport
equation in the first spatial coordinate plus small errors. Also prove
a general superposition lemma for forward problems with displacement trace data.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.Cross

set_option autoImplicit false

open scoped Price VDom

open Filter Topology
open scoped Accelerate

/-- Setup with slab, host, actual operator, forcing. -/
structure Base where
  k : Shape
  s : Scales
  P : ℋ (Pair k.Idx)
  Q : ℋ (Pair k.Idx)
  m : ℝ
  B : ℝ
  i : ℝ
  φ : ℋ (X 4 → ℝ)
  f : ℋ k.Field
  ok : Crossing s P Q m B i φ f

/-- Mild case setup, for going through a shutter (`gate`). -/
structure Stage extends Base where
  gate : Bridge s P Q m B
  quiet : Ev (∀ y ∈ s.med, -0.1 ≤ y 0 → f y = 0)

namespace Base

variable (d : Base)

abbrev p := d.m + 20*d.B
abbrev N := d.m + d.B
abbrev I := Twin.Idx d.k.Idx
abbrev reach : ℋ ℝ := d.s.r ^ 101

/-- Same displacement trace, modulo negligible. -/
def Match (z : ℋ ℝ) (u v : ℋ d.k.Field) : Prop :=
  ∀ y : ℋ (X 4), Ev (y ∈ d.s.box) → Ev (y 0 = z) → d.s.K.Negl (u y - v y)

lemma Match.symm {d : Base} {z : ℋ ℝ} {u v : ℋ d.k.Field}
    (h : d.Match z u v) : d.Match z v u :=
  fun _ hy he => (h _ hy he).neg.congr (Ev.all (neg_sub ..))

lemma Match.trans {d : Base} {z : ℋ ℝ} {u v w : ℋ d.k.Field}
    (h : d.Match z u v) (k : d.Match z v w) : d.Match z u w :=
  fun _ hy he => ((h _ hy he).add (k _ hy he)).congr (Ev.all (sub_add_sub_cancel ..))

lemma mpos : 0 < d.m := by
  vdom +npow [d.s.R_big, d.s.sizes, d.ok.freq]

lemma Bpos : 0 < d.B := by
  vdom +npow [d.s.R_big, d.s.sizes, d.ok.fast]

lemma narrow : Ev (4*d.reach < d.s.w) := by
  unfold reach Scales.w
  have h := d.s.tiny.1
  unfold Scales.w at h
  vdom +npow [d.s.r_small, h]

lemma med {y : ℋ (X 4)} (hy : Ev (y ∈ d.s.box)) : Ev (y ∈ d.s.med) :=
  hy.mono fun h => d.s.box_subset_med h

lemma big {y : ℋ (X 4)} (hy : Ev (y ∈ d.s.med)) : Ev (y ∈ d.s.big) :=
  hy.mono fun h => d.s.med_subset_big h

lemma Npos : 0 < d.N := add_pos d.mpos d.Bpos

structure At (a : ℝ) (F u : ℋ d.k.Field) (y : ℋ (X 4)) : Prop where
  tame : d.s.K.Tame y d.p a u
  supp : Ev (u y ≠ 0 → -0.31 < y 0 ∧ ‖X.tail y‖ ≤ d.reach)
  solves : d.s.K.Negl (d.Q.act u y - F y)

/-- Approximate solution of Q u = F on a longitudinal interval, with early vanishing,
spatial localization to the reach, and tame derivative prices (intercept a,
slope p). Here and throughout we restrict also to the slab box. -/
def Beam (a : ℝ) (lo hi : ℋ ℝ) (F u : ℋ d.k.Field) : Prop :=
  ∀ y : ℋ (X 4), Ev (y ∈ d.s.box) → Ev (lo ≤ y 0 ∧ y 0 ≤ hi) → d.At a F u y

lemma Beam.mono {d : Base} {a b} {lo hi : ℋ ℝ} {F u : ℋ d.k.Field}
    (h : d.Beam a lo hi F u) (hab : a ≤ b) : d.Beam b lo hi F u := by
  intro y hy hy'
  obtain ⟨ht, hs, he⟩ := h y hy hy'
  exact ⟨ht.mono hab, hs, he⟩

variable {d} {a : ℝ} {F u v : ℋ d.k.Field}

lemma At.congr {x : ℋ (X 4)} (h : d.At a F u x) (he : Ev (v =ᶠ[𝓝 x] u)) :
    d.At a F v x := by
  refine ⟨h.tame.congr he, ?_, h.solves.congr ?_⟩
  · evt [he, h.supp] with he hs
    rw [he.self_of_nhds]
    exact hs
  · evt [he]
    rw [d.Q.act_congr he]

end Base

namespace Stage

variable (d : Stage)

abbrev σ : ℋ ℝ := d.gate.W.deck.w
abbrev δ := d.gate.scene.δ
abbrev entry : ℋ ℝ := -(3*d.σ)
abbrev exit : ℋ ℝ := 3*d.σ

lemma mag : d.s.K.Mag (-d.δ) d.σ := by
  have h := d.gate.scene.shutter
  rw [d.gate.scale] at h
  exact h

lemma width : Ev (0 < d.σ) :=
  d.gate.scene.table.scales.mono fun h => h.2.2.1

lemma pos : 0 < d.δ := d.gate.scene.pos

lemma gap : 10000 * d.δ ≤ d.m :=
  (mul_le_mul_of_nonneg_left d.gate.scene.shutter_le (by norm_num)).trans
    (d.gate.scene.soft_le.trans_eq d.gate.freq)

lemma narrow_width : Ev (d.σ < 0.01) := by vdom [d.mag, d.pos]

end Stage

/-! ## Algebra -/

section
variable {ι : Type} [Fintype ι] {y : X 4} {u v : Field ι}

private lemma raw_sub (R : Raw ι) {u v : X 4 → ι → ℂ}
    (hu : CAt ⊤ u y) (hv : CAt ⊤ v y) :
    R.act (fun z => u z - v z) y = R.act u y - R.act v y := by
  ext i
  simp only [Raw.act, pds_sub _ (hu.lower le_top) (hv.lower le_top),
    pd_sub _ (hu.diff le_top) (hv.diff le_top), Pi.add_apply, Pi.sub_apply, smul_sub,
    Finset.sum_sub_distrib]
  abel

lemma act_sub (P : Pair ι) (hu : CAt ⊤ u y) (hv : CAt ⊤ v y) :
    P.act (u - v) y = P.act u y - P.act v y := by
  have aux (b : Bool) (R : Raw ι) :
      R.act (Twin.row b (u - v)) y = R.act (Twin.row b u) y - R.act (Twin.row b v) y :=
    raw_sub R (CAt.pi_iff.mpr fun i => CAt.pi_iff.mp hu (b, i))
      (CAt.pi_iff.mpr fun i => CAt.pi_iff.mp hv (b, i))
  funext ⟨b, i⟩
  cases b <;> simp only [Pair.act, Twin.join, Pi.sub_apply, cond, aux, Pi.add_apply]
  abel

private lemma act_add (P : Pair ι) (hu : CAt ⊤ u y) (hv : CAt ⊤ v y) :
    P.act (u+v) y = P.act u y + P.act v y := by
  apply sub_eq_iff_eq_add.mp
  rw [← act_sub (u := u+v) P (hu.add hv) hv, add_sub_cancel_right]

lemma act_zero (P : Pair ι) (y) : P.act 0 y = 0 := by
  simpa only [sub_self] using act_sub (y := y) (u := 0) (v := 0)
    P (CAt.const _) (CAt.const _)

end

section
variable {ι : Type} [Fintype ι] {R : ℋ (Raw ι)} {f : ℋ (X 4 → ι → ℂ)}
  {x : ℋ (X 4)}

private lemma raw_terms {G : Gauge} {a b : ℋ ℝ}
    (T : ℋ (ι → ℂ))
    (hR : G.Dom R a)
    (h₁ : ∀ i, G.Dom (pd i f x) b)
    (h₀ : G.Dom (f x) b)
    (h₂ : G.Dom ((∑ i, ∑ j, R.a i j • pds [i, j] f x) - T) (a*b)) :
    G.Dom (R.act f x - T) (a*b) := by
  simp only [Raw.act, add_sub_right_comm]
  refine .add (.add h₂ ?_) ?_
  · exact .pi fun k => .sum _ fun i _ => .sum _ fun j _ =>
      .smul (((hR.snd.fst.coord i).coord k).coord j) ((h₁ i).coord j)
  · exact .pi fun k => .sum _ fun j _ => .smul ((hR.snd.snd.coord k).coord j) (h₀.coord j)

private lemma raw_negl {K : Scale}
    (hR : K.Modt R) (hf : ∀ w, K.Negl (pds w f x)) :
    K.Negl (R.act f x) := by
  obtain ⟨r, hr⟩ := hR
  intro t
  have jets (w) := (hf w (t-r)).dom
  have h := raw_terms (x := x) (f := f) 0 hr.dom (fun i => jets [i]) (jets []) (by
    simp only [sub_zero]
    exact .sum _ fun i _ => .sum _ fun j _ =>
      .smul ((hr.dom.fst.coord i).coord j) (jets [i, j]))
  simp only [sub_zero] at h
  vdom [h]

private lemma principal {R : Raw ι} (sym : ∀ i j, R.a i j = R.a j i)
    (null : ∀ j, j ≠ 1 → R.a 0 j = 0)
    {f : X 4 → ι → ℂ} {x : X 4} (sm : CAt ⊤ f x) :
    (∑ i, ∑ j, R.a i j • pds [i, j] f x) - (2 * R.a 0 1) • pd 1 (pd 0 f) x =
    ∑ i : Fin 3, ∑ j : Fin 3, R.a i.succ j.succ • pds [i.succ, j.succ] f x := by
  have row : (∑ j, R.a 0 j • pds [0, j] f x) = R.a 0 1 • pd 1 (pd 0 f) x := by
    rw [Fintype.sum_eq_single 1, pds_cons, pds_cons, pds_nil, pd_comm 0 1 (sm.lower le_top)]
    exact fun j h => by rw [null j h, zero_smul]
  have col : (∑ i : Fin 3, R.a i.succ 0 • pds [i.succ, 0] f x) =
      R.a 0 1 • pd 1 (pd 0 f) x := by
    rw [Fintype.sum_eq_single 0, sym]
    · rfl
    · intro i h
      rw [sym, null _ (fun e => h (Fin.succ_injective _ e)), zero_smul]
  rw [Fin.sum_univ_succ, row]
  simp only [Fin.sum_univ_succ (n := 3), Finset.sum_add_distrib]
  rw [col, two_mul, add_smul, ← add_assoc, add_sub_cancel_left]

end

section Flat
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth germ (eventually), with all jets negligible, i.e. tame at every price. -/
def Flat (K : Scale) (x : ℋ (X 4)) (f : ℋ (X 4 → F)) : Prop :=
  ∀ p a, K.Tame x p a f

variable {K : Scale} {x : ℋ (X 4)} {f : ℋ (X 4 → F)}

lemma Flat.jets (hf : Flat K x f) (w) : K.Negl (pds w f x) := by
  intro a
  simpa only [zero_mul, add_zero] using (hf 0 a).bound w

lemma Flat.of_cap {p : ℝ} (hf : ∀ a, K.Tame x p a f) : Flat K x f := by
  intro q a
  refine .of_bound (hf 0).smooth fun w => ?_
  exact ((hf (a + q*w.length - p*w.length)).bound w).mono (by linarith)

lemma Flat.smul {g : ℋ (X 4 → ℝ)} {q}
    (hf : Flat K x f) (hg : K.Tame x q 0 g) :
    Flat K x (fun y => g y • f y) :=
  .of_cap fun a => (hg.smul (hf _ a)).mono (by linarith)

variable {ι : Type} [Fintype ι] {P : ℋ (Pair ι)} {u : ℋ (Field ι)}

lemma Flat.act (hf : Flat K x u) (hP : K.Modt ‖P x‖) : K.Negl (P.act u x) := by
  have rows (b) : Flat K x (Twin.row b u) :=
    fun p a => .pi fun i => (hf p a).apply (b, i)
  obtain ⟨_, hb⟩ := hP
  have diag (b) : K.Negl ((P x).1.act (Twin.row b u) x) :=
    raw_negl hb.of_norm.fst.modt (rows b).jets
  have off := raw_negl hb.of_norm.snd.modt (rows false).jets
  apply Scale.Negl.of_pi
  rintro ⟨_ | _, i⟩
  · exact (diag false).apply i
  · exact ((diag true).add off).apply i

end Flat

lemma fog_tame {K : Scale} {r : ℋ ℝ} {p}
    (hr : Ev (0 < r)) (hp : K.Mag (-p) r)
    (S : ℋ (Set (X 4))) (x : ℋ (X 4)) : K.Tame x p 0 (fog S r) := by
  refine ⟨?_, ?_⟩
  · evt [hr]
    exact fog_cAt hr _ _
  · have h := fog_sym K.g hr S x
    exact (h.cost fun _ => by vdom [hp.inv]).mono (by vdom [])

lemma tail_dist (x y : X 4) : dist (X.tail x) (X.tail y) ≤ dist x y := by
  simpa only [dist_eq_norm, X.tail_sub] using X.norm_tail_le (x - y)

/-! ## Thin-layer uniqueness

First some general estimates: interpolation and axis Poincaré
on rectangles; an internal sup argument.
-/

open Set

/-- Open rectangle of half-widths `r`. -/
def rectangle (c r : X 4) : Set (X 4) :=
  univ.pi fun i => Metric.ball (c i) (r i)

section
variable {c r : X 4}

lemma open_rectangle : IsOpen (rectangle c r) :=
  isOpen_set_pi (toFinite _) fun _ _ => Metric.isOpen_ball

lemma convex_rectangle : Convex ℝ (rectangle c r) :=
  convex_pi fun _ _ => convex_ball _ _

lemma mem_rectangle {x : X 4} : x ∈ rectangle c r ↔ ∀ i, |x i - c i| < r i := by
  simp [rectangle, Set.mem_pi, Real.dist_eq]

end

private lemma rectangle_rich {c r p : ℋ (X 4)} (hp : ∀ i, Ev (0 < p i ∧ (p i)⁻¹ < r i))
    (G : Gauge) : G.Rich p {x : ℋ (X 4) | Ev (x ∈ rectangle c r)} (fun _ => 1) := by
  intro x (hx : Ev _) i
  let h : ℋ ℝ := if x i < c i then (p i)⁻¹ else -(p i)⁻¹
  have eh : Ev (|p i * h| = 1) := by
    evt [hp i] with hp
    unfold h
    split <;> price +logs only [hp]
  refine ⟨0, h, ⟨.zero, ?_⟩, ?_, ?_⟩
  · simp only [smul_zero, add_zero]
    exact fun _ _ => ⟨hx, .refl⟩
  · simp only [zero_add]
    refine ⟨(Gauge.Box.smul .refl (.axis i)).mono ?_, fun t ht => ⟨?_, .refl⟩⟩
    · vdom [eh]
    · change Ev _
      evt [hp i, hx, ht] with hp hx ht
      rw [mem_rectangle] at hx ⊢
      intro j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, axis_pi, Pi.single_apply]
      by_cases hj : j = i
      · subst j
        simp only [ite_true, mul_one]
        unfold h
        split <;> rename_i e <;> price +logs only [hx i, hp, ht, e]
      · simpa [hj] using hx j
  · vdom [eh]

/-- A one-axis Poincaré estimate. -/
lemma rectangle_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c r : ℋ (X 4)} {f : ℋ (X 4 → F)} {A : ℋ ℝ}
    (i : Fin 4)
    (h : ∀ x : ℋ (X 4), Ev (x ∈ rectangle c r) →
      Ev (CAt ⊤ f x) ∧ ordinary.Dom (pd i f x) A)
    (z : ℋ ℝ) (hz : Ev (|z - c i| < r i))
    (h₀ : ∀ y : ℋ (X 4), Ev (y ∈ rectangle c r) → Ev (y i = z) →
      ordinary.Dom (f y) (r i * A))
    {x : ℋ (X 4)} (hx : Ev (x ∈ rectangle c r)) :
    ordinary.Dom (f x) (r i * A) := by
  let y : ℋ (X 4) := Function.update x i z
  have hy : Ev (y ∈ rectangle c r) := by
    evt [hx, hz]
    rw [mem_rectangle] at hx ⊢
    intro j
    by_cases hj : j = i <;> simp [y, hj, hz, hx]
  have hd : ordinary.Dom (f x - f y) (r i * A) := by
    apply Gauge.dom_segment_coord
    intro t ht
    obtain ⟨sm, dom⟩ := h t (by evt [hx, hy, ht]; exact convex_rectangle.segment_subset hy hx ht)
    refine ⟨sm.mono (fun hs => hs.diff le_top), fun j => ?_⟩
    simp only [Axes.coord_pi, Pi.sub_apply]
    by_cases hj : j = i
    · subst j
      have hb : Ev (|x i - y i| ≤ 2 * r i) := by
        evt [hx, hy]
        price only [mem_rectangle.mp hx i, mem_rectangle.mp hy i]
      exact .smul (by vdom [hb]) dom
    · exact Gauge.Dom.zero.congr (Ev.all (by intro; simp [y, hj]))
  simpa only [sub_add_cancel] using hd.add (h₀ y hy (Ev.all (Function.update_self ..)))

/-- Sup estimate absorption, using internality of `S`. -/
lemma negl_of_absorb {E F : Type} [Nonempty E] [NormedAddCommGroup F]
    {K : Scale} {S : ℋ (Set E)} {q : ℋ (E → F)} {b : ℝ}
    (hb : ∀ x : ℋ E, Ev (x ∈ S) → K.Bd b (q x))
    (h : ∀ A : ℋ ℝ, ¬ K.Negl A →
      (∀ y : ℋ E, Ev (y ∈ S) → ordinary.Dom (q y) A) →
      ∀ x : ℋ E, Ev (x ∈ S) → ¬ ordinary.Dom A ‖q x‖)
    {x : ℋ E} (hx : Ev (x ∈ S)) :
    K.Negl (q x) := by
  by_contra hn
  let A : ℋ ℝ := sSup ((fun y => ‖q y‖) '' S)
  have bound : Ev (BddAbove ((fun y => ‖q y‖) '' S)) := by
    evt [Scale.Bd.uniform hb (b+1) (by linarith)] with u
    exact ⟨_, forall_mem_image.mpr u⟩
  have le (y : ℋ E) (hy : Ev (y ∈ S)) : Ev (‖q y‖ ≤ A) := by
    evt [hy, bound]
    exact le_csSup bound (mem_image_of_mem _ hy)
  have hA : ¬ K.Negl A := by vdom [le x hx, hn]
  have half : Ev (∀ y ∈ S, ‖q y‖ ≤ A / 2) :=
    Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => by
      vdom [le y hy, h A hA (fun z hz => by vdom [le z hz]) y hy]
  have le_half : Ev (A ≤ A / 2) := by
    evt [hx, half]
    exact csSup_le (Nonempty.image _ ⟨x, hx⟩) (forall_mem_image.mpr half)
  have hzero : Ev (A = 0) := by
    evt [le x hx, le_half] with h le_half
    linarith only [h, le_half, norm_nonneg (q x)]
  exact hA (Scale.Negl.zero.congr (hzero.mono Eq.symm))

namespace Stage

variable (d : Stage)

lemma fast_width : d.δ < d.p := by
  unfold Base.p
  linarith [d.Bpos, d.gap, d.pos]

lemma ppos : 0 < d.p := d.pos.trans d.fast_width

abbrev eps : ℋ ℝ := d.s.K.val ^ (-(3*d.p))

lemma ep : Ev (0 < d.eps) := Ev.all (Real.rpow_pos_of_pos d.s.K.pos _)
lemma em : d.s.K.Mag (-(3*d.p)) d.eps := d.s.K.pow_mag _
lemma ew : Ev (3*d.eps < d.σ) := by vdom [d.em, d.mag, d.width, d.fast_width, d.pos]

abbrev radius : ℋ (X 4) := fun i => if i = 0 then 3*d.eps else d.s.w
abbrev center (z : ℋ ℝ) : ℋ (X 4) := fun i => if i = 0 then z else 0

/-- Layer of half-width of price `-3*p` around a seam. -/
def layer (z : ℋ ℝ) : ℋ (Set (X 4)) := rectangle (center z) d.radius

lemma mem_layer [Cur] (hp : 0 < d.s.w) {z : ℋ ℝ} {x : X 4} :
    x ∈ d.layer z ↔ |x 0 - z| < 3*d.eps ∧ ‖X.tail x‖ < d.s.w := by
  rw [layer, mem_rectangle, Fin.forall_fin_succ]
  simp only [center, radius, ite_true, Fin.succ_ne_zero, ite_false, sub_zero]
  exact and_congr_right fun _ => (pi_norm_lt_iff (x := X.tail x) hp).symm

abbrev Seam (z : ℋ ℝ) := Ev (|z| = 3*d.σ)

section
variable {d} {z : ℋ ℝ} {x : ℋ (X 4)}

lemma Seam.in_layer (hz : d.Seam z) (hx : Ev (x ∈ d.layer z)) :
    Ev (x ∈ d.s.box) ∧ Ev (z-d.σ ≤ x 0 ∧ x 0 ≤ z+d.σ) := by
  rw [← Ev.and_iff]
  evt [hx, hz, d.s.tiny.1, d.ew, d.narrow_width] with hx hz hp ew hw
  obtain ⟨hx, h⟩ := (d.mem_layer hp).mp hx
  exact ⟨⟨by price! only [hx, hz, hw, ew], h⟩, by price only [hx, ew]⟩

lemma Seam.clear (hz : d.Seam z) (hx : Ev (x ∈ d.layer z)) :
    Ev (d.Q x = d.P x) := by
  obtain ⟨hb, hi⟩ := hz.in_layer hx
  evt [hb, hi, d.gate.clear, hz, d.width] with hb hi h hz hw
  exact h _ hb (by price! only [hz, hi, hw])

end

/-- Candidate for zero. It suffices to handle a single copy (diagonal PDE),
as the off-diagonal terms will be negligible once the first copy vanishes. -/
structure DeadLayer (z : ℋ ℝ) (b : ℝ) (f : ℋ (X 4 → d.k.Idx → ℂ)) : Prop where
  seam : d.Seam z
  tame (x : ℋ (X 4)) (hx : Ev (x ∈ d.layer z)) : d.s.K.Tame x d.p b f
  supp (x : ℋ (X 4)) (hx : Ev (x ∈ d.layer z)) :
    Ev (d.reach < ‖x 1‖ → f x = 0)
  trace (x : ℋ (X 4)) (hx : Ev (x ∈ d.layer z)) (h : Ev (x 0 = z)) :
    d.s.K.Negl (f x)
  solves (x : ℋ (X 4)) (hx : Ev (x ∈ d.layer z)) :
    d.s.K.Negl ((d.P x).1.act f x)

abbrev rate : ℋ (Fin 4 → ℝ) :=
  fun i => d.s.K.val ^ (if i = 0 then 3*d.p else d.p)

namespace DeadLayer
open scoped Dominance

variable {d} {z : ℋ ℝ} {b : ℝ} {f : ℋ (X 4 → d.k.Idx → ℂ)}
  (h : d.DeadLayer z b f) {x : ℋ (X 4)}

include h

section

variable {A : ℋ ℝ} (hA : ¬ d.s.K.Negl A)
  (hq : ∀ y : ℋ (X 4), Ev (y ∈ d.layer z) → ordinary.Dom (pd 0 f y) A)

include hA hq

/-- Gain a full thickness by integrating `q = ∂₀ f`. -/
lemma thickness (hx : Ev (x ∈ d.layer z)) : ordinary.Dom (f x) (d.eps * A) := by
  have hv : ordinary.Dom (f x) ((d.radius 0) * A) := by
    apply rectangle_bound 0 (fun y hy => ⟨(h.tame _ hy).smooth, hq _ hy⟩) z ?_ ?_ hx
    · change Ev (|z - z| < 3*d.eps)
      vdom [d.ep]
    · intro y hy he
      change ordinary.Dom _ (3*d.eps * A)
      vdom [h.trace _ hy he, hA, d.em]
  change ordinary.Dom _ (3*d.eps * A) at hv
  vdom [hv]

/-- Interpolate across the layer. Spatial derivatives retain the gain. -/
lemma price (hx : Ev (x ∈ d.layer z)) :
    d.s.K.g.Sym ⊤ f x d.rate (d.eps * A) := by
  obtain ⟨a, ha⟩ := Scale.not_negl_iff.mp hA
  suffices d.s.K.g.Sym ⊤ f x d.rate (1 * (d.eps * A)) by simpa only [one_mul]
  refine Gauge.renew (S := {y : ℋ (X 4) | Ev (y ∈ d.layer z)})
    (wt := fun _ => 1) ?_ ⟨b + 3*d.p - a, ?_⟩ ?_ hx
  · intro δ hδ
    apply rectangle_rich
    intro i
    rw [Ev.and_iff]
    refine ⟨Ev.all (mul_pos (Real.rpow_pos_of_pos d.s.K.pos _)
      (Real.rpow_pos_of_pos d.s.K.pos _)), ?_⟩
    have inv_rate : d.s.K.Mag (-((if i = 0 then 3*d.p else d.p) + δ))
        (d.rate i * d.s.K.val ^ δ)⁻¹ :=
      ((d.s.K.pow_mag _).mul (d.s.K.pow_mag _)).inv
    by_cases hi : i = 0 <;> simp only [radius, hi, ite_true, ite_false] at inv_rate ⊢
    · vdom [hδ, d.em, d.ep, inv_rate]
    · vdom [hδ, d.ppos, d.s.w_mag, d.s.tiny.1, inv_rate]
  · intro y hy
    refine ((h.tame _ hy).sym.cost ?_).mono ?_
    · intro i
      unfold rate
      by_cases hi : i = 0 <;> simp only [hi, ite_true, ite_false] <;> vdom [d.ppos]
    · vdom [d.em, ha]
  · intro y hy
    vdom [h.thickness hA hq hy]

/-- Solving for the mixed derivative. `q` controlled by A implies
`∂₁ q` controlled by A. Importantly, both in ordinary bounds. -/
lemma slope (hx : Ev (x ∈ d.layer z)) : ordinary.Dom (pd 1 (pd 0 f) x) A := by
  have hs := h.price hA hq hx
  have hb := (h.seam.in_layer hx).1
  have host := d.ok.host _ (d.big (d.med hb))
  have h₀ : ordinary.Dom (f x) A := by vdom [hs.val, d.em, d.ppos]
  have h₁ (i) : ordinary.Dom (pd i f x) A := by
    by_cases hi : i = 0
    · exact hi ▸ (hq _ hx)
    have he := (hs.pd i (l := ⊤) le_top).val
    simp only [rate, ite_eq_right hi] at he
    dominance only [he, d.em, d.ppos]
  have h₂ (i j : Fin 3) : ordinary.Dom (pds [i.succ, j.succ] f x) A := by
    have he := hs.bound [i.succ, j.succ] le_top
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, rate,
      Fin.succ_ne_zero, ite_false] at he
    dominance! only [he, d.em, d.ppos]
  have rem : ordinary.Dom
      (∑ i : Fin 3, ∑ j : Fin 3, d.P.a x i.succ j.succ • pds [i.succ, j.succ] f x) (1*A) := by
    exact .sum _ fun i _ => .sum _ fun j _ =>
      .smul ((host.bound.fst.coord i.succ).coord j.succ) (h₂ i j)
  have herr := raw_terms ((2 * d.P.a x 0 1) • pd 1 (pd 0 f) x) host.bound h₁ h₀
    (rem.congr (by
      evt [host.symm, d.gate.null, hb, (h.tame _ hx).smooth] with sym hn hb sm
      exact (principal sym (hn _ hb) sm).symm))
  have ok : ordinary.Dom ((d.P x).1.act f x) A := by vdom [hA, h.solves _ hx]
  simp only [one_mul] at herr
  have hM := ok.sub herr
  simp only [sub_sub_cancel] at hM
  vdom [hM, host.mixed]

end

lemma zero (hx : Ev (x ∈ d.layer z)) (h₁ : Ev (x 1 = d.s.w/2)) :
    Ev (pd 0 f x = 0) := by
  have supp : Ev (∀ y ∈ d.layer z, d.reach < ‖y 1‖ → f y = 0) :=
    Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr (h.supp y)
  evt [hx, h₁, d.narrow, supp] with hx h₁ hn hs
  have hfar : d.reach < ‖x 1‖ := by price only [h₁, hn]
  refine (pd_congr 0 ?_).trans (pd_const 0 0)
  filter_upwards [open_rectangle.mem_nhds hx,
    (continuous_apply _).norm.continuousAt.eventually (lt_mem_nhds hfar)] with y hy hf
  exact hs _ hy hf

lemma q_negl (hx : Ev (x ∈ d.layer z)) : d.s.K.Negl (pd 0 f x) := by
  apply negl_of_absorb (fun y hy => ((h.tame y hy).pd 0).val) _ hx
  intro A hA hq x hx
  have ht : ordinary.Dom (pd 0 f x) (d.s.w * A) := by
    apply rectangle_bound 1
      (fun y hy => ⟨((h.tame y hy).pd 0).smooth, h.slope hA hq hy⟩) (d.s.w/2) ?_ ?_ hx
    · change Ev (|d.s.w/2 - 0| < d.s.w)
      evt [d.s.tiny.1] with h
      exact abs_lt.mpr ⟨by linarith only [h], by linarith only [h]⟩
    · intro y hy he
      exact Gauge.Dom.zero.congr ((h.zero hy he).mono Eq.symm)
  dominance only [ht, hA, d.s.w_small]

lemma flat (hx : Ev (x ∈ d.layer z)) : Flat d.s.K x f := by
  refine .of_cap (p := 3*d.p) fun a => ?_
  have hs := h.price (d.s.K.pow_mag a).lo.not_negl
    (fun y hy => by dominance only [h.q_negl hy]) hx
  refine ⟨(h.tame _ hx).smooth, (hs.cost ?_).mono ?_⟩
  · intro i
    unfold rate
    by_cases hi : i = 0 <;> simp only [hi, ite_true, ite_false] <;> dominance only [d.ppos]
  · dominance only [d.em, d.ppos]

end DeadLayer

/-! ## Stitching -/
lemma host_modt {x : ℋ (X 4)} (hx : Ev (x ∈ d.s.box)) :
    d.s.K.Modt ‖d.P x‖ := by
  refine ⟨0, .of_dom ?_⟩
  simp only [Real.rpow_zero]
  exact (d.ok.host _ (d.big (d.med hx))).all_high.val.norm

section
open scoped VPrice

variable {d} {z : ℋ ℝ} {a : ℝ} {F u v : ℋ d.k.Field}

/-- In an overlap with common trace the difference is flat throughout
the thin layer. Apply `DeadLayer.flat` to each copy in turn. -/
lemma flat_diff (hz : d.Seam z)
    (h : ∀ y : ℋ (X 4), Ev (y ∈ d.layer z) → d.At a F u y ∧ d.At a F v y)
    (hm : d.Match z u v)
    {x : ℋ (X 4)} (hx : Ev (x ∈ d.layer z)) : Flat d.s.K x (u-v) := by
  let f : ℋ d.k.Field := u - v
  have solves (y : ℋ (X 4)) (hy : Ev (y ∈ d.layer z)) : d.s.K.Negl (d.P.act f y) := by
    obtain ⟨u₁, v₁⟩ := h y hy
    refine (u₁.solves.sub v₁.solves).congr ?_
    evt [u₁.tame.smooth, v₁.tame.smooth, hz.clear hy] with su sv he
    rw [sub_sub_sub_cancel_right, ← act_sub d.Q su sv]
    exact Pair.act_at he _
  have dead (b : Bool) (hs : ∀ y : ℋ (X 4), Ev (y ∈ d.layer z) →
      d.s.K.Negl ((d.P y).1.act (Twin.row b f) y)) :
      d.DeadLayer z a (Twin.row b f) := by
    refine ⟨hz, ?_, ?_, ?_, hs⟩
    · exact fun y hy => .pi fun i =>
        ((h y hy).1.tame.sub (h y hy).2.tame).apply (b, i)
    · intro y hy
      evt [(h y hy).1.supp, (h y hy).2.supp] with hu hv
      intro h
      have far : d.reach < ‖X.tail y‖ := h.trans_le (norm_le_pi_norm (X.tail y) 0)
      have eu : u y = 0 := by_contra fun hn => far.not_ge (hu hn).2
      have ev : v y = 0 := by_contra fun hn => far.not_ge (hv hn).2
      ext i
      simp [Twin.row, f, eu, ev]
    · intro y hy he
      exact .of_pi fun i => (hm y (hz.in_layer hy).1 he).apply (b, i)
  have d₀ := dead false (fun y hy => .of_pi fun i => (solves y hy).apply (false, i))
  have d₁ : d.DeadLayer z a (Twin.row true f) := by
    apply dead
    intro y hy
    obtain ⟨_, hb⟩ := d.host_modt (hz.in_layer hy).1
    have off := raw_negl hb.of_norm.snd.modt (d₀.flat hy).jets
    have join : d.s.K.Negl ((d.P y).1.act (Twin.row true f) y +
        (d.P y).2.act (Twin.row false f) y) :=
      .of_pi fun i => (solves y hy).apply (true, i)
    simpa only [add_sub_cancel_right] using join.sub off
  intro p c
  apply Scale.Tame.pi
  rintro ⟨_ | _, i⟩
  · exact (d₀.flat hx p c).apply i
  · exact (d₁.flat hx p c).apply i

/-- Glue across either buffer. -/
lemma stitch
    (hz : d.Seam z) {lo : ℋ ℝ} (hl : Ev (lo ≤ z-d.σ))
    (hu : d.Beam a lo (z+d.σ) F u)
    (hv : d.Beam a (z-d.σ) 1 F v)
    (hm : d.Match z u v) :
    ∃ r : ℋ d.k.Field, d.Beam a lo 1 F r ∧ Ev (∀ y, y 0 ≤ z-d.σ → r y = u y) := by
  let χ : ℋ (X 4 → ℝ) := fog {y | z ≤ y 0} d.eps
  let D : ℋ d.k.Field := fun x => χ x • (u-v) x
  let r : ℋ d.k.Field := u - D
  have ep := d.ep
  -- On the two sides we have equality of germs with u resp. v.
  have left {x : ℋ (X 4)} (hx : Ev (x 0 ≤ z-2*d.eps)) : Ev (r =ᶠ[𝓝 x] u) := by
    evt [hx, ep]
    have cut : χ =ᶠ[𝓝 x] fun _ => 0 :=
      fog_eventually_zero ep fun y (hy : z ≤ y 0) => by vprice! only [hx, hy]
    filter_upwards [cut] with y hy
    simp [r, D, hy]
  refine ⟨r, ?_, Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy =>
    (left (by vdom [d.ew, d.ep, hy])).mono fun h => h.self_of_nhds⟩
  intro x hx h
  by_cases right : Ev (z ≤ x 0)
  · refine (hv x hx (Ev.and_iff.mpr ⟨by vdom! [right, d.width], h.mono fun k => k.2⟩)).congr ?_
    evt [right, ep]
    have cut : χ =ᶠ[𝓝 x] fun _ => 1 := fog_eventually_one ep (y := x) right (by simpa using ep.le)
    filter_upwards [cut] with y hy
    simp [r, D, hy]
  have hu₁ := hu x hx (Ev.and_iff.mpr ⟨h.mono fun k => k.1, by vdom! [right, d.width]⟩)
  by_cases l : Ev (x 0 ≤ z-2*d.eps)
  · exact hu₁.congr (left l)
  -- In the transition region the difference is flat.
  have ht : Ev (x ∈ d.layer z) := by
    have hthin : Ev (|x 0-z| < 3*d.eps) := by
      evt [Ev.not_iff.mpr right, Ev.not_iff.mpr l, ep] with r l ep
      exact abs_lt.mpr ⟨by linarith only [l, ep], by linarith only [r, ep]⟩
    evt [hx, hthin, d.s.tiny.1] with hx hz hp
    exact (d.mem_layer hp).mpr ⟨hz, hx.2⟩
  have zv : Ev (z+d.σ ≤ 1) := by vdom [hz, d.narrow_width]
  have both (y : ℋ (X 4)) (hy : Ev (y ∈ d.layer z)) : d.At a F u y ∧ d.At a F v y := by
    obtain ⟨hb, hi⟩ := hz.in_layer hy
    refine ⟨hu _ hb ?_, hv _ hb ?_⟩
    · evt [hi, hl]; exact ⟨hl.trans hi.1, hi.2⟩
    · evt [hi, zv]; exact ⟨hi.1, hi.2.trans zv⟩
  have fd : Flat d.s.K x D :=
    (flat_diff hz both hm ht).smul (fog_tame ep d.em _ _)
  have hd := fd d.p a
  refine ⟨hu₁.tame.sub hd, ?_, ?_⟩
  · evt [hu₁.supp, (both _ ht).2.supp] with su sv
    intro hne
    by_cases h₁ : u x = 0
    · exact sv fun h₂ => hne (by simp [r, D, h₁, h₂])
    exact su h₁
  · have he : d.s.K.Modt ‖d.Q x‖ :=
      (d.host_modt hx).congr ((hz.clear ht).mono fun h => congrArg norm h.symm)
    refine (hu₁.solves.sub (fd.act he)).congr ?_
    evt [hu₁.tame.smooth, hd.smooth] with su sd
    exact (sub_right_comm _ _ _).trans
      (congrArg (· - F x) (act_sub d.Q su sd).symm)

end
end Stage

/-! ## Traces and superposition -/

open Torus

def cuff (R : ℝ) : X 4 → ℝ := fog {y | X.tail y = 0} R

lemma cuff_in {R : ℝ} {y : X 4} (hp : 0 < R) (hy : ‖X.tail y‖ ≤ R) :
    cuff R =ᶠ[𝓝 y] fun _ => 1 := by
  let x := X.cons (y 0) (0 : X 3)
  refine fog_eventually_one hp (y := x) (X.tail_cons ..) ?_
  unfold x
  calc
    _ = ‖X.cons (y 0 - y 0) (X.tail y - 0)‖ := by rw [dist_eq_norm, X.cons_sub, X.cons_tail]
    _ = ‖X.tail y‖ := by simp [X.norm_cons]
    _ ≤ R := hy

lemma cuff_out {R : ℝ} {y : X 4} (hp : 0 < R) (hy : 2*R ≤ ‖X.tail y‖) :
    cuff R =ᶠ[𝓝 y] fun _ => 0 := by
  refine fog_eventually_zero hp fun x (hx : X.tail x = 0) => hy.trans ?_
  simpa only [hx, dist_zero_right] using tail_dist y x

def plane {ι : Type} (R : ℝ) (p : X 3) (c : ι → ℂ) (y : X 4) : ι → ℂ :=
  cuff R y • wave p (X.tail y) • c

namespace Stage
open scoped Sat.Tactic

variable (d : Stage)

/-- An admissible spatial frequency, in ordinary (not power) bounds. -/
structure Dir (p : ℋ (X 3)) : Prop where
  tau : ¬ ordinary.Dom d.s.M (p 0 - d.s.M)
  eta : ordinary.Dom (X.tail p) (d.s.β*d.s.M)

/-- A torus field to be used as displacement data at the section z. -/
structure Trace (z : ℋ ℝ) (a : ℝ) (g : ℋ d.k.Field) : Prop where
  reg (i) : d.s.K.RegT (fun x => g x i)
  sup (i) : d.s.K.SupT a (fun x => g x i)
  dir (i) (k : ℋ (Z 3)) : d.s.K.Spec (atU z (fun x => g x i)) k → d.Dir (lat k)

/-- Clearing a trace forward from a buffer. -/
def Tail (z : ℋ ℝ) (a : ℝ) (g : ℋ d.k.Field) : Prop :=
  ∃ u : ℋ d.k.Field, d.Beam a (z-d.σ) 1 0 u ∧ d.Match z u g

variable {d}

lemma Dir.carrier {p : ℋ (X 3)} (hp : d.Dir p) : d.s.K.Mag d.m (p 0) := by
  vdom! [hp.tau, d.ok.freq]

lemma Dir.size {p : ℋ (X 3)} (hp : d.Dir p) : d.s.K.Bd d.m p := by
  have h : d.s.K.Bd d.m (X.tail p) := by vdom [hp.eta, d.ok.freq, d.s.β_mag]
  simpa only [X.cons_tail] using hp.carrier.1.cons h

private lemma add_beams {I : Type} {s : ℋ (Finset I)} {u : ℋ (I → d.k.Field)}
    {a b : ℝ} {lo : ℋ ℝ} (hs : d.s.K.Bd b (s.card : ℋ ℝ))
    (hu : ∀ i : ℋ I, Ev (i ∈ s) → d.Beam a lo 1 0 (u i)) :
    d.Beam (a+b) lo 1 0 (fun y => ∑ i ∈ s, u i y) := by
  intro y hy hy'
  have h (i : ℋ I) (hi : Ev (i ∈ s)) := hu i hi y hy hy'
  have sm : Ev (∀ i ∈ s, CAt ⊤ (u i) y) :=
    Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr fun hi => (h i hi).tame.smooth
  refine ⟨⟨sm.mono (fun k => ContDiffAt.sum k), ?_⟩, ?_, ?_⟩
  · exact (Gauge.Sym.hsum_card (fun i hi => (h i hi).tame.sym)).mono (by vdom [hs])
  · have sp : Ev (∀ i ∈ s, u i y ≠ 0 → -0.31 < y 0 ∧ ‖X.tail y‖ ≤ d.reach) :=
      Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr fun hi => (h i hi).supp
    evt [sp]
    intro hne
    obtain ⟨i, hi, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact sp i hi hn
  · simp only [Pi.zero_apply, sub_zero]
    have err : d.s.K.Negl (∑ i ∈ s, d.Q.act (u i) y) := by
      apply Scale.Negl.hsum ⟨_, hs⟩
      intro i hi
      simpa only [Pi.zero_apply, sub_zero] using (h i hi).solves
    refine err.congr ?_
    evt [sm]
    symm
    rw [← Finset.sum_fn]
    exact map_sum_on (fun v => CAt ⊤ v y) (fun v => d.Q.act v y)
      (fun hu hv => hu.add hv) (CAt.const _) (fun hu hv => act_add _ hu hv) sm

private lemma tail_sum {I : Type} {s : ℋ (Finset I)} {g : ℋ d.k.Field}
    (G : ℋ (I → d.k.Field)) {z : ℋ ℝ} {a b : ℝ} (hs : d.s.K.Bd b (s.card : ℋ ℝ))
    (hg : ∀ i : ℋ I, d.Tail z a (G i))
    (he : d.Match z (fun y => ∑ i ∈ s, G i y) g) :
    d.Tail z (a+b) g := by
  -- Externally indexed family of solutions upgraded to an internal family,
  -- so we can sum over the hyperfinite frequency set.
  obtain ⟨u, hu⟩ := Sat.selector (R := fun (i : ℋ I) (v : ℋ d.k.Field) =>
    d.Beam a (z-d.σ) 1 0 v ∧ d.Match z v (G i)) (by sati)
  refine ⟨_, add_beams hs (fun i _ => (hu i (hg i)).1), ?_⟩
  refine Base.Match.trans ?_ he
  intro y hy hy'
  simp only [← Finset.sum_sub_distrib]
  exact .hsum ⟨_, hs⟩ fun i _ => (hu i (hg i)).2 y hy hy'

private lemma tail_zero {z : ℋ ℝ} {a : ℝ} {g : ℋ d.k.Field}
    (hg : ∀ x : ℋ (X 4), d.s.K.Negl (g x)) :
    d.Tail z a g := by
  refine ⟨0, ?_, ?_⟩
  · intro y _ _
    refine ⟨Scale.Tame.zero, Ev.all (fun h => False.elim (h rfl)), ?_⟩
    simp only [Pi.zero_apply, act_zero, sub_zero]
    exact Scale.Negl.zero
  · intro y _ _
    simpa only [Pi.zero_apply, zero_sub] using (hg y).neg

/-- Fourier synthesis. Clear arbitrary (cuffed) traces by clearing individual
localized plane traces. `j` is the price of the input data, `a` is a price
for the output on single-plane input. The solution price for general data is
a little higher, charging for the number of modes summed. -/
lemma superpose {z R : ℋ ℝ} {a j : ℝ} {g : ℋ d.k.Field}
    (hg : d.Trace z j g)
    (hr : Ev (0 < R))
    (h : ∀ (p : ℋ (X 3)) (c : ℋ (d.I → ℂ)), d.Dir p → d.s.K.Bd j c →
      d.Tail z a (plane R p c)) :
    d.Tail z (a + 6*d.N) (fun y => cuff R y • g y) := by
  let B : ℋ ℝ := d.s.K.val ^ (2*d.N)
  let s : ℋ (Finset (Z 3)) := (finite_wt B).toFinset
  have mem [Cur] (k) : k ∈ s ↔ wt k ≤ B := Set.Finite.mem_toFinset _
  have hs : d.s.K.Bd (6*d.N) (s.card : ℋ ℝ) := by
    have hs : Ev (‖(s.card : ℝ)‖ ≤ (3*B)^3) := by
      apply Ev.all
      intro
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact card_wt (Real.rpow_pos_of_pos d.s.K.pos _).le s (fun k => (mem k).mp)
    unfold B at hs
    vdom +npow [hs]
  let F : ℋ (d.I → X 3 → ℂ) := fun i => atU z (fun x => g x i)
  let c : ℋ (Z 3 → d.I → ℂ) := fun k i => fc (F i) k
  have cuff_bd (y : ℋ (X 4)) : d.s.K.g.Dom (cuff R y) 1 := (fog_sym _ hr _ _).val
  refine tail_sum (fun k => plane R (lat k) (c k)) hs ?_ ?_
  -- First assign solutions mode by mode (zero for out-of-angle modes);
  -- then check reconstruction up to negligibles.
  · intro k
    by_cases hd : d.Dir (lat k)
    · have sup (i) : d.s.K.SupT j (F i) := fun x => hg.sup i _
      exact h _ _ hd (.pi fun i => (sup i).fc k)
    · have hc : d.s.K.Negl (c k) :=
        .of_pi fun i => by_contra fun he => hd (hg.dir i k he)
      apply tail_zero
      intro x
      unfold plane
      vdom [hc, cuff_bd x, Ev.all (norm_wave (lat k) (X.tail x))]
  · intro y _ hy
    apply Scale.Negl.of_pi
    intro i
    have hb : d.s.K.BandT 0 d.m (F i) := by
      apply Scale.BandT.of_freq ((hg.reg i).atU z)
      intro k hk
      exact ⟨by vdom [Ev.all (one_le_wt k)],
        Scale.lat_wt_bd d.mpos.le (hg.dir i k hk).size⟩
    have he := hb.partial_sum (t := s) (by
      intro k _ hk
      evt [hk (2*d.N) (by unfold Base.N; price only [d.mpos, d.Bpos])] with h
      exact (mem k).mpr ((le_abs_self _).trans h)) (X.tail y)
    have ey : Ev (F i (X.tail y) = g y i) := by
      evt [hy]
      rw [show F i (X.tail y) = g (X.cons z (X.tail y)) i from rfl, ← hy, X.cons_tail]
    simp only [plane, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c,
      ← Finset.smul_sum, ← smul_sub]
    vdom [ey, he, cuff_bd y]

end Stage

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.Cross
