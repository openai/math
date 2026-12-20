module

public import Mathlib.Algebra.Order.Monoid.Prod
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.BoundOps
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Perturb
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos

/-!
# Testing matrix degrees

Algebra of `test` and `side`. They preserve degree laws and quantitative
growth bounds (positive sides). Closedness persists if the test matrix is PD.
Convexity and scaling of the resulting energy by `Energy.Ops` and linearity.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

open Energy

variable {B : Blocks} {v : Dims B} {L : Type*}
variable (d e : Deg L (Form v))

section
variable (X Y : Form v) (r : ℝ)

@[simp] lemma reg_test : (d.test X).Reg = d.Reg := rfl

lemma deg_test (U : L) : (d.test X).deg U = X.dot (d.deg U) := rfl

lemma test_add : d.test (X+Y) = d.test X + d.test Y :=
  Deg.ext (by simp) (by simp [deg_test])

lemma test_smul : d.test (r • X) = r • d.test X :=
  Deg.ext (by simp) (by simp [deg_test])

lemma add_test : (d+e).test X = d.test X + e.test X :=
  Deg.ext (by simp) (by simp [deg_test])

lemma smul_test : (r • d).test X = r • d.test X :=
  Deg.ext (by simp) (by simp [deg_test])

@[simp] lemma zero_test : (0 : Deg L (Form v)).test X = 0 :=
  Deg.ext (by simp) (by simp [deg_test])

lemma Same.test {d e : Deg L (Form v)} (h : d.Same e) :
    (d.test X).Same (e.test X) := h.map _

end

variable [RankLat L] {ι : Type*} [Fintype ι]

section
variable (f : ι → F L) (a b : Side v ι) (X : Form v)

@[simp] lemma reg_side : (d.side f a).Reg = d.Reg := rfl

lemma deg_side (U : L) :
    (d.side f a).deg U = a.1.dot (d.deg U) + ∑ i, pair (f i) (indic U) * a.2 i :=
  rfl

lemma side_add : d.side f (a+b) = d.side f a + d.side f b := by
  simp only [side, Prod.fst_add, Prod.snd_add, test_add, add_charges]
  rfl

lemma side_smul (r : ℝ) : d.side f (r • a) = r • d.side f a :=
  Deg.ext (by simp) (by simp [deg_side, mul_add, Finset.mul_sum, mul_left_comm r])

@[simp] lemma side_test : d.side f (X,0) = d.test X := charges_zero ..

lemma side_zero : d.side f 0 = d.test 0 := side_test ..

@[simp] lemma side_zero_left : d.side (fun _ => 0) a = d.test a.1 :=
  charges_zero_left ..

lemma side_empty [IsEmpty ι] : d.side f a = d.test a.1 := charges_empty ..

lemma Same.side {d e : Deg L (Form v)} (h : d.Same e) :
    (d.side f a).Same (e.side f a) := (h.test _).charges ..

lemma charges_test (m : ι → Form v) :
    (d.charges f m).test X = d.side f (X, fun i => X.dot (m i)) :=
  charges_map ..

lemma charge_test (x : F L) (M : Form v) :
    (d.charge x M).test X = (d.test X).charge x (X.dot M) := by
  rw [charge_eq_charges, charge_eq_charges, charges_test]
  rfl

@[simp] lemma finReg_test (x : F L) : (d.test X).FinReg x ↔ d.FinReg x := .rfl

@[simp] lemma finReg_side (x : F L) : (d.side f a).FinReg x ↔ d.FinReg x := .rfl

lemma slab_test (x : F L) : (d.test X).slab x = fun t => X.dot (d.slab x t) :=
  d.slab_map X.dot.toContinuousLinearMap _

@[simp] lemma adm_side (x : F L) : (d.side f a).Adm x ↔ (d.test a.1).Adm x :=
  adm_charges ..

end

variable {d e} {x y : F L} {c : ℝ}

namespace Adm

variable (hx : d.Adm x)
include hx

lemma test (X : Form v) : (d.test X).Adm x :=
  hx.map X.dot.toContinuousLinearMap

lemma side (f : ι → F L) (a : Side v ι) : (d.side f a).Adm x :=
  (hx.test _).charges ..

lemma fd_test (X : Form v) : (d.test X).fd x = X.dot (d.fd x) :=
  hx.fd_map X.dot.toContinuousLinearMap

variable (f : ι → F L) (a b : Side v ι)

lemma fd_side : (d.side f a).fd x = a.1.dot (d.fd x) + ∑ i, pair (f i) x * a.2 i := by
  rw [Deg.side, (hx.test _).fd_charges, hx.fd_test]
  rfl

lemma fd_side_add :
    (d.side f (a+b)).fd x = (d.side f a).fd x + (d.side f b).fd x := by
  rw [side_add, fd_add (hx.side ..) (hx.side ..)]

end Adm

lemma fd_side_smul (d : Deg L (Form v)) (f : ι → F L) (a : Side v ι)
    (t : ℝ) (x : F L) :
    (d.side f (t • a)).fd x = t * (d.side f a).fd x := by
  rw [side_smul, fd_smul, smul_eq_mul]

variable {X : Form v} {m : ι → Form v} {a b : Side v ι}

lemma Law.test (h : d.Law) (hX : 0 ≤ X) : (d.test X).Law :=
  h.map X.dot (map_zero _) (map_add _) (Form.monotone_dot hX)

lemma Law.side (h : d.Law) (f : ι → F L) (ha : 0 ≤ a) : (d.side f a).Law :=
  (h.test ha.1).charges _ ha.2

namespace EBase

variable (h : d.EBase)
include h

lemma test (hX : 0 ≤ X) : (d.test X).EBase := ⟨h.toLaw.test hX, h.top⟩

lemma side (f : ι → F L) (ha : 0 ≤ a) : (d.side f a).EBase :=
  (h.test ha.1).charges _ ha.2

lemma le_fd_cadd_form (hx : d.FinReg x) (hy : d.FinReg y) :
    d.fd x + d.fd y ≤ d.fd (cadd x y) := by
  refine Form.le_iff_probe.mpr fun p => ?_
  rw [map_add, ← (h.adm hx).fd_test, ← (h.adm hy).fd_test,
    ← (h.adm (h.finReg_cadd hx hy)).fd_test]
  exact (h.test p.sq_nonneg).le_fd_cadd hx hy

lemma le_fd_chord_form (hx : d.FinReg x) (hy : d.FinReg y) (t : I) :
    (1-(t:ℝ)) • d.fd x + (t:ℝ) • d.fd y ≤ d.fd (chord x y t) := by
  refine Form.le_iff_probe.mpr fun p => ?_
  rw [map_add, map_smul, map_smul, ← (h.adm hx).fd_test, ← (h.adm hy).fd_test,
    ← (h.adm (h.finReg_chord hx hy _)).fd_test]
  exact (h.test p.sq_nonneg).le_fd_chord hx hy t

lemma energy_side_convex (f : ι → F L) (a b : Side v ι)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (d.side f (s • a + t • b)).energy ≤
      (s : EReal) * (d.side f a).energy + (t : EReal) * (d.side f b).energy := by
  refine energy_convex_bound hs ht hst (fun x hx => ⟨hx,hx,?_⟩)
  rw [(h.adm hx).fd_side_add, fd_side_smul, fd_side_smul]

end EBase

namespace EBound
variable (h : d.EBound c)
include h

lemma eGrowth : d.EGrowth := ⟨h.toEBase,h.growth⟩

lemma test (hX : 0 ≤ X) : (d.test X).EBound (c * X.dot 1) :=
  h.map X.dot.toContinuousLinearMap (Form.monotone_dot hX)
    (Form.dot_nonneg hX zero_le_one)
    (by rw [smul_eq_mul, mul_one]; exact le_rfl)

lemma side (f : ι → F L) (ha : 0 ≤ a) :
    (d.side f a).EBound (c * a.1.dot 1 + ∑ i, a.2 i * size (f i)) :=
  (h.test ha.1).charges_real _ ha.2

lemma charges (f : ι → F L) (hm : ∀ i, 0 ≤ m i) :
    (d.charges f m).EBound (c + ∑ i, ‖m i‖ * size (f i)) :=
  h.charges_of_norm Form.le_norm_one f hm

lemma norm_deg_top_le : ‖d.deg ⊤‖ ≤ c * √(total L) * ‖(1 : Form v)‖ := by
  let M := (c * √(total L)) • (1 : Form v)
  have hm : -d.deg ⊤ ≤ M := by
    have ht := h.sub_deg_top_le h.bot
    rw [h.deg_bot, zero_sub] at ht
    simpa using ht
  have hu := Form.norm_le_of_sandwich (neg_le.mp hm) (h.deg_le h.top)
  dsimp [M] at hu
  rwa [norm_smul, Real.norm_of_nonneg (mul_nonneg h.nonneg (Real.sqrt_nonneg _))] at hu

end EBound

lemma EBase.eBound_iff (h : d.EBase) (hc : 0 ≤ c) :
    d.EBound c ↔ ∀ p : Probe v, (d.test p.sq).EBound (c * p.sq.dot 1) := by
  refine ⟨fun hb p => hb.test p.sq_nonneg, fun hp => ⟨h, hc, fun x hx => ?_⟩⟩
  refine Form.le_iff_probe.mpr fun p => ?_
  rw [← (h.adm hx).fd_test, map_smul, smul_eq_mul, mul_right_comm]
  simpa using (hp p).bound _ hx

namespace EGrowth

lemma zero : (0 : Deg L (Form v)).EGrowth := EBound.zero.eGrowth

variable (h : d.EGrowth)
include h

lemma bound : ∃ c, d.EBound c := h.bound_of_growth h.growth

lemma upper : ∃ M, ∀ ⦃U⦄, d.Reg U → d.deg U ≤ M := by
  obtain ⟨c,hc⟩ := h.bound
  exact ⟨_, fun _ hr => hc.deg_le_uniform hr⟩

lemma add (he : e.EGrowth) : (d + e).EGrowth := by
  obtain ⟨_,hb⟩ := h.bound
  obtain ⟨_,hb'⟩ := he.bound
  exact (hb.add hb').eGrowth

lemma smul (hc : 0 ≤ c) : (c • d).EGrowth := by
  obtain ⟨_,hb⟩ := h.bound
  exact (hb.smul hc).eGrowth

lemma charges (f : ι → F L) (hm : ∀ i, 0 ≤ m i) : (d.charges f m).EGrowth := by
  obtain ⟨_,hb⟩ := h.bound
  exact (hb.charges f hm).eGrowth

lemma charge (x : F L) (hX : 0 ≤ X) : (d.charge x X).EGrowth := by
  rw [charge_eq_charges]
  exact h.charges _ (fun _ => hX)

lemma test (hX : 0 ≤ X) : (d.test X).EFin := by
  obtain ⟨_,hb⟩ := h.bound
  exact (hb.test hX).eFin

lemma side (f : ι → F L) (ha : 0 ≤ a) : (d.side f a).EFin :=
  (h.test ha.1).charges f ha.2

lemma convexOn_test : ConvexOn ℝ (Ici 0) (fun X => (d.test X).s) := by
  refine ⟨convex_Ici _, fun X hX Y hY s t hs ht hst => ?_⟩
  dsimp only
  rw [test_add, test_smul, test_smul]
  exact (h.test hX).s_convex (h.test hY) hs ht hst

lemma convexOn_side (f : ι → F L) : ConvexOn ℝ (Ici 0) (fun a => (d.side f a).s) := by
  refine ⟨convex_Ici _, fun a ha b hb s t hs ht hst => ?_⟩
  dsimp only
  rw [side_add, side_smul, side_smul]
  exact (h.side f ha).s_convex (h.side f hb) hs ht hst

end EGrowth

lemma le_of_pd_tests {M N : Form v} (h : ∀ X : Form v, X.PD → X.dot M ≤ X.dot N) :
    M ≤ N := by
  refine Form.le_iff_probe.mpr fun p => ?_
  obtain ⟨u,-,hu,ht⟩ := exists_seq_strictAnti_tendsto' (show (0:ℝ) < 1 from zero_lt_one)
  have hs : Tendsto (fun n => p.sq + u n • (1 : Form v)) atTop (𝓝 p.sq) := by
    simpa using (ht.smul (tendsto_const_nhds (x := (1 : Form v)))).const_add p.sq
  exact le_of_tendsto_of_tendsto' (Form.tendsto_dot hs tendsto_const_nhds)
    (Form.tendsto_dot hs tendsto_const_nhds)
    (fun n => h _ ((Form.pd_one.smul (hu n).1).add' p.sq_nonneg))

lemma EClosed.limit_pair {V : Type*} [TopologicalSpace V] [LE V] {g : Deg L V}
    (h : g.EClosed) {J : Type*} {l : Filter J} [l.NeBot] {u : J → L} {m : J → V}
    {U : L} {M : V} (hu : Tendsto u l (𝓝 U)) (hm : Tendsto m l (𝓝 M))
    (hh : ∀ᶠ i in l, g.Reg (u i) ∧ m i ≤ g.deg (u i)) :
    g.Reg U ∧ M ≤ g.deg U := by
  have hr := IsClosed.mem_of_tendsto h (hu.prodMk_nhds hm) hh
  exact hr

lemma eClosed_of_tests (h : ∀ X : Form v, X.PD → (d.test X).EClosed) : d.EClosed := by
  apply IsSeqClosed.isClosed
  intro z u hz ht
  have H (X : Form v) (hX : X.PD) : d.Reg u.1 ∧ X.dot u.2 ≤ X.dot (d.deg u.1) :=
    (h X hX).limit_pair ht.fst_nhds (Form.tendsto_dot tendsto_const_nhds ht.snd_nhds)
      (Eventually.of_forall fun n => ⟨(hz n).1, Form.monotone_dot hX.nonneg (hz n).2⟩)
  exact ⟨(H 1 Form.pd_one).1, le_of_pd_tests (fun X hX => (H X hX).2)⟩

lemma EClosed.test (h : d.EClosed) (hb : ∃ M, ∀ ⦃U⦄, d.Reg U → d.deg U ≤ M)
    (hX : X.PD) : (d.test X).EClosed := by
  obtain ⟨M,hM⟩ := hb
  apply IsSeqClosed.isClosed
  intro z u hz ht
  change ∀ n, d.Reg (z n).1 ∧ (z n).2 ≤ X.dot (d.deg (z n).1) at hz
  obtain ⟨r,hr⟩ := exists_lt u.2
  have hb' : ∀ᶠ n in atTop,
      d.deg (z n).1 ∈ {N | N ≤ M ∧ r ≤ X.dot N} := by
    filter_upwards [ht.snd_nhds.eventually (lt_mem_nhds hr)] with n hn
    exact ⟨hM (hz n).1, hn.le.trans (hz n).2⟩
  obtain ⟨N,-,φ,hφ,hN⟩ := (hX.compact_cap M r).tendsto_subseq' hb'.frequently
  have hd : d.Reg u.1 ∧ N ≤ d.deg u.1 :=
    h.limit_pair (ht.fst_nhds.comp hφ.tendsto_atTop) hN
      (Eventually.of_forall fun n => ⟨(hz _).1,le_refl _⟩)
  refine ⟨hd.1, le_trans ?_ (Form.monotone_dot hX.nonneg hd.2)⟩
  exact le_of_tendsto_of_tendsto' (ht.snd_nhds.comp hφ.tendsto_atTop)
    (Form.tendsto_dot tendsto_const_nhds hN) (fun n => (hz (φ n)).2)

namespace ESystem

lemma zero : (0 : Deg L (Form v)).ESystem :=
  ⟨.zero, eClosed_of_tests (fun X _ => by rw [zero_test]; exact EGood.zero.closed)⟩

variable (h : d.ESystem)
include h

lemma testPD (hX : X.PD) : (d.test X).EGood :=
  ⟨h.test hX.nonneg, h.closed.test h.upper hX⟩

lemma sidePD (f : ι → F L) (ha : a.1.PD) (ha' : 0 ≤ a.2) :
    (d.side f a).EGood :=
  (h.testPD ha).charges f ha'

lemma add (he : e.ESystem) : (d + e).ESystem := by
  refine ⟨h.toEGrowth.add he.toEGrowth, eClosed_of_tests (fun X hX => ?_)⟩
  rw [add_test]
  exact ((h.testPD hX).add (he.testPD hX)).closed

lemma smul (hc : 0 < c) : (c • d).ESystem := by
  refine ⟨h.toEGrowth.smul hc.le, eClosed_of_tests (fun X hX => ?_)⟩
  rw [smul_test]
  exact ((h.testPD hX).smul hc).closed

lemma charges (f : ι → F L) (hm : ∀ i, 0 ≤ m i) : (d.charges f m).ESystem :=
  ⟨h.toEGrowth.charges f hm, h.closed.charges ..⟩

lemma charge (x : F L) (hX : 0 ≤ X) : (d.charge x X).ESystem :=
  ⟨h.toEGrowth.charge x hX, h.closed.charge ..⟩

end ESystem

end OAI.NumberTheory.BSD.RADCOM.Deg
