module

public import OAI.NumberTheory.Langlands.BlochKato.Hedge.Tube
public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Permit.Receipt

/-!
# Paying for total charges

Use polygon support on the tubes to get: a certificate pays at each ray
for tube tariff times curvature. Here tariffs are nonnegative at every ray.
As we have arbitrarily large curvature, we can apply `stagger_paths`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Hedge
open Section Fam _root_.MeasureTheory Filter _root_.Topology Transverse Sheets
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {p : Nat.Primes}
  {R : Radar F} {M : F.Model} {L : Filter ℝ}
  {c cost : ℝ}

open scoped RealInnerProductSpace

section
variable {m : Mesh} {P : Curve m} {k : PhasePair G p → F}

def backlog (R : Radar F) (M : F.Model) (s : ℝ) (Z : Strip F p) :=
  ∫ z, tariff R M s Z z ∂legMeasure G p

lemma Prime.here (f : Prime R M p) (s : m.Index) : Here R M p s.val :=
  ⟨f, s.pos⟩

lemma eval_nonneg (pos : 0 ≤ P.curv) (s : m.Index) : 0 ≤ P.eval s.val :=
  Finset.sum_nonneg fun i _ => mul_nonneg (pos i) (le_min i.pos.le s.pos.le)

variable [F.Sound] [RRAPI] [AxisAPI] [BasicAPI]

private lemma local_cost [L.NeBot] (deep : L ≤ atTop)
    (f : Prime R M p) (hm : M.Admissible) (hc : 0 ≤ c)
    {X : m.Index → Strip F p} (x : ∀ s, Level R M L c s.val (X s))
    (pos : 0 ≤ P.curv) (hk : Permit.Allowed R M k)
    (r : ∀ s, Read R M L c s.val (X s) (P.eval s.val) k) :
    let b := ∫ z, bill R M P k z ∂legMeasure G p
    0 ≤ b ∧ ∀ s : m.Index,
      let t := backlog R M s.val (tube M c s.val (P.eval s.val) k)
      0 ≤ t ∧ P.curv s * t ≤ b := by
  let W (s : m.Index) := tube M c s.val (P.eval s.val) k
  let t (s : m.Index) := tariff R M s.val (W s)
  have path s : Path R M (max c (P.eval s.val)) s.val (W s) :=
    path_tube (f.here s) hc hk _
  have fit s := tube_fits (f.here s) deep hc hk (x s).toBox (eval_nonneg pos s) (r s)
  have nn s : ∀ᵐ z ∂legMeasure G p, 0 ≤ t s z :=
    (path s).tariff_nonneg (f.here s) deep (x s) (fit s)
  obtain ⟨fin,g⟩ := Permit.expense f.jet f.good hm hk
  have price : ∀ᵐ z ∂legMeasure G p,
      0 ≤ bill R M P k z ∧ ∀ s, P.curv s * t s z ≤ bill R M P k z := by
    filter_upwards [ae_all_iff.mpr fun s => (path s).trail (f.here s),
      ae_all_iff.mpr fun s => (path s).rolls, fin, ae_all_iff.mpr nn] with z trail rolls ok nz
    let T := Curve.valueEquiv.symm (fun s => t s z)
    have reach : Reaches (R.j p z) (k z) (fun s => W s z) P :=
      fun _ => (R.j p z).zero (reaches_tube k z)
    have sup := (f.film z).support rolls reach ok (e := -T)
      (fun s => by simp only [Curve.eval_neg, T, Curve.eval_valueEquiv_symm, neg_neg]; exact trail s)
      pos
    rw [one_smul, sub_neg_eq_add, inner_add_right, real_inner_self_eq_norm_sq,
      ← Curve.pair_eq_inner] at sup
    simp only [T,Curve.pair,Curve.eval_valueEquiv_symm] at sup
    have nn' s := mul_nonneg (pos s) (nz s)
    have hsum : 0 ≤ ∑ s, P.curv s * t s z := Finset.sum_nonneg fun s _ => nn' s
    have up : ∑ s, P.curv s * t s z ≤ bill R M P k z := by
      unfold bill
      linarith
    exact ⟨hsum.trans up, fun s =>
      le_trans (Finset.single_le_sum (fun i _ => nn' i) (Finset.mem_univ s)) up⟩
  refine ⟨integral_nonneg_of_ae (price.mono fun _ h => h.1), fun s =>
    ⟨integral_nonneg_of_ae (nn s), ?_⟩⟩
  show P.curv s * (∫ z, t s z ∂legMeasure G p) ≤ _
  rw [← integral_const_mul]
  have gb : Integrable (bill R M P k) (legMeasure G p) :=
    (g.const_mul 2).sub (integrable_const _)
  exact integral_mono_ae (((path s).tariff_int (f.here s)).const_mul _)
    gb (price.mono fun _ h => h.2 s)

end

variable {S : Finset Nat.Primes} {m : S → Mesh} {X : Strips F m} {A : Shape m}

lemma shape_pos (A : Shape m) {n : ℝ} (hn : 0 ≤ n) (p : S) :
    0 ≤ ((n • A.A) p).curv :=
  fun s => mul_nonneg hn (A.pos p s).le

variable [F.Sound] [RRAPI] [AxisAPI] [BasicAPI]

lemma choose_tube [L.NeBot] (deep : L ≤ atTop) (hc : 0 ≤ c)
    (jet : R.JetLaws) (hm : M.Admissible)
    (x : Tilt R M L c X) (cert : Certificate R M L c X A cost)
    (p : S) (s : (m p).Index) {ε} (hε : 0 < ε) :
    ∃ d W, Path R M d s.val W ∧ Fits R L s.val W (X p s) ∧
      0 ≤ backlog R M s.val W ∧ backlog R M s.val W ≤ ε := by
  have ep : 0 < (A.A p).curv s := A.pos p s
  have ev := eventually_ge_atTop (2*cost / ((A.A p).curv s * ε))
  unfold Certificate at cert
  obtain ⟨n,⟨k,h⟩,ge,hn⟩ := (cert.and_eventually (ev.and (eventually_gt_atTop 0))).exists
  let P := n • A.A
  have f (q : S) : Prime R M q :=
    ⟨jet,x.good _,fun z => jet.film_model (x.good q) z hm⟩
  have pay (q : S) := local_cost deep (f q) hm hc (x.level q) (shape_pos A hn.le q)
    (h.allowed q) (h.read q)
  obtain ⟨nn,le⟩ := (pay p).2 s
  have here := (f p).here s
  refine ⟨_,_, path_tube here hc (h.allowed p) ((P p).eval s.val),
    tube_fits here deep hc (h.allowed p) (x.level p s).toBox
      (eval_nonneg (shape_pos A hn.le p) s) (h.read p s), nn, ?_⟩
  refine le_of_mul_le_mul_left ?_ (mul_pos hn ep)
  refine le_trans le ?_
  rw [mul_assoc]
  exact le_trans (Finset.single_le_sum (fun q _ => (pay q).1) (Finset.mem_univ p))
    (h.limit.trans ((div_le_iff₀ (mul_pos ep hε)).mp ge))

lemma recovered [L.NeBot] (deep : L ≤ atTop) (hc : 0 ≤ c)
    (jet : R.JetLaws) (hm : M.Admissible)
    (x : Tilt R M L c X) (cert : Certificate R M L c X A cost) :
    ∃ Y, Recovered R M L c X Y := by
  have f (p : S) : Prime R M p :=
    ⟨jet,x.good _,fun z => jet.film_model (x.good p) z hm⟩
  have ray (p : S) (s : (m p).Index) : ∃ Y, Path R M c s.val Y ∧
      Fits R L s.val (X p s) Y ∧ Fits R L s.val Y (X p s) ∧
      tariff R M s.val Y =ᵐ[legMeasure G p] 0 := by
    obtain ⟨e,-,pos,l⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
    choose w V v fit nn le using fun i => choose_tube deep hc jet hm x cert p s (pos i)
    exact stagger_paths ((f p).here s) deep hc (x.level p s) v fit
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l nn le)
  choose Y path both using ray
  refine ⟨Y, ⟨x.good,fun p => ?_⟩, fun p s => (path p s).toBox,
    fun p s => ⟨(both p s).1,(both p s).2.1⟩⟩
  refine ⟨⟨c,ae_all_iff.mpr (fun s => (path p s).housed)⟩, ae_all_iff.mpr (fun s => ?_),
    fun s => (path p s).soft⟩
  filter_upwards [(path p s).rolls, (path p s).trail ((f p).here s), (both p s).2.2] with z r t e
  exact ⟨r,t.cast rfl (e.trans (neg_zero.symm))⟩

end OAI.NumberTheory.Langlands.BlochKato.Hedge
