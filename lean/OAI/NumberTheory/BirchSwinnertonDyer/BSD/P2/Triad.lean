module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Lat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairDefs
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.UniformSpace.Dini
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Gap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.PolyBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory H SharedCat
open Filter Topology

namespace Triad

open FM

section

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable (G : C ⥤ D) {X : C} (a b c : Subobject (G.obj X))

/-- The triples solving x = y + z with x,y,z in a,b,c, respectively.
Variables x and y. -/
def sol : Subobject (G.obj (X ⊞ X)) :=
  a.pull (G.map biprod.fst) ⊓ b.pull (G.map biprod.snd) ⊓
    c.pull (G.map (biprod.fst - biprod.snd))

variable [G.Additive]

lemma sol_image :
    (sol G a b c).push (G.map biprod.fst) = a ⊓ (b ⊔ c) := by
  rw [FM.ext_iff]
  simp [sol]
  intro x
  constructor
  · rintro ⟨v,⟨⟨hx,hy⟩,hz⟩,rfl⟩
    exact ⟨hx,_,hy,_,hz,add_sub_cancel ..⟩
  · rintro ⟨hx,y,hy,z,hz,rfl⟩
    refine ⟨ap (G.map biprod.inl) (y+z) + ap (G.map biprod.inr) y, ?_⟩
    simp only [map_add, ← ap_comp, ← Functor.map_comp, biprod.inl_fst, biprod.inl_snd,
      biprod.inr_fst, biprod.inr_snd, Functor.map_zero, ap_zero,
      add_zero, zero_add]
    simp [hx,hy,hz]

lemma sol_fiber :
    sol G a b c ⊓ kernelSubobject (G.map biprod.fst) =
      (b ⊓ c).push (G.map biprod.inr) := by
  rw [FM.ext_iff]
  simp [sol]
  intro v
  constructor
  · rintro ⟨⟨⟨-,hy⟩,hz⟩,e⟩
    refine ⟨_,⟨hy,by simpa [e] using c.neg_mem hz⟩,?_⟩
    conv => rhs; rw [← ap_id v, ← G.map_id, ← biprod.total]
    rw [G.map_add, ap_add, G.map_comp, G.map_comp, ap_comp, ap_comp,
      e, map_zero, zero_add]
  · rintro ⟨y,⟨hy,hz⟩,rfl⟩
    rw [← ap_comp, ← G.map_comp, ← ap_comp, ← G.map_comp]
    simp [hy, c.neg_mem hz]

lemma triple_eq {L : Type*} [Lattice L] [BoundedOrder L] [MetricSpace L]
    [LengthLattice L] (a b c : L) :
    tripleSize a b c = size (b ⊓ c) + size (a ⊓ (b ⊔ c)) := by
  rw [tripleSize, sup_assoc]
  linarith only [size_inf_add_size_sup b c, size_inf_add_size_sup a (b ⊔ c)]

lemma size_sol [Length D] :
    size (sol G a b c) = tripleSize a b c := by
  rw [← size_inf_add_size_push (G.map biprod.fst), sol_fiber,
    size_push_of_mono, sol_image, triple_eq]

end

variable {A : Arith} {X : A.C} (a b c : Subobject X)

lemma sol_chi (v : ℝ) :
    subchi (sol (𝟭 _) a b c) v =
      subchi (b ⊓ c) v + subchi (a ⊓ (b ⊔ c)) v := by
  rw [subchi_push ((𝟭 _).map biprod.fst), sol_image, sol_fiber, subchi_push_of_mono]

lemma sol_chi' (v : ℝ) :
    subchi (sol (𝟭 _) a b c) v =
      subchi a v + subchi b v + subchi c v - subchi (a ⊔ (b ⊔ c)) v := by
  rw [sol_chi]
  linarith only [subchi_modular b c v, subchi_modular a (b ⊔ c) v]

lemma sol_loss {b' : Subobject X} (hb : b' ≤ b)
    (h : liftCut b ≤ liftCut a) (v : ℝ) :
    subchi (sol (𝟭 _) a b c) v - subchi b v + subchi b' v ≤
      subchi (sol (𝟭 _) a b' c) v := by
  have u : subchi (a ⊔ (b' ⊔ c)) v ≤ subchi (a ⊔ (b ⊔ c)) v := by
    apply subchi_mono_of_lift (sup_le_sup le_rfl (sup_le_sup hb le_rfl))
    rw [liftCut_sup, liftCut_sup, liftCut_sup, liftCut_sup]
    exact sup_le le_sup_left (sup_le (h.trans le_sup_left)
      (le_sup_right.trans le_sup_right))
  rw [sol_chi', sol_chi']
  linarith

end Triad

open Triad

namespace Tape

variable {A : Arith} [Shifts A] [H.Good A]
variable (T : Tape A) [T.Good] [T.Detection]
variable {F : Level} {D P Q V : Rx} {a b : ℝ}

/-- Paired triple cut rank. -/
def triples (a b : ℝ) (V P Q : Rx) : ℝ :=
  tripleSize (T.pairCut a b V) (T.pairCut a b P) (T.pairCut a b Q)

/-- Lattice of solutions. -/
def relations (a : ℝ) (V P Q : Rx) : Subobject (T.obj a ⊞ T.obj a) :=
  sol (𝟭 _) (T.lat a V) (T.lat a P) (T.lat a Q)

theorem triples_eq (hv : V.Mixed F) (hp : P.Mixed F) (hq : Q.Mixed F) (a b : ℝ) :
    T.triples a b V P Q = H0 (T.relations a V P Q : A.C) b := by
  refine (size_sol (tensorLeft (T.obj b) ⋙ A.η) (X := T.obj a)
    (T.pairCut a b V) (T.pairCut a b P) (T.pairCut a b Q)).symm.trans ?_
  exact ((((T.weave_pairCut hv a b).pull biprod.fst).inf
    ((T.weave_pairCut hp a b).pull biprod.snd)).inf
      ((T.weave_pairCut hq a b).pull (biprod.fst - biprod.snd))).rank

theorem chi_le_triples (hv : V.Mixed F) (hp : P.Mixed F) (hq : Q.Mixed F) (a b : ℝ) :
    subchi (T.relations a V P Q) b ≤ T.triples a b V P Q := by
  rw [T.triples_eq hv hp hq]
  exact chi_le_H0 _ _

omit [T.Detection] in
theorem triples_transpose (hv : V.Mixed F) (hp : P.Mixed F) (hq : Q.Mixed F) (a b : ℝ) :
    T.triples b a V.transpose P.transpose Q.transpose = T.triples a b V P Q := by
  unfold triples
  rw [← T.transpose_pairCut hv, ← T.transpose_pairCut hp, ← T.transpose_pairCut hq]
  simp only [tripleSize, ← pushCut_sup, size_pushCut_mono]

structure Triangle (F : Level) (D V P Q : Rx) : Prop where
  d : D.Mixed F
  v : V.Mixed F
  p : P.Mixed F
  q : Q.Mixed F
  apart : P ⊓ Q = 0

/-- Horizontal width threshold of a triangle. -/
def bar (D V P Q : Rx) : ℝ :=
  max (D + P + Q).mu (D + V).mu

/-- Obstruction length c(a). -/
def obstruction (D V P Q : Rx) (a : ℝ) : ℝ :=
  dgap (T.lat a (D+V)) (T.lat a (D+P) ⊔ T.lat a (D+Q))

omit [H.Good A] [T.Detection] [T.Good] in
theorem lat_add_ofY {U : Pole} (h : P.Mixed F) (nn : 0 ≤ U) (pin : U.IsPin) (a : ℝ) :
    T.lat a (P + Rx.ofY U) = (A.depth U).onSub (T.lat a P) := by
  rw [lat, lat, Rx.y_add, Rx.y_ofY, A.depth_add h.y h.pinned.y nn pin, Depth.add_onSub]
  simp [latCut]

namespace Triangle

variable (r : Triangle F D V P Q)
include r

lemma transpose : Triangle F D.transpose V.transpose P.transpose Q.transpose :=
  ⟨r.d.transpose, r.v.transpose, r.p.transpose, r.q.transpose,
    by rw [← Rx.transpose_inf, r.apart, Rx.transpose_zero]⟩

lemma sup : (D+P) ⊔ (D+Q) = D+P+Q := by
  rw [← add_sup, add_assoc, ← inf_add_sup P Q, r.apart, zero_add]

omit [T.Detection] in
lemma lat_le {R : Rx} (hr : R.Mixed F) :
    T.lat a (D+R) ≤ T.lat a D :=
  T.lat_antitone a r.d (r.d.add hr) (le_add_of_nonneg_right hr.nonneg)

variable (ha : bar D V P Q < a)
include ha

lemma lift_eq :
    liftCut (T.lat a (D+P) ⊔ T.lat a (D+Q)) = liftCut (T.lat a D) := by
  rw [(T.lat_contact r.d r.p r.q r.apart (max_lt_iff.mp ha).1).1,
    T.liftCut_lat a r.d]

lemma lift_le :
    liftCut (T.lat a (D+V)) ≤ liftCut (T.lat a (D+P) ⊔ T.lat a (D+Q)) :=
  (liftCut_mono (r.lat_le T r.v)).trans_eq (r.lift_eq T ha).symm

theorem bounds :
    0 ≤ T.obstruction D V P Q a ∧ T.obstruction D V P Q a ≤ P.contact Q := by
  refine ⟨dgap_nonneg (r.lift_le T ha),
    (dgap_mono (r.lift_eq T ha).ge (r.lat_le T r.v) le_rfl).trans_eq ?_⟩
  rw [dgap_of_le (sup_le (r.lat_le T r.p) (r.lat_le T r.q))]
  exact (T.lat_contact r.d r.p r.q r.apart (max_lt_iff.mp ha).1).2

/-- Vertical pin priors do not affect c(a). -/
theorem add_ofY {U : Pole} (nn : 0 ≤ U) (pin : U.IsPin) :
    T.obstruction (D + Rx.ofY U) V P Q a = T.obstruction D V P Q a := by
  unfold obstruction
  simp only [add_right_comm D (Rx.ofY U)]
  rw [T.lat_add_ofY (r.d.add r.v) nn pin, T.lat_add_ofY (r.d.add r.p) nn pin,
    T.lat_add_ofY (r.d.add r.q) nn pin, ← Depth.onSub_sup, Depth.dgap_onSub _ (r.lift_le T ha)]

theorem chi (b : ℝ) :
    subchi (T.relations a (D+V) (D+P) (D+Q)) b =
      (D+V).predLen a b + (D+P+Q).predLen a b - T.obstruction D V P Q a := by
  obtain ⟨h,k⟩ := max_lt_iff.mp ha
  refine (sol_chi (T.lat a (D+V)) (T.lat a (D+P)) (T.lat a (D+Q)) b).trans ?_
  have subchi_def (S : Subobject (T.obj a)) :
      subchi S b = subdeg S + b * size (liftCut S) := by rw [size_liftCut]; rfl
  rw [← T.lat_sup _ (r.d.add r.p) (r.d.add r.q),
    r.sup, T.subchi_lat ((r.d.add r.p).add r.q) h, ← T.subchi_lat (r.d.add r.v) k,
    obstruction, dgap_eq, subchi_def, subchi_def,
    liftCut_inf, inf_eq_left.mpr (r.lift_le T ha)]
  ring

theorem lower (b : ℝ) :
    (D+V).predLen a b + (D+P+Q).predLen a b - T.obstruction D V P Q a ≤
      T.triples a b (D+V) (D+P) (D+Q) := by
  rw [← r.chi T ha]
  exact T.chi_le_triples (r.d.add r.v) (r.d.add r.p) (r.d.add r.q) a b

theorem extra {R : Rx} (hr : R.Mixed F) (inc : P ≤ R)
    (hw : (D+R).mu < a) (vertical : V.mu = 0) (b : ℝ) :
    (D+V).predLen a b + (D+P+Q).predLen a b - T.obstruction D V P Q a
      - (D+P).predLen a b + (D+R).predLen a b ≤
        T.triples a b (D+V) (D+R) (D+Q) := by
  refine le_trans ?_ (T.chi_le_triples (r.d.add r.v) (r.d.add hr) (r.d.add r.q) a b)
  have u := add_le_add_right inc D
  rw [← r.chi T ha, ← T.subchi_lat (r.d.add hr) hw,
    ← T.subchi_lat (r.d.add r.p) ((Rx.mu_mono u).trans_lt hw)]
  have e : liftCut (T.lat a (D+V)) = liftCut (T.lat a D) := by
    refine eq_of_le_of_size_eq (liftCut_mono (r.lat_le T r.v)) ?_
    rw [T.liftCut_lat _ (r.d.add r.v), T.liftCut_lat _ r.d,
      T.size_latCut _ (r.d.add r.v), T.size_latCut _ r.d, Rx.mu_add, vertical, add_zero]
  exact sol_loss _ _ _ (T.lat_antitone a (r.d.add r.p) (r.d.add hr) u)
    ((liftCut_mono (r.lat_le T r.p)).trans_eq e.symm) b

end Triangle

def tripleDeficit (D V P Q : Rx) (a b : ℝ) : ℝ :=
  (D+V).predLen a b + (D+P+Q).predLen a b - T.triples a b (D+V) (D+P) (D+Q)

namespace Triangle

variable (r : Triangle F D V P Q)
include r

omit [T.Detection] in
lemma swap (a b : ℝ) :
    T.tripleDeficit D.transpose V.transpose P.transpose Q.transpose b a =
      T.tripleDeficit D V P Q a b := by
  simp only [tripleDeficit, ← Rx.transpose_add, Rx.predLen_transpose,
    T.triples_transpose (r.d.add r.v) (r.d.add r.p) (r.d.add r.q)]

omit r [Shifts A] [H.Good A] in
private lemma convex_H0 (X : A.C) : ConvexOn ℝ Set.univ (H0 X) := by
  refine ⟨convex_univ, ?_⟩
  rintro x - y - u v hu hv h
  simp only [smul_eq_mul]
  let z := u*x + v*y
  let k := size (geCut X (-z))
  have e (t : ℝ) : (t-z)*k ≤ H0 X t - H0 X z := by
    simpa only [neg_neg] using H0_support_ge X (-z) t
  calc
    _ = u*(H0 X z + (x-z)*k) + v*(H0 X z + (y-z)*k) := by
      unfold z
      linear_combination (z*k - H0 X z) * h
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (by linarith only [e x]) hu)
      (mul_le_mul_of_nonneg_left (by linarith only [e y]) hv)

omit r in
private lemma concave_predLen (P : Rx) (a : ℝ) :
    ConcaveOn ℝ Set.univ (P.predLen a) := by
  refine ⟨convex_univ, ?_⟩
  rintro x - y - u v - - h
  simp only [smul_eq_mul]
  rw [show v = 1-u by linarith]
  unfold Rx.predLen
  exact le_of_eq (by ring)

lemma concave (a : ℝ) : ConcaveOn ℝ Set.univ (T.tripleDeficit D V P Q a) := by
  have h : ConvexOn ℝ Set.univ (fun b => T.triples a b (D+V) (D+P) (D+Q)) := by
    simp only [T.triples_eq (r.d.add r.v) (r.d.add r.p) (r.d.add r.q)]
    exact convex_H0 _
  exact ((concave_predLen _ _).add (concave_predLen _ _)).sub h

lemma concave_left (b : ℝ) : ConcaveOn ℝ Set.univ (fun a => T.tripleDeficit D V P Q a b) := by
  simp only [← r.swap T]
  exact r.transpose.concave T b

section

variable (ha : bar D V P Q < a)
include ha

lemma tripleDeficit_eq (b : ℝ) :
    T.tripleDeficit D V P Q a b = T.obstruction D V P Q a -
      H1 (T.relations a (D+V) (D+P) (D+Q) : A.C) b := by
  rw [tripleDeficit, T.triples_eq (r.d.add r.v) (r.d.add r.p) (r.d.add r.q)]
  change _ = _ - (_ - subchi _ _)
  rw [r.chi T ha]
  ring

lemma tripleDeficit_le (b : ℝ) :
    T.tripleDeficit D V P Q a b ≤ T.obstruction D V P Q a := by
  rw [r.tripleDeficit_eq T ha]
  exact sub_le_self _ (H1_nonneg ..)

lemma mono : Monotone (T.tripleDeficit D V P Q a) := by
  intro x y h
  rw [r.tripleDeficit_eq T ha, r.tripleDeficit_eq T ha]
  exact sub_le_sub_left (antitone_H1 _ h) _

lemma tendsto :
    Tendsto (T.tripleDeficit D V P Q a) atTop (𝓝 (T.obstruction D V P Q a)) := by
  rw [funext (r.tripleDeficit_eq T ha)]
  simpa only [sub_zero] using
    (lim_H1 (T.relations a (D+V) (D+P) (D+Q) : A.C)).const_sub (T.obstruction D V P Q a)

end

lemma mono_left (hb : bar D.transpose V.transpose P.transpose Q.transpose < b) :
    Monotone (fun a => T.tripleDeficit D V P Q a b) := by
  simp only [← r.swap T]
  exact r.transpose.mono T hb

theorem obstruction_mono :
    MonotoneOn (T.obstruction D V P Q) (Set.Ioi (bar D V P Q)) := by
  intro x hx y hy hxy
  refine le_of_tendsto_of_tendsto (r.tendsto T hx) (r.tendsto T hy) ?_
  filter_upwards [eventually_gt_atTop _] with b hb using r.mono_left T hb hxy

theorem obstruction_concave :
    ConcaveOn ℝ (Set.Ioi (bar D V P Q)) (T.obstruction D V P Q) := by
  have h : Convex ℝ (Set.Ioi (bar D V P Q)) := convex_Ioi _
  refine ⟨h, fun x hx y hy u v hu hv e => ?_⟩
  refine le_of_tendsto_of_tendsto
    (((r.tendsto T hx).const_smul u).add ((r.tendsto T hy).const_smul v))
    (r.tendsto T (h hx hy hu hv e)) (.of_forall fun b => ?_)
  exact (r.concave_left T b).2 (Set.mem_univ x) (Set.mem_univ y) hu hv e

lemma dini {K : Set ℝ} (hk : IsCompact K) (i : K ⊆ Set.Ioi (bar D V P Q)) :
    TendstoUniformlyOn (fun b a => T.tripleDeficit D V P Q a b)
      (T.obstruction D V P Q) atTop K :=
  Monotone.tendstoUniformlyOn_of_forall_tendsto hk
    (fun b => ((r.concave_left T b).continuousOn isOpen_univ).mono (Set.subset_univ K))
    (fun _ hx => r.mono T (i hx))
    (((r.obstruction_concave T).continuousOn isOpen_Ioi).mono i)
    (fun _ hx => r.tendsto T (i hx))

lemma uniform (ha : bar D V P Q < a) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b in atTop, ∀ x ≥ a, T.obstruction D V P Q x - T.tripleDeficit D V P Q x b < ε := by
  let S := T.obstruction D V P Q '' Set.Ici a
  have ne : S.Nonempty := Set.nonempty_Ici.image _
  have bd : BddAbove S := by
    refine ⟨P.contact Q, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (r.bounds T (ha.trans_le hx)).2
  obtain ⟨_,⟨y,hy,rfl⟩,hi⟩ := exists_lt_of_lt_csSup ne (sub_lt_self _ (half_pos he))
  have d := Metric.tendstoUniformlyOn_iff.mp (r.dini T
    (K := Set.Icc a y) isCompact_Icc (fun _ h => ha.trans_le h.1)) _ (half_pos he)
  filter_upwards [eventually_gt_atTop
    (bar D.transpose V.transpose P.transpose Q.transpose), d] with b hb h x hx
  simp only [Real.dist_eq, abs_lt] at h
  rcases le_total x y with hxy|hyx
  · exact (h x ⟨hx,hxy⟩).2.trans (half_lt_self he)
  · have high := le_csSup bd (Set.mem_image_of_mem _ (show x ∈ Set.Ici a from hx))
    have low := r.mono_left T hb hyx
    linarith only [high, low, hi, (h y ⟨hy, le_rfl⟩).2]

theorem decomposition (ha : bar D V P Q < a) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b in atTop, ∀ x ≥ a,
      |dirDist (T.pairCut x b (D+V)) (T.pairCut x b (D+P) ⊔ T.pairCut x b (D+Q)) -
        T.obstruction D V P Q x| < ε := by
  obtain ⟨h,k⟩ := max_lt_iff.mp ha
  have hpq := (r.d.add r.p).add r.q
  have hv := r.d.add r.v
  filter_upwards [r.uniform T ha he, T.excess_uniform hpq h (half_pos he),
    T.excess_uniform hv k (half_pos he)] with b u f g x hx
  specialize u x hx
  have z := r.tripleDeficit_le T (ha.trans_le hx) b
  unfold tripleDeficit triples at z u
  rw [triple_eq,
    ← T.pairCut_sup _ _ (r.d.add r.p).nonneg (r.d.add r.q).nonneg, r.sup] at z u
  rw [abs_lt, dirDist]
  exact ⟨by linarith only [u, T.lower_pairCut hpq (h.trans_le hx) b,
      T.lower_pairCut hv (k.trans_le hx) b],
    by linarith only [z, f x hx, g x hx]⟩

end Triangle
end Tape
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
