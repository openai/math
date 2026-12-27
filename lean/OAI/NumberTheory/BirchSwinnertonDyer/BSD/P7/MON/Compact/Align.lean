module
import Mathlib.Topology.Separation.CompletelyRegular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Weyl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Tag

/-!
# Compact: Aligning tori using profile laws
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius Matrix RealInnerProductSpace

namespace BSD.P7.MON.Compact

variable {n : Type} [Fintype n] [DecidableEq n]

open Model Equiv

variable {ι : Type*} {K L : Subgroup (G n)} {E F : Submodule ℝ (V n)}

def spec (k : G n) (z : ℂ) := Matrix.det (z • 1 - k.val)

lemma spec_act (u k : G n) : spec (act u k) = spec k := by
  funext z
  unfold spec
  rw [act_val, show z • 1 = adj u (z • 1) by simp, ← map_sub, adj_apply,
    Matrix.det_units_conj, map_smul, map_one]

lemma spec_diag {k : G n} (hd : k.val.IsDiag) (z : ℂ) :
    spec k z = ∏ i, (z - k.val.diag i) := by
  rw [spec]
  nth_rw 1 [← hd.diagonal_diag]
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub, Matrix.det_diagonal]
  simp

omit [DecidableEq n] in
private lemma align_factors {f g : n → ℂ}
    (h : ∀ z, ∏ i, (z - f i) = ∏ i, (z - g i)) :
    ∃ p : Perm n, ∀ i, g (p i) = f i := by
  classical
  have e : Finset.univ.val.map f = Finset.univ.val.map g := by
    rw [← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map f),
       ← Polynomial.roots_multiset_prod_X_sub_C
      (Finset.univ.val.map g), Multiset.map_map, Multiset.map_map]
    congr 1
    apply Polynomial.funext
    intro z
    change Polynomial.eval z (∏ i, (Polynomial.X - Polynomial.C (f i))) =
      Polynomial.eval z (∏ i, (Polynomial.X - Polynomial.C (g i)))
    simp [Polynomial.eval_prod, h]
  have count (k : n → ℂ) (z : ℂ) :
      Fintype.card {i // k i = z} = (Finset.univ.val.map k).count z := by
    rw [Fintype.card_subtype, Multiset.count_map]
    simp_rw [eq_comm (a := z)]
    rfl
  let u (z : ℂ) : {i // f i = z} ≃ {i // g i = z} :=
    Fintype.equivOfCardEq (by rw [count, count, e])
  exact ⟨ofFiberEquiv u, ofFiberEquiv_map u⟩

lemma align_spec (s : T E) (t : T F) (h : spec s.val = spec t.val) :
    ∃ p : Perm n, act (pm p) s = t.val := by
  have l := T_diag s.property
  have r := T_diag t.property
  obtain ⟨p, hp⟩ := align_factors (fun z => (spec_diag l z).symm.trans
    ((congrFun h z).trans (spec_diag r z)))
  refine ⟨p, Units.ext ?_⟩
  ext i j : 2
  rw [act_val, adj_pm]
  by_cases e : i = j
  · subst j
    simpa using (hp (p⁻¹ i)).symm
  · rw [l (p⁻¹.injective.ne e), r e]

abbrev Reading (ι : Type*) := (ℂ → ℂ) × (ι → ℂ)

lemma bump {x : Reading ι} {S : Set (Reading ι)}
    (h : IsClosed S) (hx : x ∉ S) :
    ∃ f : Reading ι → ℝ, Continuous f ∧ (∀ y, 0 ≤ f y) ∧ f x = 1 ∧ ∀ y ∈ S, f y = 0 := by
  obtain ⟨g, cg, e, t⟩ := CompletelyRegularSpace.completely_regular x S h hx
  refine ⟨fun y => 1 - (g y : ℝ), by fun_prop, fun y => sub_nonneg.mpr (g y).property.2,
    by simp [e], fun y hy => ?_⟩
  beta_reduce
  rw [t hy]
  exact sub_self _

def Same [CompactSpace K] [CompactSpace L] (x : ι → K →ₜ* ℂ) (y : ι → L →ₜ* ℂ) : Prop :=
  ∀ H : Reading ι → ℂ, Continuous H →
    mean (fun k => H (profile x k)) = mean (fun l => H (profile y l))

lemma profile_conj (x : ι → K →ₜ* ℂ) (k l : K) :
    profile x (k * l * k⁻¹) = profile x l :=
  Prod.ext (spec_act k.val l.val) (funext (fun _ => char_conj _ _ _))

namespace Same

variable [CompactSpace K] [CompactSpace L] {x : ι → K →ₜ* ℂ} {y : ι → L →ₜ* ℂ}

lemma symm (h : Same x y) : Same y x := fun H c => (h H c).symm

lemma matches_profile (h : Same x y) (k : K) :
    ∃ l, profile y l = profile x k := by
  by_contra no
  obtain ⟨f, c, nn, one, zero⟩ :=
    bump (isCompact_range (continuous_profile y)).isClosed no
  have pos : 0 < mean (fun k' => f (profile x k')) :=
    mean_pos (c.comp (continuous_profile x)) (fun _ => nn _) (x := k)
      (by rw [one]; exact zero_lt_one)
  apply pos.ne'
  apply Complex.ofReal_injective
  rw [← mean_ofReal, h (fun r => (f r : ℂ)) (by fun_prop), Complex.ofReal_zero]
  exact (mean_congr (fun l => by rw [zero _ ⟨l,rfl⟩, Complex.ofReal_zero])).trans mean_zero

end Same

abbrev Tag (E : Submodule ℝ (V n)) (ι : Type*) := ι → T E →ₜ* ℂ

def sensor (S : Tag E ι) (t : T E) : Reading ι := profile S t

@[fun_prop] lemma continuous_sensor (S : Tag E ι) : Continuous (sensor S) :=
  continuous_profile S

/-- The subgroup on which a given permutation fits, tags included. -/
def domain (S : Tag E ι) (R : Tag F ι) (p : Perm n) : Subgroup (T E) where
  carrier := {s | ∃ t : T F, act (pm p) s = t.val ∧ ∀ i, S i s = R i t}
  one_mem' := ⟨1, map_one _, by simp⟩
  mul_mem' := by
    rintro a b ⟨x, ex, hx⟩ ⟨y, ey, hy⟩
    exact ⟨x*y, by rw [Subgroup.coe_mul, map_mul, ex, ey]; rfl, by simp [hx, hy]⟩
  inv_mem' := by
    rintro a ⟨x, ex, hx⟩
    refine ⟨x⁻¹, by rw [Subgroup.coe_inv, map_inv, ex]; rfl, fun i => ?_⟩
    calc
      S i a⁻¹ = S i a⁻¹ * (R i x * R i x⁻¹) := by rw [← map_mul, mul_inv_cancel, map_one, mul_one]
      _ = R i x⁻¹ := by rw [← hx, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

lemma closed_domain (S : Tag E ι) (R : Tag F ι) (p : Perm n) :
    IsClosed (domain S R p : Set (T E)) := by
  let rel : Set (T E × T F) := {x | act (pm p) x.1 = x.2.val} ∩
    {x | ∀ i, S i x.1 = R i x.2}
  have e : (domain S R p : Set (T E)) = Prod.fst '' rel := by
    ext s
    exact ⟨fun ⟨t,h⟩ => ⟨(s,t), h, rfl⟩, by rintro ⟨⟨_,t⟩, h, rfl⟩; exact ⟨t,h⟩⟩
  rw [e]
  refine isClosedMap_fst_of_compactSpace _
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter ?_)
  rw [_root_.Set.ofPred_forall]
  exact isClosed_iInter (fun _ => isClosed_eq (by fun_prop) (by fun_prop))

lemma domain_of_eq {S : Tag E ι} {R : Tag F ι} {s : T E} {t : T F}
    (h : sensor S s = sensor R t) :
    ∃ p, s ∈ domain S R p ∧ act (pm p) s = t.val := by
  obtain ⟨p,hp⟩ := align_spec s t (congrArg Prod.fst h)
  exact ⟨p, ⟨t,hp,congrFun (congrArg Prod.snd h)⟩, hp⟩

namespace Chart

variable (c : Chart K E)

def enter : T E →ₜ* K where
  toFun t := c.equiv.symm (c.m.inc t)
  map_one' := map_one c.equiv.symm
  map_mul' s t := map_mul c.equiv.symm (c.m.inc s) (c.m.inc t)
  continuous_toFun := by fun_prop

lemma enter_val (t : T E) : (c.enter t).val = act c.b⁻¹ t := rfl

def tag (x : ι → K →ₜ* ℂ) : Tag E ι := fun i => (x i).comp c.enter

lemma reading (x : ι → K →ₜ* ℂ) (t : T E) :
    profile x (c.enter t) = sensor (c.tag x) t :=
  Prod.ext (spec_act c.b⁻¹ t.val) rfl

lemma reading_at (x : ι → K →ₜ* ℂ) (k : K) :
    ∃ t, sensor (c.tag x) t = profile x k := by
  obtain ⟨k, rfl⟩ := c.equiv.symm.surjective k
  obtain ⟨l, t, rfl⟩ := c.m.conjugate k
  rw [rad, map_mul, map_mul, map_inv, profile_conj]
  exact ⟨t, (c.reading x t).symm⟩

lemma mean_profile [CompactSpace K] (x : ι → K →ₜ* ℂ)
    {H : Reading ι → ℂ} (h : Continuous H) :
    mean (fun t => c.m.weight t * H (sensor (c.tag x) t)) =
      c.m.mass * mean (fun k => H (profile x k)) := by
  have cont := h.comp (continuous_profile x)
  simp_rw [← c.reading]
  rw [← mean_equiv c.equiv.symm (f := fun k => H (profile x k)) cont]
  exact c.m.weyl_class (f := fun k => H (profile x (c.equiv.symm k)))
    (cont.comp (map_continuous _)) (fun _ _ => by
      rw [map_mul, map_mul, map_inv, profile_conj])

lemma reflect_tag (x : ι → K →ₜ* ℂ) {α a : V n} (hr : α ∈ c.m.roots) (ha : a ∈ E) (i : ι) :
    c.tag x i (tOf (mirror_mem (root_mem hr) ha)) = c.tag x i (tOf ha) :=
  tk_mirror ((x i).comp (c.equiv.symm : c.m.K →ₜ* K)) hr ha

lemma detect_span {x : ι → K →ₜ* ℂ} (hx : Function.Surjective x)
    {a : V n} (ha : a ∈ E) :
    a ∈ c.m.spanR ↔ ∀ i (s : ℝ), c.tag x i (tOf (E.smul_mem s ha)) = 1 := by
  rw [c.m.spanR_iff ha]
  refine ⟨fun h i => h ((x i).comp c.equiv.symm), fun h χ s => ?_⟩
  obtain ⟨i, e⟩ := hx (χ.comp c.equiv)
  rw [← h i s]
  change _ = x i (c.equiv.symm (c.m.tk (E.smul_mem s ha)))
  rw [e]
  exact congrArg χ (c.equiv.apply_symm_apply _).symm

include c in
lemma sat_of_torus {a : V n} (h : ∀ s : ℝ, tor (s • a) ∈ T E) : a ∈ E :=
  c.sat (fun s => c.m.T_le (h s))

end Chart

namespace Same

variable [CompactSpace K] [CompactSpace L] {x : ι → K →ₜ* ℂ} {y : ι → L →ₜ* ℂ}

lemma all_domain (h : Same x y) (c : Chart K E) (d : Chart L F) :
    ∃ p, ∀ s, s ∈ domain (c.tag x) (d.tag y) p := by
  obtain ⟨s, hs⟩ := (probing _ (closed_domain (c.tag x) (d.tag y))).nonempty
  obtain ⟨l, hl⟩ := h.matches_profile (c.enter s)
  obtain ⟨t, ht⟩ := d.reading_at y l
  obtain ⟨p, w, -⟩ := domain_of_eq (ht.trans (hl.trans (c.reading x s))).symm
  exact ⟨p, hs p w⟩

lemma fit [ConnectedSpace L] (h : Same x y) (hL : L ≤ U n) (c : Chart K E) :
    ∃ F, ∃ d : Chart L F, E ≤ F ∧
      ∀ (s : T E) (t : T F), s.val = t.val → ∀ i, c.tag x i s = d.tag y i t := by
  obtain ⟨F, d, flex⟩ := Chart.find hL
  obtain ⟨p, hp⟩ := h.all_domain c d
  obtain ⟨F', d', e⟩ := flex p⁻¹
  have e' (k : G n) : act d'.b⁻¹ k = act d.b⁻¹ (act (pm p) k) := by
    rw [e, mul_inv_rev, map_inv, inv_inv, act_mul]
  have sub (s : T E) : s.val ∈ d'.m.K := by
    obtain ⟨t, ht, -⟩ := hp s
    rw [← d'.back, e', ht, d.back]
    exact d.m.T_le t.property
  refine ⟨F', d', fun a ha => d'.sat (fun s => sub (tOf (E.smul_mem s ha))), ?_⟩
  intro s t eq i
  obtain ⟨u, hu, he⟩ := hp s
  rw [he i]
  exact congrArg (y i) (show d.enter u = d'.enter t from
    Subtype.ext (by rw [d.enter_val, d'.enter_val, e', ← eq, hu]))

variable [ConnectedSpace K] [ConnectedSpace L]

/-- Align the tori, including tags. -/
lemma align (h : Same x y) (hK : K ≤ U n) (hL : L ≤ U n) :
    ∃ E, ∃ c : Chart K E, ∃ d : Chart L E, c.tag x = d.tag y := by
  obtain ⟨E, c, -⟩ := Chart.find hK
  have wf : WellFounded (fun A B : Submodule ℝ (V n) => A > B) := wellFounded_gt
  induction E using wf.induction with
  | h E ih =>
    obtain ⟨F, d, le, a⟩ := h.fit hL c
    rcases lt_or_eq_of_le le with lt | eq
    · obtain ⟨B, b, le, -⟩ := h.symm.fit hK d
      exact ih B (lt.trans_le le) b
    · subst F
      exact ⟨E,c,d, funext fun i => DFunLike.ext _ _ (fun s => a s s rfl i)⟩

end Same

/-- A continuous density difference that integrates out to zero against
every reading. If it is constant over a particular fiber, it vanishes
there. -/
lemma fiber_zero {A : Type*} [TopologicalSpace A] [Group A] [IsTopologicalGroup A]
    [CompactSpace A] {f : A → Reading ι} {w : A → ℂ}
    (cf : Continuous f) (cw : Continuous w)
    (h : ∀ H : Reading ι → ℂ, Continuous H → mean (fun a => w a * H (f a)) = 0)
    (a : A) (c : ∀ b, f b = f a → w b = w a) : w a = 0 := by
  by_contra ne
  let u (b : A) := (w b * (w a)⁻¹).re
  have no : f a ∉ f '' {b | u b ≤ 0} := by
    rintro ⟨b,hb,e⟩
    change (w b * _).re ≤ 0 at hb
    rw [c b e, mul_inv_cancel₀ ne, Complex.one_re] at hb
    exact one_pos.not_ge hb
  have closed : IsClosed (f '' {b | u b ≤ 0}) :=
    ((isClosed_le (by unfold u; fun_prop) continuous_const).isCompact.image cf).isClosed
  obtain ⟨g,cg,nn,one,zero⟩ := bump closed no
  let H (x) := (w a)⁻¹ * (g x : ℂ)
  have hc : Continuous H := continuous_const.mul (by fun_prop)
  have pos : 0 < mean (fun b => (w b * H (f b)).re) := by
    refine mean_pos (by fun_prop) (fun b => ?_) (x := a) ?_
    · unfold H
      rw [← mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rcases le_total 0 (u b) with h' | h'
      · exact mul_nonneg h' (nn _)
      · rw [zero _ ⟨b,h',rfl⟩, mul_zero]
    · simp [H, one, ne]
  rw [mean_re (by fun_prop), h H hc, Complex.zero_re] at pos
  exact lt_irrefl _ pos

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact
