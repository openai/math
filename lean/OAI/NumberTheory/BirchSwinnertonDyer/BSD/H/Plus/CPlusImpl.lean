module
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Order.Filter.FilterProduct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.CPlusModel
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.H.Plus

/-!
Model for the enhanced p-adic field CPlus: metric ultraproduct of
algebraic numbers. Take a coefficient field inside the ultraproduct
to get exact representatives.
-/
open Polynomial

/-!
Section of a valuation residue map when ambient field algebraically closed,
extending a subfield already lifted.
-/

section
variable {K : Type} [Field K] [IsAlgClosed K]

open IntermediateField

lemma section_field (R : ValuationSubring K)
    (B : Subfield K) (hb : (B : Set K) ⊆ R) :
    ∃ F : Subfield K, B ≤ F ∧ (F : Set K) ⊆ R ∧ IsAlgClosed F ∧
      ∀ x ∈ R, ∃ y : F, x - y = 0 ∨ (x - y)⁻¹ ∉ R := by
  let s := {F : Subfield K | (F : Set K) ⊆ R}
  have chain (c) (hc : c ⊆ s) (hc' : IsChain (· ≤ ·) c) (y) (hy : y ∈ c) :
      ∃ u ∈ s, ∀ z ∈ c, z ≤ u := by
    have : Nonempty c := ⟨⟨_,hy⟩⟩
    refine ⟨⨆ i : c, i.val, ?_, fun z hz => le_iSup (fun i : c => i.val) ⟨_,hz⟩⟩
    intro x hx
    obtain ⟨i,h⟩ := (Subfield.mem_iSup_of_directed hc'.directedOn.directed_val).mp hx
    exact hc i.property h
  obtain ⟨F,hB,inF,m⟩ := zorn_le_nonempty₀ s chain B hb
  change (F : Set K) ⊆ R at inF
  have max (G : IntermediateField F K) (hg : (G : Set K) ⊆ R) :
      G.toSubfield ≤ F := m hg (fun x h => G.algebraMap_mem ⟨x,h⟩)
  have alg : IsAlgClosed F := by
    have ok : (algebraicClosure F K : Set K) ⊆ R := by
      let := ((algebraMap F K).codRestrict R (fun x => inF x.property)).toAlgebra
      have : IsScalarTower F R K := IsScalarTower.of_algebraMap_eq (by intro; rfl)
      intro x hx
      have i : IsIntegral R x := (mem_algebraicClosure_iff.mp hx).isIntegral.tower_top
      obtain ⟨a,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp i
      exact a.property
    refine IsAlgClosed.of_exists_root _ (fun p mp ip => ?_)
    obtain ⟨x,e⟩ := IsAlgClosed.exists_aeval_eq_zero K p ip.degree_pos.ne'
    have g : x ∈ algebraicClosure F K :=
      mem_algebraicClosure_iff.mpr ⟨p,mp.ne_zero,e⟩
    let y : F := ⟨x,max _ ok g⟩
    change aeval (algebraMap F K y) p = 0 at e
    rw [aeval_algebraMap_apply] at e
    exact ⟨y,by simpa using e⟩
  refine ⟨F,hB,inF,alg, fun x hx => ?_⟩
  by_contra! g
  let ok (a : K) := a ∈ R ∧ a⁻¹ ∈ R
  have mul {a b} (h : ok a) (h' : ok b) : ok (a*b) :=
    ⟨mul_mem h.1 h'.1, by rw [mul_inv]; exact mul_mem h.2 h'.2⟩
  have eval (p : F[X]) : ok (aeval x p) := by
    rw [(IsAlgClosed.splits p).eq_prod_roots,map_mul,aeval_C]
    apply mul
    · exact ⟨inF p.leadingCoeff.property,inF p.leadingCoeff⁻¹.property⟩
    · generalize p.roots = d
      induction d using Multiset.induction_on with
      | empty => simp [ok]
      | cons y d ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, map_mul,map_sub,aeval_X,aeval_C]
        exact mul ⟨sub_mem hx (inF y.property),(g y).2⟩ ih
  have good : (F⟮x⟯ : Set K) ⊆ R := by
    intro y hy
    obtain ⟨p,q,rfl⟩ := (mem_adjoin_simple_iff _ _).mp hy
    rw [div_eq_mul_inv]
    exact mul_mem (eval p).1 (eval q).2
  exact (g ⟨x,max _ good (mem_adjoin_simple_self _ _)⟩).1 (sub_self _)

open Filter

abbrev u := Ultrafilter.of (atTop : Filter ℕ)

abbrev U (K : Type) := Germ (u : Filter ℕ) K

abbrev germ {K : Type} [CommRing K] : (ℕ → K) →+* U K :=
  Germ.coeRingHom _

lemma algClosed : IsAlgClosed (U K) := by
  refine IsAlgClosed.of_exists_root _ (fun p mp ip => ?_)
  let d := p.natDegree
  have hd : (0 : WithBot ℕ) < d := by
    simpa only [d,←degree_eq_natDegree mp.ne_zero] using ip.degree_pos
  have cd : p.coeff d = 1 := mp
  obtain ⟨q,hq⟩ := Polynomial.map_surjective (@germ K _) (fun z => ⟨_,Quotient.out_eq z⟩) p
  rw [←hq,coeff_map] at cd
  have ok : ∀ᶠ n in u, q.coeff d n = 1 := Germ.coe_eq.mp cd
  let e n := Pi.evalRingHom (fun _ : ℕ => K) n
  have g : ∀ᶠ n in u, ∃ x, (q.map (e n)).eval x = 0 := by
    filter_upwards [ok] with n hn
    exact IsAlgClosed.exists_root _ (hd.trans_le (le_degree_of_ne_zero
      (by rw [coeff_map]; exact hn.trans_ne one_ne_zero))).ne'
  obtain ⟨s,hs,h⟩ := eventually_iff_exists_mem.mp g
  choose! x hx using h
  refine ⟨germ x,?_⟩
  rw [←hq,eval_map_apply]
  apply Germ.coe_eq.mpr
  filter_upwards [hs] with n hn
  exact (eval_map_apply (e n) x).symm.trans (hx _ hn)

end

open Filter Topology

variable {K : Type} [NormedField K]

def diagonal : K →+* U K :=
  germ.comp (RingHom.pi (fun _ => RingHom.id K))

def bounded (f : ℕ → K) : Prop := ∃ C : ℝ, ∀ᶠ i in u, ‖f i‖ ≤ C

def O (K : Type) [NormedField K] : ValuationSubring (U K) where
  carrier := germ '' {f | bounded f}
  zero_mem' := ⟨0,⟨0,by simp⟩,map_zero _⟩
  one_mem' := ⟨1,⟨1,by simp⟩,map_one _⟩
  add_mem' := by
    rintro _ _ ⟨f,⟨c,h⟩,rfl⟩ ⟨g,⟨d,j⟩,rfl⟩
    exact ⟨_,⟨c+d,(h.and j).mono fun _ p => (norm_add_le ..).trans
      (add_le_add p.1 p.2)⟩,map_add _ f g⟩
  neg_mem' := by
    rintro _ ⟨f,⟨c,h⟩,rfl⟩
    exact ⟨-f,⟨c,by simpa⟩,map_neg ..⟩
  mul_mem' := by
    rintro _ _ ⟨f,⟨c,h⟩,rfl⟩ ⟨g,⟨d,j⟩,rfl⟩
    refine ⟨f*g,⟨c*d,(h.and j).mono ?_⟩,map_mul ..⟩
    rintro i ⟨a,b⟩
    simp; gcongr
    exact (norm_nonneg _).trans a
  mem_or_inv_mem' := by
    intro x
    obtain ⟨f,rfl⟩ : ∃ f, germ f = x := ⟨_,Quotient.out_eq x⟩
    by_cases h : ∀ᶠ i in u, ‖f i‖ ≤ 1
    · exact Or.inl ⟨f,⟨1,h⟩,rfl⟩
    · have g : ∀ᶠ i in u, ¬‖f i‖ ≤ 1 := u.compl_mem_iff_notMem.mpr h
      right
      refine ⟨f⁻¹,⟨1,g.mono ?_⟩,rfl⟩
      intro i hi
      simpa using inv_le_one_of_one_le₀ (not_le.mp hi).le

lemma bounded.limit {f : ℕ → K} (h : bounded f) :
    ∃ r, Tendsto (fun i => ‖f i‖) u (𝓝 r) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨r,_,t⟩ := (isCompact_Icc (a:=0) (b:=c)).ultrafilter_le_nhds'
    (u.map fun i => ‖f i‖) (h.mono fun _ g => ⟨norm_nonneg _,g⟩)
  exact ⟨r,t⟩

lemma bounded_of_limit {f : ℕ → K} {r} (h : Tendsto (fun i => ‖f i‖) u (𝓝 r)) :
    bounded f :=
  ⟨r+1,h.eventually (ge_mem_nhds (by linarith))⟩

lemma o_iff (f : ℕ → K) : germ f ∈ O K ↔ bounded f := by
  refine ⟨?_,fun h => ⟨_,h,rfl⟩⟩
  rintro ⟨g,⟨c,h⟩,e⟩
  exact ⟨c,(h.and (Germ.coe_eq.mp e)).mono fun _ p => p.2 ▸ p.1⟩

lemma residue_zero (f : ℕ → K) (h : germ f ∈ O K)
    (g : germ f = 0 ∨ (germ f)⁻¹ ∉ O K) :
    Tendsto (fun i => ‖f i‖) u (𝓝 0) := by
  rcases g with e|n
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [show f =ᶠ[(u : Filter ℕ)] 0 from Germ.coe_eq.mp e] with i hi
    simp [hi]
  obtain ⟨r,t⟩ := ((o_iff f).mp h).limit
  by_cases e : r = 0
  · rwa [←e]
  exact (n ((o_iff f⁻¹).mpr (bounded_of_limit (r:=r⁻¹) (by simpa using t.inv₀ e)))).elim

/-- Enhanced field with exact lifts and metric realization of all bounded sequences. -/
structure Lift (K : Type) [NormedField K] where
  L : Type
  [field : NormedField L]
  [closed : IsAlgClosed L]
  emb : K →+* L
  inc : L →+* U K
  diag x : inc (emb x) = diagonal x
  norm (x : L) (f : ℕ → K) : germ f = inc x →
    Tendsto (fun i => ‖f i‖) u (𝓝 ‖x‖)
  realize (f : ℕ → K) : bounded f → ∃ x : L, ∃ g : ℕ → K,
    germ g = inc x ∧ Tendsto (fun i => dist (f i) (g i)) u (𝓝 0)

attribute [instance] Lift.field Lift.closed

lemma lift [IsAlgClosed K] : Nonempty (Lift K) := by
  have : IsAlgClosed (U K) := algClosed
  let B := (diagonal (K:=K)).fieldRange
  have hb : (B : Set (U K)) ⊆ O K := by
    rintro _ ⟨x,rfl⟩
    exact (o_iff (fun _ => x)).mpr ⟨_,Eventually.of_forall fun _ => le_rfl⟩
  obtain ⟨F,i,inF,alg,approx⟩ := section_field _ _ hb
  let r (x : F) : ℕ → K := Quotient.out x.val
  have e x : germ (r x) = x.val := Quotient.out_eq _
  choose v hv using fun x : F => ((o_iff (r x)).mp (by rw [e]; exact inF x.property)).limit
  have t (x : F) f (hf : germ f = x.val) : Tendsto (fun i => ‖f i‖) u (𝓝 (v x)) :=
    (hv x).congr' ((Germ.coe_eq.mp ((e x).trans hf.symm)).mono fun _ h => congrArg norm h)
  have one : v 1 = 1 := tendsto_nhds_unique (t 1 1 (map_one _)) (by simp)
  have mul x y : v (x*y) = v x * v y := tendsto_nhds_unique
    (t (x*y) (r x * r y) (by rw [map_mul,e,e]; rfl)) (by simpa using (hv x).mul (hv y))
  let abs : AbsoluteValue F ℝ := {
    toFun := v
    map_mul' := mul
    nonneg' x := ge_of_tendsto' (hv x) (fun _ => norm_nonneg _)
    add_le' x y := le_of_tendsto_of_tendsto' (t (x+y) (r x + r y) (by rw [map_add,e,e]; rfl))
      ((hv x).add (hv y)) (fun _ => norm_add_le ..)
    eq_zero' x := by
      refine ⟨fun z => ?_,by rintro rfl; exact tendsto_nhds_unique (t 0 0 (map_zero _)) (by simp)⟩
      by_contra ne
      have h := mul x x⁻¹
      simp [ne,one,z] at h }
  let := abs.toNormedField
  refine ⟨⟨F,diagonal.codRestrict F (fun x => i ⟨_,rfl⟩),F.subtype,fun _ => rfl,t,?_⟩⟩
  intro f hf
  have of' := (o_iff f).mpr hf
  obtain ⟨x,h⟩ := approx _ of'
  refine ⟨x,r x,e x,?_⟩
  simp only [dist_eq_norm]
  refine residue_zero (f - r x) ?_ ?_
  · rw [map_sub,e]; exact sub_mem of' (inF x.property)
  · rw [map_sub,e]; exact h

end BSD.H.Plus

namespace BSD.H.Plus

open Filter Topology

variable {K : Type} [NormedField K]

namespace Lift

variable (A : Lift K)

def rep (x : A.L) : ℕ → K := Quotient.out (A.inc x)

lemma e (x) : germ (A.rep x) = A.inc x := Quotient.out_eq _

lemma norm_emb (x : K) : ‖A.emb x‖ = ‖x‖ :=
  tendsto_nhds_unique (A.norm _ (fun _ => x) (A.diag x).symm) tendsto_const_nhds

lemma td (x y : A.L) {f g : ℕ → K} (hf : germ f = A.inc x) (hg : germ g = A.inc y) :
    Tendsto (fun i => dist (f i) (g i)) u (𝓝 (dist x y)) := by
  simp only [dist_eq_norm]; exact A.norm _ (f - g) (by rw [map_sub,hf,hg,map_sub])

lemma ultra [IsUltrametricDist K] : IsUltrametricDist A.L where
  dist_triangle_max x y z := le_of_tendsto_of_tendsto'
    (A.td _ _ (A.e x) (A.e z)) ((A.td _ _ (A.e x) (A.e y)).max (A.td _ _ (A.e y) (A.e z)))
      (fun _ => IsUltrametricDist.dist_triangle_max ..)

lemma sphere (x : ℕ → A.L) (r : ℕ → ℝ)
    (h : ∀ k n, k ≤ n → dist (x k) (x n) ≤ r k) :
    ∃ a, ∀ k, dist (x k) a ≤ r k := by
  classical
  let z k := A.rep (x k)
  let ok i n := ∀ k ∈ Finset.Iic n, dist (z k i) (z n i) ≤ r k + 1/(n+1:ℝ)
  let m i := Nat.findGreatest (ok i) i
  have P n : ∀ᶠ i in u, n ≤ m i ∧ ok i (m i) := by
    have g : ∀ᶠ i in u, ok i n := by

      unfold ok
      refine (eventually_all_finset _).mpr (fun k hk => ?_)
      exact (A.td _ _ (A.e (x k)) (A.e (x n))).eventually (ge_mem_nhds
        ((h _ _ (Finset.mem_Iic.mp hk)).trans_lt (lt_add_of_pos_right _ (by positivity))))
    filter_upwards [g,(eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _)] with i gi hi
    exact ⟨Nat.le_findGreatest hi gi, Nat.findGreatest_spec hi gi⟩
  let f i := z (m i) i
  have b k : ∀ᶠ i in u, dist (z k i) (f i) ≤ r k + 1/(m i + 1 : ℝ) :=
    (P k).mono fun _ g => g.2 k (Finset.mem_Iic.mpr g.1)
  have t : Tendsto (fun i => 1/(m i+1 : ℝ)) u (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp
      (tendsto_atTop.2 (fun k => (P k).mono (fun _ => And.left)))
  have bf : bounded f := by
    obtain ⟨C,hC⟩ : bounded (z 0) := bounded_of_limit (A.norm _ _ (A.e (x 0)))
    refine ⟨C + r 0 + 1,?_⟩
    filter_upwards [b 0,hC,t.eventually (ge_mem_nhds one_pos)] with i bi ci ti
    change 1 / (_ + 1 : ℝ) ≤ 1 at ti
    rw [dist_comm,dist_eq_norm] at bi
    linarith [norm_sub_norm_le (f i) (z 0 i)]
  obtain ⟨a,g,e,d⟩ := A.realize _ bf
  refine ⟨a,fun k => ?_⟩
  have v := le_of_tendsto_of_tendsto (A.td _ _ (A.e (x k)) e)
    ((t.const_add (r k)).add d) ((b k).mono fun i hi =>
      (dist_triangle (z k i) (f i) (g i)).trans (add_le_add_left hi _))
  simpa using v

lemma complete : CompleteSpace A.L := Metric.complete_of_cauchySeq_tendsto (by
  intro x hx
  obtain ⟨r,_,h,t⟩ := cauchySeq_iff_le_tendsto_0.mp hx
  obtain ⟨a,ha⟩ := A.sphere x r (fun k n => h k n k le_rfl)
  exact ⟨a,tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) ha t)⟩)

lemma surj [IsAlgClosed K] (x : K) (hx : 1 < ‖x‖)
    {r : ℝ} (hr : 0 ≤ r) : ∃ y : A.L, ‖y‖ = r := by
  rcases hr.eq_or_lt with e|hr
  · exact ⟨0,by simp [←e]⟩
  have near (b : ℝ) (hb : r < b) : ∃ y : K, r ≤ ‖y‖ ∧ ‖y‖ ≤ b := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖x‖ ((one_lt_div hr).mpr hb)
    have np : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn; linarith)
    obtain ⟨z,rfl⟩ := IsAlgClosed.exists_pow_nat_eq x np
    rw [norm_pow] at hx hn
    have hz : 1 < ‖z‖ := lt_of_not_ge (fun g => hx.not_ge
      (pow_le_one₀ (norm_nonneg _) g))
    obtain ⟨m,h,g⟩ := exists_mem_Ico_zpow hr hz
    refine ⟨z^(m+1), ?_⟩
    rw [norm_zpow]
    refine ⟨g.le,?_⟩
    rw [zpow_add_one₀ (by linarith)]
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans
      ((le_div_iff₀' hr).mp (le_of_not_ge fun q => hn.not_ge
        (pow_le_pow_left₀ (div_nonneg (by linarith) hr.le) q _)))
  choose f lf hf using fun n : ℕ => near (r + 1/(n+1 : ℝ)) (lt_add_of_pos_right _ (by positivity))
  have t : Tendsto (fun n => ‖f n‖) u (𝓝 r) := Tendsto.mono_left
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add r)
      lf hf) (Ultrafilter.of_le _)
  obtain ⟨a,g,e,d⟩ := A.realize _ (bounded_of_limit t)
  have := le_of_tendsto_of_tendsto' (t.sub (A.norm a _ e)).abs d
    (fun _ => by rw [dist_eq_norm]; exact abs_norm_sub_norm_le ..)
  exact ⟨a,(sub_eq_zero.mp (abs_nonpos_iff.mp this)).symm⟩

lemma graph_alg [CharZero K] [CompleteSpace K] (p : Nat.Primes)
    (h : ∀ x : ℚ, ‖(x : K)‖ = ‖(x : ℚ_[p])‖) :
    Nonempty (NormedAlgebra ℚ_[p] K) := by
  let S := ((Rat.castHom ℚ_[p]).prod (Rat.castHom K)).range
  let R := S.topologicalClosure
  have : CompleteSpace R := S.isClosed_topologicalClosure.completeSpace_coe
  let f := (RingHom.fst _ _).comp R.subtype
  let g := (RingHom.snd _ _).comp R.subtype
  have e (x : R) : ‖g x‖ = ‖f x‖ := closure_minimal
    (s := (S : Set (ℚ_[p] × K))) (t := {z | ‖z.2‖ = ‖z.1‖})
    (by rintro _ ⟨x,rfl⟩; exact h x)
    (isClosed_eq (by fun_prop) (by fun_prop)) x.property
  have i : Isometry f := AddMonoidHomClass.isometry_of_norm f <| by
    intro x; change ‖f x‖ = max ‖f x‖ ‖g x‖; rw [e,max_self]
  have j : Function.Surjective f := by
    intro y
    refine closure_minimal ?_ i.isClosedEmbedding.isClosed_range (Padic.denseRange_ratCast p y)
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨(x,x), S.le_topologicalClosure ⟨x,rfl⟩⟩,rfl⟩
  let l := RingEquiv.ofBijective f ⟨i.injective,j⟩
  let := (g.comp l.symm.toRingHom).toAlgebra
  refine ⟨⟨fun r x => ?_⟩⟩
  change ‖g (l.symm r) * x‖ ≤ _
  rw [norm_mul,e, show f (l.symm r) = r from l.apply_symm_apply _]

include A in
lemma model [IsUltrametricDist K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    [IsAlgClosed K] (p : Nat.Primes)
    (h : ∀ x : ℚ, ‖(x : K)‖ = ‖(x : ℚ_[p])‖) :
    Nonempty (CPlusModel p) := by
  have : CharZero A.L :=
    ⟨fun m n e => Nat.cast_injective (R:=K) (A.emb.injective (by simpa))⟩
  have := A.ultra
  have := A.complete
  obtain ⟨alg⟩ := graph_alg (K:=A.L) p (fun x => by
    rw [←map_ratCast A.emb,A.norm_emb,h])
  let z := ((p.val : ℚ)⁻¹ : ℚ)
  have hz : 1 < ‖(z : K)‖ := by
    rw [h]
    simpa [z] using (one_lt_inv₀ (norm_pos_iff.mpr (show (p.val : ℚ_[p]) ≠ 0 by
      exact_mod_cast p.property.ne_zero))).mpr Padic.norm_p_lt_one
  let : NontriviallyNormedField A.L :=
    { A.field with non_trivial := ⟨A.emb z,by rw [A.norm_emb]; exact hz⟩ }
  refine ⟨⟨A.L, A.surj _ hz, fun x r _ => A.sphere x r, ?_⟩⟩
  have sel (x : A.L) : ∃ f, germ f = A.inc x ∧
      (IsAlgebraic ℚ x → ∀ n, A.emb (f n) = x) := by
    by_cases g : IsAlgebraic ℚ x
    · let := A.emb.toAlgebra
      have m : x ∈ algebraicClosure K A.L :=
        mem_algebraicClosure_iff.mpr (g.extendScalars (algebraMap ℚ K).injective)
      rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K A.L),
          IntermediateField.mem_bot] at m
      obtain ⟨y,rfl⟩ := m
      exact ⟨fun _ => y,(A.diag y).symm, fun _ _ => rfl⟩
    · exact ⟨_,A.e x,fun j => (g j).elim⟩
  choose f ef sf using sel
  refine ⟨u,fun n x => A.emb (f x n),sf,?_,?_,?_,?_⟩
  · exact fun n x => (Algebra.IsAlgebraic.isAlgebraic (f x n)).algHom A.emb.toRatAlgHom
  · intro x y
    filter_upwards [Germ.coe_eq.mp (show germ (f (x+y)) = germ (f x + f y) by
      rw [map_add,ef,ef,ef,map_add])] with i hi
    rw [hi,Pi.add_apply,map_add]
  · intro x y
    filter_upwards [Germ.coe_eq.mp (show germ (f (x*y)) = germ (f x * f y) by
      rw [map_mul,ef,ef,ef,map_mul])] with i hi
    rw [hi,Pi.mul_apply,map_mul]
  · intro x
    simp only [A.norm_emb]
    exact A.norm _ _ (ef x)

end Lift

lemma model (p : Nat.Primes) : Nonempty (CPlusModel p) := by
  let E := algebraicClosure ℚ (PadicAlgCl p)
  have : IsAlgClosure ℚ E := algebraicClosure.isAlgClosure _ _
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨A⟩ := lift (K:=E)
  apply A.model p
  intro x
  change ‖E.val (x : E)‖ = _
  rw [map_ratCast, ←map_ratCast (algebraMap ℚ_[p] (PadicAlgCl p))]
  exact PadicAlgCl.norm_extends ..

end BSD.H.Plus

end OAI.NumberTheory.BirchSwinnertonDyer
