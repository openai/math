module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Metric

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Fare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Integral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.AInfTop
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TiltExtra
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Instances

/-!
# Seam image convergence: setup

* Quadrature in the all-windings chart, heterogeneous atoms.
  We need only weak approximation on locally constant tests;
  measurability through finite precision; an eventual bound on
  chart depth and degrees.
* Abstract basin: measured section scalar action, events, fare,
  incidence image with the two strict comparison rules.
* The pasted product on the object.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge MeasureTheory Filter
open scoped SharedCat.Cut

attribute [local irreducible] QSlot

open Topology Cyc Layer
open scoped RankMetric

variable {p : Nat.Primes}

def Prism (I : Ideal (Bi p)) : Prop :=
  ∃ n a b : ℕ, Cuts I n a ∧ (amb p).y (AInf.z p) ^ b ∈ I

lemma Prism.countable {I : Ideal (Bi p)} (h : Prism I) : Countable (Bi p ⧸ I) := by
  obtain ⟨n,a,b,⟨hp,hx⟩,hy⟩ := h
  let q := Ideal.Quotient.mk I
  have cnt (f : AInf p →+* Bi p) (r : ℕ) (hz : f (AInf.z p) ^ r ∈ I) :
      Countable (q.comp f).range := by
    let J := RingHom.ker (q.comp f)
    have : Countable (AInf p ⧸ J) := by
      apply AInf.countable_quotient
      apply AInf.isOpen_of_red _ (a := AInf.z p ^ r) (n := n)
      · rw [map_pow,AInf.red_z]
        exact pow_ne_zero _ (ne_zero_of_v (r := 1) Cyc.v_pFlat)
      · rw [RingHom.mem_ker,RingHom.comp_apply,map_pow f]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hz
      · rw [RingHom.mem_ker,RingHom.comp_apply,map_pow f,map_natCast]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
    exact Countable.of_equiv _ (RingHom.quotientKerEquivRange _).toEquiv
  have := cnt (amb p).x _ hx
  have := cnt (amb p).y _ hy
  let W := (q.comp (amb p).x).range × (q.comp (amb p).y).range
  apply Function.Surjective.countable (f := fun l : List W =>
    (l.map fun i => i.1.val * i.2.val).sum)
  intro z
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
  induction z using Bi.induction with
  | h0 => exact ⟨[], by simp⟩
  | hp x y =>
    refine ⟨[(⟨_,x,rfl⟩,⟨_,y,rfl⟩)], ?_⟩
    simp [q]
  | ha a b ha hb =>
    obtain ⟨l,hl⟩ := ha
    obtain ⟨k,hk⟩ := hb
    refine ⟨l++k, ?_⟩
    dsimp only at hl hk ⊢
    rw [List.map_append,List.sum_append,hl,hk,_root_.map_add]

structure Fleck {V : Type*} (f : Pair p → V) : Prop where
  count : (Set.range f).Countable
  fiber : ∀ v, MeasurableSet {z | f z = v}

lemma Fleck.test {V : Type*} {f : Pair p → V} (h : Fleck f) (P : V → Prop) :
    MeasurableSet {z | P (f z)} := by
  rw [show {z | P (f z)} = ⋃ v ∈ {v ∈ Set.range f | P v}, {z | f z = v} by ext; simp]
  exact MeasurableSet.biUnion (h.count.mono fun _ hv => hv.1) (fun v _ => h.fiber v)

lemma Fleck.map {V W : Type*} {f : Pair p → V} (h : Fleck f) (g : V → W) :
    Fleck (g ∘ f) where
  count := by rw [Set.range_comp]; exact h.count.image g
  fiber w := h.test (fun v => g v = w)

lemma fleck_simple {V : Type*} (f : SimpleFunc (Pair p) V) : Fleck f :=
  ⟨f.finite_range.countable,f.measurableSet_fiber⟩

lemma Fleck.pair {V W : Type*} {f : Pair p → V} {g : Pair p → W}
    (h : Fleck f) (k : Fleck g) : Fleck (fun z => (f z, g z)) where
  count := (h.count.prod k.count).mono (by rintro _ ⟨z,rfl⟩; exact ⟨⟨z,rfl⟩,⟨z,rfl⟩⟩)
  fiber := by
    rintro ⟨v,w⟩
    simp only [Prod.mk.injEq]
    exact (h.fiber v).inter (k.fiber w)

/-- Measurability through each rectangular precision. -/
def Low (f : Pair p → Bi p) :=
  ∀ (I : Ideal (Bi p)), Prism I → ∀ a, MeasurableSet {z | Ideal.Quotient.mk I (f z) = a}

lemma Low.fleck {f : Pair p → Bi p} (hf : Low f)
    {R : Type*} [Ring R] (φ : Bi p →+* R) (h : Prism (RingHom.ker φ)) :
    Fleck (φ ∘ f) := by
  have := h.countable
  have : Fleck ((Ideal.Quotient.mk (RingHom.ker φ)) ∘ f) := ⟨Set.to_countable _, hf _ h⟩
  exact this.map (Ideal.Quotient.lift _ φ (fun _ h => h))

lemma Fleck.low {f : Pair p → Bi p} (h : Fleck f) : Low f :=
  fun I _ => (h.map (Ideal.Quotient.mk I)).fiber

abbrev opus (P : Flotilla p) := P.product (amb p)
abbrev shelf (p : Nat.Primes) (d : Finset ℤ) := {g : WeilGroup p | g.deg ∈ d}
abbrev target {E : Cut Seam} (hE : E.val.Compact) (z : Pair p) :=
  E.val.profile E.2 hE z

structure Quadrature {E : Cut Seam} (hE : E.val.Compact)
    (P : ℕ → Pair p → Flotilla p) : Prop where
  measurable : ∀ j, Low (opus ∘ P j)
  limit : ∀ᵐ z, Teems atTop (fun j => P j z) (target hE z)
  degrees : ∃ d, ∀ᵐ z, ∀ᶠ j in atTop, (P j z).In (shelf p d)

variable {C : Type*} [Category* C] [Abelian C] [Length C] {V : C}

abbrev ran (a : End V) := imageSubobject a.coeHom
abbrev net (a : End V) (U : Subobject V) := U.push a.coeHom

structure Basin (p : Nat.Primes) (V : C) where
  ev : Events (Pair p) (End V)
  φ : Bi p →+* End V
  ica : ev.IsCountablyAdditive
  ae : ev.ae ≤ MeasureTheory.ae volume
  comm : ∀ a, ev.CommutesWith (φ a)
  prism : Prism (RingHom.ker φ)
  fare : Fare φ

namespace Basin
variable (B : Basin p V) {E : Cut Seam} {U : Subobject V}

/-- Incidence image, controlled by the strict profile comparisons. -/
structure Frame (E : Cut Seam) (U : Subobject V) : Prop where
  ev : ∀ s, net (B.ev s) U ≤ U
  bi : ∀ w, net (B.φ w) U ≤ U
  over {s} (m : MeasurableSet s) {h k : EdgeProfile p} (cov : h.Covers E.val s)
      (st : Strict h k) {A : Cyc.Chart p} (hk : A.Stable k) :
    ∀ᶠ u in A.sampling k, ran (B.φ (A.P false u) * B.ev s) ≤ U
  under {s} (m : MeasurableSet s) {h k : EdgeProfile p} (lo : Below h E s)
      (st : Strict k h) {A : Cyc.Chart p} (hk : A.Stable k) :
    ∀ᶠ u in A.sampling k, net (B.ev s) U ≤ ran (B.φ (A.P false u))

/-- Acting with measurable pair-phase dependence. -/
def play (f : Pair p → Bi p) : End V := B.ev.integral (B.φ ∘ f)

lemma play_has [Length.Complete C] {f} (hf : Low f) :
    B.ev.HasIntegral (B.φ ∘ f) (B.play f) :=
  (B.ica.integrable_of_countable (hf.fleck B.φ B.prism).count
    (hf.fleck B.φ B.prism).fiber).hasIntegral

end Basin

/-! ### Helpers for the two directed gaps -/

variable {U W : Subobject V}

section Net
omit [Length C]

lemma net_mul (a b : End V) (U) : net (a*b) U = net a (net b U) := Subobject.push_comp ..

lemma net_top (a : End V) : net a ⊤ = ran a := Subobject.push_top _

lemma net_ran (a b : End V) : net a (ran b) = ran (a*b) := by
  rw [←net_top,←net_mul,net_top]

lemma net_mono (a : End V) (h : U ≤ W) : net a U ≤ net a W := Subobject.push_mono _ h

lemma net_le_ran (a : End V) (U) : net a U ≤ ran a :=
  (net_mono a le_top).trans_eq (net_top a)

lemma ran_mul (a b : End V) : ran (a*b) ≤ ran a := by rw [← net_ran]; exact net_le_ran ..

lemma net_commute {a b : End V} (h : Commute a b) : net a (ran b) ≤ ran b := by
  rw [net_ran,h.eq]; exact ran_mul ..

end Net

lemma continuous_net (U : Subobject V) : Continuous (net · U) :=
  RankMetric.continuous_push_pair.comp
    ((continuous_id (X := V ⟶ V)).prodMk continuous_const)

lemma pay_gap {a : End V} (self : net a U ≤ U) (other : net a U ≤ W) :
    dirDist U W ≤ len (kernel a.coeHom) := by
  rw [dirDist,←size_inf_add_size_push a.coeHom U,sub_le_iff_le_add]
  apply add_le_add _ (size_mono (le_inf self other))
  refine (size_mono inf_le_right).trans_eq ?_
  exact size_kernelSubobject _

lemma pay_fee (a w : End V) :
    len (kernel (a*w).coeHom) ≤ len (kernel a.coeHom) + ‖1-w‖ := by
  have h := rk_add_le (a*w).coeHom (a*(1-w)).coeHom
  rw [←End.coeHom_add,←mul_add,add_sub_cancel,mul_one] at h
  rw [len_kernel,len_kernel]
  have e : rk (a*(1-w)).coeHom ≤ ‖1-w‖ := rk_comp_le_left ..
  linarith

lemma net_local (B : Basin p V) (a : End V) {s} (m : MeasurableSet s)
    (h : ∀ᶠ e in B.ev.localFilter, e.s ⊆ s → net (a * B.ev e.s) U ≤ W) :
    net (a * B.ev s) U ≤ W := by
  obtain ⟨t,mt,ae,ht⟩ := B.ev.eventually_local_iff.mp h
  let r i := s ∩ disjointed t i
  have mr i : MeasurableSet (r i) := m.inter (MeasurableSet.disjointed mt i)
  have d : Pairwise (Function.onFun Disjoint r) := fun i j ne =>
    (disjoint_disjointed t ne).mono Set.inter_subset_right Set.inter_subset_right
  have un : B.ev (⋃ i, r i) = B.ev s := by
    rw [show (⋃ i, r i) = s ∩ ⋃ i, t i by
      simp_rw [r, ← Set.inter_iUnion, iUnion_disjointed]]
    have M := MeasurableSet.iUnion mt
    rw [B.ev.inter m M, (B.ev.mem_ae_iff M).mp ae, mul_one]
  rw [←un]
  refine le_of_tendsto' (((continuous_net U).tendsto _).comp
    ((B.ica.hasSum mr d).const_mul a)) ?_
  simp only [Function.comp_apply]
  intro c
  induction c using Finset.induction_on with
  | empty => simp [net]
  | @insert i c n ih =>
    rw [Finset.sum_insert n, mul_add, net, End.coeHom_add]
    refine Subobject.push_add_le_same ?_ ih
    rcases Set.eq_empty_or_nonempty (r i) with eq|⟨z,hz⟩
    · simp [eq]
    · exact ht i ⟨_,z,mr i,hz⟩ (fun _ h => disjointed_le t i h.2) Set.inter_subset_left

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
