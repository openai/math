module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Deriv
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Scale
public import OAI.NumberTheory.Transcendence.Shared.SpecCycle

/-!
# Peeling off generators

The trace formula for the Hopf structure. In lowest positive degree of a
certain quotient, choose an eigenvector. It admits contraction by an
invariant derivation; in particular it has odd degree, and quotienting by
it factors the trace generating function as if peeling off an exterior
algebra on one generator. Iterate.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry Module Function
open scoped TensorProduct

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Hopf

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass OAI.NumberTheory.Transcendence.PeriodRelations.GoodReduction

universe u

variable {k E : Type} [Field k] [Field E] {H : Coh.{u} k E}
variable {A B : AGp (Sp k)}

namespace Theory

local notation "R" => H.Total A.alg
local notation "gr" => grade H A.alg

variable (T : Theory H) (a : A.Good) (F : Op H A.alg)

structure Stage (I : Submodule E R) : Prop where
  not_one : (1 : R) ∉ I
  left {p : ℤ} {x y} (hx : x ∈ gr p) (hy : y ∈ I) : x * y ∈ I
  right {x} (hx : x ∈ I) (y) : x * y ∈ I
  stable (n : ℕ) (t : Eˣ) : I ≤ I.comap (F.twist n t).total
  contract {p : ℤ} (v : Dual E (H.g A.alg p)) (hv : Prim v)
    (hann : ∀ x, H.incl _ p x ∈ I → v x = 0) :
    I ≤ I.comap (T.contract a p v)


include T a in
lemma one_ne : (1 : R) ≠ 0 := by
  intro h
  have h' : H.one A.alg = 0 :=
    H.incl_injective _ 0 (by rw [map_zero]; exact h)
  exact one_ne_zero ((T.h0 a).1 (by simp [h']))

lemma start : T.Stage a F ⊥ where
  not_one := fun h => T.one_ne a h
  left := by simp +contextual
  right := by simp
  stable := by simp
  contract := by simp


variable {T a F} {I : Submodule E (H.Total A.alg)}

namespace Stage

variable (h : T.Stage a F I)

def onQ (n : ℕ) (t : Eˣ) : Module.End E (R ⧸ I) :=
  I.mapQ I (F.twist n t).total (h.stable n t)

lemma onQ_mk (n : ℕ) (t : Eˣ) (x) : h.onQ n t (I.mkQ x) = I.mkQ ((F.twist n t).total x) :=
  rfl

variable (T a F I)

/-- Data for an eigenvector to use next. -/
structure Slot (d : ℕ) (x : R) (r : E) : Prop where
  stage : T.Stage a F I
  pos : (0:ℤ) < d
  lower {j : ℤ} (hj : 0 < j) (hjd : j < d) : gr j ≤ I
  mem : x ∈ gr d
  new : x ∉ I
  eigen (n : ℕ) (t : Eˣ) : (F.twist n t).total x - ((t:E)^d * r^n) • x ∈ I


variable {T a F I}

namespace Slot

variable {d : ℕ} {x : H.Total A.alg} {r : E}
variable (s : Slot T a F I d x r)
include s

local notation "m" => LinearMap.mul E R x
local notation "J" => I ⊔ LinearMap.range m

lemma contract :
    ∃ D : Module.End E R, I ≤ I.comap D ∧
      ∀ y, D (x*y) = y + (((d:ℤ)*d).negOnePow : ℤ) • (x * D y) := by
  have hx : I.mkQ x ≠ 0 := fun h => s.new ((Submodule.Quotient.mk_eq_zero _).mp h)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one E hx
  let v := l ∘ₗ I.mkQ ∘ₗ H.incl A.alg d
  have hv0 : ∀ y, H.incl _ d y ∈ I → v y = 0 := by
    intro y hy
    have : I.mkQ (H.incl _ d y) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hy
    simp only [v, LinearMap.comp_apply, this, map_zero]
  have hv : Prim v := by
    refine ⟨s.pos,?_⟩
    intro i j hi hj y z hy hz
    have hyz := gr_mul hy hz
    by_cases e : i+j=d
    · rw [e] at hyz
      apply hv0
      rw [gr_incl_proj hyz]
      exact s.stage.right (s.lower hi (by omega) hy) z
    rw [gr_proj_ne hyz e, map_zero]
  refine ⟨_,s.stage.contract v hv hv0,fun y => ?_⟩
  have ev : v (H.proj _ d x) = 1 := by
    simpa only [v, LinearMap.comp_apply, gr_incl_proj s.mem]
  rw [T.contract_mul' a v hv s.mem, T.contract_eval a v s.pos s.mem, ev,
    one_smul, one_mul]

variable [CharZero E] [Module.Finite E (H.Total A.alg)]

lemma odd : Odd d := by
  by_contra hd
  have he : Even (d : ℤ) := by exact_mod_cast Nat.not_odd_iff_even.mp hd
  obtain ⟨D,_,h⟩ := s.contract
  have eq : D * m = LinearMap.id + m * D := by
    ext y : 1
    simpa [Int.negOnePow_even _ (he.mul_right (d : ℤ))] using h y
  have tr := LinearMap.trace_mul_comm E D m
  rw [eq, map_add, LinearMap.trace_id, add_eq_right, Nat.cast_eq_zero] at tr
  have : Nontrivial R := ⟨1,0,T.one_ne a⟩
  exact finrank_pos.ne' tr

lemma sq : x*x = 0 := by
  have he : Odd (d : ℤ) := by exact_mod_cast s.odd
  have h := gr_comm s.mem s.mem
  rw [Int.negOnePow_odd _ (he.mul he), Units.val_neg, Units.val_one, neg_smul,
    one_smul, eq_neg_iff_add_eq_zero, ← two_smul E] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero


lemma mem_iff (y : R) : x*y ∈ I ↔ y ∈ J := by
  constructor
  · obtain ⟨D,hD,e⟩ := s.contract
    intro h
    have hd : D (x*y) ∈ I := hD h
    rw [e] at hd
    exact (Submodule.add_mem_iff_left _
      (zsmul_mem (Submodule.mem_sup_right
        (show x * D y ∈ (LinearMap.range m) from ⟨_,rfl⟩)) (((d:ℤ)*d).negOnePow : ℤ))).mp
      (Submodule.mem_sup_left hd)
  · intro hy
    obtain ⟨z,hz,_,⟨w,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
    rw [LinearMap.mul_apply', mul_add, ← mul_assoc _ _ w, s.sq, zero_mul, add_zero]
    exact s.stage.left s.mem hz


lemma self_mem : x ∈ J :=
  (s.mem_iff x).mp (by rw [s.sq]; exact zero_mem _)

lemma grows : I < J :=
  lt_of_le_not_ge le_sup_left fun h => s.new (h s.self_mem)

lemma advance : T.Stage a F J where
  not_one := by rw [← s.mem_iff, mul_one]; exact s.new
  left := by
    intro p y z hy hz
    rw [← s.mem_iff] at hz ⊢
    rw [← mul_assoc, gr_comm s.mem hy, smul_mul_assoc, mul_assoc]
    exact zsmul_mem (s.stage.left hy hz) _
  right := by
    intro y hy z
    rw [← s.mem_iff] at hy ⊢
    rw [← mul_assoc]
    exact s.stage.right hy _
  stable n t := by
    refine sup_le ((s.stage.stable n t).trans (Submodule.comap_mono le_sup_left)) ?_
    rintro _ ⟨y,rfl⟩
    rw [Submodule.mem_comap, LinearMap.mul_apply', Op.total_mul]
    have e := sub_add_cancel ((F.twist n t).total x) (((t:E)^d * r^n) • x)
    rw [← e, add_mul, smul_mul_assoc]
    exact add_mem
      (Submodule.mem_sup_left (s.stage.right (s.eigen n t) _))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right ⟨_,rfl⟩))

  contract {p} v hv hann := by
    have hx : T.contract a p v x = 0 := by
      rcases lt_trichotomy p d with hp|rfl|hp
      · have he : v = 0 := LinearMap.ext fun y =>
          hann y (Submodule.mem_sup_left (s.lower hv.pos hp ⟨_,rfl⟩))
        simp [he]
      · rw [T.contract_eval a v hv.pos s.mem, hann _ (by rw [gr_incl_proj s.mem]; exact s.self_mem),
          zero_smul]
      · exact T.van_neg a (sub_neg.mpr hp) (T.contract_grade a v hv.pos s.mem)
    refine sup_le ((s.stage.contract v hv (fun y hy => hann y (Submodule.mem_sup_left hy))).trans
      (Submodule.comap_mono le_sup_left)) ?_
    rintro _ ⟨y,rfl⟩
    rw [Submodule.mem_comap, LinearMap.mul_apply', T.contract_mul' a v hv s.mem, hx,
      zero_mul, zero_add]
    apply zsmul_mem
    exact Submodule.mem_sup_right ⟨_,rfl⟩


lemma peel (n : ℕ) (t : Eˣ) : LinearMap.trace E _ (s.stage.onQ n t) =
    (1 + (t:E)^d * r^n) * LinearMap.trace E _ (s.advance.onQ n t) := by
  let i := (J).mapQ I m (fun y => (s.mem_iff y).mpr)
  have hi (y) : i ((J).mkQ y) = I.mkQ (x*y) := rfl
  rw [add_mul, one_mul, add_comm, ← smul_eq_mul, ← map_smul]
  refine SpecCycle.trace_exact (i := i) ?_ (Submodule.factor_surjective s.grows.le) ?_ ?_ ?_
  · apply (injective_iff_map_eq_zero i).mpr
    intro z
    obtain ⟨y,rfl⟩ := (J).mkQ_surjective z
    rw [hi]
    simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, s.mem_iff, imp_self]

  · intro z
    constructor
    · obtain ⟨y,rfl⟩ := I.mkQ_surjective z
      intro hy
      have hy' : y ∈ J := (Submodule.Quotient.mk_eq_zero _).mp hy
      obtain ⟨w,hw,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy'
      refine ⟨(J).mkQ y, ?_⟩
      have hw' : I.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hw
      rw [hi, map_add, hw', zero_add, LinearMap.mul_apply']
    · rintro ⟨z,rfl⟩
      obtain ⟨y,rfl⟩ := (J).mkQ_surjective z
      rw [hi]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (show x*y ∈ J from
        Submodule.mem_sup_right ⟨_,rfl⟩)
  · refine LinearMap.ext fun z => ?_
    obtain ⟨y,rfl⟩ := (J).mkQ_surjective z
    rw [LinearMap.comp_apply, LinearMap.smul_apply, onQ_mk, map_smul, hi,
      LinearMap.comp_apply, hi, onQ_mk, Op.total_mul]
    symm
    rw [← sub_eq_zero, ← map_smul, ← map_sub, ← smul_mul_assoc, ← sub_mul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (s.stage.right (s.eigen n t) _)
  · refine LinearMap.ext fun z => ?_
    obtain ⟨y,rfl⟩ := I.mkQ_surjective z
    rfl

end Slot

lemma stop [Module.Finite E (H.Total A.alg)] (hz : ∀ d : ℕ, (0:ℤ) < d → gr d ≤ I)
    (n : ℕ) (t : Eˣ) : LinearMap.trace E _ (h.onQ n t) = 1 := by
  have ne : I.mkQ 1 ≠ 0 := fun e => h.not_one ((Submodule.Quotient.mk_eq_zero _).mp e)
  have gen (y) : ∃ c : E, c • I.mkQ 1 = y := by
    obtain ⟨y,rfl⟩ := I.mkQ_surjective y
    induction y using Coh.Total.induction with
    | zero => exact ⟨0, by simp⟩
    | add _ _ h g =>
      obtain ⟨c,hc⟩ := h
      obtain ⟨c',hc'⟩ := g
      exact ⟨c+c', by rw [add_smul,hc,hc',map_add]⟩
    | incl i y =>
      have hy : H.incl _ i y ∈ gr i := ⟨_,rfl⟩
      rcases lt_trichotomy i 0 with hi|rfl|hi
      · rw [T.van_neg a hi hy]; exact ⟨0, by simp⟩
      · obtain ⟨c,hc⟩ := T.deg0 a hy
        exact ⟨c, by rw [hc,map_smul]⟩
      lift i to ℕ using hi.le
      exact ⟨0, (zero_smul ..).trans
        ((Submodule.Quotient.mk_eq_zero _).mpr (hz i hi hy)).symm⟩
  have he : h.onQ n t = LinearMap.id := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨c,rfl⟩ := gen y
    rw [map_smul, onQ_mk, Op.total_one, LinearMap.id_apply]
  rw [he, LinearMap.trace_id, (finrank_eq_one_iff_of_nonzero' _ ne).mpr gen, Nat.cast_one]

private lemma step_eigen {V : Type*} [AddCommGroup V] [Module E V] [Module.Finite E V]
    [IsAlgClosed E] (f : Module.End E V) (W : Submodule E V)
    (hW : ¬ ⊤ ≤ W) (hf : W ≤ W.comap f) :
    ∃ r x, f.HasEigenvalue r ∧ x ∉ W ∧ ∀ n : ℕ, (f^n) x - r^n • x ∈ W := by
  rw [← f.iSup_maxGenEigenspace_eq_top, iSup_le_iff] at hW
  obtain ⟨r,hr⟩ := not_forall.mp hW
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hr
  obtain ⟨k,hk⟩ := (f.mem_maxGenEigenspace _ _).mp hx
  have he : f.HasEigenvalue r :=
    Module.End.hasEigenvalue_of_hasGenEigenvalue (k := k) fun h =>
      hx' (show x ∈ W from (show f.genEigenspace r k ≤ W by rw [h]; exact bot_le)
        (Module.End.mem_genEigenspace_nat.mpr hk))
  clear hx
  induction k generalizing x with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at hk
    exact (hx' (hk ▸ zero_mem W)).elim
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply] at hk
    by_cases h : f x - r • x ∈ W
    · refine ⟨r,x,he,hx',fun n => ?_⟩
      induction n with
      | zero => simp
      | succ n ih =>
        have g := add_mem (show f _ ∈ W from hf ih) (W.smul_mem (r^n) h)
        rwa [map_sub, map_smul, smul_sub, sub_add_sub_cancel, smul_smul,
          ← pow_succ, ← Module.End.mul_apply, ← pow_succ'] at g
    · exact ih _ h hk


include h in
lemma find [IsAlgClosed E] [∀ i, Module.Finite E (H.g A.alg i)]
    (hex : ∃ d : ℕ, (0:ℤ) < d ∧ ¬ gr d ≤ I) :
    ∃ d x r, Slot T a F I d x r ∧ (F.act d).HasEigenvalue r := by
  classical
  let d := Nat.find hex
  let W := I.comap (H.incl _ d)
  have proper : ¬ ⊤ ≤ W :=
    fun h => (Nat.find_spec hex).2 (by rintro _ ⟨x,rfl⟩; exact h (Submodule.mem_top (x := x)))
  have stable : W ≤ W.comap (F.act d) := by
    intro x hx
    have h' : (F.twist 1 1).total (H.incl _ d x) ∈ I := h.stable 1 1 hx
    change H.incl _ d _ ∈ I
    simpa only [Op.total_incl,Op.twist_act,one_zpow,Units.val_one,pow_one,one_smul] using h'
  obtain ⟨r,x,hr,hx,he⟩ := step_eigen _ W proper stable
  refine ⟨d,H.incl _ d x,r,⟨h,(Nat.find_spec hex).1,?_,⟨_,rfl⟩,hx,?_⟩,hr⟩
  · intro j hj hjd
    lift j to ℕ using hj.le
    exact not_not.mp fun h => Nat.find_min hex (m := j) (Int.ofNat_lt.mp hjd) ⟨hj,h⟩
  · intro n t
    rw [Op.total_incl, Op.twist_act, LinearMap.smul_apply, zpow_natCast, Units.val_pow_eq_pow_val,
      ← map_smul (H.incl _ d), ← map_sub, mul_smul, ← smul_sub]
    exact W.smul_mem _ (he n)


lemma product [IsAlgClosed E] [CharZero E] [∀ i, Module.Finite E (H.g A.alg i)]
    [Module.Finite E (H.Total A.alg)] :
    ∃ s : Multiset (ℕ × E),
      (∀ z ∈ s, Odd z.1 ∧ (F.act z.1).HasEigenvalue z.2) ∧
      ∀ n t, LinearMap.trace E _ (h.onQ n t) =
        (s.map fun z => 1 + (t:E)^z.1 * z.2^n).prod := by
  induction I using (IsNoetherian.wf (inferInstance : _root_.IsNoetherian E R)).induction with
  | ind I ih =>
    by_cases hex : ∃ d : ℕ, (0:ℤ) < d ∧ ¬ gr d ≤ I
    · obtain ⟨d,x,r,c,hr⟩ := h.find hex
      obtain ⟨s,hs,eq⟩ := ih _ c.grows c.advance
      refine ⟨(d,r) ::ₘ s, Multiset.forall_mem_cons.mpr ⟨⟨c.odd,hr⟩,hs⟩, fun n t => ?_⟩
      rw [c.peel, eq, Multiset.map_cons, Multiset.prod_cons]
    · push Not at hex
      exact ⟨0, by simp, fun n t => by simpa using h.stop hex n t⟩

end Stage

variable (T a F)
include T a

lemma product [IsAlgClosed E] [CharZero E] {N : ℕ} (b : Bounded H A.alg N) :
    ∃ s : Multiset (ℕ × E),
      (∀ z ∈ s, Odd z.1 ∧ (F.act z.1).HasEigenvalue z.2) ∧
      ∀ (n : ℕ) (t : Eˣ),
        ∑ i ∈ Finset.range (N+1), (t:E)^i * LinearMap.trace E _ (F.act i ^ n) =
          (s.map fun z => 1 + (t:E)^z.1 * z.2^n).prod := by
  have := b.finite
  have := b.total_finite
  obtain ⟨s,hs,he⟩ := (T.start a F).product
  refine ⟨s,hs,fun n t => ?_⟩
  let e := Submodule.quotEquivOfEqBot (⊥ : Submodule E R) rfl
  have eq : e.conj ((T.start a F).onQ n t) = (F.twist n t).total :=
    LinearMap.ext fun _ => rfl
  rw [← he, ← LinearMap.trace_conj' _ e, eq, b.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Op.twist_act, map_smul, zpow_natCast, Units.val_pow_eq_pow_val, smul_eq_mul]

end Theory

end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Hopf
