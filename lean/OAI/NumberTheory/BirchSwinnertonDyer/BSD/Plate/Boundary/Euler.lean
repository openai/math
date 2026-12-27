module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.AffineSplit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology

/-!
# A contraction argument for stripping poles

On a plaque, take the pointwise contraction dual to a frame index i
(defined on the interior). For a boundary coordinate h, the anticommutator
with d acts like an Euler operator: on valid forms, even its quotient
by h remains valid. Consequently on pole order n it acts with leading
factor -n. This lets us strip poles up to exact forms.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : QP R}


namespace Boundary.Plaque

variable {D : Boundary X} (p : D.Plaque)
variable (i : p.ι)

lemma dual_exists (x : X.space.All) :
    ∃ v, ∀ (hx : x ∈ p.c.region), x ∈ D.Inner →
      ∀ j, p.atomCov hx j v = if i = j then 1 else 0 := by
  by_cases h : x ∈ p.c.region ∧ x ∈ D.Inner
  · obtain ⟨v,hv⟩ := p.atomCov_surj h.1 h.2 fun j => if i = j then 1 else 0
    exact ⟨v,fun _ _ => hv⟩
  · exact ⟨0,fun a b => (h ⟨a,b⟩).elim⟩

def dual (x : X.space.All) : X.space.Tangent x.pt :=
  (p.dual_exists i x).choose

def hook : X.Raw →ₗ[ℂ] X.Raw where
  toFun α y := Blade.cut (p.dual i y) (α y)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

def euler : X.Raw →ₗ[ℂ] X.Raw :=
  X.d.comp (p.hook i) + (p.hook i).comp X.d

variable {α β : X.Raw} {x : X.space.All}
  {f : X.space.All → ℂ}

lemma hook_apply (α : X.Raw) (x) :
    p.hook i α x = Blade.cut (p.dual i x) (α x) := rfl

lemma euler_eq (α) : p.euler i α = X.d (p.hook i α) + p.hook i (X.d α) := rfl

lemma hook_smul (α : X.Raw) (f : X.space.All → ℂ) :
    p.hook i (f • α) = f • p.hook i α :=
  funext fun y => map_smul (Blade.cut (p.dual i y)) (f y) (α y)

lemma euler_smul (hf : X.FiberReg f x) (ha : X.Fresh α x)
    (hk : X.Fresh (p.hook i α) x) :
    p.euler i (f • α) x = f x • p.euler i α x + p.hook i (X.df f) x * α x := by
  rw [euler_eq, euler_eq, hook_smul, Pi.add_apply, Pi.add_apply, hook_apply _ _ (X.d _),
    hf.d_smul hk, hf.d_smul ha, map_add, map_smul, Blade.cut_mul]
  have e : Blade.odd (X.df f x) = -X.df f x := congrFun (X.odd_df f) x
  simp only [e, hook_apply, smul_add, neg_mul]
  abel

lemma hook_match (e : X.Match (D.punct .alg x) α β) :
    X.Match (D.punct .alg x) (p.hook i α) (p.hook i β) :=
  e.eventual.mono fun _ he => congrArg (Blade.cut _) he

lemma euler_match (e : X.Match (D.punct .alg x) α β) :
    X.Match (D.punct .alg x) (p.euler i α) (p.euler i β) :=
  (d_match (p.hook_match i e)).add (p.hook_match i (d_match e))

variable (hx : x ∈ p.c.region)
include hx
section

variable (hi : x ∈ D.Inner)
include hi

lemma duality (j) : p.atomCov hx j (p.dual i x) = if i = j then 1 else 0 :=
  (p.dual_exists i x).choose_spec hx hi j

lemma hook_coord (j) :
    p.hook i (X.df (p.coordFn j)) x = if i = j then p.denom i x • 1 else 0 := by
  rw [hook_apply, ← p.smul_atom hx hi, map_smul, p.atom_apply hx,
    Blade.cut_of, p.duality i hx hi]
  split
  · subst j; rw [one_smul]
  · rw [zero_smul, smul_zero]

lemma hook_mono_zero (s : Finset p.ι) (hs : i ∉ s) :
    p.hook i (p.mono s) x = 0 := by
  rw [hook_apply]
  induction s using Finset.induction_on_min with
  | empty => rw [mono_empty, Pi.one_apply, Blade.cut_one]
  | insert j s hj ih =>
    rw [Finset.mem_insert, not_or] at hs
    rw [p.mono_insert hj, Pi.mul_apply, p.atom_apply hx, Blade.cut_of_mul,
      p.duality i hx hi, _root_.ite_eq_right hs.1, ih hs.2, mul_zero, sub_zero, zero_smul]

lemma hook_mono (s : Finset p.ι) (hs : i ∈ s) :
    p.hook i (p.mono s) x =
      (-1 : ℂ)^(Blade.crossings i (s.erase i) : ℤ) • p.mono (s.erase i) x := by
  rw [p.mono_erase hs, map_smul, Pi.smul_apply, hook_apply,
    Pi.mul_apply, p.atom_apply hx, Blade.cut_of_mul, p.duality i hx hi,
    _root_.ite_eq_left rfl, one_smul, ← p.hook_apply,
    p.hook_mono_zero i hx hi _ (Finset.notMem_erase _ _), mul_zero, sub_zero]

end

private lemma region_inner : ∀ᶠ y in D.punct .alg x, y ∈ p.c.region ∧ y ∈ D.Inner :=
  ((p.c.region_mem hx).filter_mono (D.punct_le .alg x)).and (D.punct_inner .alg x)

lemma hook_mono_closed (s : Finset p.ι) :
    D.Valid .alg (p.hook i (p.mono s)) x ∧
    X.Match (D.punct .alg x) (X.d (p.hook i (p.mono s))) 0 := by
  by_cases hs : i ∈ s
  · have e : X.Match (D.punct .alg x) (p.hook i (p.mono s))
        ((-1 : ℂ)^(Blade.crossings i (s.erase i) : ℤ) • p.mono (s.erase i)) :=
      (p.region_inner hx).mono fun _ h => p.hook_mono i h.1 h.2 _ hs
    refine ⟨((p.valid_mono (v := .alg) (x := x) hx _).sign _).congr e, (d_match e).trans ?_⟩
    rw [map_smul]
    filter_upwards [p.d_mono (v := .alg) (x := x) hx (s.erase i)] with y hy
    rw [Pi.smul_apply, hy, Pi.zero_apply, smul_zero]
  · have e : X.Match (D.punct .alg x) (p.hook i (p.mono s)) 0 :=
      (p.region_inner hx).mono fun _ h => p.hook_mono_zero i h.1 h.2 _ hs
    exact ⟨Valid.zero.congr e, (d_match e).trans (.of_eq (map_zero _))⟩

lemma euler_mono (s : Finset p.ι) :
    X.Match (D.punct .alg x) (p.euler i (p.mono s)) 0 :=
  ((p.hook_mono_closed i hx s).2.add
    (p.hook_match i (p.d_mono (v := .alg) (x := x) hx _))).trans (.of_eq (by simp))

lemma hook_df (hf : View.alg.Reg f x) :
    D.Valid .alg ((p.denom i)⁻¹ • p.hook i (X.df f)) x := by
  obtain ⟨b,hb,e⟩ := p.exists_df (v := .alg) (x := x) hx hf
  have eq := p.hook_match i (e.filter_mono (D.punct_le_nh _ _))
  simp only [map_sum, hook_smul] at eq
  apply (Valid.fn (hb i)).congr
  filter_upwards [eq,p.region_inner hx] with y hy hy'
  simp only [Pi.smul_apply', hy, Finset.sum_apply, p.hook_coord i hy'.1 hy'.2,
    Pi.inv_apply, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, _root_.ite_true]
  rw [smul_comm _ (b i y), inv_smul_smul₀ (p.denom_ne hy'.1 hy'.2 i)]
  exact (X.fn_apply _ _).symm

variable [GoodBase R]

lemma hook_valid (ha : D.Valid .alg α x) : D.Valid .alg (p.hook i α) x := by
  obtain ⟨b,hb,e⟩ := p.expands (v := .alg) (x := x) hx ha
  apply Valid.congr _ (p.hook_match i e)
  rw [map_sum]
  exact Valid.sum _ fun s _ => p.hook_smul i _ (b s) ▸ ((p.hook_mono_closed i hx s).1.smul (hb s))

lemma euler_div (ha : D.Valid .alg α x) :
    D.Valid .alg ((p.denom i)⁻¹ • p.euler i α) x := by
  obtain ⟨b,hb,e⟩ := p.expands (v := .alg) (x := x) hx ha
  apply Valid.congr _ ((p.euler_match i e).smul .rfl)
  rw [map_sum, Finset.smul_sum]
  apply Valid.sum
  intro s _
  have v := p.valid_mono (v := .alg) (x := x) hx s
  apply ((p.hook_df i hx (hb s)).mul v).congr
  filter_upwards [(hb s).eventually_fiber.filter_mono (D.punct_le_nh .alg x),
    v.fresh_punct, (p.hook_mono_closed i hx s).1.fresh_punct, p.euler_mono i hx s]
    with y f a k z
  rw [Pi.smul_apply', p.euler_smul i f a k, z, Pi.zero_apply, smul_zero,
    zero_add, ← smul_mul_assoc]
  rfl

variable (j : p.active)

omit [GoodBase R] in
lemma hook_eqn (hi : x ∈ D.Inner) :
    p.hook (p.slot j) (X.df (p.eqn j)) x = p.eqn j x • 1 := by
  rw [eqn_slot, p.hook_coord _ hx hi, _root_.ite_eq_left rfl, denom_slot, eqn_slot]

omit hx [GoodBase R] in
private lemma nextCoeff {M : Type} [AddCommGroup M] [Module ℂ M]
    (n : ℕ) (z : ℂ) (a b : M) :
    z • z ^ n • (b + (n : ℂ) • a) + z • z ^ n • a =
      (z * z ^ n) • (b + (n.succ : ℂ) • a) := by
  rw [← smul_add, ← smul_add, Nat.cast_succ, add_smul, one_smul, add_assoc, smul_smul]

lemma euler_pow (hi : x ∈ D.Inner) (ha : D.Valid .alg α x) (n : ℕ) :
    p.euler (p.slot j) ((p.eqn j ^ n) • α) x =
      p.eqn j x ^ n • (p.euler (p.slot j) α x + (n : ℂ) • α x) := by
  have c := p.clears hx j
  induction n with
  | zero => simp
  | succ n ih =>
    have v : D.Valid .alg ((p.eqn j ^ n) • α) x := ha.smul (c.pow n).reg
    have f := v.fresh hi
    have k := (p.hook_valid (p.slot j) hx v).fresh hi
    rw [pow_succ', pow_succ', mul_smul, p.euler_smul _ (.of_algAt c.algAt) f k,
      ih, p.hook_eqn hx j hi, smul_mul_assoc, one_mul, Pi.smul_apply', Pi.pow_apply]
    exact nextCoeff ..

omit hx [GoodBase R] in
lemma valid_div (n : ℕ) (ha : D.Valid .alg α x) : D.Valid .alg ((n : ℂ)⁻¹ • α) x := by
  have k : Sch.AlgAt (fun _ => (n : ℂ)) x := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero]
      exact .zero
    | succ n ih =>
      simp only [Nat.cast_succ]
      exact ih.add .one
  by_cases h : (n : ℂ) = 0
  · simpa only [h, inv_zero, zero_smul] using (Valid.zero (D := D) (v := .alg) (x := x))
  exact ha.smul (k.inv h)

def primitive (n : ℕ) (α : X.Raw) : X.Raw :=
  (n : ℂ)⁻¹ • p.hook (p.slot j) α

lemma primitive_valid (ha : D.Valid .alg α x) (n) :
    D.Valid .alg (p.primitive j n α) x :=
  valid_div n (p.hook_valid _ hx ha)

omit hx [GoodBase R] in
private lemma lower_smul {M : Type} [AddCommGroup M] [Module ℂ M]
    (n : ℕ) (z : ℂ) (a b c : M) (hz : z ≠ 0) :
    z ^ n • (a + (n.succ : ℂ)⁻¹ • b) =
    (n.succ : ℂ)⁻¹ • (z⁻¹ • z ^ (n+1) • (b + c + (n.succ : ℂ) • a) - z ^ n • c) := by
  rw [pow_succ', mul_smul, inv_smul_smul₀ hz, ← smul_sub, smul_comm (n.succ : ℂ)⁻¹,
    add_comm (b+c), ← add_assoc, add_sub_cancel_right, smul_add (n.succ : ℂ)⁻¹,
    inv_smul_smul₀ (show (n.succ : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)]

lemma lower (n : ℕ) (ha : ∀ᶠ y in D.punct .alg x, D.Valid .alg α y)
    (hd : D.Valid .alg (X.d α) x)
    (hv : D.Valid .alg ((p.eqn j ^ (n+1)) • α) x) :
    D.Valid .alg ((p.eqn j ^ n) • (α + X.d (p.primitive j (n+1) α))) x := by
  have c := p.clears hx j
  have e := p.euler_div (p.slot j) hx hv
  rw [denom_slot] at e
  have d := (p.hook_valid (p.slot j) hx hd).smul (c.pow n).reg
  apply (valid_div (n+1) (e.sub d)).congr
  rw [primitive, map_smul]
  filter_upwards [ha, p.region_inner hx, c.nonzero] with y v hy hn
  simp only [Pi.add_apply, Pi.smul_apply', Pi.pow_apply, Pi.smul_apply,
    Pi.sub_apply, Pi.inv_apply]
  rw [p.euler_pow hy.1 j hy.2 v]
  exact lower_smul _ _ (α y) (X.d (p.hook (p.slot j) α) y)
    (p.hook (p.slot j) (X.d α) y) hn

omit hx in
/-- Pole removal up to exact forms throughout a plaque. -/
lemma depole (n : ℕ)
    (ha : ∀ x ∈ p.c.region, p.eqn j x ≠ 0 → D.Valid .alg α x)
    (hd : ∀ x ∈ p.c.region, D.Valid .alg (X.d α) x)
    (hv : ∀ x ∈ p.c.region, D.Valid .alg ((p.eqn j ^ n) • α) x) :
    ∃ β, (∀ x ∈ p.c.region, p.eqn j x ≠ 0 → D.Valid .alg β x) ∧
      ∀ x ∈ p.c.region, D.Valid .alg (α + X.d β) x := by
  induction n generalizing α with
  | zero =>
    refine ⟨0,fun _ _ _ => .zero, ?_⟩
    simpa only [map_zero, add_zero, pow_zero, one_smul] using hv
  | succ n ih =>
    let b := p.primitive j (n+1) α
    have hb x (hx : x ∈ p.c.region) (hne : p.eqn j x ≠ 0) : D.Valid .alg b x :=
      p.primitive_valid hx j (ha x hx hne) _
    have dv x (hx : x ∈ p.c.region) : D.Valid .alg (X.d (α + X.d b)) x := by
      apply (hd x hx).congr
      filter_upwards [p.region_inner hx,(p.clears hx j).nonzero] with y hy hn
      rw [map_add, Pi.add_apply]
      exact add_eq_left.mpr ((hb y hy.1 hn).fresh hy.2).d_d
    have lo x (hx : x ∈ p.c.region) :
        D.Valid .alg ((p.eqn j ^ n) • (α + X.d b)) x :=
      p.lower hx j n
        (((p.region_inner hx).and (p.clears hx j).nonzero).mono fun _ h =>
          ha _ h.1.1 h.2) (hd x hx) (hv x hx)
    obtain ⟨β,h,e⟩ := ih (fun x hx hn => (ha x hx hn).add (hb x hx hn).d) dv lo
    refine ⟨b + β, fun x hx hn => (hb x hx hn).add (h x hx hn), ?_⟩
    rw [map_add, ← add_assoc]
    exact e

end Boundary.Plaque

/-! ## Quasi-isomorphism on sections -/

namespace Boundary

private lemma qi_test {A B : DG} (f : A.Hom B)
    (inj : Function.Injective f)
    (h : ∀ x y, B.d y = f x → ∃ a b, f a = y + B.d b) :
    f.QI := by
  rw [f.qi_iff,f.H_injective_iff,f.H_surjective_iff]
  constructor
  · rintro x _ ⟨y,e⟩
    obtain ⟨a,b,z⟩ := h x y e
    refine ⟨a, inj ?_⟩
    rw [← f.d_apply₀, z, map_add, B.d_d, add_zero, e]
  · intro y hy
    obtain ⟨a,b,z⟩ := h 0 y (hy.eq.trans (map_zero _).symm)
    refine ⟨a, inj ?_, -b, ?_⟩
    · rw [← f.d_apply₀, z, map_add, B.d_d, hy.eq, add_zero, map_zero]
    · rw [map_neg, z, sub_add_cancel_left]

variable (D : Boundary X)

lemma injective_resOn_inner {U V : Set X.space.All} (hu : IsOpen U)
    (k : V ⊆ U) (e : U ∩ D.Inner ⊆ V) :
    Function.Injective ((D.forms .alg).resOn k) := by
  intro s t h
  refine D.ext_on .alg hu fun x hx => ?_
  have a := DFunLike.congr_fun h ⟨x.val,e ⟨x.property,hx⟩⟩
  exact congrArg (D.value .alg hx) a

namespace Plaque
variable {D} (p : D.Plaque)

@[instance_reducible]
def remove (i : D.I) := p.shrink (p.c.away_le (p.param i))

lemma mem_remove (i : D.I) (x) :
    x ∈ (p.remove i).c.region ↔ p.eqn i x ≠ 0 :=
  p.c.mem_region_away _ _

lemma remove_sub (i : D.I) : (p.remove i).c.region ⊆ p.c.region :=
  Sch.AffChart.region_mono (p.c.away_le _)

lemma remove_inner (i : D.I) : p.c.region ∩ D.Inner ⊆ (p.remove i).c.region :=
  fun x hx => (p.mem_remove i x).mpr ((p.clears hx.1 i).ne hx.2)

variable [GoodBase R]

lemma depole_exists (j : p.active) (α : X.Raw)
    (ha : ∀ x ∈ (p.remove j).c.region, D.Valid .alg α x)
    (hd : ∀ x ∈ p.c.region, D.Valid .alg (X.d α) x) :
    ∃ β, (∀ x ∈ (p.remove j).c.region, D.Valid .alg β x) ∧
      ∀ x ∈ p.c.region, D.Valid .alg (α + X.d β) x := by
  obtain ⟨n,h⟩ := D.extend_valid p.c (p.param j) α ha
  have eq : ∀ x ∈ p.c.region, D.Valid .alg ((p.eqn j ^ n) • α) x := by
    intro x hx
    apply (h x hx).congr
    filter_upwards [p.region_inner hx] with y hy
    rw [Pi.smul_apply', Pi.smul_apply', Pi.pow_apply, p.c.value_pow hy.1]
    rfl
  obtain ⟨β,hb,hb'⟩ := p.depole j n
    (fun x _ h => ha x ((p.mem_remove j x).mpr h)) hd eq
  exact ⟨β, fun x hx => hb x (p.remove_sub j hx) ((p.mem_remove j x).mp hx), hb'⟩

lemma qi_remove_active (j : p.active) :
    ((D.forms .alg).resOn (p.remove_sub j)).QI := by
  apply qi_test _ (D.injective_resOn_inner p.c.isOpen_region _ (p.remove_inner j))
  intro s t e
  obtain ⟨γ,hg,rfl⟩ := D.exists_secOn .alg p.c.isOpen_region s
  obtain ⟨α,ha,rfl⟩ := D.exists_secOn .alg (p.remove j).c.isOpen_region t
  erw [D.d_secOn, D.resOn_secOn, D.secOn_eq _ _ _ (p.remove j).c.isOpen_region] at e
  have hd : ∀ x ∈ p.c.region, D.Valid .alg (X.d α) x := fun x hx =>
    (hg x hx).congr ((p.region_inner hx).mono fun y hy => e y (p.remove_inner j hy) hy.2)
  obtain ⟨β,hb,k⟩ := p.depole_exists j α ha hd
  refine ⟨D.secOn .alg _ _ k, D.secOn .alg _ _ hb, ?_⟩
  erw [D.resOn_secOn, D.d_secOn, D.secOn_add]

omit [GoodBase R] in
private lemma qi_self {U V : Set X.space.All} (k : V ⊆ U) (e : U ⊆ V) :
    ((D.forms .alg).resOn k).QI := by
  obtain rfl := k.antisymm e
  exact DG.Hom.qi_id _

lemma qi_remove (i : D.I) :
    ((D.forms .alg).resOn (p.remove_sub i)).QI := by
  by_cases hi : i ∈ p.active
  · exact p.qi_remove_active ⟨i,hi⟩
  · exact qi_self _ fun x hx => (p.mem_remove i x).mpr (by rw [p.eqn_one hx hi]; exact one_ne_zero)

/-- The interior portion of a plaque is affine, and restriction of sections
of logarithmic forms induces a quasi-isomorphism there. -/
lemma interior_comparison :
    Sch.All.AffineRegion (p.c.region ∩ D.Inner) ∧
      ((D.forms .alg).resOn
        (Set.inter_subset_left (s := p.c.region) (t := D.Inner))).QI := by
  classical
  let U := p.c.region ∩ D.Inner
  suffices loop : ∀ (s : Finset D.I) (q : D.Plaque) (k : U ⊆ q.c.region),
      q.c.region ⊆ p.c.region →
      (∀ x ∈ q.c.region, ∀ i, i ∉ s → (D.cut i).Good x.pt) →
      Sch.All.AffineRegion U ∧ ((D.forms .alg).resOn k).QI by
    let := Fintype.ofFinite D.I
    exact loop .univ p _ (fun _ => id) (by simp)
  intro s
  induction s using Finset.induction with
  | empty =>
    intro q k le h
    have e : q.c.region ⊆ U := fun x hx => ⟨le hx,fun i => h x hx i (by simp)⟩
    exact ⟨⟨q.c,e.antisymm k⟩,qi_self _ e⟩
  | @insert i s _ ih =>
    intro q k le h
    obtain ⟨a,b⟩ := ih (q.remove i) (fun _ hx => q.remove_inner i ⟨k hx,hx.2⟩)
      ((q.remove_sub i).trans le) (by
        intro x hx j hj
        by_cases e : j = i
        · subst j
          exact (q.good_eqn (q.remove_sub i hx) i).mpr ((q.mem_remove i x).mp hx)
        exact h x (q.remove_sub i hx) j (by simpa only [Finset.mem_insert, not_or] using And.intro e hj))
    have := b.comp (q.qi_remove i)
    exact ⟨a,this⟩

end Plaque
end Boundary
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
