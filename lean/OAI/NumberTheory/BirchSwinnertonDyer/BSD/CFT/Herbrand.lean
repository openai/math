module
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Subgroup.Order

/-! Herbrand quotient of a cyclic module. -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT

abbrev Act (G A : Type*) [Group G] [CommGroup A] := G →* Monoid.End A

namespace Act

open Function Subgroup
variable {G A B C : Type*} [Group G] [CommGroup A] [CommGroup B] [CommGroup C]

/-! We prove the cyclic long exact sequence count using subgroup indices. -/

private theorem split_index {H L : Subgroup B} (h : H ≤ L) (q : B →* C) :
    H.relIndex (q.ker ⊓ L) * (H.map q).relIndex (L.map q) = H.relIndex L := by
  rw [← relIndex_comap, comap_map_eq,
    ← relIndex_sup_left _ H, ← sup_inf_assoc_of_le _ h, relIndex_inf_mul_relIndex,
    inf_of_le_left le_sup_left]

private def defect (d : B →* B) (K : Subgroup B) :=
  (K.map d).relIndex (d.range ⊓ K)

private theorem count {i : A →* B} {q : B →* C}
    (hi : Injective i) (he : i.range = q.ker) (hq : Surjective q)
    (da ra : A →* A) (d r : B →* B) (dc rc : C →* C)
    (id' : ∀ x, i (da x) = d (i x)) (ir : ∀ x, i (ra x) = r (i x))
    (qd : ∀ x, q (d x) = dc (q x)) (qr : ∀ x, q (r x) = rc (q x))
    (h : r.range ≤ d.ker) :
    ra.range.relIndex da.ker * rc.range.relIndex dc.ker =
      (defect r q.ker * defect d q.ker) * r.range.relIndex d.ker ∧
    defect r q.ker ∣ ra.range.relIndex da.ker := by
  have z : da.ker.map i = q.ker ⊓ d.ker := by
    have e : da.ker = d.ker.comap i := by
      ext x
      rw [mem_comap, MonoidHom.mem_ker, MonoidHom.mem_ker, ← id', ← hi.eq_iff, map_one]
    rw [e, map_comap_eq, he]
  have rr : ra.range.map i = q.ker.map r := by
    rw [← MonoidHom.range_comp, ← he, ← MonoidHom.range_comp,
      show i.comp ra = r.comp i from MonoidHom.ext ir]
  have ha : ra.range.relIndex da.ker =
      defect r q.ker * r.range.relIndex (q.ker ⊓ d.ker) := by
    rw [← relIndex_map_map_of_injective _ _ hi, rr, z, defect,
      ← relIndex_mul_relIndex _ (r.range ⊓ q.ker)]
    · rw [← inf_relIndex_right r.range, ← inf_assoc,
        inf_of_le_left (show r.range ⊓ q.ker ≤ d.ker from inf_le_left.trans h)]
    · exact le_inf (map_le_range ..) (rr ▸ ((map_le_range ..).trans_eq he))
    · exact le_inf inf_le_right (inf_le_left.trans h)
  have rc' : r.range.map q = rc.range := by
    rw [← MonoidHom.range_comp, show q.comp r = rc.comp q from MonoidHom.ext qr,
      MonoidHom.range_comp, MonoidHom.range_eq_top.mpr hq, ← MonoidHom.range_eq_map]
  have e : dc.ker.comap q = q.ker.comap d := by
    ext x
    simp only [mem_comap, MonoidHom.mem_ker, qd]
  have hc : (d.ker.map q).relIndex dc.ker = defect d q.ker := by
    rw [defect, ← map_comap_eq, ← e, ← relIndex_comap, comap_map_eq, sup_comm,
      ← comap_map_eq q, relIndex_comap, map_comap_eq, MonoidHom.range_eq_top.mpr hq, top_inf_eq]
  rw [ha]
  refine ⟨?_, dvd_mul_right ..⟩
  rw [← rc', ← relIndex_mul_relIndex _ _ _ (map_mono h), hc, ← split_index h q]
  · ac_rfl
  · rw [map_le_iff_le_comap, e]
    exact ker_le_comap ..

abbrev Intertwines (a : Act G A) (b : Act G B) (f : A →* B) : Prop :=
  ∀ g x, f (a g x) = b g (f x)

variable (a : Act G A) (b : Act G B) (c : Act G C)

theorem one_apply (x) : a 1 x = x := by rw [map_one]; rfl
theorem mul_apply (g h x) : a (g * h) x = a g (a h x) := by rw [map_mul]; rfl

def sub (H : Subgroup A) (stable : ∀ g, H ≤ H.comap (a g)) : Act G H where
  toFun g := ((a g).comp H.subtype).codRestrict H (fun x => stable g x.property)
  map_one' := MonoidHom.ext (fun _ => Subtype.ext (a.one_apply _))
  map_mul' _ _ := MonoidHom.ext (fun _ => Subtype.ext (a.mul_apply ..))

def quo (H : Subgroup A) (stable : ∀ g, H ≤ H.comap (a g)) : Act G (A ⧸ H) where
  toFun g := QuotientGroup.map _ _ (a g) (stable g)
  map_one' := MonoidHom.ext (by
    rintro ⟨x⟩
    exact congrArg (QuotientGroup.mk' H) (a.one_apply x))
  map_mul' g h := MonoidHom.ext (by
    rintro ⟨x⟩
    exact congrArg (QuotientGroup.mk' H) (a.mul_apply g h x))

def prod : Act G (A × B) where
  toFun g := MonoidHom.prodMap (a g) (b g)
  map_one' := MonoidHom.ext (fun _ => Prod.ext (a.one_apply _) (b.one_apply _))
  map_mul' _ _ := MonoidHom.ext (fun _ => Prod.ext (a.mul_apply ..) (b.mul_apply ..))

section Average
variable [Fintype G]

def norm : A →* A where
  toFun x := ∏ g, a g x
  map_one' := by simp
  map_mul' _ _ := by simp only [map_mul, Finset.prod_mul_distrib]

theorem norm_apply (x) : a.norm x = ∏ g, a g x := rfl

theorem norm_act (g x) : a.norm (a g x) = a.norm x := by
  simp only [norm_apply, ← mul_apply]
  exact Equiv.prod_comp (Equiv.mulRight g) (fun h => a h x)

theorem act_norm (g x) : a g (a.norm x) = a.norm x := by
  simp only [norm_apply, map_prod, ← mul_apply]
  exact Equiv.prod_comp (Equiv.mulLeft g) (fun h => a h x)

variable {a b} in
theorem map_norm {f : A →* B} (h : a.Intertwines b f) (x) :
    f (a.norm x) = b.norm (f x) := by
  simp only [norm_apply, map_prod, h]
end Average

variable [IsCyclic G]

variable (G) in
def gen : G := IsCyclic.exists_generator.choose

theorem gen_generates (g : G) : g ∈ zpowers (gen G) := IsCyclic.exists_generator.choose_spec g

def diff : A →* A where
  toFun x := a (gen G) x / x
  map_one' := by simp
  map_mul' _ _ := by rw [map_mul, div_mul_div_comm]

theorem diff_apply (x) : a.diff x = a (gen G) x / x := rfl

variable {a b} in
theorem map_diff {f : A →* B} (h : a.Intertwines b f) (x) :
    f (a.diff x) = b.diff (f x) := by rw [diff_apply, map_div, h, diff_apply]

variable [Fintype G]

theorem gen_induction {P : G → Prop} (one : P 1) (step : ∀ g, P g → P (gen G * g)) (g : G) :
    P g := by
  obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr (gen_generates g)
  change P (gen G ^ n)
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ']; exact step _ ih

theorem mem_diff_ker {x} : x ∈ a.diff.ker ↔ ∀ g, a g x = x := by
  rw [MonoidHom.mem_ker, diff_apply, div_eq_one]
  exact ⟨fun h => gen_induction (one_apply ..) (by intros; rw [mul_apply]; simp_all),
    fun h => h _⟩

theorem mem_diff_range (x : A) : ∀ g, a g x / x ∈ a.diff.range := by
  refine gen_induction (by simp) ?_
  intro g h
  rw [mul_apply, ← div_mul_div_cancel _ (a g x)]
  exact mul_mem ⟨a g x,rfl⟩ h

theorem norm_le : a.norm.range ≤ a.diff.ker := by
  rintro _ ⟨x,rfl⟩
  exact a.mem_diff_ker.mpr (fun _ => act_norm ..)

theorem diff_le : a.diff.range ≤ a.norm.ker := by
  rintro _ ⟨x,rfl⟩
  rw [MonoidHom.mem_ker, diff_apply, map_div, norm_act, div_self']

def h0 := a.norm.range.relIndex a.diff.ker
def h1 := a.diff.range.relIndex a.norm.ker
/-- The Herbrand quotient; zero if either cohomology group is infinite. -/
def h : ℚ := a.h0 / a.h1

theorem h_ne_zero : a.h ≠ 0 ↔ a.h0 ≠ 0 ∧ a.h1 ≠ 0 := by simp [h]

/-- Multiplicativity in an exact sequence; only the leftmost term needs
finite Tate cohomology under our convention. -/
theorem h_exact (i : A →* B) (q : B →* C)
    (fi : a.Intertwines b i) (fq : b.Intertwines c q)
    (hi : Injective i) (he : i.range = q.ker) (hq : Surjective q)
    (ha : a.h ≠ 0) : b.h = a.h * c.h := by
  obtain ⟨e₀,h₀⟩ := count hi he hq _ _ _ _ _ _
    (map_diff fi) (map_norm fi) (map_diff fq) (map_norm fq) b.norm_le
  obtain ⟨e₁,h₁⟩ := count hi he hq _ _ _ _ _ _
    (map_norm fi) (map_diff fi) (map_norm fq) (map_diff fq) b.diff_le
  obtain ⟨ha₀,ha₁⟩ := a.h_ne_zero.mp ha
  unfold h h0 h1
  rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, e₀, e₁, mul_comm (defect b.norm _),
    Nat.cast_mul, Nat.cast_mul (defect _ _ * _), mul_div_mul_left _ _]
  exact_mod_cast mul_ne_zero (ne_zero_of_dvd_ne_zero ha₁ h₁) (ne_zero_of_dvd_ne_zero ha₀ h₀)

theorem h_finite [Finite A] : a.h = 1 := by
  have e : a.h0 = a.h1 := by
    apply mul_right_cancel₀ (mul_ne_zero a.diff.ker.index_ne_zero_of_finite a.norm.ker.index_ne_zero_of_finite)
    rw [h0, h1, ← mul_assoc, relIndex_mul_index a.norm_le,
      mul_comm a.diff.ker.index a.norm.ker.index, ← mul_assoc, relIndex_mul_index a.diff_le,
      index_ker, index_ker, index_mul_card, index_mul_card]
  rw [h, e, div_self]
  exact Nat.cast_ne_zero.mpr (show (a.diff.range.subgroupOf a.norm.ker).index ≠ 0 from index_ne_zero_of_finite)

theorem h_of_finiteIndex (i : A →* B) (fi : a.Intertwines b i)
    (hi : Injective i) (hk : i.range.index ≠ 0) (ha : a.h ≠ 0) : b.h = a.h := by
  let c := b.quo i.range (by
    rintro g _ ⟨x,rfl⟩
    exact ⟨_,fi g x⟩)
  have := index_ne_zero_iff_finite.mp hk
  rw [h_exact a b c i (QuotientGroup.mk' _) fi (fun _ _ => rfl) hi
    (QuotientGroup.ker_mk' _).symm (QuotientGroup.mk'_surjective _) ha,
    h_finite c, mul_one]

theorem transfer (i : A →* B) (fi : a.Intertwines b i) (hi : Bijective i)
    {r : ℚ} (hr : r ≠ 0) (ha : a.h = r) : b.h = r :=
  (h_of_finiteIndex a b i fi hi.1 (by simp [MonoidHom.range_eq_top.mpr hi.2])
    (ha ▸ hr)).trans ha

theorem h_prod (ha : a.h ≠ 0) : (a.prod b).h = a.h * b.h := by
  refine h_exact a _ b (MonoidHom.inl _ _) (MonoidHom.snd _ _)
    (fun g _ => Prod.ext rfl (map_one (b g)).symm) (fun _ _ => rfl)
    (fun _ _ e => congrArg Prod.fst e) ?_ Prod.snd_surjective ha
  ext ⟨x,y⟩
  change (∃ z, (z, 1) = (x, y)) ↔ y = 1
  simp [eq_comm]

variable (G B)

def induced : Act G (G → B) where
  toFun g := {
    toFun := fun f h => f (g⁻¹ * h)
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  map_one' := MonoidHom.ext (fun f => funext (fun _ => congrArg f (by simp)))
  map_mul' _ _ := MonoidHom.ext (fun f => funext (fun _ => congrArg f (by simp [mul_assoc])))

theorem h_induced : (induced G B).h = 1 := by
  classical
  let a := induced G B
  have nm (f : G → B) (h : G) : a.norm f h = ∏ g, f g := by
    rw [norm_apply, Finset.prod_apply]
    exact Equiv.prod_comp ((Equiv.inv G).trans (Equiv.mulRight h)) f
  have h0 : a.h0 = 1 := relIndex_eq_one.mpr (by
    intro f hf
    refine ⟨Pi.mulSingle 1 (f 1), funext fun h => ?_⟩
    have t : f (h⁻¹ * h) = f h := congrFun (a.mem_diff_ker.mp hf h) h
    rw [nm]
    simpa using t)
  have h1 : a.h1 = 1 := relIndex_eq_one.mpr (by
    intro f hf
    have e : ∏ g, f g = 1 := (nm f 1).symm.trans (congrFun hf _)
    let x (g : G) : G → B := Pi.mulSingle 1 (f g)
    have : ∏ g, a g (x g) / x g = f := by
      funext h
      rw [Finset.prod_apply]
      change ∏ g, x g (g⁻¹ * h) / x g h = f h
      rw [Finset.prod_div_distrib]
      simp only [x, Pi.mulSingle_apply, inv_mul_eq_one, Finset.prod_ite_eq']
      simp [e]
    rw [← this]
    exact prod_mem fun _ _ => a.mem_diff_range ..)
  rw [h, h0, h1, Nat.cast_one, div_one]

def trivial : Act G B := 1

open Multiplicative in
theorem h_int : (trivial G (Multiplicative ℤ)).h = Fintype.card G := by
  let a := trivial G (Multiplicative ℤ)
  have nm (x : ℤ) : a.norm (ofAdd x) = ofAdd (x • (Fintype.card G : ℤ)) := by
    rw [norm_apply]
    change ∏ _ : G, ofAdd x = _
    apply toAdd.injective
    simp [mul_comm]
  have h1 : a.h1 = 1 := relIndex_eq_one.mpr (by
    rintro x hx
    rw [MonoidHom.mem_ker, ← ofAdd_toAdd x, nm] at hx
    have : x = 1 := by simpa using hx
    rw [this]; exact one_mem _)
  have z : a.diff.ker = ⊤ := top_unique fun _ _ => a.mem_diff_ker.mpr (fun _ => rfl)
  have r : a.norm.range =
      (AddSubgroup.zmultiples (Fintype.card G : ℤ)).toSubgroup := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨toAdd y, congrArg toAdd (nm _).symm⟩
    · rintro ⟨y,h⟩
      exact ⟨_,(nm y).trans (congrArg ofAdd h)⟩
  rw [h, h1, Nat.cast_one, div_one, h0, z, relIndex_top_right, r,
    AddSubgroup.index_toSubgroup, Int.index_zmultiples, Int.natAbs_natCast]

universe u
variable {G} {I : Type u} {M : I → Type*} [∀ i, CommGroup (M i)] (v : ∀ i, Act G (M i))

def pi : Act G (∀ i, M i) where
  toFun g := MonoidHom.pi fun i => (v i g).comp (Pi.evalMonoidHom M i)
  map_one' := MonoidHom.ext (fun x => funext (fun i => (v i).one_apply (x i)))
  map_mul' g h := MonoidHom.ext (fun x => funext (fun i => (v i).mul_apply g h (x i)))

private theorem pi_good (h : ∀ i, (v i).h = 1) (h0 : ∀ i, (v i).h0 = 1) : (pi v).h = 1 := by
  have h1 (i) : (v i).h1 = 1 := by
    specialize h i
    rw [Act.h, h0, Nat.cast_one, one_div, inv_eq_one] at h
    exact_mod_cast h
  have hi (i) : (pi v).Intertwines (v i) (Pi.evalMonoidHom M i) := fun _ _ => rfl
  have z : (pi v).h0 = 1 := relIndex_eq_one.mpr (by
    intro x hx
    choose y hy using fun i => relIndex_eq_one.mp (h0 i)
      (show (v i).diff _ = 1 from (map_diff (hi i) x).symm.trans (congrFun hx i))
    exact ⟨y, funext fun i => (map_norm (hi i) y).trans (hy i)⟩)
  have o : (pi v).h1 = 1 := relIndex_eq_one.mpr (by
    intro x hx
    choose y hy using fun i => relIndex_eq_one.mp (h1 i)
      (show (v i).norm _ = 1 from (map_norm (hi i) x).symm.trans (congrFun hx i))
    exact ⟨y, funext fun i => (map_diff (hi i) y).trans (hy i)⟩)
  rw [Act.h, z, o, Nat.cast_one, div_one]

private theorem pi_step (i : I) (hi : (v i).h = 1) :
    (pi v).h = (pi (fun j : {j // j ≠ i} => v j)).h := by
  classical
  let f : M i →* ∀ j, M j := {
    toFun := Pi.mulSingle i
    map_one' := Pi.mulSingle_one _
    map_mul' := Pi.mulSingle_mul _ }
  let q := MonoidHom.pi (fun j : {j // j ≠ i} => Pi.evalMonoidHom M j)
  refine (h_exact (v i) _ (pi (fun j : {j // j ≠ i} => v j)) f q ?_
    (fun _ _ => rfl) (Pi.mulSingle_injective _) ?_ ?_ (hi ▸ one_ne_zero)).trans
      (by rw [hi, one_mul])
  · intro g x; ext j
    change Pi.mulSingle i _ j = v j g (Pi.mulSingle i _ j)
    by_cases e : j = i
    · subst j; simp
    · simp [e]
  · ext x
    constructor
    · rintro ⟨_,rfl⟩
      exact funext fun j => Pi.mulSingle_eq_of_ne j.property _
    · intro h
      refine ⟨x i, funext fun j => ?_⟩
      obtain rfl|e := eq_or_ne j i
      · simp [f]
      · exact (Pi.mulSingle_eq_of_ne e _).trans (congrFun h ⟨j,e⟩).symm
  · intro x
    exact ⟨fun j => if e : j ≠ i then x ⟨j,e⟩ else 1, funext fun j => _root_.dite_eq_left j.property⟩

theorem h_pi (h : ∀ i, (v i).h = 1)
    (h0 : {i | (v i).h0 ≠ 1}.Finite) : (pi v).h = 1 := by
  suffices ∀ S : Set I, S.Finite → ∀ (J : Type u) (f : J → I), Injective f →
      (∀ j, f j ∉ S → (v (f j)).h0 = 1) → (pi (fun j => v (f j))).h = 1 from
    this _ h0 I id injective_id (fun _ e => not_not.mp e)
  intro S hS
  induction S,hS using Set.Finite.induction_on with
  | empty =>
    exact fun J f _ hj => pi_good _ (fun _ => h _) (fun _ => hj _ (by simp))
  | @insert i S _ _ ih =>
    intro J f hf hj
    by_cases e : ∃ j, f j = i
    · obtain ⟨j,rfl⟩ := e
      rw [pi_step (fun j => v (f j)) j (h (f j))]
      exact ih _ (fun k : {k // k ≠ j} => f k) (hf.comp Subtype.val_injective)
        (fun k hk => hj k (not_or.mpr ⟨(hf.ne k.property), hk⟩))
    exact ih _ f hf fun k hk => hj k (not_or.mpr ⟨(fun he => e ⟨k,he⟩), hk⟩)

end Act
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT
