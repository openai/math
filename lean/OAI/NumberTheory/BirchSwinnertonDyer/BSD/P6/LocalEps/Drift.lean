module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Box.Boxes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ticket
import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Function Module

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℚ_[p] X]
  [IsUltrametricDist X] [CompleteSpace X]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℚ_[p] Y]
  [IsUltrametricDist Y] [CompleteSpace Y]
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℚ_[p] Z]
  [IsUltrametricDist Z] [CompleteSpace Z]

lemma split_surj (f : X →L[ℚ_[p]] Y) (v : Surjective f) :
    ∃ g : Y →L[ℚ_[p]] X, RightInverse g f := by
  obtain ⟨d,hd,h⟩ := f.exists_preimage_norm_le v
  obtain ⟨l,e,-⟩ := exists_lift p (.id _ _) f d hd.le h 2 (by norm_num)
  exact ⟨l,e⟩

variable (R : Type) [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R]

namespace Box

lemma right_surj (f : X →L[ℚ_[p]] Y) (v : Surjective f) : Surjective (right p R f) := by
  obtain ⟨g,e⟩ := split_surj f v
  exact fun y => ⟨_, right_left p R e y⟩

lemma right_inj (f : X →L[ℚ_[p]] Y) (i : Injective f) : Injective (right p R f) := by
  intro x y h
  refine ext_probe p fun d => i ?_
  rw [←probe_right,←probe_right,h]

lemma right_bij (f : X →L[ℚ_[p]] Y) (h : Bijective f) : Bijective (right p R f) :=
  ⟨right_inj R _ h.1,right_surj R _ h.2⟩

lemma right_exact (f : X →L[ℚ_[p]] Y) (g : Y →L[ℚ_[p]] Z) (e : Exact f g) :
    Exact (right p R f) (right p R g) := by
  let j : LinearMap.ker g.toLinearMap →L[ℚ_[p]] Y := Submodule.subtypeL _
  let f' : X →L[ℚ_[p]] LinearMap.ker g.toLinearMap :=
    f.codRestrict _ (fun x => (e _).mpr ⟨x,rfl⟩)
  have v : Surjective f' := fun y =>
    ((e y.val).mp y.property).imp fun _ h => Subtype.ext h
  have : CompleteSpace (LinearMap.ker g.toLinearMap) := g.isClosed_ker.completeSpace_coe
  intro y
  constructor
  · intro h
    have low d : probe p d y ∈ Set.range j := by
      have eq : g (probe p d y) = 0 := by rw [←probe_right,h,map_zero]
      exact ⟨⟨_,eq⟩,rfl⟩
    obtain ⟨z,rfl⟩ := right_preserve_mem p R j (fun _ => rfl) y low
    obtain ⟨x,rfl⟩ := right_surj R f' v z
    refine ⟨x,ext_probe p fun d => ?_⟩
    rw [probe_right,probe_right,probe_right]; rfl
  · rintro ⟨x,rfl⟩
    refine ext_probe p fun d => ?_
    rw [probe_right,probe_right,map_zero,e _]
    exact ⟨_,rfl⟩

lemma basis [CompleteSpace R] {ι : Type} [Fintype ι] (b : Basis ι ℚ_[p] X) :
    ∃ b' : Basis ι R (Box R X), ∀ i, b' i = tmul 1 (b i) := by
  classical
  let e := b.equivFun.symm
  let f : (ι → ℚ_[p]) →L[ℚ_[p]] X :=
    ⟨e.toLinearMap,e.toLinearMap.continuous_of_finiteDimensional⟩
  let g := (right p R f).comp (fromPi p R ι)
  have i : Injective (fromPi p R ι) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [← norm_eq_zero, ← norm_fromPi p R,hx,norm_zero]
  have bij : Bijective g := (right_bij R f e.bijective).comp ⟨i,fromPi_surjective p R ι⟩
  refine ⟨(Pi.basisFun R ι).map (LinearEquiv.ofBijective g.toLinearMap bij), fun j => ?_⟩
  rw [Basis.map_apply,Pi.basisFun_apply]
  change right p R f (fromPi p R ι (Pi.single j 1)) = _
  rw [fromPi_apply,Finset.sum_eq_single j,Pi.single_eq_same,right_tmul]
  · congr 1
    change b.equivFun.symm _ = _
    simp
  · intro i _ ne
    rw [Pi.single_eq_of_ne ne, zero_tmul]
  · simp

end Box

open Box

variable {R}

/-- The vertical operator. -/
def drift (v : R) (s : X →L[ℚ_[p]] X) : End R (Box R X) :=
  v • (right p R s).toLinearMap - 1

namespace Drift

variable {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {s : X →L[ℚ_[p]] X} {t : Y →L[ℚ_[p]] Y} {u : Z →L[ℚ_[p]] Z} {v : R}

omit [IsUltrametricDist X] [CompleteSpace X] [IsUltrametricDist Y] [CompleteSpace Y] in
lemma map (f : X →L[ℚ_[p]] Y) (e : ∀ x, f (s x) = t (f x)) (x) :
    right p R f (drift v s x) = drift v t (right p R f x) := by
  change right p R f (v • right p R s x - x) = _
  rw [map_sub,map_smul,right_square p e]
  rfl

lemma glue (f : X →L[ℚ_[p]] Y) (g : Y →L[ℚ_[p]] Z)
    (i : Injective f) (e : Exact f g) (q : Surjective g)
    (st : ∀ x, f (s x) = t (f x))
    (tu : ∀ y, g (t y) = u (g y))
    (r : R) (left : Bijective (fun a : A => r • a))
    (right : ∀ b : B, r • b = 0)
    (hs : Ticket (drift v s) A) (hu : Ticket (drift v u) B) :
    Ticket (drift v t) (A × B) := by
  exact hs.glue hu (Box.right p R f).toLinearMap (Box.right p R g).toLinearMap
    (right_inj R _ i) (right_exact R _ _ e) (right_surj R _ q) (map f st) (map g tu)
    r left right

lemma peel (f : X →L[ℚ_[p]] Y) (g : Y →L[ℚ_[p]] Z)
    (i : Injective f) (e : Exact f g) (q : Surjective g)
    (st : ∀ x, f (s x) = t (f x))
    (tu : ∀ y, g (t y) = u (g y))
    (hs : Bijective (drift v s)) (hu : Ticket (drift v u) A) :
    Ticket (drift v t) A := by
  refine hu.pull (right p R g).toLinearMap (right_surj R _ q) (map g tu) ?_ ?_
  · intro y gy
    obtain ⟨x,rfl⟩ := (right_exact R _ _ e _).mp gy
    rw [←map f st]
    intro hx
    have h : x = 0 := hs.1 (right_inj R _ i (by rw [hx,map_zero,map_zero]))
    rw [h,map_zero]
  · intro y gy
    obtain ⟨x,rfl⟩ := (right_exact R _ _ e _).mp gy
    obtain ⟨z,rfl⟩ := hs.2 x
    exact ⟨_,(map f st z).symm⟩

lemma via (f : X →L[ℚ_[p]] Y) (i : Bijective f)
    (st : ∀ x, f (s x) = t (f x))
    (ht : Ticket (drift v t) A) : Ticket (drift v s) A :=
  ht.via (right p R f).toLinearMap (right_bij R _ i) (map f st)

omit [IsUltrametricDist X] [CompleteSpace X] in
lemma scaled (s : X →L[ℚ_[p]] X) (v : R) (a : ℚ_[p]) :
    drift v (a • s) = drift (v * algebraMap ℚ_[p] _ a) s := by
  ext x
  change v • right p R _ x - x = (v * _) • right p R s x - x
  rw [mul_smul]
  congr 2
  induction x using Box.induction with
  | add x y hx hy => rw [map_add,map_add,smul_add,hx,hy]
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | tmul r y =>
    rw [right_tmul,right_tmul,smul_t,smul_eq_mul,←Algebra.smul_def]
    change tmul _ (a • s y) = _
    rw [tmul_smul_right,tmul_smul_left]

lemma rational {M : Type} [AddCommGroup M] [Module ℚ_[p] M]
    (s : X →L[ℚ_[p]] X)
    (h : Ticket (drift (1:ℚ_[p]) s) M) :
    Ticket (s.toLinearMap - (1 : End ℚ_[p] X)) M := by
  let f : X →L[ℚ_[p]] Box ℚ_[p] X := single p
  refine h.via f.toLinearMap (single_bij p) fun x => ?_
  change f (s x - x) = (1:ℚ_[p]) • right p ℚ_[p] s (f x) - f x
  rw [map_sub]
  simp [f]

private lemma perturb {E S : Type} [CommRing S] [NormedAddCommGroup E] [CompleteSpace E]
    [Module S E] (s t : End S E) (bij : Bijective s)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a*b < 1)
    (bs : ∀ x, ‖x‖ ≤ a * ‖s x‖)
    (diff : ∀ x, ‖s x - t x‖ ≤ b * ‖x‖) :
    Bijective t := by
  rw [bijective_iff_existsUnique]
  intro y
  let e := LinearEquiv.ofBijective s bij
  let f := fun x => e.symm (y + (s x - t x))
  have c : ContractingWith ⟨a*b,mul_nonneg ha hb⟩ f := by
    refine ⟨h,LipschitzWith.of_dist_le_mul fun x z => ?_⟩
    rw [dist_eq_norm,dist_eq_norm]
    refine (bs _).trans ?_
    change a * ‖e (e.symm _ - e.symm _)‖ ≤ a*b * _
    rw [map_sub,e.apply_symm_apply,e.apply_symm_apply,add_sub_add_left_eq_sub,
      sub_sub_sub_comm,← map_sub,← map_sub,mul_assoc]
    exact mul_le_mul_of_nonneg_left (diff _) ha
  have iff (x) : IsFixedPt f x ↔ t x = y := by
    change e.symm _ = x ↔ _
    rw [←e.injective.eq_iff,e.apply_symm_apply]
    change _ = s x ↔ _
    rw [add_comm,sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj, eq_comm]
  exact ⟨_,(iff _).mp c.fixedPoint_isFixedPt,
    fun x hx => c.fixedPoint_unique ((iff _).mpr hx)⟩

lemma invert (k : ℕ) (s : X →L[ℚ_[p]] X) (v : R)
    (bij : Bijective ⇑(s^k - 1))
    (a : ℝ) (ha : 0 ≤ a)
    (bs : ∀ x, ‖x‖ ≤ a * ‖(s^k - 1) x‖)
    (weak : ∀ x, ‖(s^k) x‖ ≤ ‖x‖)
    (small : a * ‖v^k - 1‖ < 1) :
    Bijective (drift v s) := by
  let t := v • (right p R s).toLinearMap
  have pow (n : ℕ) (x) : (t^n) x = v^n • right p R (s^n) x := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero,pow_zero,pow_zero,one_smul]
      refine ext_probe p fun d => ?_
      rw [probe_right]
      rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',pow_succ',End.mul_apply,ih]
      change v • right p R s _ = _
      rw [map_smul,mul_smul]
      congr 2
      refine ext_probe p fun d => ?_
      rw [probe_right,probe_right,probe_right]
      rfl
  have big : Bijective ⇑(t^k - 1) := by
    refine perturb (Box.right p R (s^k - 1)).toLinearMap _ (right_bij R _ bij) a _
      ha (norm_nonneg _) small (le_map p _ ha bs) ?_
    intro x
    have lin : right p R (s^k - 1) x = right p R (s^k) x - x := by
      refine ext_probe p fun d => ?_
      rw [probe_right,map_sub,probe_right]
      rfl
    change ‖right p R _ x - ((t ^ k) x - x)‖ ≤ _
    have e (z : Box R X) : v^k • z - z = (v^k - 1) • z := by rw [sub_smul,one_smul]
    rw [lin,pow, sub_sub_sub_cancel_right,norm_sub_rev,e]
    exact (norm_smul_le ..).trans (mul_le_mul_of_nonneg_left (right_shrink p R _ weak _) (norm_nonneg _))
  let h := ∑ i ∈ Finset.range k, t^i
  have e : t^k - 1 = h * drift v s := (geom_sum_mul t k).symm
  have e' : t^k - 1 = drift v s * h := (mul_geom_sum t k).symm
  refine ⟨fun x y he => big.1 ?_, fun y => ?_⟩
  · rw [e,End.mul_apply,End.mul_apply,he]
  · obtain ⟨x,rfl⟩ := big.2 y
    rw [e',End.mul_apply]
    exact ⟨_,rfl⟩

end Drift
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
