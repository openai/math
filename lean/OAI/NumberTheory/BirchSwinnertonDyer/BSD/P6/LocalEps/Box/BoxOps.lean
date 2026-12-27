module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Box

/-!
# Operations on completed tensors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

variable (p : Nat.Primes)

namespace Box

variable {X Y X' Y' R S : Type}

section

variable [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedAddCommGroup X'] [NormedAddCommGroup Y']

instance [NormedRing R] [IsUltrametricDist R] [Module R X] [IsBoundedSMul R X]
    [NormedRing S] [IsUltrametricDist S] [Module S X] [IsBoundedSMul S X]
    [SMul R S] [IsScalarTower R S X] : IsScalarTower R S (Box X Y) where
  smul_assoc r s := ext_cont (by fun_prop) (by fun_prop) (smul_add _) (by simp)
    (by intro x y; rw [smul_t, smul_t, smul_t, smul_assoc])

variable [NormedSpace ℚ_[p] X] [NormedSpace ℚ_[p] Y]
  [NormedSpace ℚ_[p] X'] [NormedSpace ℚ_[p] Y']

def map (f : X →L[ℚ_[p]] X') (g : Y →L[ℚ_[p]] Y') :
    Box X Y →L[ℚ_[p]] Box X' Y' :=
  lift p ((mkL p).bilinearComp f g)

@[simp] lemma map_tmul (f : X →L[ℚ_[p]] X') (g : Y →L[ℚ_[p]] Y') (x y) :
    map p f g (tmul x y) = tmul (f x) (g y) := by
  rw [map, lift_tmul]; rfl

lemma norm_map_le (f : X →L[ℚ_[p]] X') (g : Y →L[ℚ_[p]] Y') :
    ‖map p f g‖ ≤ ‖f‖ * ‖g‖ :=
  op_le p _ (by positivity) fun x y => by
    rw [map_tmul, mul_mul_mul_comm ‖f‖]
    exact (norm_tmul_le ..).trans
      (mul_le_mul (f.le_opNorm x) (g.le_opNorm y) (by positivity) (by positivity))

end

section

variable [NormedCommRing X] [NormedCommRing Y]

lemma exists_act :
    ∃ f : Box X Y → Box X Y →+ Box X Y,
      (∀ a, Continuous (f a)) ∧
      (∀ b, Continuous (fun a => f a b)) ∧
      (∀ b a a', f (a+a') b = f a b + f a' b) ∧
      (∀ x y x' y', f (tmul x y) (tmul x' y') = tmul (x*x') (y*y')) ∧
      ∀ a b, ‖f a b‖ ≤ ‖a‖ * ‖b‖ := by
  have hn (x : X) (y : Y) x' y' :
      ‖tmul (x*x') (y*y')‖ ≤ ‖x‖ * ‖y‖ * (‖x'‖ * ‖y'‖) := by
    rw [mul_mul_mul_comm]
    exact (norm_tmul_le ..).trans (mul_le_mul (norm_mul_le ..) (norm_mul_le ..)
      (by positivity) (by positivity))
  have h (x : X) (y : Y) := lift_exists (fun x' y' => tmul (x*x') (y*y'))
    (by simp [mul_add, add_tmul]) (by simp [mul_add, tmul_add])
    (c := ‖x‖ * ‖y‖) (by positivity) (hn x y)
  choose f cf ft using h
  have nf (a : Box X Y) (x : X) (y : Y) :
      ‖f x y a‖ ≤ ‖a‖ * (‖x‖ * ‖y‖) := by
    rw [mul_comm]
    exact norm_le (cf x y) (map_add _) (by positivity)
      (fun _ _ => by rw [ft]; apply hn) a
  have h (a : Box X Y) := lift_exists (fun x y => f x y a)
    (fun x y z => ext_cont (cf ..) ((cf ..).add (cf ..)) (map_add _)
      (by intros; simp [add_add_add_comm])
      (by simp [ft, add_mul, add_tmul]) a)
    (fun x y z => ext_cont (cf ..) ((cf ..).add (cf ..)) (map_add _)
      (by intros; simp [add_add_add_comm])
      (by simp [ft, add_mul, tmul_add]) a)
    (norm_nonneg a) (nf a)
  choose g cg gt using h
  have ng (a b : Box X Y) : ‖g a b‖ ≤ ‖a‖ * ‖b‖ :=
    norm_le (cg a) (map_add _) (norm_nonneg _) (by intros; rw [gt]; apply nf) b
  have ga (b a a' : Box X Y) : g (a+a') b = g a b + g a' b :=
    ext_cont (cg _) ((cg _).add (cg _)) (map_add _)
      (by intros; simp [add_add_add_comm])
      (by simp [gt]) b
  refine ⟨g, cg, fun b => ?_, ga, ?_, ng⟩
  · exact AddMonoidHomClass.continuous_of_bound
      (AddMonoidHom.mk' (fun a => g a b) (ga b)) ‖b‖
      (fun a => (ng a b).trans_eq (mul_comm ..))
  · simp [gt, ft, mul_comm]

instance : Mul (Box X Y) := ⟨fun a b => exists_act.choose a b⟩
instance : One (Box X Y) := ⟨tmul 1 1⟩

lemma one_tmul_one : tmul (1 : X) (1 : Y) = 1 := rfl

lemma tmul_mul (x : X) (y : Y) (x' : X) (y' : Y) :
    tmul x y * tmul x' y' = tmul (x*x') (y*y') :=
  exists_act.choose_spec.2.2.2.1 ..

lemma cl (a : Box X Y) : Continuous (a * ·) := exists_act.choose_spec.1 a
lemma cr (b : Box X Y) : Continuous (· * b) := exists_act.choose_spec.2.1 b


instance : NonUnitalNonAssocRing (Box X Y) where
  left_distrib a := map_add (exists_act.choose a)
  right_distrib a b c := exists_act.choose_spec.2.2.1 ..
  zero_mul a := by
    have h := exists_act.choose_spec.2.2.1 a 0 0
    simp at h
    exact h
  mul_zero a := map_zero (exists_act.choose a)

lemma comm (a b : Box X Y) : a * b = b * a :=
  ext_cont (cr _) (cl _) (fun _ _ => add_mul ..) (mul_add _)
    (fun x y => ext_cont (cl _) (cr _) (mul_add _) (fun _ _ => add_mul ..)
      (by simp [tmul_mul, mul_comm]) b) a

lemma assoc (a b c : Box X Y) : a * b * c = a * (b * c) := by
  refine ext_cont ((cr _).comp (cr _)) (cr _) (by simp [add_mul]) (by simp [add_mul]) ?_ a
  intro x y
  refine ext_cont ((cr _).comp (cl _)) ((cl _).comp (cr _))
    (by simp [mul_add, add_mul]) (by simp [mul_add, add_mul]) ?_ b
  intro x' y'
  refine ext_cont (cl _) ((cl _).comp (cl _)) (by simp [mul_add])
    (by simp [mul_add]) ?_ c
  simp [tmul_mul, mul_assoc]

lemma unit (a : Box X Y) : 1 * a = a :=
  ext_cont (cl _) continuous_id (mul_add _) (fun _ _ => rfl)
    (by rw [← one_tmul_one]; simp [tmul_mul]) a

instance : NormedCommRing (Box X Y) where
  mul_assoc := assoc
  one_mul := unit
  mul_one a := (comm _ _).trans (unit _)
  mul_comm := comm
  norm_mul_le := exists_act.choose_spec.2.2.2.2
  dist_eq := SeminormedAddGroup.dist_eq

section
variable [NormedCommRing R] [IsUltrametricDist R] [Algebra R X] [IsBoundedSMul R X]

lemma smul_eq (r : R) (a : Box X Y) : r • a = tmul (algebraMap R X r) 1 * a :=
  ext_cont (cs r) (cl _) (smul_add _) (mul_add _)
    (by simp [smul_t, tmul_mul, Algebra.smul_def]) a

instance : Algebra R (Box X Y) := Algebra.ofModule
  (fun r a b => by rw [smul_eq, smul_eq, assoc])
  (fun r a b => by rw [smul_eq, smul_eq, mul_left_comm])

lemma algebraMap_eq (r : R) :
    algebraMap R (Box X Y) r = tmul (algebraMap R X r) 1 := by
  rw [Algebra.algebraMap_eq_smul_one, smul_eq, mul_one]
end

instance [NormedField R] [IsUltrametricDist R] [NormedAlgebra R X] :
    NormedAlgebra R (Box X Y) := .mk norm_smul_le

end

section

variable [NormedAddCommGroup X] [NormedSpace ℚ_[p] X]
  [NormedAddCommGroup Y] [NormedSpace ℚ_[p] Y]
  [NormedRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R]

def single : X →L[ℚ_[p]] Box R X := mkL p 1

omit [IsUltrametricDist R] in
@[simp] lemma single_apply (x : X) :
    single (R := R) p x = tmul 1 x := rfl

lemma smul_single (r : R) (x : X) :
    r • single (R := R) p x = tmul r x := by simp [smul_t]

variable [Module R Y]

omit [NormedSpace ℚ_[p] Y] in
lemma ext_R (f g : Box R X →L[R] Y)
    (H : ∀ x, f (single p x) = g (single p x)) : f = g := by
  ext r x
  rw [← smul_single p, map_smul, map_smul, H]

variable [IsUltrametricDist Y] [CompleteSpace Y] [IsBoundedSMul R Y]

lemma exists_extend (f : X →L[ℚ_[p]] Y) :
    ∃ g : Box R X →L[R] Y, ∀ r x, g (tmul r x) = r • f x := by
  obtain ⟨g, hg⟩ := exists_clm p (fun (r : R) x => r • f x)
    (by simp [add_smul]) (by simp) (norm_nonneg f)
    (fun r x => by
      rw [mul_left_comm]
      exact (norm_smul_le ..).trans
        (mul_le_mul_of_nonneg_left (f.le_opNorm x) (norm_nonneg r)))
  refine ⟨⟨{ g with map_smul' := ?_ }, g.cont⟩, hg⟩
  intro r
  change ∀ x, g (r • x) = r • g x
  exact ext_cont (by fun_prop) (by fun_prop) (by simp) (by simp)
    (by simp [smul_t, hg, mul_smul])

@[no_expose]
def extend (f : X →L[ℚ_[p]] Y) : Box R X →L[R] Y :=
  (exists_extend (R := R) p f).choose

@[simp] lemma extend_tmul (f : X →L[ℚ_[p]] Y) (r : R) (x : X) :
    extend p f (tmul r x) = r • f x :=
  (exists_extend (R := R) p f).choose_spec ..

end

end Box
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
