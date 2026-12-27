module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Unitor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Assoc

/-!
# Tate twists

Addition of twists comes from multiplying in common coordinates at every
geometric point. Thus tensoring with a Tate object gives an autoequivalence
on the primary part.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open CategoryTheory Modular.Auto Plate

variable {X Y : Land} {p : Nat.Primes}

namespace Tate

variable (v : X.Inv p)

/-- Identification at zero weight. -/
def rawZero : (Tate v 0).raw (U p X) :=
  raw.ofHom (fun _ => DG.id _) (fun _ f _ hs =>
    ((TGl.weight_zero (v.pull f)).mp hs).mono fun _ _ ⟨a,e⟩ => ⟨a,fun _ => (e _).symm⟩)

theorem rawZero_apply (x a) : rawZero v x a = a := by rfl

theorem closed_rawZero : (rawZero v).Closed 0 := raw.closed_ofHom ..

theorem bij_rawZero : (rawZero v).Bij := fun _ => Function.bijective_id

theorem rp_rawZero (f : Y ⟶ X) : rp f (rawZero v) = rawZero (v.pull f) := by rfl

private theorem unit_sym {t : PMod p} {n} (h : Killed p n t) (r : ℤ_[p]ˣ) :
    dgCot.unit p (Udg p) (Cot.sym p n (r • (PMod.gen n : PMod p)) t) = r • t := by
  obtain ⟨k,hk⟩ := (killed_gen (p := p) (n := n)).smul r |>.multiple
  erw [hk,Cot.sym_nsmul_left killed_gen,map_nsmul,dgCot.unit_gen h]
  obtain ⟨l,rfl⟩ := h.multiple
  erw [smul_comm r,hk,smul_comm k]

variable (i j : ℤ)

private theorem passes_mul :
    Passes (boxdot p (Tate v i) (Tate v j)) (Tate v (i+j))
      (fun _ => dgCot.unit p (Udg p)) := by
  intro Y f s hs
  refine gl_map_of_realizes _ (fun _ => map_add _)
    (fun _ z => ∃ (n : ℕ) (t : PMod p), Killed p n t ∧
      z = Cot.sym p n (PMod.gen n : PMod p) t) ?_ ?_ f s hs
  · intro x P g add z
    exact dgCot.induction_unit (motive := P) z
      (fun _ _ _ h _ => g _ ⟨_,_,h,rfl⟩) add
  rintro Z g P k z _ ⟨n,t,h,rfl⟩
  obtain ⟨W,u,w,hu,rfl,σ,hσ⟩ := TFrame.exists_at (v.pull g) n z
  let ρ (a) := σ a * (σ w)⁻¹
  have fr : TFrame p n ρ := hσ.mul_const _
  have e : ρ w = 1 := mul_inv_cancel _
  have a : (Tate v i).Gl (u ≫ g) (fun y => ρ y ^ i • (PMod.gen n : PMod p)) :=
    TGl.mk fr killed_gen (fun _ => rfl)
  have b : (Tate v j).Gl (u ≫ g) (fun y => ρ y ^ j • t) :=
    TGl.mk fr h (fun _ => rfl)
  have ab := a.dot_sym b (fun _ => killed_gen.smul _) (fun _ => h.smul _)
  have out : (Tate v (i+j)).Gl (u ≫ g) (fun y =>
      dgCot.unit p (Udg p) (Cot.sym p n (ρ y ^ i • (PMod.gen n : PMod p)) (ρ y ^ j • t))) := by
    erw [gl_Tate]
    refine TGl.mk fr h (fun y => ?_)
    rw [zpow_add,mul_smul]
    exact unit_sym (h.smul _) _
  simpa only [e, one_zpow, one_smul] using! k u hu _ ⟨ab,out⟩ w

/-- Addition of weights. -/
def rawMul : (boxdot p (Tate v i) (Tate v j)).raw (Tate v (i+j)) :=
  raw.ofHom (fun _ => dgCot.unit p (Udg p)) (passes_mul v i j)

theorem rawMul_apply (x z) : rawMul v i j x z = dgCot.unit p (Udg p) z := by rfl

theorem closed_rawMul : (rawMul v i j).Closed 0 :=
  raw.closed_ofHom ..

theorem bij_rawMul : (rawMul v i j).Bij :=
  fun _ => ⟨dgCot.unit_injective,fun t => dgCot.mem_range_unit.mpr (primary_pmod t)⟩

theorem rp_rawMul (f : Y ⟶ X) : rp f (rawMul v i j) = rawMul (v.pull f) i j := by rfl

instance : IsIso (dcl (rawZero v)) :=
  ((closed_rawZero v).qi_of_bij (bij_rawZero v)).iso

instance : IsIso (dcl (rawMul v i j)) :=
  ((closed_rawMul ..).qi_of_bij (bij_rawMul v i j)).iso

instance : IsIso (fromRaw p (Tate v i) (Tate v j)) :=
  isIso_fromRaw p (isDivisible_Tate v i) (isDivisible_Tate v j)

def mul : Tate v i ⊙[p] Tate v j ⟶ Tate v (i+j) :=
  inv (fromRaw p (Tate v i) (Tate v j)) ≫ dcl (rawMul v i j)

instance : IsIso (mul v i j) := by unfold mul; infer_instance

@[simp] theorem deg_mul : Deg 0 (mul v i j) :=
  (deg_fromRaw ..).inv₀.compR (closed_rawMul ..).deg_dcl

@[reassoc] theorem fromRaw_mul :
    fromRaw p (Tate v i) (Tate v j) ≫ mul v i j =
      dcl (rawMul v i j) := by simp [mul]

@[simp] theorem pb_mul (f : Y ⟶ X) : pb f (mul v i j) = mul (v.pull f) i j := by
  erw [← cancel_epi (pb f (fromRaw p (Tate v i) (Tate v j))), ← pb_comp,
    fromRaw_mul, pb_fromRaw, fromRaw_mul,pb_dcl _ (closed_rawMul ..).cyc,rp_rawMul]

def toUnit (h : i = 0) : Tate v i ⟶ U p X :=
  eqToHom (congrArg (Tate v) h) ≫ dcl (rawZero v)

instance (h : i = 0) : IsIso (toUnit v i h) := by unfold toUnit; infer_instance

@[simp] theorem deg_toUnit (h : i = 0) : Deg 0 (toUnit v i h) :=
  (deg_eqToHom _).compR (closed_rawZero _).deg_dcl

@[simp] theorem pb_toUnit (f : Y ⟶ X) (h : i = 0) :
    pb f (toUnit v i h) = toUnit (v.pull f) i h := by
  subst i
  simp only [toUnit,eqToHom_refl,Category.id_comp]
  rw [pb_dcl _ (closed_rawZero v).cyc,rp_rawZero]

end Tate

/-- Twist by a Tate object. On arrows use `Tate v i ◁[p] ...`. -/
abbrev twist (v : X.Inv p) (i : ℤ) (A : Box X) := Tate v i ⊙[p] A

variable (v : X.Inv p) (i j : ℤ) (A : Box X)

theorem pull_twist (f : Y ⟶ X) :
    pull f (twist v i A) = twist (v.pull f) i (pull f A) := rfl

theorem primary_twist : Primary p (twist v i A) := primary_tensor p _ _

def twistAdd : twist v i (twist v j A) ⟶ twist v (i+j) A :=
  inv (associator p (Tate v i) (Tate v j) A) ≫ Tate.mul v i j ▷[p] A

instance : IsIso (twistAdd v i j A) := by unfold twistAdd; infer_instance
@[simp] theorem deg_twistAdd : Deg 0 (twistAdd v i j A) :=
  deg_associator.inv₀.compR ((Tate.deg_mul ..).whiskerRight p A)

@[simp] theorem pb_twistAdd (f : Y ⟶ X) :
    pb f (twistAdd v i j A) = twistAdd (v.pull f) i j (pull f A) := by
  simp only [twistAdd,pb_comp,pb_inv,pb_associator,pb_whiskerRight,Tate.pb_mul]
  rfl

variable {A} in
@[reassoc] theorem twistAdd_natural {B} (s : A ⟶ B) :
    Tate v i ◁[p] Tate v j ◁[p] s ≫ twistAdd v i j B =
      twistAdd v i j A ≫ Tate v (i+j) ◁[p] s := by
  unfold twistAdd
  rw [← cancel_epi (associator p (Tate v i) (Tate v j) A),
    ← associator_natural_right_assoc]
  simp [exchange_left (Tate.deg_mul v i j)]

def untwist (h : i = 0) : twist v i A ⟶ A :=
  Tate.toUnit v i h ▷[p] A ≫ leftUnitor p A

@[simp] theorem deg_untwist (h : i = 0) : Deg 0 (untwist v i A h) :=
  ((Tate.deg_toUnit v i h).whiskerRight p _).compR deg_leftUnitor

@[simp] theorem pb_untwist (f : Y ⟶ X) (h : i = 0) :
    pb f (untwist v i A h) = untwist (v.pull f) i (pull f A) h := by
  simp [untwist]
  rfl

variable {A}

theorem isIso_untwist (h : i = 0) (a : Primary p A) :
    IsIso (untwist v i A h) := by
  have := isIso_leftUnitor a
  unfold untwist
  infer_instance

@[reassoc] theorem untwist_natural (h : i = 0) {B} (s : A ⟶ B) :
    Tate v i ◁[p] s ≫ untwist v i B h = untwist v i A h ≫ s := by
  simp [untwist, ← leftUnitor_natural, exchange_left_assoc (Tate.deg_toUnit v i h)]

variable (A) in
/-- Undo a twist. -/
def detwist : twist v (-i) (twist v i A) ⟶ A :=
  twistAdd v (-i) i A ≫ untwist v (-i+i) A (neg_add_cancel i)

@[simp] theorem deg_detwist : Deg 0 (detwist v i A) :=
  (deg_twistAdd ..).compR (deg_untwist ..)

@[simp] theorem pb_detwist (f : Y ⟶ X) :
    pb f (detwist v i A) = detwist (v.pull f) i (pull f A) := by
  simp [detwist]

theorem isIso_detwist (a : Primary p A) :
    IsIso (detwist v i A) := by
  have := isIso_untwist v _ (neg_add_cancel i) a
  unfold detwist; infer_instance

variable {B : Box X}

@[reassoc] theorem detwist_natural (s : A ⟶ B) :
    Tate v (-i) ◁[p] Tate v i ◁[p] s ≫ detwist v i B =
      detwist v i A ≫ s := by
  simp [detwist,twistAdd_natural_assoc,untwist_natural]

theorem twist_injective (a : Primary p A) :
    Function.Injective (whiskerLeft (B := A) (B' := B) p (Tate v i)) := by
  have := isIso_detwist v i a
  intro s t h
  rw [← cancel_epi (detwist v i A), ← detwist_natural, ← detwist_natural,h]

theorem twist_bijective (a : Primary p A) (b : Primary p B) :
    Function.Bijective (whiskerLeft (B := A) (B' := B) p (Tate v i)) := by
  have := isIso_detwist v i a
  have := isIso_detwist v i b
  refine ⟨twist_injective v i a,fun s => ?_⟩
  let t : A ⟶ B := inv (detwist v i A) ≫ Tate v (-i) ◁[p] s ≫ detwist v i B
  refine ⟨t, twist_injective v (-i) (primary_twist v i A) ?_⟩
  rw [← cancel_mono (detwist v i B), detwist_natural]
  simp [t]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
