module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Loom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Finial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Kite

/-!
# Balcony: label tower and its parameters
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop

open Filter BSD.Common Hodge

variable {p : Nat.Primes}
namespace Willow

open Esis Polar Edge

variable {Φ : Sea p ≃+* ℂ} {s : Stair p} {a j : ℕ} {J : Subgroup (Zephyr p)}

lemma windth (s : Stair p) (a j) : p.val ^ j ∣ s.D (a+j) := by
  rw [s.add]; exact dvd_mul_left ..

lemma full_width (s : Stair p) (a j) : p.val ^ plies p (s.D a) j ∣ s.D (a+j) := by
  rw [s.add]; exact plies_dvd ..

lemma stalk (s : Stair p) (a j) : s.D a ∣ s.D (a+j) := s.step (Nat.le_add_right ..)

lemma twig (s : Stair p) (a j) : s.D (a+j) ∣ s.D (a+(j+1)) :=
  s.step (Nat.le_succ _)

/-- Evaluation at the j-th root of S. -/
abbrev sip (j : ℕ) : Rift p →ₐ[Cp p] Sea p :=
  Rift.pour (NeZero.pos _) (bud_pow j (Sea.S p))

lemma sip_zero (x : Rift p) : sip 0 x = algebraMap _ (Sea p) x := by
  rw [← Rift.pour_pull (NeZero.pos _) (bud_pow 0 (Sea.S p))]
  congr 1
  exact (Rift.pull_one x).symm

lemma sip_pull (x : Rift p) :
    sip (j+1) (Rift.pull (NeZero.pos p.val) x) = sip j x := by
  exact Rift.pour_comp _ _ _ _ (pow_succ' p.val j) _ (bud_succ ..) x


open BSD.Modular hiding Cp
open GF

lemma zeta_tooth (Φ : Sea p ≃+* ℂ) {L : ℕ} [NeZero L] (u : ZMod L) :
    algebraMap _ (Sea p) (zeta Φ u) = tooth Φ u := by
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective u
  apply Φ.injective
  rw [tooth, RingEquiv.apply_symm_apply,ZMod.stdAddChar_coe]
  change thru Φ _ = _
  rw [thru_zeta,root_int,qp,Function.Periodic.qParam]
  push_cast; rfl

lemma finial_mist (Φ : Sea p ≃+* ℂ) (J : Subgroup (Zephyr p))
    {L N : ℕ} [NeZero L] (d : N ∣ L) {t : Sea p} (ht : t ^ N = Sea.S p) :
    ∀ᶠ g : J in mist J, finial Φ d ht g = 1 := by
  let f := fun u : ZMod L => tooth Φ u * t
  have h : ∀ᶠ g in mist J, g • t = t := by
    apply mist_fixed (Set.finite_range f)
    refine .of_forall fun g => ⟨gustTag Φ d ht g, ?_⟩
    rw [show g • t = g.val • t from rfl, gustTag_spec Φ d ht, zeta_tooth]
  filter_upwards [h,mist_res J] with g hg hr
  have c : (cyc L (tempest Φ g)).val = 1 := by
    apply zeta_injective Φ
    rw [← one_mul (cyc L (tempest Φ g)).val,← zeta_smul,hr,one_smul]

  have u : gustTag Φ d ht g = 0 := by
    apply tooth_injective Φ
    apply mul_right_cancel₀ (base_ne (neat d) ht)
    rw [tooth_zero, one_mul, ← zeta_tooth, ← gustTag_spec]
    exact hg
  apply Units.ext
  rw [finial_val,c,u]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

structure Balcony (Φ : Sea p ≃+* ℂ) (s : Stair p) (a : ℕ) (J : Subgroup (Zephyr p)) where
  M : Label (s.D a)
  fixed (g : J) : finial Φ (one_dvd (s.D a)) (pow_one (Sea.S p)) g = 1

namespace Balcony

@[ext]
structure I (B : Balcony Φ s a J) (j : ℕ) where
  val : Label (s.D (a+j))
  base : redLabel (stalk s a j) val = B.M

variable {B : Balcony Φ s a J}

lemma bottom (i : B.I 0) : i.val = B.M :=
  (redLabel_self i.val).symm.trans i.base

instance : Unique (B.I 0) where
  default := ⟨B.M,redLabel_self _⟩
  uniq i := I.ext (bottom i)

instance : Finite (B.I j) :=
  Finite.of_injective I.val (fun _ _ => I.ext)


local notation "f" => finial Φ (windth s a j) (bud_pow j (Sea.S p))

instance : SMul J (B.I j) where
  smul g i := ⟨i.val * f g, by
    rw [map_mul, i.base, finial_reduce Φ (one_dvd _) _ _
      ((s.add ..).trans (mul_comm ..)) (pow_one _) _ (bud_pow ..), B.fixed, mul_one]⟩

lemma smul_val (g : J) (i : B.I j) : (g • i).val = i.val * f g := rfl

instance : MulAction J (B.I j) where
  one_smul i := by
    have u : f 1 = 1 := by
      apply mul_left_cancel (a := f 1)
      rw [← finial_mul,mul_one,mul_one]
    apply I.ext
    rw [smul_val,OneMemClass.coe_one,u,mul_one]
  mul_smul g h i := by
    apply I.ext
    rw [smul_val,smul_val,smul_val,MulMemClass.coe_mul,finial_mul,mul_assoc]

lemma near (i : B.I j) : ∀ᶠ g in mist J, g • i = i := by
  filter_upwards [finial_mist Φ J (windth s a j) (bud_pow j (Sea.S p))] with g hg
  exact I.ext (by rw [smul_val,hg,mul_one])

lemma stabilizer {g : J} {i : B.I j} (h : g • i = i) :
    (∀ x : Sea p, x ^ (s.D a * p.val ^ j) = 1 → g • x = x) ∧
      (∀ x : Sea p, x ^ (p.val ^ j) = Sea.S p → g • x = x) := by
  have u : f g = 1 := by apply mul_left_cancel (a := i.val); rw [← smul_val,h,mul_one]
  rw [← s.add]
  exact fixed_of_finial Φ _ _ _ u


def lower (i : B.I (j+1)) : B.I j :=
  ⟨redLabel (twig s a j) i.val, by rw [redLabel_redLabel,i.base]⟩

lemma lower_smul (g : J) (i : B.I (j+1)) : lower (g • i) = g • lower i := by
  apply I.ext
  rw [smul_val]
  dsimp only [lower]
  rw [smul_val, map_mul]
  apply congrArg (redLabel (twig s a j) i.val * ·)
  exact finial_reduce Φ (windth s a j) (windth s a (j+1)) (twig s a j)
    ((s.succ _).trans (mul_comm ..)) (bud_pow j _) (bud_pow (j+1) _) (bud_succ ..) g

/-- One further step over a label does not depend on which balcony we started in. -/
def next (i : B.I j) :
    {k : B.I (j+1) // lower k = i} ≃
    {y : Label (s.D (a+(j+1))) // redLabel (twig s a j) y = i.val} where
  toFun k := ⟨k.1.val, congrArg I.val k.2⟩
  invFun y := ⟨⟨y.val,by rw [← redLabel_redLabel (stalk s a j) (twig s a j),y.property,i.base]⟩,
    I.ext y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ## Roots and orientation -/

local notation "L" => s.D (a+j)
local notation "N" => (p.val ^ plies p (s.D a) j)

def z (i : B.I j) : Sea p := tooth Φ i.val.val.det

def orient (i : B.I j) : (ZMod N)ˣ :=
  ZMod.unitsMap (full_width s a j) (Matrix.GeneralLinearGroup.det i.val)

def ink (i : B.I j) : ZMod N := ((orient i)⁻¹).val

lemma orient_def (i : B.I j) :
    (orient i).val = ZMod.castHom (full_width s a j) _ i.val.val.det := rfl


lemma primitive (i : B.I j) : IsPrimitiveRoot (z i) (s.D a * p.val ^ j) := by
  rw [← s.add]
  refine ⟨tooth_pow ..,fun m h => ?_⟩
  rw [z, ← tooth_natCast_mul, ← tooth_zero (K:=L) Φ, (tooth_injective Φ).eq_iff] at h
  apply (CharP.cast_eq_zero_iff (ZMod L) L m).mp
  apply (Matrix.GeneralLinearGroup.det i.val).isUnit.mul_right_cancel
  rw [zero_mul]
  exact h

lemma smul_z (g : J) (i : B.I j) : g • z i = z (g • i) := by
  rw [z,z,← zeta_tooth,← zeta_tooth,smul_val, Units.val_mul, Matrix.det_mul]
  rw [show g • _ = g.val • _ from rfl,g.val.smul_cp,zeta_smul,finial_val]
  simp [Matrix.det_fin_two]

lemma ink_spec (i : B.I j) :
    (z i ^ ((s.D a * p.val ^ j) / N)) ^ (ink i).val =
      tooth Φ (1 : ZMod N) := by
  rw [← s.add,z,← tooth_cast Φ (full_width ..),← orient_def, ← tooth_mul,ink]
  simp

lemma ink_shift (ℓ : ℕ) {i y : B.I j} (h : (orient y).val = ℓ * (orient i).val) :
    ink i = ℓ * ink y := by
  apply (orient i).isUnit.mul_right_cancel
  rw [mul_right_comm,← h,ink,ink]
  simp


def clock (P : Tile L) (i : B.I j) : Sea p := sip j (mon Φ (display i.val P))

def pitch (P : Tile L) (i : B.I j) : ℕ := ((display i.val P) 0).val

lemma clocks (P : Tile L) : Strings J (clock (B:=B) P) where
  ne i := ((isUnit_mon Φ _).map (sip j)).ne_zero
  smul g i := by
    rw [clock,clock,smul_val,display_mul]
    exact smul_pour_mon Φ (windth ..) (bud_pow ..) _ _

lemma pitch_smul (P : Tile L) (g : J) (i : B.I j) :
    pitch P (g • i) = pitch P i := by
  rw [pitch,pitch,smul_val,display_mul,display_finial_zero]

lemma clock_eq (P : Tile L) (i : B.I j) :
    clock P i = tooth Φ ((display i.val P) 1) * bud j (Sea.S p) ^ pitch P i := by
  rw [clock,sip,mon,map_mul,AlgHom.commutes,zeta_tooth,map_pow,Rift.pour_X,pitch]

lemma slope (P : Tile L) (i : B.I j) :
    clock P i ^ (s.D a * p.val ^ j) = (Sea.S p ^ s.D a) ^ pitch P i := by
  rw [clock_eq,mul_pow, ← s.add, tooth_pow,one_mul,pow_right_comm,s.add,pow_mul',bud_pow]


lemma clocks_box (P Q : Tile L) (i : B.I j) :
    clock Q i ^ pitch P i / clock P i ^ pitch Q i =
      tooth Φ (box (display i.val P) (display i.val Q)) := by
  rw [clock_eq,clock_eq,mul_pow,mul_pow,pow_right_comm (bud j (Sea.S p)),
    mul_div_mul_right _ _ (pow_ne_zero _ (pow_ne_zero _ (bud_ne _ Sea.S_ne_zero))),
    pitch,pitch,← tooth_mul,← tooth_mul,← tooth_sub]
  unfold box
  congr 1
  ring

variable {r : Tail s} (k : Kite r)

-- The stronger p-primary orientation follows by going high enough in the tower.
lemma P_full :
    redTile (full_width s a j) (k.P (a+j)) = ![1,0] := by
  let h := plies p (s.D a) j
  rw [← k.P_down (Nat.le_add_right _ h), redTile_redTile]
  apply k.P_red
  exact pow_dvd_pow _ ((Nat.le_add_left h (a+j)).trans (Nat.le_succ _))

local notation "left" => k.P (a+j)
local notation "right" => s.Q (a+j)

lemma box_orient (i : B.I j) :
    ZMod.castHom (full_width s a j) _ (box (display i.val left) (display i.val right)) =
      (orient i).val := by
  rw [display_def,display_def,box_vecMul,map_mul,redTile_box,P_full,s.Q_red,orient_def]
  simp [box]

lemma det (i : B.I j) :
    (clock right i ^ pitch left i / clock left i ^ pitch right i) ^ ((s.D a * p.val ^ j) / N) =
      z i ^ ((s.D a * p.val ^ j) / N) := by
  rw [clocks_box,z,← s.add,← tooth_cast Φ (full_width ..),← tooth_cast Φ (full_width ..),
    box_orient,orient_def]


lemma ink_shift_pair {i y : B.I j} (n m : ℕ)
    (h : spot y.val left = n • spot i.val left)
    (g : spot y.val right = m • spot i.val right) :
    ink i = ((n*m : ℕ) : ZMod N) * ink y := by
  have h' : display y.val left = n • display i.val left := mark_injective _ (by
    rw [map_nsmul]; exact h)
  have g' : display y.val right = m • display i.val right := mark_injective _ (by
    rw [map_nsmul]; exact g)
  apply ink_shift
  rw [← box_orient k, ← box_orient k, h', g',
    ← map_natCast (ZMod.castHom (full_width s a j) (ZMod N)), ← map_mul]
  congr 1
  simp only [box, Pi.smul_apply,nsmul_eq_mul,Nat.cast_mul]
  ring

end Balcony

end Willow
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop
