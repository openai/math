module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Brush

/-!
# Biased readings

The group of readings ("points") with an integral bias. The bias
multiplies the word coefficients by powers of an arithmetic unit,
the boost λ. On the arch side the bias simply changes pitch, by
multiples of our chosen radius 2 log λ — this absorbs many size
issues.

Group direction is arithmetic. To map leg positions into points we
read *inversely*.

The masked compact and finite labels in a point are stored separately.
This allows camera snaps to have a representative compact label
independent of finite label.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open _root_.Filter

variable (μ : Mission)

abbrev Stamp (k : ℕ) := Multiplicative ℤ × (μ.C.dye k).ker
abbrev Label := μ.C.paint.toMonoidHom.ker
abbrev Tone := Multiplicative ℝ × Label μ
abbrev Point (k : ℕ) := Stamp μ k × Tone μ

abbrev Step (k : ℕ) := TimeGroup (μ.C.G k)
abbrev Masked {k} (z : Step μ k) := μ.C.paint (μ.C.blur k z).2 = 1

abbrev Face := Option μ.P.R
abbrev rank (r : Face μ) := optDim μ.P.n r
abbrev Tabloid (n : ℕ) := Matrix (Fin n) (Fin n)

abbrev boost (k) := mast μ.D 0.85 k
abbrev reach (k) := stretch μ.D 0.85 k
def radius (k) := 2 * Real.log (reach μ k)
def gain (k : ℕ) (w : ℤ) := (boost μ k ^ w).val

lemma reach_pos (k) : 0 < reach μ k := stretch_pos ..

lemma gain_add (k u w) : gain μ k (u+w) = gain μ k u * gain μ k w := by
  simp [gain,zpow_add]

lemma gain_zero (k) : gain μ k 0 = 1 := by simp [gain]

lemma gain_entry (w) : Entry (fun k => gain μ k w) :=
  Entry.zpow (mast_entry _ le_rfl) (rev_entry _ le_rfl) w

/-- Arch exponential. -/
def aura (x : ℝ) := (Real.exp x : ℂ)

lemma aura_add (x y) : aura (x+y) = aura x * aura y := by
  simp [aura,Real.exp_add]

lemma aura_zero : aura 0 = 1 := by simp [aura]

lemma aura_norm (x) : ‖aura x‖ = Real.exp x := by
  simp [aura]


lemma exp_integer (x : ℝ) (w : ℤ) :
    Real.exp (w*x) = Real.exp x ^ w := by
  cases w with
  | ofNat n => simp [Real.exp_nat_mul]
  | negSucc n =>
    change Real.exp ((-((n+1 : ℕ) : ℤ) : ℤ) * x) = _
    rw [Int.cast_neg,Int.cast_natCast,neg_mul,Real.exp_neg,Real.exp_nat_mul,zpow_negSucc]

/-- In each arch place. -/
lemma gain_map (σ : μ.D.R →+* ℂ) (k w) :
    σ (gain μ k w) = aura (w * radius μ k / 2) := by
  have h (u : μ.D.Rˣ) : σ (u ^ w).val = σ u.val ^ w := by
    cases w with
    | ofNat n => simp
    | negSucc n => simp only [zpow_negSucc,unit_map_rev,Units.val_pow_eq_pow_val,map_pow]
  rw [gain,h,radius,show _ * (2 * _) / 2 = (w : ℝ) * Real.log (reach μ k) by ring,
    aura,exp_integer,Real.exp_log (reach_pos ..),Complex.ofReal_zpow,
    boost,mast_map]

variable {μ} {k : ℕ}

abbrev bias (g : Point μ k) := g.1.1.toAdd
abbrev sealant (g : Point μ k) : μ.C.A k := g.1.2.val
abbrev theta (g : Point μ k) := g.2.1.toAdd
abbrev timbre (g : Point μ k) := g.2.2.val

lemma theta_mul (g h : Point μ k) :
    theta (g*h) = theta g + theta h := rfl

lemma theta_inv (g : Point μ k) : theta g⁻¹ = -theta g := rfl

lemma point_ext {g h : Point μ k} (a : bias g = bias h) (b : sealant g = sealant h)
    (c : theta g = theta h) (d : timbre g = timbre h) :
    g = h :=
  Prod.ext (Prod.ext a (Subtype.ext b)) (Prod.ext c (Subtype.ext d))

variable (μ)
open Classical in
def stamp {k} (b : ℤ) (a : μ.C.A k) : Stamp μ k :=
  (Multiplicative.ofAdd b, if h : μ.C.dye k a = 1 then ⟨a,h⟩ else 1)
open Classical in
def tone (x : ℝ) (l : μ.C.base.G) : Tone μ :=
  (Multiplicative.ofAdd x, if h : μ.C.paint l = 1 then ⟨l,h⟩ else 1)

/-- Biased pitch. -/
abbrev slide (b : ℤ) (z : Step μ k) :=
  -z.1.toAdd + b * radius μ k

/-- Reading. -/
def read (b : ℤ) (z : Step μ k) : Point μ k :=
  (stamp μ b (μ.C.record k z), tone μ (slide μ b z) (μ.C.blur k z).2⁻¹)

lemma theta_read (b) (z : Step μ k) : theta (read μ b z) = slide μ b z := rfl

variable {μ} {z v : Step μ k}

lemma read_sealant (h : Masked μ z) (b) :
    sealant (read μ b z) = μ.C.record k z := by
  simp only [sealant,read,stamp,dite_eq_left ((μ.C.dye_record_eq_one ..).mpr h)]

lemma read_timbre (h : Masked μ z) (b) :
    timbre (read μ b z) = (μ.C.blur k z).2⁻¹ := by
  simp [timbre,read,tone,h]

lemma Masked.mul (h : Masked μ z) (g : Masked μ v) : Masked μ (z*v) := by
  unfold Masked at *
  simp [h,g]

lemma Masked.inv (h : Masked μ z) : Masked μ z⁻¹ := by
  unfold Masked at *
  simp [h]

lemma Masked.pow (h : Masked μ z) (n : ℕ) : Masked μ (z^n) := by
  unfold Masked at *
  simp [h]

lemma read_mul (h : Masked μ z) (e : Masked μ v) (a b) :
    read μ (b+a) (z*v) = read μ b v * read μ a z := by
  refine point_ext rfl ?_ ?_ ?_
  · rw [read_sealant (h.mul e),μ.C.record_mul, ← read_sealant e b, ← read_sealant h a]
    rfl
  · rw [theta_mul]; simp [theta_read,slide]; ring
  · rw [read_timbre (h.mul e),map_mul,Prod.snd_mul,mul_inv_rev,← read_timbre e b,
      ← read_timbre h a]
    rfl

lemma read_one (μ k) : read μ (k := k) 0 1 = 1 := by
  have m : Masked μ (1 : Step μ k) := by simp [Masked]
  simpa using (read_mul m m 0 0).symm

lemma read_inv (h : Masked μ z) (b) :
    read μ (-b) z⁻¹ = (read μ b z)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← read_mul h h.inv, mul_inv_cancel, neg_add_cancel, read_one]

lemma read_pow (h : Masked μ z) (b) (n : ℕ) :
    read μ (b*n) (z^n) = read μ b z ^ n := by
  induction n with
  | zero => simp [read_one]
  | succ _ ih => rw [pow_succ',pow_succ,Nat.cast_succ,mul_add,mul_one,read_mul h (h.pow _),ih]

lemma bias_mul (g h : Point μ k) : bias (g*h) = bias g + bias h := rfl
lemma timbre_mul (g h : Point μ k) : timbre (g*h) = timbre g * timbre h := rfl
lemma sealant_mul (g h : Point μ k) : sealant (g*h) = sealant g * sealant h := rfl

abbrev gloss (g : Point μ k) : (μ.D.W k)ˣ := μ.P.F.omega k (sealant g)

def cycl : Point μ k →* Sig μ.D k where
  toFun g := (μ.D.red k (gain μ k (2*bias g)) * (gloss g).val, aura (theta g))
  map_one' := Prod.ext (by
    change μ.D.red k (gain μ k (2*0)) * (μ.P.F.omega k 1).val = 1
    simp [gain_zero]) aura_zero
  map_mul' g h := Prod.ext (by
    simp only [gloss,bias_mul,sealant_mul,mul_add,gain_add,map_mul,
      Units.val_mul,Prod.fst_mul]
    exact mul_mul_mul_comm ..) (aura_add (theta g) (theta h))

/-- Power c of the cyclotomic reading. -/
def twist (c : ℤ) : Point μ k →* Sig μ.D k :=
  let f := cycl (μ := μ) (k := k)
  -- via unit-valued power
  { toFun := fun g => ((MonoidHom.toHomUnits f g)^c).val
    map_one' := by simp
    map_mul' := by intros; rw [map_mul,mul_zpow]; rfl }


section
variable (g : Point μ k)

lemma twist_def (c) : twist c g = ((cycl.toHomUnits g)^c).val := rfl

lemma twist_zpow (c) : twist c g = cycl (g^c) := by
  rw [twist_def, ← map_zpow,MonoidHom.coe_toHomUnits]

lemma twist_zero : twist 0 g = 1 := by simp [twist_def]

lemma twist_neg (c) : twist (-c) g = twist c g⁻¹ := by
  rw [twist_zpow, twist_zpow,zpow_neg,inv_zpow]

lemma twist_add (a b) :
    twist (a+b) g = twist a g * twist b g := by
  simp [twist_def,zpow_add]

lemma twist_nat (n : ℕ) :
    twist n g = cycl g ^ n := by simp [twist_zpow]

lemma twist_arch (c) :
    (twist c g).2 = aura (c * theta g) := by
  rw [twist_zpow]
  change aura (theta (g^c)) = _
  simp [theta]

lemma twist_word (c) :
    (twist c g).1 = μ.D.red k (gain μ k (2*(c*bias g))) * (gloss g ^ c).val := by
  have b : bias (g^c) = c * bias g := by simp [bias]
  have e : sealant (g^c) = sealant g ^ c := by simp [sealant]
  rw [twist_zpow]
  simp [cycl,b,gloss,e]

end

variable (μ)

/-- Underlying tint (we adjoin the rank-one trivial representation). -/
abbrev wash : (r : Face μ) → μ.C.Tint μ.D (rank μ r)
| none => { w := 0, T := fun _ => 1, V := fun _ _ => 1 }
| some r => μ.P.τ r

variable {μ}

def wordImage (r : Face μ) : Point μ k →* Tabloid (rank μ r) (μ.D.W k) where
  toFun g := μ.D.red k (gain μ k ((wash μ r).w * bias g)) • (wash μ r).V k (sealant g)
  map_one' := by
    rw [show bias (μ := μ) (k := k) 1 = 0 by rfl,mul_zero,gain_zero,map_one,one_smul]
    cases r with
    | none => rfl
    | some r => exact (μ.valid.tint r).V_one _
  map_mul' g h := by
    have e : (wash μ r).V k (sealant g * sealant h) =
        (wash μ r).V k (sealant g) * (wash μ r).V k (sealant h) := by
      cases r with
      | none => exact (one_mul _).symm
      | some r => exact (μ.valid.tint r).V_mul _ g.1.2.property _
    rw [bias_mul,mul_add,gain_add,map_mul,sealant_mul,e,mul_smul,
      Matrix.smul_mul,Matrix.mul_smul]

def archImage (r : Face μ) : Point μ k →* Tabloid (rank μ r) ℂ where
  toFun g := aura ((wash μ r).w * theta g / 2) • (wash μ r).T (timbre g)
  map_one' := by
    rw [show theta (μ := μ) (k := k) 1 = 0 by rfl,mul_zero,zero_div,aura_zero,one_smul]
    cases r with
    | none => rfl
    | some r => exact (μ.valid.tint r).T_one
  map_mul' g h := by
    have e : (wash μ r).T (timbre g * timbre h) =
        (wash μ r).T (timbre g) * (wash μ r).T (timbre h) := by
      cases r with
      | none => exact (one_mul _).symm
      | some r => exact (μ.valid.tint r).T_mul g.2.2.property _
    rw [theta_mul,mul_add,add_div,aura_add,timbre_mul,e,mul_smul,
      Matrix.smul_mul,Matrix.mul_smul]

/-- Biased representation with values in signal matrices. -/
def plate (r : Face μ) : Point μ k →* Tabloid (rank μ r) (Sig μ.D k) where
  toFun g := Matrix.of fun i j => (wordImage r g i j,archImage r g i j)
  map_one' := by
    refine Matrix.ext fun i j => ?_
    simp [Matrix.one_apply]
    split <;> rfl
  map_mul' g h := by
    refine Matrix.ext fun i j => Prod.ext ?_ ?_ <;>
      simp [Matrix.mul_apply,Prod.fst_sum,Prod.snd_sum]

abbrev bib (D : Hub) (k) : Sig D k →+* D.W k := RingHom.fst ..
abbrev blur (D : Hub) (k) : Sig D k →+* ℂ := RingHom.snd ..

lemma plate_word (r) (g : Point μ k) :
    (plate r g).map (bib _ _) =
      μ.D.red k (gain μ k ((wash μ r).w * bias g)) • (wash μ r).V k (sealant g) := rfl

lemma plate_arch (r) (g : Point μ k) :
    (plate r g).map (blur _ _) =
      aura ((wash μ r).w * theta g / 2) • (wash μ r).T (timbre g) := rfl

lemma plate_none (g : Point μ k) : plate none g = 1 := by
  refine Matrix.ext fun i j => ?_
  simp [plate,wordImage,archImage,gain_zero,aura_zero,Matrix.one_apply]
  split <;> rfl

/-- Exponentials fit in the chamber. -/
def Chaste (x : ℕ → ℝ) := ∀ c : ℝ, home.M 0.813 (fun k => Real.exp (c * x k))

def Muted (g : ∀ k, Point μ k) := Chaste (fun k => theta (g k))

namespace Chaste

lemma constant (x) : Chaste (fun _ => x) := fun _ => .const _

lemma small {x} {b} (l : b < 0.813)
    (h : ∀ᶠ k in home.f, |x k| ≤ wave b k) : Chaste x :=
  fun c => Run.M.self.lower ((h.and (wave_gap l |c|)).mono fun _ ⟨a,d⟩ =>
    ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left a (abs_nonneg c)).trans d))⟩)

lemma neg {x} (h : Chaste x) : Chaste (fun k => -x k) :=
  fun c => by simpa using h (-c)

lemma add {x y} (h : Chaste x) (e : Chaste y) : Chaste (fun k => x k + y k) :=
  fun c => by simpa [mul_add,Real.exp_add] using (h c).mul (e c)

lemma congr {x y} (h : Chaste x) (e : x =ᶠ[home.f] y) : Chaste y :=
  fun c => (h c).congr (e.mono fun _ a => by beta_reduce; rw [a])

lemma room {x} (h : Chaste x) (c) : Room (fun k => aura (c * x k)) := by
  change home.M 0.813 _
  simp only [aura_norm]
  exact h c

end Chaste

lemma Muted.inv {g : ∀ k, Point μ k} (h : Muted g) : Muted (fun k => (g k)⁻¹) :=
  Chaste.neg h

lemma Muted.room {g : ∀ k, Point μ k} (h : Muted g) (c) :
    Room (fun k => aura (c * theta (g k))) :=
  Chaste.room h c


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
