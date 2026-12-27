module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Bit.DepthTime
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Face


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.P3.Vol BSD.Bound

namespace BSD.Depth
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    {X Y : PropCat C}

namespace ClockFace

lemma lower_val (D : ClockFace) {n : ℕ} (s : Fin n → Bool) :
    D.lower s = D.lo + D.width * Bit.val s := D.lower_eq_sum s

lemma upper_val (D : ClockFace) {n : ℕ} (s : Fin n → Bool) :
    D.upper s = D.lo + D.width * (Bit.val s + Bit.mesh n) := by
  rw [upper,lower_val,step,Bit.mesh,mul_add,← add_assoc,div_eq_mul_inv]

lemma unit_box (D : ClockFace) {n : ℕ} {s : Fin n → Bool} {r : ℝ} :
    (r - D.lo) / D.width ∈ Set.Icc (Bit.val s) (Bit.val s + Bit.mesh n) ↔
      r ∈ D.box s := by
  simp only [box,Set.mem_Icc,lower_val,upper_val,le_div_iff₀ D.width_pos,div_le_iff₀ D.width_pos,
    mul_comm _ D.width, le_sub_iff_add_le',sub_le_iff_le_add']

lemma box_frame (D : ClockFace) {n : ℕ} (s : Fin n → Bool) :
    D.box s ⊆ Set.Icc D.lo D.hi :=
  Set.Icc_subset_Icc (D.lo_le_lower s) (D.upper_le_hi s)

end ClockFace

namespace Clock

/-- A sufficiently small per-digit log loss. -/
def ε : ℝ := Real.log 2 / 16

lemma ε_pos : 0 < ε := div_pos (Real.log_pos (by norm_num)) (by norm_num)
lemma ε_lt : ε < Real.log 2 := by
  unfold ε
  linarith [Real.log_pos (show (1:ℝ)<2 from by norm_num)]

def Tame (B : Bit X) : Prop :=
  ∃ l : Label, Bit.Propagation (fun _ : Unit => 0) (fun _ => l) ε (fun _ => B)

lemma tame_of {I : Type*} {X : I → PropCat C} {B : ∀ i, Bit (X i)}
    {u : I → ℝ} {l : I → Label} (h : Bit.Propagation u l ε B) (i : I) :
    Tame (B i) := ⟨_,h.pin i⟩

end Clock

/-- Dyadic clock with controlled bits. -/
@[ext] structure Clock (X : PropCat C) where
  face : ClockFace
  bits : Bit X
  tame : Clock.Tame bits

namespace Clock

variable (x : Clock X)

def label : Label := x.tame.choose

lemma propagation : Bit.Propagation (fun _ : Unit => 0) (fun _ => x.label) ε
    (fun _ => x.bits) := x.tame.choose_spec

lemma label_a : x.label.a = 0 := x.propagation.a ()
lemma label_b : x.label.b = 0 := x.propagation.b ()

abbrev cell {n : ℕ} (s : Fin n → Bool) : X ⟶ X := x.bits.cell s

/-- Commuting picture. -/
def Sync (y : Clock X) : Prop := ∀ i j, Commute (x.bits.bit i) (y.bits.bit j)

lemma Sync.refl : x.Sync x := x.bits.commute

lemma Sync.symm {x y : Clock X} (h : x.Sync y) : y.Sync x :=
  fun _ _ => (h ..).symm

/-- Every nonempty box touches [l,h]. -/
def Touch (l h : ℝ) : Prop :=
  ∀ ⦃n : ℕ⦄ (s : Fin n → Bool), x.cell s ≠ 0 →
    ∃ r ∈ x.face.box s, r ∈ Set.Icc l h

lemma touch : x.Touch x.face.lo x.face.hi := by
  intro n s _
  have hz : x.face.lower s ∈ x.face.box s := ⟨le_rfl,(x.face.lower_lt_upper s).le⟩
  exact ⟨_,hz,x.face.box_frame s hz⟩

lemma Touch.mono {x : Clock X} {l h l' h' : ℝ} (hx : x.Touch l h)
    (hl : l' ≤ l) (hh : h ≤ h') : x.Touch l' h' := by
  intro n s hs
  obtain ⟨r,hr,hr'⟩ := hx s hs
  exact ⟨r,hr,Set.Icc_subset_Icc hl hh hr'⟩

lemma Touch.bits {x : Clock X} {l h : ℝ} (hx : x.Touch l h) :
    x.bits.Touch x.face.lo x.face.width l h := by
  intro n s hs
  obtain ⟨r,hr,hr'⟩ := hx s hs
  refine ⟨_,x.face.unit_box.mpr hr,?_⟩
  rwa [mul_div_cancel₀ _ x.face.width_pos.ne', add_sub_cancel]

/-- Constant-time clock (unit frame, zero bits). -/
def const (X : PropCat C) (r : ℝ) : Clock X where
  face := .unit r
  bits := ⟨fun _ => 0,fun _ => zero_mul _,fun _ _ => Commute.refl _⟩
  tame := ⟨.basic, ε_lt, fun _ => rfl, fun _ => rfl,
    DWt.zero (.const ..) (.const ..) (.const ..)⟩

@[simp] lemma face_const (r : ℝ) : (const X r).face = .unit r := rfl
@[simp] lemma bit_const (r : ℝ) (n : ℕ) : (const X r).bits.bit n = 0 := rfl

lemma sync_const (r : ℝ) : x.Sync (const X r) :=
  fun _ _ => Commute.zero_right _

lemma const_cell {r : ℝ} {n : ℕ} {s : Fin n → Bool} (h : (const X r).cell s ≠ 0) :
    r ∈ (const X r).face.box s := by
  refine (const X r).face.cell_box s ((const X r).face.mem_cell.mpr ⟨ClockFace.lo_mem _,?_⟩)
  intro i
  refine ((const X r).face.digit_lo i).trans ?_
  have := (const X r).bits.bit_mul_cell s i
  rw [bit_const, zero_mul] at this
  cases he : s i
  · rfl
  · exact False.elim (h (this.trans (_root_.ite_eq_left he)).symm)

lemma touch_const (r : ℝ) : (const X r).Touch r r :=
  fun _ _ h => ⟨_,const_cell h,le_rfl,le_rfl⟩

variable [Linear ℝ C] [CostLinear ℝ C]

/-- Static clock operator via the binary series. -/
def time : End X :=
  x.face.lo • 1 + x.face.width • x.bits.dtime

lemma time_asHom :
    x.time.asHom = x.face.lo • 𝟙 X + x.face.width • x.bits.dtime.asHom := rfl

lemma hasSum :
    HasSum (fun n => (x.bits.term n).asHom.mat) x.bits.dtime.asHom.mat :=
  x.propagation.hasSum ()

lemma pbound_time : PBound x.label x.time.asHom.mat :=
  ((x.propagation.id.smul_const x.face.lo).add
    (x.propagation.dtime.smul_const x.face.width)).pbound ()

lemma delayed_time : Delayed 0 x.time.asHom :=
  ⟨x.label, (), x.label_a.ge, x.pbound_time⟩

lemma time_square (y : Clock Y) {f : X ⟶ Y} (hxy : x.face = y.face)
    (hf : ∀ n, x.bits.bit n ≫ f = f ≫ y.bits.bit n) :
    x.time.asHom ≫ f = f ≫ y.time.asHom := by
  have t : x.bits.dtime.asHom ≫ f = f ≫ y.bits.dtime.asHom :=
    x.propagation.square () y.propagation () hf
  rw [time_asHom,y.time_asHom,hxy]
  simp only [Preadditive.add_comp, Linear.smul_comp, Category.id_comp, Preadditive.comp_add,
    Linear.comp_smul, Category.comp_id]
  rw [t]

lemma commute_time {f : End X} (hf : ∀ n, Commute f (x.bits.bit n)) :
    Commute f x.time :=
  x.time_square x rfl hf

lemma Sync.time {x y : Clock X} (h : x.Sync y) :
    Commute x.time y.time :=
  y.commute_time fun i => (x.commute_time (h.symm i)).symm

lemma time_of_zero (hz : ∀ n, x.bits.bit n = 0) : x.time = x.face.lo • 1 := by
  have h : x.bits.trunc 0 = x.bits := Bit.ext (funext fun i => by simp [hz])
  have hz' : x.bits.dtime = 0 := by
    rw [← h, Bit.dtime_trunc, Bit.pref_zero]
  rw [time,hz',smul_zero,add_zero]

@[simp] lemma time_const (r : ℝ) : (const X r).time = r • 1 :=
  time_of_zero _ (fun _ => rfl)

/-- Dyadic approximation. -/
def pref (n : ℕ) : End X :=
  x.face.lo • 1 + x.face.width • x.bits.pref n

lemma pref_asHom (n : ℕ) :
    (x.pref n).asHom = x.face.lo • 𝟙 X + x.face.width • (x.bits.pref n).asHom := rfl

lemma pref_mul_cell {n : ℕ} (s : Fin n → Bool) :
    x.pref n * x.bits.cell s = x.face.lower s • x.bits.cell s := by
  rw [pref,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,
    Bit.pref_mul_cell,smul_smul,← add_smul,ClockFace.lower_val]

lemma commute_pref {f : End X} (hf : ∀ n, Commute f (x.bits.bit n)) (n : ℕ) :
    Commute f (x.pref n) :=
  ((Commute.one_right f).smul_right _).add_right
    ((x.bits.commute_pref hf n).smul_right _)

open Filter Topology

lemma tendsto_pref {Z : PropCat C} (f : Y ⟶ X) (g : X ⟶ Z) :
    Tendsto (fun n => (f ≫ (x.pref n).asHom ≫ g).mat) atTop
      (𝓝 (f ≫ x.time.asHom ≫ g).mat) := by
  have h : Tendsto (fun n => (f ≫ (x.bits.pref n).asHom ≫ (x.face.width • g)).mat) atTop
      (𝓝 (f ≫ x.bits.dtime.asHom ≫ (x.face.width • g)).mat) :=
    x.propagation.tendsto_pref () _ _
  simpa only [pref_asHom,time_asHom,Preadditive.add_comp, Preadditive.comp_add,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, MatSystem.mat_add] using
    h.const_add (x.face.lo • (f ≫ g)).mat

lemma tendsto_pref_left (f : Y ⟶ X) :
    Tendsto (fun n => (f ≫ (x.pref n).asHom).mat) atTop
      (𝓝 (f ≫ x.time.asHom).mat) := by
  simpa only [Category.comp_id] using x.tendsto_pref f (𝟙 _)

lemma tendsto_pref_right (f : X ⟶ Y) :
    Tendsto (fun n => ((x.pref n).asHom ≫ f).mat) atTop
      (𝓝 (x.time.asHom ≫ f).mat) := by
  simpa only [Category.id_comp] using x.tendsto_pref (𝟙 _) f

end Clock
end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
