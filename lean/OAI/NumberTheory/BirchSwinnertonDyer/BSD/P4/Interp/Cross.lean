module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GPencilData.GeoBaseChange

/-!
# Reading columns of one pencil with jets in another

Always normalize in the frame R=1 and use the parameter from the chosen
pencil data at the centers: U=X^e. We work with the associated formal
series and also with the matrices giving their coefficients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory

namespace BSD.P4.Interp

local notation "Ω" => AlgebraicClosure ℚ

namespace DivTable

open BSD.P2
open scoped PowerSeries

variable {T : Tower} (U S : DivTable T)
  {K : Type} [Field K] (σ : AlgebraicClosure ℚ →+* K) {n : ℕ+}

open PowerSeries

abbrev Mon (n : ℕ+) (d : ℕ) := (U.pencil n).HMon d

abbrev Gen (n : ℕ+) := (U.pencil n).Gen

abbrev sections {d : ℕ} := (U.data n).sectionsBC σ d

namespace Index

variable {U}

lemma radical (a : U.Index n) :
    (U.pencil n).tY (U.point n a.pt) = 1 ∧
    (U.pencil n).tX (U.point n a.pt) = X ^ a.mult := by
  have h : ((U.pencil n).tX (U.point n a.pt)).order = a.mult := by
    unfold pencil point
    rw [(U.data n).tX, ← LineBundle.Section.order_param, sec_order]
  have h0 : ((U.pencil n).tX (U.point n a.pt)).constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    apply coeff_of_lt_order
    rw [h]
    exact_mod_cast a.pos
  obtain ⟨e,he,⟨hy,x,hx⟩|⟨hx,-⟩⟩ := (U.isGeom n).radical (U.point n a.pt)
  · refine ⟨hy, ?_⟩
    have hx0 : x = 0 := by simpa [hx,he.ne'] using h0
    rw [hx0,map_zero,zero_add] at hx
    rw [hx,order_X_pow] at h
    rwa [← (by exact_mod_cast h : e = a.mult)]
  · simp [hx] at h0

variable (a : U.Index n) {d : ℕ}

def total : (T.line n).Total (C (R := Ω)) :=
  ⟨((U.data n).param a.pt).arc, (U.data n).frame a.pt⟩

theorem total_R : a.total.coord (T.liftSection n T.R) = 1 :=
  ((U.data n).tY a.pt).symm.trans a.radical.1

def cross : Ω⟦X⟧ := a.total.coord (S.sec n)

theorem cross_self : a.cross U = X ^ a.mult :=
  ((U.data n).tX a.pt).symm.trans a.radical.2

def gen (g : S.Gen n) : Ω⟦X⟧ := a.total.read ((S.data n).split g)

theorem gen_self (g : U.Gen n) :
    a.gen U g = (U.pencil n).tGen (U.point n a.pt) g :=
  ((U.data n).tGen a.pt g).symm

def term (m : S.Mon n d) : Ω⟦X⟧ := a.gen S m.1.gen * a.cross S ^ m.1.x

theorem term_eq (m : S.Mon n d) :
    a.term S m = a.total.read ((S.data n).basis d m) := by
  rw [GPencilData.read_basis, total_R, one_pow, mul_one]
  rfl

abbrev param := ((U.data n).param a.pt).bc σ

def ev : ((T.line n).bc σ).Total (C (R := K)) :=
  ⟨(a.param σ).arc, (U.data n).frameBC σ a.pt⟩

theorem ev_coord (s : (T.line n).Section) :
    (a.ev σ).coord (s.bc σ) = map σ (a.total.coord s) :=
  LineBundle.taylor_bc σ _ ((U.data n).frame a.pt) s

theorem ev_R : (a.ev σ).coord ((T.liftSection n T.R).bc σ) = 1 := by
  rw [ev_coord,total_R,map_one]

theorem ev_cross : (a.ev σ).coord ((S.sec n).bc σ) = map σ (a.cross S) :=
  a.ev_coord σ _

theorem ev_sec : (a.ev σ).coord ((U.sec n).bc σ) = X ^ a.mult := by
  rw [ev_cross,cross_self,map_pow,map_X]

def jet : (((T.line n).bc σ)^d).Section →ₗ[K] K⟦X⟧ :=
  (U.data n).taylorBC σ a.pt d

theorem jet_eq (s : (((T.line n).bc σ)^d).Section) :
    a.jet σ s = (a.ev σ).read s := rfl

theorem order_jet (s : (((T.line n).bc σ)^d).Section) :
    (a.jet σ s).order = s.order ((T.X n).bcPoint σ a.pt) :=
  ((U.data n).order_eq_bc σ _ s _).symm

theorem jet_bc (s : ((T.line n)^d).Section) :
    a.jet σ (s.bc σ) = map σ (a.total.read s) :=
  (U.data n).taylorBC_bc σ a.pt d s

/-- Read S-coordinates in U-jets at a. -/
def read : (S.Mon n d → K) →ₗ[K] K⟦X⟧ :=
  (a.jet σ).comp (S.sections σ).toLinearMap

theorem read_eq (z : S.Mon n d → K) :
    a.read S σ z = a.jet σ (S.sections σ z) := rfl

theorem read_apply (z : S.Mon n d → K) :
    a.read S σ z = ∑ m, z m • map σ (a.term S m) := by
  simp only [read_eq, sections, GPencilData.sectionsBC_apply,
    map_sum, map_smul, GPencilData.basisBC_apply, term_eq, jet_bc]
  rfl

theorem read_single [DecidableEq (S.Mon n d)] (m : S.Mon n d) :
    a.read S σ (Pi.single m 1) = map σ (a.term S m) := by
  simp [read_apply, Pi.single_apply]

theorem read_id (z : S.Mon n d → Ω) :
    a.read S (.id Ω) z = a.total.read ((S.data n).sections d z) := by
  change a.jet _ (S.sections _ ((RingHom.id Ω) ∘ z)) = _
  rw [sections, GPencilData.sectionsBC_map, jet_bc, map_id]
  rfl

theorem order_read_iff (z : S.Mon n d → K) (m : ℕ) :
    (m : ℕ∞) ≤ (a.read S σ z).order ↔
    (((S.pencil n).taylor (S.point n a.pt) d m).map σ).mulVec z = 0 := by
  rw [read_eq, order_jet]
  exact (S.data n).le_order_sectionsBC_iff σ a.pt d z m

theorem order_read_id_iff (z : S.Mon n d → Ω) (m : ℕ) :
    (m : ℕ∞) ≤ (a.read S (.id Ω) z).order ↔
    ((S.pencil n).taylor (S.point n a.pt) d m).mulVec z = 0 :=
  a.order_read_iff S (.id Ω) z m

/-- Coefficient vector up to a cutoff. -/
def coeffs (m : ℕ) : (S.Mon n d → K) →ₗ[K] (Fin m → K) :=
  LinearMap.pi fun j => (coeff j).comp (a.read S σ)

theorem coeffs_apply (m : ℕ) (z : S.Mon n d → K) (i : Fin m) :
    a.coeffs S σ m z i = (a.read S σ z).coeff i := rfl

theorem coeffs_zero_iff (z : S.Mon n d → K) (m : ℕ) :
    a.coeffs S σ m z = 0 ↔ (m : ℕ∞) ≤ (a.read S σ z).order := by
  simp only [funext_iff, coeffs_apply, Pi.zero_apply, Fin.forall_iff]
  exact ⟨nat_le_order _ _, fun h i hi => coeff_of_lt_order i
    (lt_of_lt_of_le (by exact_mod_cast hi) h)⟩

theorem jetZero_iff {w : ℚ} {k : ℕ} (z : S.Col n w k → K) (r : ℝ) :
    Masks.JetZero (S.pencil n) (S.width n w) σ k (S.point n a.pt) r z ↔
      a.coeffs S σ ⌊k*r⌋₊ z = 0 := by
  rw [coeffs_zero_iff, order_read_iff]
  rfl

def mat (d r : ℕ) : Matrix (Fin r) (S.Mon n d) Ω :=
  .of fun j m => (a.term S m).coeff j

theorem mulVec_mat (z : S.Mon n d → K) (r : ℕ) :
    ((a.mat S d r).map σ).mulVec z = a.coeffs S σ r z := by
  ext i
  simp [Matrix.mulVec, dotProduct, mat, coeffs_apply, read_apply, mul_comm]

end Index

variable {U} {d : ℕ}

/-- All the coefficient rows (variable lengths). -/
abbrev Rows (r : U.Index n → ℕ) := Σ a, Fin (r a)

theorem card_rows (r : U.Index n → ℕ) :
    Fintype.card (Rows r) = ∑ a, r a := by simp [Rows]

variable (U)

/-- Coefficients at all centers. -/
def jets (r : U.Index n → ℕ) :
    (S.Mon n d → K) →ₗ[K] (Rows r → K) :=
  LinearMap.pi fun p => (coeff p.2).comp (p.1.read S σ)

theorem jets_apply (r : U.Index n → ℕ)
    (z : S.Mon n d → K) (p : Rows r) :
    U.jets S σ r z p = (p.1.read S σ z).coeff p.2 := rfl

/-- Switch sections from S-coordinates to U-coordinates. -/
def switch : (S.Mon n d → K) ≃ₗ[K] (U.Mon n d → K) :=
  (S.sections σ).trans (U.sections σ).symm

theorem switch_symm : (U.switch S σ (n:=n) (d:=d)).symm = S.switch U σ := rfl

theorem sections_switch (z : S.Mon n d → K) :
    U.sections σ (U.switch S σ z) = S.sections σ z :=
  (U.sections σ).apply_symm_apply _

theorem Index.read_switch {V : DivTable T} (a : V.Index n) (z : S.Mon n d → K) :
    a.read U σ (U.switch S σ z) = a.read S σ z := by
  rw [read_eq, read_eq, sections_switch]

end DivTable
end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
