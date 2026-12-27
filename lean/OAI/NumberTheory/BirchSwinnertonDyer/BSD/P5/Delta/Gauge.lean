module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Basis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Adic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Haar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Scalars
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarMatrix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Chart

/-! # Gauge

The same tower coordinates, realized in different categories. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Log P2 P3.Vol P4

variable {R : Realization} {s : Setting} {p : Nat.Primes}
variable {X Y : Wallet R.W} {ι : Type} [Fintype ι] [DecidableEq ι]

open SharedCat

namespace Wallet

variable {Z : Wallet R.W} (p : Nat.Primes)

lemma tower_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    tower p (f ≫ g) = tower p g * tower p f :=
  Matrix.map_mul ..

lemma tower_add (f g : X ⟶ Y) : tower p (f + g) = tower p f + tower p g :=
  Matrix.ext fun _ _ => map_add (R.af p) _ _

lemma tower_zero : tower p (0 : X ⟶ Y) = 0 :=
  Matrix.ext fun _ _ => map_zero (R.af p)

lemma tower_injective : Function.Injective (tower p (X := X) (Y := Y)) :=
  fun _ _ h => (bill _).map_injective (Proj.Hom.ext_matrix (Matrix.map_injective (R.af_injective p) h))

end Wallet

namespace Needle

variable (n : Needle p X ι)

lemma e_col : Wallet.tower p (𝟙 X) * n.col = n.col := by
  rw [← n.cr, Matrix.mul_assoc, n.rc, Matrix.mul_one]

lemma row_e : n.row * Wallet.tower p (𝟙 X) = n.row := by
  rw [← n.cr, ← Matrix.mul_assoc, n.rc, Matrix.one_mul]

/-- Tower change of basis. -/
def encode : End X →+* Matrix ι ι (R.F p) where
  toFun f := n.row * Wallet.tower p f.coeHom * n.col
  map_one' := by rw [End.coeHom_one, n.row_e, n.rc]
  map_mul' f g := by
    rw [End.coeHom_mul]
    symm
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc n.col, n.cr, ← Matrix.mul_assoc (Wallet.tower p (𝟙 X)),
      ← Wallet.tower_comp, Category.comp_id, Wallet.tower_comp, Matrix.mul_assoc]
  map_zero' := by rw [End.coeHom_zero, Wallet.tower_zero, Matrix.mul_zero, Matrix.zero_mul]
  map_add' _ _ := by rw [End.coeHom_add, Wallet.tower_add, Matrix.mul_add, Matrix.add_mul]

lemma encode_apply (f : X ⟶ X) :
    n.encode (End.coeEnd f) = n.row * Wallet.tower p f * n.col := rfl

lemma col_encode (f : X ⟶ X) :
    n.col * n.encode (End.coeEnd f) * n.row = Wallet.tower p f := by
  rw [n.encode_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, n.cr,
    Matrix.mul_assoc _ n.col, n.cr, ← Wallet.tower_comp, Category.comp_id,
    ← Wallet.tower_comp, Category.id_comp]

lemma encode_injective : Function.Injective n.encode := by
  intro f g h
  change n.encode (End.coeEnd f.coeHom) = n.encode (End.coeEnd g.coeHom) at h
  apply End.coeHom_injective
  apply Wallet.tower_injective p
  rw [← n.col_encode, ← n.col_encode g.coeHom, h]

lemma reads_iff (f : X ⟶ X) (a : Matrix ι ι ℚ_[p]) :
    n.Reads f a ↔ n.encode (End.coeEnd f) = a.map (algebraMap _ _) := by
  unfold Reads
  constructor
  · intro h
    rw [n.encode_apply, h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, n.rc,
      Matrix.one_mul, Matrix.mul_assoc, n.rc, Matrix.mul_one]
  · intro h
    rw [← h, n.col_encode]

end Needle

variable {E : Type*} [Category* E] [Preadditive E]

/-- Coordinates from the tower. -/
structure Gauge (p : Nat.Primes) (X : Wallet R.W) (H : Wallet R.W ⥤ E) (U : E) where
  act : Scalars (R.F p) U
  inc : X.back.shape → (U ⟶ H.obj X)
  proj : X.back.shape → (H.obj X ⟶ U)
  total : ∑ i, proj i ≫ inc i = 𝟙 _
  entry (f : X ⟶ X) (i j) : inc j ≫ H.map f ≫ proj i = act (Wallet.tower p f i j)

namespace Gauge

open Preadditive

variable {H : Wallet R.W ⥤ E} {U : E}
variable (g : Gauge p X H U) (n : Needle p X ι)

lemma inc_proj (i j) : g.inc j ≫ g.proj i = g.act (Wallet.tower p (𝟙 X) i j) := by
  simpa using g.entry (𝟙 X) i j

lemma inc_ext {Z : E} {u v : H.obj X ⟶ Z} (h : ∀ j, g.inc j ≫ u = g.inc j ≫ v) : u = v := by
  rw [← Category.id_comp u, ← Category.id_comp v, ← g.total]
  simp only [sum_comp, Category.assoc, h]

lemma proj_ext {Z : E} {u v : Z ⟶ H.obj X} (h : ∀ i, u ≫ g.proj i = v ≫ g.proj i) : u = v := by
  rw [← Category.comp_id u, ← Category.comp_id v, ← g.total]
  simp only [comp_sum, ← Category.assoc, h]

lemma act_mul_apply {I J K : Type} [Fintype J]
    (a : Matrix I J (R.F p)) (b : Matrix J K (R.F p)) (i k) :
    g.act ((a * b) i k) = ∑ j, g.act (b j k) ≫ g.act (a i j) := by
  simp only [Matrix.mul_apply, ← g.act.mul]
  exact map_sum g.act.additive ..

def col (j : ι) : U ⟶ H.obj X :=
  ∑ k, g.act (n.col k j) ≫ g.inc k

def row (i : ι) : H.obj X ⟶ U :=
  ∑ k, g.proj k ≫ g.act (n.row i k)

lemma col_proj (i j) : g.col n j ≫ g.proj i = g.act (n.col i j) := by
  simp only [col, sum_comp, Category.assoc, inc_proj, ← act_mul_apply, n.e_col]

lemma inc_row (i j) : g.inc j ≫ g.row n i = g.act (n.row i j) := by
  simp only [row, comp_sum, ← Category.assoc, inc_proj, ← act_mul_apply, n.row_e]

lemma col_map_row (f : X ⟶ X) (i j) :
    g.col n j ≫ H.map f ≫ g.row n i = g.act (n.encode (End.coeEnd f) i j) := by
  have v (k : X.back.shape) :
      g.inc k ≫ H.map f ≫ g.row n i = g.act ((n.row * Wallet.tower p f) i k) := by
    rw [row, comp_sum, comp_sum, act_mul_apply]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Category.assoc (H.map f), ← Category.assoc, g.entry]
  simp only [col, sum_comp, Category.assoc, v, ← act_mul_apply, n.encode_apply]

lemma col_row (i j) : g.col n j ≫ g.row n i = if i = j then 𝟙 _ else 0 := by
  simp only [col, sum_comp, Category.assoc, inc_row, ← act_mul_apply, n.rc, Matrix.one_apply]
  split <;> simp

/-- The resulting actual direct sum decomposition. -/
def parts : Parts (fun _ : ι => U) (H.obj X) where
  ι := g.col n
  π := g.row n
  ι_π _ := by rw [col_row, ite_eq_left rfl]
  ι_π_ne h := by rw [col_row, ite_eq_right h.symm]
  sum_id := by
    refine ⟨Finset.univ, g.inc_ext fun j => g.proj_ext fun i => ?_⟩
    simp only [comp_sum, ← Category.assoc, inc_row, sum_comp, Category.comp_id]
    simp only [Category.assoc, col_proj, ← act_mul_apply, n.cr, inc_proj]

lemma read (f : X ⟶ X) (a : Matrix ι ι ℚ_[p]) (h : n.Reads f a) (i j) :
    (g.parts n).ι j ≫ H.map f ≫ (g.parts n).π i = g.act (algebraMap _ _ (a i j)) := by
  rw [n.reads_iff] at h
  dsimp only [parts]
  rw [col_map_row, h]
  rfl

lemma read_of (hinj : Function.Injective g.act)
    (f : X ⟶ X) (a : Matrix ι ι ℚ_[p])
    (h : ∀ i j, (g.parts n).ι j ≫ H.map f ≫ (g.parts n).π i = g.act (algebraMap _ _ (a i j))) :
    n.Reads f a := by
  rw [n.reads_iff]; ext i j; apply hinj
  rw [← col_map_row]
  exact h i j

end Gauge

/-! Application: the adic weight -/

private def adicGauge (p : Nat.Primes) (X : Wallet R.W) :
    Gauge p X (Wallet.see R.W ⋙ Lat.adicFunctor _ p) (R.W.adic p) where
  act := Scalars.ofRingHom (R.fc p)
  inc i := (Lat.evalIncl R.W.actAQ ((Wallet.bill _).obj X) i).adic p
  proj i := (Lat.evalProj R.W.actAQ ((Wallet.bill _).obj X) i).adic p
  total := by
    have e := congrArg (Lat.Hom.adic p)
      (Lat.eval_total R.W.actAQ ((Wallet.bill _).obj X))
    simp only [Lat.sum_adic, Lat.comp_adic, Lat.id_adic] at e
    exact e
  entry f i j := by
    change _ ≫ ((Lat.evalRaw R.W.actAQ).map ((Wallet.bill _).map f)).adic p ≫ _ = _
    rw [← Lat.comp_adic, ← Lat.comp_adic, Lat.evalIncl_map_proj]
    exact (R.fc_af p _).symm

lemma Needle.adic (n : Needle p X ι)
    (f : X ⟶ X) (a : Matrix ι ι ℚ_[p])
    (h : n.Reads f a) (hd : a.det ≠ 0) :
    let F := ((Wallet.see R.W).map f).adic p
    IsIso F ∧ logDet F = Real.log ‖a.det‖ := by
  have r : R.W.toQ.rank = 1 := R.W_dim
  dsimp only
  rw [← one_mul (Real.log _), ← r]
  exact R.W.toQ.logDet_of_matrix (.finite p) ((adicGauge p X).parts n) a hd _
    (fun i j => ((adicGauge p X).read n f a h i j).trans (R.fc_algebraMap p _))

theorem Compass.mu_aux {X : s.A} {phi : X ⟶ X} {op : s.J → (X ⟶ X)}
    (h : Compass s X phi op) (hdet : LinearMap.det (1 - s.φ) ≠ 0) :
    let F := ((Wallet.see s.W).map (𝟙 X - phi)).adic s.p
    IsIso F ∧ logDet F = Real.log ‖LinearMap.det (1 - s.φ)‖ := by
  let b := Module.finBasis ℚ_[s.p] s.V
  obtain ⟨n, -, e, -⟩ := h b
  rw [← LinearMap.det_toMatrix b] at hdet ⊢
  refine n.adic _ _ ?_ hdet
  rw [n.reads_iff] at e ⊢
  change n.encode (1 - End.coeEnd phi) = _
  rw [map_sub, map_one, e, map_sub, LinearMap.toMatrix_one, Matrix.map_sub,
    Matrix.map_one]
  · exact map_zero _
  · exact map_one _
  · exact map_sub _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
