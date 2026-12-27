module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TruncMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Layer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Prism

/-!
# Truncation dévissage; adjoint bounds
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory CategoryTheory.Limits

variable {X Y : Land} {A B : Box X} {i j k : ℤ}
  {f : A ⟶ B}

/-! ## Top layer -/

theorem ge_topQuot (A : Box X) (i) : (τgt (i-1) A).GE i :=
  (ge_τgt (i-1) A).mono (by omega)

theorem LE.single_topQuot (a : A.LE i) : (τgt (i-1) A).Single i :=
  single_iff.mpr ⟨ge_topQuot A i, (τcut (i-1) A).leR a⟩

/-- Compare the top layer to the truncation quotient. -/
def layerTo (i : ℤ) (A : Box X) : A.Hi i ⟶ τgt (i-1) A :=
  dcl (HiMap i i (τout (i-1) A)) ≫ (ge_topQuot A i).fromHi

def layerδ (i : ℤ) (A : Box X) : A.Hi i ⟶ τle (i-1) A :=
  layerTo i A ≫ τδ (i-1) A

theorem deg_layerTo (i : ℤ) (A : Box X) : Deg i (layerTo i A) :=
  (closed_HiMap ..).deg_dcl.compL (ge_topQuot A i).deg_fromHi

theorem deg_layerδ (i : ℤ) (A : Box X) : Deg (i+1) (layerδ i A) :=
  (deg_layerTo ..).comp (deg_τδ ..)

@[reassoc] theorem layerTo_nat (df : Deg k f) (e : i+k=j) :
    layerTo i A ≫ τgtMap (i-1) (j-1) f = dcl (HiMap i j f) ≫ layerTo j B := by
  rw [layerTo,layerTo,Category.assoc,(ge_topQuot A i).fromHi_nat (ge_topQuot B j)
    (df.τgtMap ..) e, ← (closed_HiMap ..).dcl_comp_assoc (closed_HiMap ..),
    ← (closed_HiMap ..).dcl_comp_assoc (closed_HiMap ..),← HiMap_comp df e,
    ← HiMap_comp (deg_τout ..) (add_zero _),df.τout_nat (by omega)]

@[reassoc] theorem layerδ_nat (df : Deg k f) (e : i+k=j) :
    layerδ i A ≫ τleMap (i-1) (j-1) f = tw k (dcl (HiMap i j f) ≫ layerδ j B) := by
  rw [layerδ,layerδ,Category.assoc,τδ_nat df (by omega),comp_tw,layerTo_nat_assoc df e]

@[reassoc] theorem layerδ_nat₀ (df : Deg 0 f) (i) :
    layerδ i A ≫ τleMap (i-1) (i-1) f = dcl (HiMap i i f) ≫ layerδ i B :=
  layerδ_nat df (add_zero _)

theorem pb_layerTo (p : Y ⟶ X) : pb p (layerTo i A) = layerTo i (pull p A) := by
  rw [layerTo,layerTo,pb_comp,pb_dcl _ (closed_HiMap ..).cyc,← HiMap_pb,pb_τout,
    (ge_topQuot A i).pb_fromHi p]
  rfl

theorem pb_layerδ (p : Y ⟶ X) : pb p (layerδ i A) = layerδ i (pull p A) := by
  rw [layerδ,layerδ,pb_comp,pb_layerTo,pb_τδ]

theorem LE.iso_layerTo (a : A.LE i) : IsIso (layerTo i A) := by
  have z : IsIso (ge_topQuot A i).fromHi := a.single_topQuot.iso_fromHi
  have : IsIso (dcl (HiMap i i (τout (i-1) A))) :=
    ((closed_HiMap ..).qi_of_bij ((τcut (i-1) A).bijR (by omega))).iso
  unfold layerTo
  infer_instance

@[reassoc] theorem LE.toHi_layerTo (a : A.LE i) :
    a.toHi ≫ layerTo i A = τout (i-1) A :=
  (deg_τout (i-1) A).extreme_HiMap a (ge_topQuot A i) (add_zero _)

/-- Remove one layer on top. -/
theorem LE.layer (a : A.LE i) :
    LES (τin (i-1) A) a.toHi (layerδ i A) := by
  have := a.iso_layerTo
  exact (les_equiv (𝟙 _) (𝟙 _) (layerTo i A) (by simp)
    (by simp [a.toHi_layerTo]) (by simp [layerδ])).mpr (τtriangle (i-1) A).les

/-! ## Induction -/

/-- Remove layers from the top. Put any auxiliary hypotheses
(such as properties of cohomology sheaves) inside `P`. -/
theorem bounded_induction (P : Box X → Prop)
    (zero : ∀ A : Box X, IsZero A → P A)
    (step : ∀ (A : Box X) (i : ℤ), A.LE i → P (τle (i-1) A) → P A)
    (a : A.LE i) : P A := by
  obtain ⟨j,b⟩ := A.exists_ge
  suffices ∀ n : ℕ, ∀ (T : Box X) (k : ℤ), k < j+n → T.GE j → T.LE k → P T from
    this ((i-j).toNat+1) _ _ (by omega) b a
  intro n
  induction n with
  | zero => exact fun T k e g l ↦ zero T (g.isZero l (by omega))
  | succ n ih =>
      exact fun T k e g l ↦ step T k l (ih _ (k-1) (by omega)
        ((τcut (k-1) T).geL g) (le_τle _ _))

/-! ## Estimates for adjoints -/

variable {p : Y ⟶ X} {T : Box Y}

theorem Cart.ge {e : pull p A ⟶ T} (h : Cart p e k) (b : T.GE i) : A.GE (i-k) := by
  refine ge_of_orthogonal fun B l u d ↦ h.ext ?_
  rw [map_zero,zero_comp]
  exact ((d.pb p).comp h.deg).zero_of_bounds (l.pull p) b (by omega)

theorem Cart.ge₀ {e : pull p A ⟶ T} (h : Cart p e) (b : T.GE i) : A.GE i := by
  simpa using h.ge b

theorem GE.R (b : T.GE i) (p : Y ⟶ X) : (R p T).GE i :=
  (cartR p T).ge₀ b

theorem Cocart.le {e : T ⟶ pull p A} (h : Cocart p e k) (b : T.LE i) : A.LE (i+k) := by
  refine le_of_orthogonal fun B g u d ↦ h.ext ?_
  rw [map_zero,comp_zero]
  exact (h.deg.comp (d.pb p)).zero_of_bounds b (g.pull p) (by omega)

theorem Cocart.le₀ {e : T ⟶ pull p A} (h : Cocart p e) (b : T.LE i) : A.LE i := by
  simpa using h.le b

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
