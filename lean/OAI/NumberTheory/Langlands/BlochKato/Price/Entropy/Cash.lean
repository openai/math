module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Diamond
public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Reading
public import OAI.NumberTheory.Langlands.BlochKato.Price.Laws

/-!
# Scalar laws
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open scoped Ac

variable {C D : Ac.{0}} [Tensor C] [Tensor D]
variable {X Y Z W : C}

@[simp] lemma zero_scalar (f : Mor X Y) : byScalar 0 f = 0 := by
  simp [byScalar]

@[simp] lemma scalar_zero (s : Scalars C) : byScalar s (0 : Mor X Y) = 0 := by
  simp [byScalar]

@[simp] lemma scalar_id (s : Scalars C) (X) : byScalar s (aid X) = tScalar s X := by
  simp [byScalar]

@[simp] lemma one_scalar (f : Mor X Y) : byScalar 1 f = f := by
  simp [byScalar, Mor.one_def]

lemma scalar_seq (s : Scalars C) (f : Mor X Y) (g : Mor Y Z) :
    byScalar s f ≫ₐ g = byScalar s (f ≫ₐ g) := Mor.seq_assoc ..

lemma seq_scalar (s : Scalars C) (f : Mor X Y) (g : Mor Y Z) :
    f ≫ₐ byScalar s g = byScalar s (f ≫ₐ g) := by
  rw [byScalar, byScalar, ←Mor.seq_assoc, ←tScalar_nat, Mor.seq_assoc]

lemma mul_scalar (s t : Scalars C) (f : Mor X Y) :
    byScalar (s * t) f = byScalar s (byScalar t f) := by
  rw [mul_comm]
  simp [byScalar, Mor.mul_def]

lemma scalar_mul (s t : Scalars C) :
    byScalar s t = s * t := by
  rw [mul_comm, Mor.mul_def, byScalar, tScalar_unit]

lemma scalar_tensor (s : Scalars C) (f : Mor X Y) (g : Mor Z W) :
    byScalar s f ⊗ₐ g = byScalar s (f ⊗ₐ g) := by
  rw [byScalar, byScalar, tScalar_tensor_left, tMap_seq_tMap, Mor.aid_seq]

lemma tensor_scalar (s : Scalars C) (f : Mor X Y) (g : Mor Z W) :
    f ⊗ₐ byScalar s g = byScalar s (f ⊗ₐ g) := by
  rw [byScalar, byScalar, tScalar_tensor_right, tMap_seq_tMap, Mor.aid_seq]

lemma scalar_product (s t : Scalars C) (f : Mor X Y) (g : Mor Z W) :
    byScalar s f ⊗ₐ byScalar t g = byScalar (s * t) (f ⊗ₐ g) := by
  rw [scalar_tensor, tensor_scalar, mul_scalar]

lemma map_scalar (F : TFun C D) (s : Scalars C) (f : Mor X Y) :
    F.map (byScalar s f) = byScalar (F.mapUnit s) (F.map f) := by
  rw [byScalar, byScalar, AF.map_seq, F.map_tScalar]

lemma cost_same (r : Rank C) {f : Mor X Y} {g : Mor Z W}
    (i : IsoA X Z) (j : IsoA Y W) (e : f ≫ₐ j.hom = i.hom ≫ₐ g) :
    cost r f = cost r g := congrArg Subtype.val (r.same i j e)

lemma cost_scalar (r : Rank C) (s : Scalars C) (f : Mor X Y) :
    cost r (byScalar s f) = cost r s * cost r f := by
  rw [←cost_tensor]
  symm
  apply cost_same r (tLUnit X) (tLUnit Y)
  rw [seq_scalar, ←tLUnit_nat, ←scalar_seq, ←scalar_tensor, scalar_id, tScalar_unit]

lemma scalar_value (r : Rank C) (s : Scalars C) (X) :
    r.val (tScalar s X) = r.val s * r.dim X := by
  rw [←scalar_id]
  exact Subtype.ext (cost_scalar r s _)

lemma cost_mul (r : Rank C) (s t : Scalars C) :
    cost r (s * t) = cost r s * cost r t := by rw [←scalar_mul, cost_scalar]

lemma cost_one (r : Rank C) : cost r (1 : Scalars C) = 1 := cost_unit _

def exchange (r : Rank C) : Scalars C →* ℝ :=
  ⟨⟨cost r, cost_one r⟩, cost_mul r⟩

variable {r : Rank C} {q : Rank D}

lemma cost_map {F : TFun C D} (h : r.Keeps q F) (f : Mor X Y) :
    cost q (F.map f) = cost r f := congrArg Subtype.val (h f)

lemma cost_mapUnit {F : TFun C D} (h : r.Keeps q F) (s : Scalars C) :
    cost q (F.mapUnit s) = cost r s :=
  (cost_same q F.unit F.unit (F.mapUnit_unit s)).trans (cost_map h _)

def Stock.map (S : Stock r) {F : TFun C D} (h : r.Keeps q F) : Stock q where
  coin a := F.mapUnitHom (S.coin a)
  value a := (cost_mapUnit h _).trans (S.value a)
  zero := by rw [S.zero, map_zero]
  one := by rw [S.one, map_one]
  mul a b := by rw [S.mul, map_mul]

lemma scalar_interval (r : Rank C) (s : Scalars C) : cost r s ∈ unitInterval :=
  ⟨cost_nonneg r s, (show cost r s ≤ cost r (aid _) from r.le_dim_dom s).trans_eq (cost_unit r)⟩

section Venue

variable {O : Type} [CommRing O]

/-- O-linear structure is equivalent to a ring hom to scalars. -/
@[instance_reducible]
def anchored (g : O →+* Scalars C) : Venue O where
  ac := C
  scale a := byScalar (g a)
  scale_add a f h := Mor.seq_add _ f h
  add_scale a b f := by rw [map_add, byScalar, tScalar_add, Mor.add_seq]; rfl
  mul_scale a b f := by rw [map_mul, mul_scalar]
  one_scale f := by rw [map_one, one_scalar]
  scale_seq a := scalar_seq _
  seq_scale a := seq_scalar _
  scale_tMap a := scalar_tensor _
  tMap_scale a := tensor_scalar _

def base (V : Venue O) : O →+* Scalars V where
  toFun := V.scalar
  map_add' _ _ := V.add_scale ..
  map_zero' := V.zero_scale _
  map_one' := V.one_scale _
  map_mul' a b := by
    rw [Venue.scalar, V.mul_scale, Mor.mul_def, Venue.scalar, Venue.scalar, V.seq_scale, Mor.seq_aid]

lemma base_scale (V : Venue O) {A B : V} (a : O) (f : Mor A B) :
    byScalar (base V a) f = V.scale a f := by
  change tScalar (V.scale a _) _ ≫ₐ _ = _
  rw [tScalar, V.scale_tMap, tMap_aid, V.scale_seq, V.seq_scale, Mor.aid_seq,
    IsoA.inv_hom, V.scale_seq, Mor.aid_seq]

lemma base_anchored (g : O →+* Scalars C) (a : O) :
    base (anchored g) a = g a := by
  change byScalar (g a) (aid (tUnit C)) = _
  rw [scalar_id, tScalar_unit]

/-- Transport an action to any target of a tensor functor. -/
@[instance_reducible]
def onward (V : Venue O) (F : TFun V D) : Venue O :=
  anchored (F.mapUnitHom.comp (base V))

lemma linear_onward (V : Venue O) (F : TFun V D) :
    VLinear (C := V) (D := onward V F) F := by
  intro A B a f
  rw [←base_scale]
  exact map_scalar ..

lemma cost_onward {V : Venue O} {p : Rank V} {F : TFun V D}
    (h : p.Keeps q F) (a : O) :
    q.val ((onward V F).scalar a) = p.val (V.scalar a) :=
  h.scalar (linear_onward V F) a

end Venue

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
