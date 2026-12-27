module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.RawPack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.EvalFull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.EvalRank

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.Bound
open Filter Topology

universe v u₀


namespace BSD.Depth

/-- Pull back a rank. -/
@[instance_reducible]
def RankCat.pull {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [RankCat D] (P : C ⥤ D) [P.Additive] [P.Faithful] : RankCat C where
  rk f := rk (P.map f)
  rk_nonneg f := rk_nonneg _
  rk_eq_zero f := by rw [rk_eq_zero, ← P.map_zero _ _]; exact P.map_injective.eq_iff
  rk_add_le f g := by rw [P.map_add]; exact rk_add_le ..
  rk_comp_le_left f g := by rw [P.map_comp]; exact rk_comp_le_left ..
  rk_comp_le_right f g := by rw [P.map_comp]; exact rk_comp_le_right ..

end BSD.Depth

namespace BSD.Log.Raw

open Depth

variable {R : Type*} [Ring R]

/-- A subring specifies integrality on raw matrices. -/
@[instance_reducible]
def integralCat (S : Subring R) : IntegralCat (Raw R) where
  subgroup _ _ :=
    { carrier := {f | f.over S}
      zero_mem' := Proj.Hom.over.zero
      add_mem' := Proj.Hom.over.add
      neg_mem' := Proj.Hom.over.neg }
  comp_mem := Proj.Hom.over.comp

end BSD.Log.Raw

namespace BSD.P3.Vol.Lat

open Log Depth

/-!
# Arithmetic depth over the tame endomorphism rings

Use lattice realization to transfer ranks and completeness.
No dimension normalization or control hypotheses necessary
to define the categories. If the base lattice is itself controlled,
we also have realization into the system of controlled lattices.
-/

variable {P : Probe.{u₀}} [P.Saturated] (W : Lat P)

abbrev tameΛ : TameSys (Raw W.Λ) := Raw.tameSys W.plot
abbrev tameA : TameSys (Raw W.A) := Raw.tameSys W.plotA

instance : RankCat (Raw W.Λ) := .pull W.eval
instance : RankCat (Raw W.A) := .pull W.evalA
instance : IntegralCat (Raw W.Λ) := Raw.integralCat W.integral

instance : (TameSys.onlyInt (Raw W.Λ)).Packs (Raw.pack W.Λ) :=
  inferInstanceAs ((Raw.supportSys W.integral).Packs _)

open RankCat

theorem rk_Λ {X Y : Raw W.Λ} (f : X ⟶ Y) : rk f = (W.eval.map f).rank := rfl
theorem rk_A {X Y : Raw W.A} (f : X ⟶ Y) : rk f = (W.evalA.map f).rank := rfl

theorem intObj_Λ {X : Raw W.Λ} : IntObj X ↔ X.over W.integral := Iff.rfl
theorem intMap_Λ {X Y : Raw W.Λ} {f : X ⟶ Y} : IntMap f ↔ f.over W.integral := Iff.rfl

theorem logRank_mat_eq_rk {X Y : Raw W.Λ} (hd : W.dim = 1) (f : X ⟶ Y) :
    (W.logRank hd).mat f.matrix = rk f :=
  rankOf_matrix ..

theorem logRankA_mat_eq_rk {X Y : Raw W.A} (hd : W.dim = 1) (f : X ⟶ Y) :
    (W.logRankA hd).mat f.matrix = rk f :=
  rankOf_matrix ..

variable {W} {b : Bool}

section

variable {R : Type*} [Ring R] (ρ : R →+* End W)

theorem preserves_evalRaw (h : b = true → W.IsControlled) :
    (Raw.tameSys (plotOf ρ)).PreservesAll (sys P b) (evalRaw ρ) where
  obj hx := sys_obj.mpr fun hb => controlled_evalRaw_basic (h hb) hx
  map_all {I u X Y f} hf := by
    apply Tame.cases (fun i => f i ≠ 0)
    · exact tame_evalRaw ((Raw.onSupport hf).good Subtype.val Subtype.property)
    · refine Tame.zero.congr fun i => ?_
      rw [not_ne_iff.mp i.property, (evalRaw ρ).map_zero]

theorem raw_goodMap_iff_eval {I : Type} {u : I → ℝ} {X Y : I → Raw R}
    (hx : (Raw.tameSys (plotOf ρ)).GoodObj u X)
    (hy : (Raw.tameSys (plotOf ρ)).GoodObj u Y) {f : ∀ i, X i ⟶ Y i} :
    (Raw.tameSys (plotOf ρ)).GoodMap u f ↔
      Tame u (fun i => (evalRaw ρ).map (f i)) :=
  (Raw.goodMap_iff hx hy).trans (tame_evalRaw_iff hx (Raw.goodObj_iff.mp hy).row).symm

end

variable (W)

theorem preserves_eval (h : b = true → W.IsControlled) :
    W.tameΛ.PreservesAll (sys P b) W.eval :=
  preserves_evalRaw W.act h

theorem preserves_eval_int (h : b = true → W.IsControlled) :
    W.tameΛ.integral.PreservesAll (sys P b).integral W.eval where
  obj hx := ⟨(W.preserves_eval h).obj hx.1, fun _ => intObj _⟩
  map_all hf := ⟨(W.preserves_eval h).map_all hf.1, fun i =>
    integral_evalRaw_map W.act _ (hf.2 i)⟩

theorem preserves_evalA (h : b = true → W.IsControlled) :
    W.tameA.PreservesAll (sys P b).integral W.evalA where
  obj hx := ⟨(preserves_evalRaw W.actA h).obj hx, fun _ => intObj _⟩
  map_all hf := ⟨(preserves_evalRaw W.actA h).map_all hf, fun _ => W.integral_evalA _⟩

theorem eval_iembed (h : b = true → W.IsControlled) :
    IEmbed W.tameΛ (sys P b) W.eval where
  toPreserves := (W.preserves_eval h).toPreserves
  rk_eq _ := rfl
  intMap_iff hx _ := integral_evalRaw_map_iff W.act _ hx
  lift {I u X Y g} hx hy hg := by
    let k := sys_map.mp hg
    let f (i) := W.evalPreimage (g i) (k.single i)
    have e (i) : W.eval.map (f i) = g i := eval_evalPreimage ..
    exact ⟨f,(raw_goodMap_iff_eval W.act hx hy).mpr
      (k.congr fun i => (e i).symm),e⟩

theorem evalA_rembed (h : b = true → W.IsControlled) :
    REmbed W.tameA (sys P b).integral W.evalA where
  toPreserves := (W.preserves_evalA h).toPreserves
  rk_eq _ := rfl
  lift {I u X Y g} hx hy hg := by
    let k := sys_map.mp hg.1
    let f (i) := W.evalAPreimage (g i) (k.single i) (hg.2 i)
    have e (i) : W.evalA.map (f i) = g i := evalA_evalAPreimage ..
    exact ⟨f,(raw_goodMap_iff_eval W.actA hx hy).mpr
      (k.congr fun i => (e i).symm),e⟩

instance : W.tameΛ.RankComplete :=
  (W.eval_iembed (b:=false) (by simp)).rankComplete

instance : W.tameΛ.integral.RankComplete :=
  (W.eval_iembed (b:=false) (by simp)).integral.rankComplete

instance : W.tameA.RankComplete :=
  (W.evalA_rembed (b:=false) (by simp)).rankComplete

variable {W}

section

variable {R : Type*} [Ring R] {ρ : R →+* End W}

private theorem good_const (k : ∀ r, (ρ r).coeHom.IsTame) {I : Type} (u : I → ℝ)
    {m n : Log.Shape} (A : Matrix m n R) :
    (plotOf ρ).Good (.basic u) (m:=fun _ => m) (n:=fun _ => n) (fun _ => A) := by
  have h : (plotOf ρ).Good (.basic (fun _ : Unit => 0)) (m:=fun _ => m)
      (n:=fun _ => n) (fun _ => A) :=
    ⟨.const ..,.const .., plotOf_tame_basic_iff.mpr (Tame.of_finite fun _ => k _)⟩
  exact h.reindex (fun _ => ()) (.of_same_scale (.const _ _) rfl)

theorem raw_allObj (k : ∀ r, (ρ r).coeHom.IsTame) :
    (Raw.tameSys (plotOf ρ)).AllObj where
  const_obj u X := good_const k u X.proj

theorem raw_allMap (k : ∀ r, (ρ r).coeHom.IsTame) :
    (Raw.tameSys (plotOf ρ)).AllMap where
  const_map u _ _ f := Raw.goodMap (good_const k u f.matrix)

end

variable (W)

instance : W.tameΛ.AllObj := raw_allObj W.isTame_act
instance : W.tameΛ.AllMap := raw_allMap W.isTame_act
instance : W.tameA.AllObj := raw_allObj W.isTame_actA
instance : W.tameA.AllMap := raw_allMap W.isTame_actA

-- This property is independent of which rational linear instance
-- we use on Raw; the instance itself is provided separately.
instance [Linear ℚ (Raw W.Λ)] : W.tameΛ.Scalars ℚ where
  smul {I u X Y f} hf q := by
    constructor
    intro J r hr
    have h := (Raw.onSupport hf).good r (fun j e => hr j (by rw [e, smul_zero]))
    refine ⟨h.row,h.col,(W.plot_tame_smul h.tame q).congr fun ⟨j,y,x⟩ => ?_⟩
    let entry : (X (r j) ⟶ Y (r j)) →+ W.Λ :=
      { toFun := fun g => g.matrix y x
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact (map_rat_smul entry q (f (r j))).symm

abbrev extend : Raw W.A ⥤ Raw W.Λ := Raw.baseChange W.toΛ

instance : W.extend.Faithful :=
  Raw.faithful_baseChange _ W.toΛ_injective

theorem intObj_extend (X) : IntObj (W.extend.obj X) :=
  fun _ _ => W.toΛ_mem_integral _

theorem intMap_extend {X Y} (f : X ⟶ Y) : IntMap (W.extend.map f) :=
  fun _ _ => W.toΛ_mem_integral _

variable {I : Type} {u : I → ℝ}

theorem goodObj_extend_iff {X} :
    W.tameΛ.GoodObj u (fun i => W.extend.obj (X i)) ↔ W.tameA.GoodObj u X := by
  exact ⟨fun h => let ⟨a,b,c⟩ := h; ⟨a,b,c⟩,
    fun h => let ⟨a,b,c⟩ := h; ⟨a,b,c⟩⟩

theorem goodMap_extend_iff {X Y : I → Raw W.A} {f : ∀ i, X i ⟶ Y i} :
    W.tameΛ.GoodMap u (fun i => W.extend.map (f i)) ↔ W.tameA.GoodMap u f := by
  constructor
  · intro h; constructor; intro J r hr
    obtain ⟨a,b,c⟩ := (Raw.onSupport h).good r (fun j e =>
      hr j (W.extend.map_injective (e.trans (W.extend.map_zero ..).symm)))
    exact ⟨a,b,c⟩
  · intro h; constructor; intro J r hr
    obtain ⟨a,b,c⟩ := (Raw.onSupport h).good r (fun j e => hr j (by rw [e, W.extend.map_zero]))
    exact ⟨a,b,c⟩

theorem preserves_extend : W.tameA.PreservesAll W.tameΛ.integral W.extend where
  obj hx := ⟨W.goodObj_extend_iff.mpr hx, fun _ => W.intObj_extend _⟩
  map_all hf := ⟨W.goodMap_extend_iff.mpr hf, fun _ => W.intMap_extend _⟩

section Lower

variable {m n k : Log.Shape}

def lowerMat (x : Matrix m n W.Λ) (h : ∀ i j, x i j ∈ W.integral) : Matrix m n W.A :=
  Matrix.of fun i j => W.ofIntegral (x i j) (h i j)

theorem mul_transfer {x : Matrix m n W.A} {y : Matrix n k W.A} {z : Matrix m k W.A}
    (h : x.map W.toΛ * y.map W.toΛ = z.map W.toΛ) : x * y = z := by
  rw [← Matrix.map_mul] at h
  exact Matrix.ext fun i j => W.toΛ_injective (congrArg (· i j) h)

/-- An integral object, read over A. -/
@[instance_reducible]
def lowerObj (X : Raw W.Λ) (h : IntObj X) : Raw W.A :=
  Raw.mk X.shape (W.lowerMat X.proj h) (W.mul_transfer X.proj_idem)

theorem extend_lowerObj (X : Raw W.Λ) (h : IntObj X) :
    W.extend.obj (W.lowerObj X h) = X := rfl

/-- Integral map, read over A. -/
def lowerMap {X Y} (f : W.extend.obj X ⟶ W.extend.obj Y) (h : IntMap f) : X ⟶ Y :=
  Raw.hom (W.lowerMat f.matrix h) (W.mul_transfer f.right_matrix) (W.mul_transfer f.left_matrix)

theorem extend_lowerMap {X Y} (f : W.extend.obj X ⟶ W.extend.obj Y) (h : IntMap f) :
    W.extend.map (W.lowerMap f h) = f :=
  Proj.Hom.ext_matrix rfl

end Lower

theorem extend_rembed : REmbed W.tameA W.tameΛ.integral W.extend where
  toPreserves := W.preserves_extend.toPreserves
  rk_eq _ := rfl
  lift {I u X Y g} _ _ hg := by
    let f (i) := W.lowerMap (g i) (hg.2 i)
    have e (i) : W.extend.map (f i) = g i := W.extend_lowerMap ..
    exact ⟨f,W.goodMap_extend_iff.mp (hg.1.congr fun i => (e i).symm),e⟩

@[instance_reducible]
def lowerSeq (X : DSeq (Raw W.Λ)) (h : X.Integral) : DSeq (Raw W.A) :=
  ⟨X.toShape, fun i => W.lowerObj (X.obj i) (h i)⟩

theorem lowerSeq_tame {X : I → DSeq (Raw W.Λ)} (h : RTame W.tameΛ.integral u X) :
    RTame W.tameA u (fun i => W.lowerSeq (X i) (h.int i)) :=
  ⟨h.format, W.goodObj_extend_iff.mp h.obj.1⟩

abbrev extendRCat (r : Regime) : RCat W.tameA r ⥤ ICat W.tameΛ r :=
  W.extend_rembed.functor r

instance (r : Regime) : (W.extendRCat r).Full :=
  W.extend_rembed.full r

theorem surjective_extendRCat (r : Regime) :
    Function.Surjective (W.extendRCat r).obj :=
  fun X => ⟨RCat.of (W.lowerSeq X.seq (X.rseq.int ())) (W.lowerSeq_tame X.rseq), rfl⟩

instance (r : Regime) : (W.extendRCat r).IsEquivalence where
  essSurj := ⟨fun X =>
    let ⟨Y,h⟩ := W.surjective_extendRCat r X
    ⟨Y,⟨eqToIso h⟩⟩⟩

end BSD.P3.Vol.Lat

end OAI.NumberTheory.BirchSwinnertonDyer
