module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Benchmark
public import OAI.GroupTheory.Langlands.GC.Row

/-!
# Homogeneous cochain packets

A packet has values in the nominal wire already (amplified cochains).
Coordinates match GC's **left** action. Thus to evaluate at a tuple of
labels we evaluate at their respective inverses.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP
noncomputable section

open GroupTheory.Langlands.GC (Row)
open scoped Classical

/-- A finite coefficient over S. -/
structure Coat (S : Finset VPlace) where
  M : Coef
  dye : Dye M
  good : dye.Good S

variable {S : Finset VPlace}

def Coat.TrivialOn (A : Coat S) (N : Level) : Prop :=
  ∀ g ∈ N, ∀ x, A.dye g x = x

variable {M N T : Coef} {R : Type} [Ring R]

/-- Relative local cochains, degree n. -/
def packet (W : Nominal R) (a : Dye M) (v : VPlace) (n : ℕ) :
    Submodule R (Row (AbsGal ℚ) (n+1) → W.val M) where
  carrier := {f | IsLocallyConstant f ∧
    ∀ σ : AbsGal v.Comp, ∀ x,
    f (Row.map (v.loc.galMap σ * ·) x) = W.map (a (v.loc.galMap σ)) (f x)}
  zero_mem' := ⟨IsLocallyConstant.const 0, fun _ _ => (map_zero _).symm⟩
  add_mem' := by
    rintro _ _ ⟨cf,hf⟩ ⟨cg,hg⟩
    exact ⟨cf.add cg, fun s x => by rw [Pi.add_apply, hf, hg, Pi.add_apply, map_add]⟩
  smul_mem' := by
    rintro r _ ⟨cf,hf⟩
    exact ⟨cf.comp (r • ·), fun s x => by simp only [Pi.smul_apply, hf, map_smul]⟩

variable {W : Nominal R} {a : Dye M} {v : VPlace} {n : ℕ}

namespace packet

lemma lc (f : packet W a v n) : IsLocallyConstant f.val := f.property.1

lemma equiv (f : packet W a v n) (σ : AbsGal v.Comp) (x) :
    f.val (Row.map (v.loc.galMap σ * ·) x) = W.map (a (v.loc.galMap σ)) (f.val x) :=
  f.property.2 σ x

lemma lc_cob {X Y : Type} [TopologicalSpace X] [AddCommGroup Y]
    {f : Row X n → Y} (h : IsLocallyConstant f) :
    IsLocallyConstant (Row.cob f) := by
  let : TopologicalSpace Y := ⊥
  let : DiscreteTopology Y := ⟨rfl⟩
  exact (IsLocallyConstant.iff_continuous _).mpr (Row.continuous_cob h.continuous)

def d : packet W a v n →ₗ[R] packet W a v (n+1) where
  toFun f := ⟨Row.cob f.val, lc_cob (lc f), fun σ =>
    Row.cob_nat _ (W.map (a (v.loc.galMap σ))).toAddMonoidHom f.val f.val (equiv f σ)⟩
  map_add' _ _ := Subtype.ext (Row.cob_add _ _)
  map_smul' r f := Subtype.ext (funext (Row.cob_val
    (AddMonoidHom.mk' (r • ·) (smul_add r)) f.val))

lemma d_val (f : packet W a v n) : (d f).val = Row.cob f.val := rfl

@[simp] lemma d_d (f : packet W a v n) : d (d f) = 0 := Subtype.ext (Row.cob_cob _)

def map {b : Dye N} (e : W.Exact) (g : M →+ N) (h : a.Maps b g) :
    packet W a v n →ₗ[R] packet W b v n where
  toFun f := ⟨fun x => W.map g (f.val x), (lc f).comp _, fun σ x => by
    dsimp only
    rw [equiv f σ, ← e.comp, ← e.comp,
      show g.comp _ = (b (v.loc.galMap σ)).comp g from AddMonoidHom.ext (h _)]⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul _ _ _)

lemma map_apply {b : Dye N} (e : W.Exact) (g : M →+ N) (h : a.Maps b g)
    (f : packet W a v n) (x) :
    (map e g h f).val x = W.map g (f.val x) := rfl

def lens (e : W.Exact) (l : Lens T M) (h : l.Good a v) :
    W.val T →ₗ[R] packet W a v 1 where
  toFun t := ⟨fun x => W.map (l x.1⁻¹ x.2.1⁻¹) t, by
    let p : Row (AbsGal ℚ) 2 → _ := fun x => (x.1⁻¹,x.2.1⁻¹)
    have : Continuous p :=
      continuous_fst.inv.prodMk (continuous_fst.comp continuous_snd).inv
    exact ((h.locallyConstant.comp (fun f => W.map f t)).comp_continuous this),
    fun σ x => by
      dsimp only
      rw [← e.comp]
      apply congrArg (fun f => W.map f t)
      simp only [Row.map, mul_inv_rev]
      ext y
      simpa using h.equiv x.1⁻¹ x.2.1⁻¹ σ⁻¹ y⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul _ _ _)

lemma lens_apply (e : W.Exact) (l : Lens T M) (h : l.Good a v) (t x) :
    (lens e l h t).val x = W.map (l x.1⁻¹ x.2.1⁻¹) t := rfl

lemma d_lens (e : W.Exact) (l : Lens T M) (h : l.Good a v) (t) :
    d (lens e l h t) = 0 := by
  apply Subtype.ext
  funext ⟨x,y,z,_⟩
  change W.map (l y⁻¹ z⁻¹) t - (W.map (l x⁻¹ z⁻¹) t - W.map (l x⁻¹ y⁻¹) t) = 0
  rw [show l x⁻¹ z⁻¹ = l x⁻¹ y⁻¹ + l y⁻¹ z⁻¹ from
    AddMonoidHom.ext (h.cocycle x⁻¹ y⁻¹ z⁻¹), e.add]
  abel

end packet

/-- Packets for all v in S. -/
abbrev Packets (W : Nominal R) (A : Coat S) (n : ℕ) :=
  ∀ v : ↥S, packet W A.dye v n

variable {A B : Coat S}

namespace Packets

open GroupTheory.Langlands

def d : Packets W A n →ₗ[R] Packets W A (n+1) :=
  LinearMap.pi fun i => packet.d ∘ₗ LinearMap.proj i

lemma d_apply (f : Packets W A n) (v) : d f v = packet.d (f v) := rfl

@[simp] lemma d_d (f : Packets W A n) : d (d f) = 0 := funext fun _ => packet.d_d _

def map (e : W.Exact) (g : A.M →+ B.M) (h : A.dye.Maps B.dye g) :
    Packets W A n →ₗ[R] Packets W B n :=
  LinearMap.pi fun i => packet.map e g h ∘ₗ LinearMap.proj i

lemma map_apply (e : W.Exact) (g : A.M →+ B.M) (h : A.dye.Maps B.dye g)
    (f : Packets W A n) (v) :
    map e g h f v = packet.map e g h (f v) := rfl

def single (A : Coat S) (v : ↥S) :
    packet W A.dye v n →ₗ[R] Packets W A n :=
  LinearMap.single R (fun i : ↥S => packet W A.dye i n) v

@[simp] lemma single_self (v : ↥S) (f : packet W A.dye v n) :
    single A v f v = f := by simp [single]

lemma single_other {u v : ↥S} (h : u ≠ v) (f : packet W A.dye v n) :
    single A v f u = 0 := by simp [single,h]

lemma d_single (v : ↥S) (f : packet W A.dye v n) :
    d (single A v f) = single A v (packet.d f) := by
  funext u
  by_cases h : u = v
  · subst u; rw [d_apply, single_self, single_self]
  · simp [d_apply, single_other h]

/-- A common global cochain, inflated to every place in S. -/
def Global (f : Packets W A n) : Prop :=
  ∃ g : Row (AbsGal ℚ) (n+1) → W.val A.M, IsLocallyConstant g ∧
    (∀ σ x, g (Row.map (σ * ·) x) = W.map (A.dye σ) (g x)) ∧
    (∀ x y, Row.map (GS.pi S) x = Row.map (GS.pi S) y → g x = g y) ∧
    ∀ v, (f v).val = g

end Packets

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
