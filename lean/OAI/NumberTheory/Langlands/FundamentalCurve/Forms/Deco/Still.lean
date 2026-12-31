module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Realize
public import OAI.Analysis.Langlands.Square.SquareRat

/-! # Constant form symbols -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco

open Analysis.Langlands

open CategoryTheory

variable {k : Type} [Field k] [Points k] {R S T : CommAlgCat.{0} k}
variable {d : Deco R} {d' : Deco S} {d'' : Deco T} {f : R ⟶ S} {g : S ⟶ T}

/-- Points over the power-bounded subring giving constant form symbols. -/
def Still (d : Deco R) : Submodule ℚ (Phi d.Pb) where
  carrier := {p | IsSymbol d (fun _ => Phi.map d.inc p)}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero]
    exact IsSymbol.zero d
  add_mem' := fun hx hy => by
    simp only [Set.mem_ofPred_eq, map_add]
    exact IsSymbol.add hx hy
  smul_mem' := fun c _ hx => by
    simp only [Set.mem_ofPred_eq, map_smul]
    exact IsSymbol.smul hx c

lemma mem_Still {p} :
    p ∈ d.Still ↔ IsSymbol d (fun _ => Phi.map d.inc p) := Iff.rfl

lemma mem_Still_iff {p} : p ∈ d.Still ↔
    ∃ b : Budget R, b.Valid d ∧ b.Pays (𝟙 R) d (Phi.map d.inc p) 1 := by
  rw [mem_Still]
  constructor
  · intro h
    obtain ⟨_,hb,h⟩ := h.entry
    exact ⟨_,hb,h 0⟩
  · rintro ⟨_,hb,h⟩
    exact IsSymbol.constant ⟨_,rfl⟩ hb h

/-- As symbols. -/
def stillSym (d : Deco R) : d.Still →ₗ[ℚ] Symbol d where
  toFun p := Symbol.mk _ (mem_Still.mp p.2)
  map_add' _ _ := Symbol.ext _ _ fun _ => map_add _ _ _
  map_smul' _ _ := Symbol.ext _ _ fun _ => map_smul _ _ _

@[simp] lemma stillSym_apply (d : Deco R) (p i) :
    d.stillSym p i = Phi.map d.inc p.val := rfl

/-- As sections. -/
def still (d : Deco R) : d.Still →+ d.O :=
  Symbol.realize.comp d.stillSym.toAddMonoidHom

lemma still_eq (d : Deco R) (p) : d.still p = Symbol.realize (d.stillSym p) := rfl

/-- On symmetric squares. -/
def stillQ (d : Deco R) : Square ℚ d.Still →ₗ[ℚ] Square ℝ d.O := Square.map_rat d.still

lemma stillQ_mul (d : Deco R) (p q) :
    d.stillQ (Square.mul ℚ p q) = Square.mul ℝ (d.still p) (d.still q) :=
  Square.map_rat_mul ..

lemma stillQ_sq (d : Deco R) (p) : d.stillQ (Square.sq ℚ p) = Square.sq ℝ (d.still p) :=
  d.stillQ_mul ..

namespace Hom

variable (hf : d.Hom d' f)

lemma still_comm (p) :
    Phi.map d'.inc (Phi.map hf.pbMap p) = Phi.map f (Phi.map d.inc p) := by
  rw [← Phi.map_comp, pbMap_inc, Phi.map_comp]

/-- Map on constant symbols. -/
def stillMap : d.Still →ₗ[ℚ] d'.Still :=
  (Phi.map hf.pbMap).restrict fun p hp => by
    rw [mem_Still, hf.still_comm]
    exact (mem_Still.mp hp).map hf

@[simp] lemma stillMap_val (p) : (hf.stillMap p).val = Phi.map hf.pbMap p.val := rfl

lemma stillSym_map (p) :
    d'.stillSym (hf.stillMap p) = Symbol.map hf (d.stillSym p) :=
  Symbol.ext _ _ fun _ => hf.still_comm p.val

lemma stillMap_comp (hg : d'.Hom d'' g) (p) :
    (hf.comp hg).stillMap p = hg.stillMap (hf.stillMap p) :=
  Subtype.ext <| by rw [stillMap_val, pbMap_comp, Phi.map_comp]; rfl

variable [HaveOmega k]

lemma omap_still (p) : hf.omap (d.still p) = d'.still (hf.stillMap p) := by
  rw [still_eq, omap_symbol, still_eq, stillSym_map]

lemma map_stillQ (x) :
    Square.map (hf.omap.restrictScalars ℝ) (d.stillQ x) =
      d'.stillQ (Square.map hf.stillMap x) := by
  induction x using Square.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul p q =>
    rw [stillQ_mul, Square.map_mul, Square.map_mul, stillQ_mul,
      LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
      omap_still, omap_still]

end Hom

@[simp] lemma stillMap_id (d : Deco R) (p) : d.hom_id.stillMap p = p :=
  Subtype.ext <| by rw [Hom.stillMap_val, pbMap_id, Phi.map_id]

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco
