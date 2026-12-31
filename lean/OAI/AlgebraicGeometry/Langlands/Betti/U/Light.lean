module

public import OAI.AlgebraicGeometry.Langlands.Betti.U.Polar
public import OAI.AlgebraicGeometry.Langlands.Betti.U.Landing

/-! Assembly of comparison. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.U

open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space

variable {X Y : Over (spec ℂ)}

def Clear (X : Over (spec ℂ)) : Prop := ∀ p, Landing (haze p) X.hom

variable (h : Clear X)

def light (h : Clear X) (i) : DR.alg X i →+ Bt X i :=
  roof (visible 0) (h 0) i

lemma light_res (k : Clear Y) (f : X ⟶ Y) (i x) :
    light h i (DR.pull DR.full f i x) = Bt.pull f i (light k i x) := by
  have t := res_roof (visible 0) (k 0) (h 0) f.left (Over.w f) i x
  rw [res] at t
  refine (congrArg (light h i) ?_).trans t.symm
  exact congrArg (fun g => Cx.Hom.H g i x) (DR.Raw.pull_linear _ _ _)

lemma light_cup {i j n} (e : i+j=n) (x y) :
    light h n ((DR.alg X).cup e x y) = (Bt X).cup e (light h i x) (light h j y) := by
  refine cup_roof (visible 0) (visible 0) (visible 0)
    (DR.pair ℂ (DR.self DR.full)) pair ?_ (h 0) (h 0) (h 0) e x y
  intro S _ u _ _ _ e a b
  refine Form.val_injective ?_
  change (prism u).through (DR.val (((DR.pair ℂ (DR.self DR.full)).app u).cup e a b)) =
    (prism u).through (DR.val a) * (prism u).through (DR.val b)
  rw [DR.val_pair _ _ _ _ trivial,map_mul]

lemma light_one (r : ℂ) : light h 0 (r • (DR.alg X).one) = r • (Bt X).one := by
  refine (congrArg _ (DR.cst_H r X)).trans ?_
  refine (roof_cls (visible 0) (h 0) _ (DR.d_constant r X.hom)
    _ (Form.d_constMap (An X) r) (same_const X.hom r)).trans ?_
  exact Form.cls_smul .one r

def see (h : Clear X) : (DR.alg X).Hom (Bt X) where
  f i := {
    __ := light h i
    map_smul' r a := by
      have := light_cup h (zero_add i) (r • (DR.alg X).one) a
      rw [light_one,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
        GAlg.one_cup,GAlg.one_cup] at this
      exact this }
  map_one := by
    have := light_one h 1
    rw [one_smul,one_smul] at this
    exact this
  map_cup := light_cup h

lemma light_fil {i p a} (ha : a ∈ DR.Fil X i p) : light h i a ∈ Bt.fil X i p := by
  obtain ⟨z,rfl⟩ := ha
  refine ⟨roof (visible p) (h p) i z, map_roof (visible p) (visible 0) (lower p)
    (DR.drop ℂ (DR.full_tail p)) ?_ (h p) (h 0) i z⟩
  intro S _ u j x
  exact Form.val_injective (congrArg (prism u).through
    (DR.val_drop (DR.full_tail p) x trivial).symm)

def picture [Concrete] (enc : DR.Encore (DR.ink ℂ).chern)
    (n : ∀ X : Over (spec ℂ), SS X → Nice (An X)) : Spectra where
  c := (DR.ink ℂ).chern
  encore := enc
  f _ h := see (haze_landing h (n _ h))
  natural h k := light_res (haze_landing h (n _ h)) (haze_landing k (n _ k))
  fil h := light_fil (haze_landing h (n _ h))
  curl h _ _ hw p :=
    have := h.scheme
    curl p hw (haze_landing h (n _ h) _)

end OAI.AlgebraicGeometry.Langlands.Betti.U
