module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Compat

/-!
# Admissible changes of variables
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic
open AlgebraicGeometry CategoryTheory

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {K : Type} [Field K]

open WeierstrassCurve

namespace Change

/-! ### Homogeneous coordinates -/

section
variable {M : Type} [AddCommGroup M] [Module R M]

def triple (c : VariableChange R) (p : Fin 3 → M) : Fin 3 → M :=
  ![((c.u : R) ^ 2) • p 0 + c.r • p 2,
    ((c.u : R) ^ 3) • p 1 + ((c.u : R) ^ 2 * c.s) • p 0 + c.t • p 2, p 2]

@[simp] theorem triple_one (p : Fin 3 → M) :
    triple (1 : VariableChange R) p = p := by
  ext i; fin_cases i <;> simp [triple, VariableChange.one_def]

theorem triple_mul (c d : VariableChange R) (p : Fin 3 → M) :
    triple (c*d) p = triple d (triple c p) := by
  ext i
  fin_cases i <;> simp [triple, VariableChange.mul_def]
    <;> module

@[simp] theorem triple_inv (c : VariableChange R) (p : Fin 3 → M) :
    triple c⁻¹ (triple c p) = p := by rw [← triple_mul, mul_inv_cancel, triple_one]

theorem span_le (c : VariableChange R) (p : Fin 3 → M) :
    Submodule.span R (Set.range (triple c p)) ≤ Submodule.span R (Set.range p) := by
  rw [Submodule.span_le]; rintro _ ⟨i,rfl⟩
  fin_cases i <;> simp [triple] <;>
    repeat' first | apply Submodule.add_mem | apply Submodule.smul_mem |
      exact Submodule.subset_span ⟨_,rfl⟩

theorem span (c : VariableChange R) (p : Fin 3 → M) :
    Submodule.span R (Set.range (triple c p)) = Submodule.span R (Set.range p) :=
  (span_le c p).antisymm (by simpa using span_le c⁻¹ (triple c p))

end

variable (c d : VariableChange R) (x : PS.Point (Fin 3) R)

def proj : PS.Point (Fin 3) R :=
  .of x.line (triple c x.coord) (by rw [span, x.span])

theorem rep : (proj c x).Rep x.line (triple c x.coord) :=
  PS.Point.rep_of _ _ _

theorem rep_of {M : LineMod R} {p : Fin 3 → M} (h : x.Rep M p) :
    (proj c x).Rep M (triple c p) := by
  refine ⟨(rep c x).equiv.trans h.equiv, fun i => ?_⟩
  rw [LinearEquiv.trans_apply, PS.Point.Rep.equiv_coord]
  fin_cases i <;> simp [triple]

theorem coords {p} (h : x.Coords p) : (proj c x).Coords (triple c p) :=
  rep_of c x h

@[simp] theorem proj_one : proj 1 x = x :=
  (rep 1 x).unique (by rw [triple_one]; exact x.rep_coord)

theorem proj_mul : proj (c*d) x = proj d (proj c x) :=
  (rep (c*d) x).unique (by rw [triple_mul]; exact rep_of d _ (rep c x))

theorem map_proj (f : R →+* S) : (proj c x).map f = proj (c.map f) (x.map f) := by
  rw [PS.Point.map_eq_iff]
  apply PS.Point.maps_of_rep (rep c x) (rep _ _) (x.maps_map f).trans.linear
  intro i
  change (x.maps_map f).trans _ = _
  fin_cases i <;> simp [triple]

variable {W V : WeierstrassCurve R}

set_option maxHeartbeats 500000 in
theorem equation (h : c • V = W) {p : Fin 3 → R}
    (hp : W.toProjective.Equation p) :
    V.toProjective.Equation (triple c p) := by
  subst W
  rw [Projective.equation_iff] at hp ⊢
  simp only [toProjective, variableChange_def] at hp
  simp [toProjective,triple]
  have := c.u.mul_inv
  grind only

def xNew (x : R) := (c.u : R) ^ 2 * x + c.r
def yNew (x y : R) := (c.u : R) ^ 3 * y + (c.u : R)^2 * c.s * x + c.t

theorem triple_affine (x y : R) :
    triple c ![x,y,1] = ![xNew c x, yNew c x y, 1] := by simp [triple,xNew,yNew]

theorem affine (h : c • V = W) {x y : R} (hp : W.toAffine.Equation x y) :
    V.toAffine.Equation (xNew c x) (yNew c x y) := by
  apply (Projective.equation_some (W' := V.toProjective) ..).mp
  rw [← triple_affine]
  exact equation c h ((Projective.equation_some ..).mpr hp)

theorem nonsingular (h : c • V = W) {x y : R} (hp : W.toAffine.Nonsingular x y) :
    V.toAffine.Nonsingular (xNew c x) (yNew c x y) := by
  rw [Affine.nonsingular_iff] at hp ⊢
  refine ⟨affine c h hp.1,?_⟩
  replace hp := hp.2
  subst W
  simp only [toAffine, variableChange_def] at hp
  simp only [toAffine,xNew,yNew]
  have := c.u.mul_inv
  by_contra! hn
  obtain ⟨a,b⟩ := hn
  rcases hp with hp | hp <;> apply hp <;> clear hp
  · linear_combination (norm := (clear a b; grind only))
      ↑c.u⁻¹ ^ 4 * (a + c.s * b)
  · linear_combination (norm := (clear a b; grind only))
      ↑c.u⁻¹ ^ 3 * b

/-! ### Map of points -/

variable (h : c • V = W)

theorem map_eq (f : R →+* S) (h : c • V = W) :
    c.map f • V.map f = W.map f := by rw [map_variableChange, h]

/-- Admissible change of point, sending affine coordinates
to (u²x+r, u³y+u²sx+t). -/
def act (h : c • V = W) (p : Point W) : Point V where
  proj := proj c p.proj
  valid f v e := by
    let d := c.map f
    rw [map_proj] at e
    have a := coords d⁻¹ _ e
    rw [← proj_mul, mul_inv_cancel, proj_one] at a
    have eq := equation d (map_eq c f h) (p.valid f a)
    rwa [← triple_mul, inv_mul_cancel, triple_one] at eq

theorem act_coords (p : Point W) {v} (e : p.proj.Coords v) :
    (act c h p).proj.Coords (triple c v) := coords _ _ e

theorem act_affine {x y : R} (e : W.toAffine.Equation x y) :
    act c h (.affine x y e) = .affine _ _ (affine c h e) := by
  have a := act_coords c h _ (Point.coords_affine x y e)
  rw [triple_affine] at a
  exact Point.ext (a.unique (Point.coords_affine ..))

theorem act_origin : act c h (.origin W) = .origin V := by
  apply Point.ext
  apply (act_coords c h _ (Point.coords_origin W)).unique
  obtain ⟨e,he⟩ := Point.coords_origin V
  change _ ≃ₗ[R] R at e
  change ∀ _, (e _ : R) = _ at he
  refine ⟨e.trans (LinearEquiv.smulOfUnit (c.u ^ 3)), fun i => ?_⟩
  change ↑(c.u ^ 3) * (e _ : R) = _
  rw [he]
  fin_cases i <;> simp [triple]

theorem map_act (f : R →+* S) (p : Point W) :
    (act c h p).map f rfl = act (c.map f) (map_eq c f h) (p.map f rfl) :=
  Point.ext (map_proj c p.proj f)

theorem act_regular (p : Point W) (hp : p.Regular) :
    (act c h p).Regular := by
  apply Point.regular_of_field
  intro K _ i
  rw [map_act]
  have a : (p.map i rfl).Regular := hp.map i rfl
  rcases (p.map i rfl).cases_field with e | ⟨x,y,hx,e⟩
  · rw [e,act_origin]; exact @Point.regular_origin _ _ _
  · rw [e,Point.regular_affine] at a
    rw [e,act_affine,Point.regular_affine]
    exact nonsingular _ (map_eq c i h) a

theorem act_one (p : Point W) : act 1 (one_smul _ W) p = p :=
  Point.ext (proj_one p.proj)

theorem act_mul {U : WeierstrassCurve R} (g : d • U = V) (p : Point W) :
    act (c*d) (by rw [mul_smul,g,h]) p = act d g (act c h p) :=
  Point.ext (proj_mul c d p.proj)

def actSm (h : c • V = W) (p : SmPoint W) : SmPoint V :=
  ⟨act c h p.val,act_regular c h p.val p.property⟩

/-- Admissible change of whole cubic. -/
def morphism (h : c • V = W) : space W ⟶ space V where
  app f := act (c.map f) (map_eq c f h)
  naturality i e p := by cases e; exact (map_act _ (map_eq c _ h) i p).symm

def smMorphism (h : c • V = W) : (sm W).space ⟶ (sm V).space where
  app f := actSm (c.map f) (map_eq c f h)
  naturality i e p := Subtype.ext ((morphism c h).naturality i e p.val)

theorem morphism_bc (f : R →+* S) :
    (morphism c h).bc f = morphism (c.map f) (map_eq c f h) := rfl

theorem morphism_mul {U : WeierstrassCurve R} (g : d • U = V) :
    morphism (c*d) (by rw [mul_smul,g,h]) = morphism c h ≫ morphism d g := by
  ext S _ f p : 1
  apply Point.ext
  change proj (VariableChange.mapHom f (c*d)) p.proj = _
  rw [map_mul,proj_mul]; rfl

theorem morphism_one : morphism 1 (one_smul _ W) = 𝟙 _ := by
  ext S _ f p : 1
  apply Point.ext
  change proj (VariableChange.mapHom f 1) p.proj = _
  rw [map_one,proj_one]; rfl

theorem morphism_congr (e : c = d) :
    morphism c h = morphism d (e ▸ h) := by cases e;rfl

def spaceIso (h : c • V = W) : space W ≅ space V where
  hom := morphism c h
  inv := morphism c⁻¹ (by rw [← h, inv_smul_smul])
  hom_inv_id := by rw [← morphism_mul,morphism_congr _ _ _ (mul_inv_cancel _),morphism_one]
  inv_hom_id := by rw [← morphism_mul,morphism_congr _ _ _ (inv_mul_cancel _),morphism_one]

end Change
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic
