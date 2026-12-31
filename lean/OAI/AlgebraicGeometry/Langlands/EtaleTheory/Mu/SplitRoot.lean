module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inclusion
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.MV
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Zero

/-! # Splitting roots in an affine binary cover -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu

open CategoryTheory Function NumberTheory.Langlands.AG Space

variable [Concrete] {n : ℕ} [NeZero n]
  {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

section
variable (h : InvertibleOn (spec A) n)

/-- Value of an affine root of unity. -/
@[expose] public noncomputable def scalar (s : (Mu (spec A) n).gammaObj) : A :=
  ↑(Gm.test (𝟙 _) (asUnit h s)).toMul

public lemma injective_scalar : Injective (scalar h) :=
  fun _ _ e => asUnit_injective h ((Gm.test_id_bijective A).1
    (Additive.toMul.injective (Units.ext e)))

public lemma scalar_add (s t) : scalar h (s + t) = scalar h s * scalar h t := by
  erw [scalar,asUnit_add,map_add]
  rfl

public lemma scalar_pow (s) : scalar h s ^ n = 1 := by
  have e := congrArg (Gm.test (𝟙 _)) (asUnit_killed h s)
  rw [map_nsmul,map_zero] at e
  exact congrArg (fun x : Additive Aˣ => (x.toMul : A)) e

public lemma scalar_pull (f : A →+* B) (s) :
    scalar (h.pull (sp f)) ((Mu (spec A) n).gammaPull (sp f) s) =
      f (scalar h s) := by
  refine Eq.trans (congrArg
    (fun r : Gm.Section (spec B) => ((Gm.test (𝟙 _) r).toMul : B))
    (asUnit_pull h s (sp f)).symm) ?_
  rw [scalar,Gm.test_sp]
  rfl

public lemma exists_scalar (a : A) (e : a ^ n = 1) : ∃ s, scalar h s = a := by
  obtain ⟨u,rfl⟩ : IsUnit a :=
    isUnit_of_dvd_unit (dvd_pow_self _ (NeZero.ne n)) (e.symm ▸ isUnit_one)
  obtain ⟨r,hr⟩ := (Gm.test_id_bijective A).2 (Additive.ofMul u)
  obtain ⟨s,rfl⟩ := exists_asUnit h r ((Gm.test_id_bijective A).1 (by
    rw [map_nsmul,hr,map_zero]
    exact Additive.toMul.injective (Units.ext e)))
  exact ⟨s, congrArg (fun x : Additive Aˣ => (x.toMul : A)) hr⟩

end

omit [Concrete] in
private lemma res {X Y Z : Spc} {u : Y ⟶ X} {v : Z ⟶ X}
    (r : Z ⟶ Y) (e : r ≫ u = v) (i) (y) :
    ((Mu X n).resolved.res r e).H i y = (Mu Y n).pullH r i y := by
  subst v
  rfl

public theorem zero_of_split {X : Spc} (h : InvertibleOn X n)
    {u : spec A ⟶ X} {v : spec B ⟶ X} (pair : etale.Binary u v)
    {f : A →+* C} {g : B →+* C} (sq : IsPullback (sp f) (sp g) u v)
    (split : ∀ c : C, c ^ n = 1 → ∃ a b, a ^ n = 1 ∧ b ^ n = 1 ∧ f a * g b = c)
    (x : (Mu X n).H 1)
    (l : (Mu X n).pullH u 1 x = 0) (r : (Mu X n).pullH v 1 x = 0) :
    x = 0 := by
  let F := Mu (spec A) n
  let G := Mu (spec B) n
  let H := Mu (spec C) n
  have hc := h.pull (sp f ≫ u)
  have mv := pair.sh sq (Mu X n)
  obtain ⟨y,rfl⟩ := (mv.exact_left 0 x).mp ⟨l,r⟩
  obtain ⟨z,rfl⟩ := H.enter_bijective.2 y
  obtain ⟨a,b,ha,hb,e⟩ := split _ (scalar_pow hc z)
  obtain ⟨s,rfl⟩ := exists_scalar (h.pull u) a ha
  obtain ⟨t,rfl⟩ := exists_scalar (h.pull v) b hb
  rw [← scalar_pull,← scalar_pull] at e
  let s' : H.gammaObj := F.gammaPull (sp f) s
  let t' : H.gammaObj := G.gammaPull (sp g) t
  have hz : s' + t' = z :=
    injective_scalar hc ((scalar_add hc _ _).trans e)
  refine (mv.exact_right _ _).mpr ⟨F.enter s, - G.enter t, ?_⟩
  have neg : G.pullH (sp g) 0 (- G.enter t) = - H.enter t' :=
    (map_neg _ _).trans (congrArg Neg.neg (G.pullH_enter (sp g) t))
  refine (congrArg₂ (fun i j : H.H 0 => i-j)
    (F.pullH_enter (sp f) s) ((res (n := n) _ sq.w.symm 0 _).trans neg)).trans ?_
  change H.enter s' - - H.enter t' = H.enter z
  rw [sub_neg_eq_add, ← map_add,hz]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu
