module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Arcs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Resonance

/-!
# Normalized triples and their integral forms

See `Arcs.space` for the unnormalized triples. Here we pass to
representatives with zero trivializing value at one place.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

variable {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {S : Finset (Place ℚ)} (s : Arcs p ι κ) (v : ↥S)

def answer : s.space S →ₗ[ℚ_[p]] (ι → ℚ_[p]) where
  toFun x := x.val.2.2 v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev leaves := LinearMap.ker (answer s v)

/-- Vector space of normalized triples. -/
def Notes := ↥(leaves s v)

namespace Notes

open GroupTheory.Langlands

instance : AddCommGroup (Notes s v) := inferInstanceAs (AddCommGroup (leaves s v))
instance : Module ℚ_[p] (Notes s v) := inferInstanceAs (Module ℚ_[p] (leaves s v))

def equivalence : Notes s v ≃ₗ[ℚ_[p]] (leaves s v) :=
  LinearEquiv.refl _ (Notes s v)

def unroll : Notes s v →ₗ[ℚ_[p]] s.space S :=
  (leaves s v).subtype ∘ₗ (equivalence s v).toLinearMap

abbrev val {s : Arcs p ι κ} {v : ↥S} := fun x => unroll s v x

lemma at_base {s : Arcs p ι κ} {v : ↥S} (x : Notes s v) :
    answer s v x.val = 0 := (equivalence s v x).property

def t : Notes s v →ₗ[ℚ_[p]] (κ → ℚ_[p]) where
  toFun x := x.val.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def c (g : AbsGal ℚ) : Notes s v →ₗ[ℚ_[p]] (ι → ℚ_[p]) where
  toFun x := x.val.val.2.1 (GS.pi S g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def y (u : ↥S) : Notes s v →ₗ[ℚ_[p]] (ι → ℚ_[p]) :=
  answer s u ∘ₗ unroll s v

def Silent (w : ↥S) (x : Notes s v) :=
  t s v x = 0 ∧ (∀ g, c s v g x = 0) ∧ ∀ u, u ≠ w → y s v u x = 0

private lemma add_one {I : Type} [Fintype I] {x z : I → ℚ_[p]} (hx : ‖x‖ ≤ 1)
    (hz : ‖z‖ ≤ 1) : ‖x + z‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one] at *
  exact fun i => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx i) (hz i))

/-- Integral notes. -/
def lattice : AddSubgroup (Notes s v) where
  carrier := {x | ‖t s v x‖ ≤ 1 ∧ (∀ g, ‖c s v g x‖ ≤ 1) ∧ ∀ u, ‖y s v u x‖ ≤ 1}
  zero_mem' := by simp
  add_mem' := by
    rintro x z ⟨ht,hc,hy⟩ ⟨jt,jc,jy⟩
    refine ⟨?_, fun g => ?_, fun u => ?_⟩
    · rw [map_add]; exact add_one ht jt
    · rw [map_add]; exact add_one (hc g) (jc g)
    · rw [map_add]; exact add_one (hy u) (jy u)
  neg_mem' := by
    rintro x ⟨ht,hc,hy⟩
    exact ⟨by simpa using ht, fun g => by simpa using hc g, fun u => by simpa using hy u⟩

variable {s v}

lemma works (x : Notes s v) :
    (s.triple S).Works PadicInt.Coe.ringHom x.val.val :=
  ((s.triple S).mem_space _ _).mp x.val.property

lemma continuous_c (x : Notes s v) : Continuous (fun g => c s v g x) :=
  (works x).cont.comp (GS.pi S).continuous

lemma vanish (x : Notes s v)
    (ht : t s v x = 0) (hc : ∀ g, c s v g x = 0) (hy : ∀ u, y s v u x = 0) : x = 0 := by
  refine (equivalence s v).injective (Subtype.ext (Subtype.ext
    (Prod.ext ht (Prod.ext (funext fun q => ?_) (funext hy)))))
  obtain ⟨g,rfl⟩ := GS.surjective S q
  exact hc g

open Filter
open scoped Topology

lemma dense : Resonance.Dense p (lattice s v).subtype := by
  intro x
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_c x).continuousOn
  let B := max ‖t s v x‖ (max C ‖fun u => y s v u x‖)
  have l : Tendsto (fun n => ‖(p : ℚ_[p])‖ ^ n * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℚ_[p]))
      Padic.norm_p_lt_one).mul_const B
  obtain ⟨n, hn⟩ := (l.eventually (ge_mem_nhds zero_lt_one)).exists
  refine ⟨n, ⟨_, ?_⟩, rfl⟩
  rw [← Nat.cast_smul_eq_nsmul (R := ℚ_[p]), Nat.cast_pow]
  refine ⟨?_, fun g => ?_, fun u => ?_⟩
  all_goals rw [map_smul, norm_smul, norm_pow]
            refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hn
  · exact le_max_left ..
  · exact le_max_of_le_right (le_max_of_le_left (hC _ trivial))
  · exact le_max_of_le_right (le_max_of_le_right (norm_le_pi_norm (fun u => y s v u x) u))

lemma lattice_scale (a : ℤ_[p]) (x : lattice s v) :
    (a : ℚ_[p]) • x.val ∈ lattice s v := by
  refine ⟨?_, fun g => ?_, fun u => ?_⟩
  all_goals rw [map_smul, norm_smul]
            refine (mul_le_of_le_one_left (norm_nonneg _) a.property).trans ?_
  · exact x.prop.1
  · exact x.prop.2.1 _
  · exact x.prop.2.2 _

def scale (a : ℤ_[p]) (x : lattice s v) : lattice s v := ⟨_, lattice_scale a x⟩

def restrict {I : Type} [Fintype I]
    (f : Notes s v →ₗ[ℚ_[p]] (I → ℚ_[p])) (h : ∀ x : lattice s v, ‖f x.val‖ ≤ 1) :
    lattice s v →+ (I → ℤ_[p]) where
  toFun x i := ⟨_, (norm_le_pi_norm _ i).trans (h x)⟩
  map_zero' := funext fun i => Subtype.ext (congrFun (map_zero f) i)
  map_add' x z := funext fun i => Subtype.ext (congrFun (map_add f x.val z.val) i)

variable (s v)

def T := restrict (t s v) fun x => x.prop.1
def C (g) := restrict (c s v g) fun x => x.prop.2.1 g
def Y (u) := restrict (y s v u) fun x => x.prop.2.2 u

variable {s v}

private lemma scale_restrict {I : Type} [Fintype I] (a : ℤ_[p]) (x : lattice s v)
    (f : Notes s v →ₗ[ℚ_[p]] (I → ℚ_[p])) (h) :
    restrict f h (scale a x) = a • restrict f h x :=
  funext fun i => Subtype.ext (congrFun (map_smul f (a : ℚ_[p]) x.val) i)

lemma scale_T (a : ℤ_[p]) (x : lattice s v) : T s v (scale a x) = a • T s v x :=
  scale_restrict ..

lemma scale_C (a : ℤ_[p]) (x : lattice s v) (g) : C s v g (scale a x) = a • C s v g x :=
  scale_restrict ..

lemma scale_Y (a : ℤ_[p]) (x : lattice s v) (u) : Y s v u (scale a x) = a • Y s v u x :=
  scale_restrict ..

variable (x : lattice s v)

lemma continuous_C : Continuous (fun g => C s v g x) :=
  continuous_pi fun i => ((continuous_apply i).comp (continuous_c x.val)).subtype_mk _

lemma viaGS (g k) (e : GS.pi S g = GS.pi S k) : C s v g x = C s v k x :=
  funext fun i => Subtype.ext (congrFun (congrArg x.val.val.val.2.1 e) i)

lemma base : Y s v v x = 0 := funext fun i =>
  Subtype.ext (congrFun (show y s v v x.val = 0 from x.val.at_base) i)

open _root_.Matrix

set_option backward.isDefEq.respectTransparency.types false in
private lemma coe_vec {I J : Type} [Fintype J] (M : Matrix I J ℤ_[p]) (z : J → ℤ_[p]) (i : I) :
    ((M *ᵥ z) i : ℚ_[p]) =
      ((M.map PadicInt.Coe.ringHom) *ᵥ (fun j => (z j : ℚ_[p]))) i := by
  simp [mulVec, dotProduct]

omit [DecidableEq ι] in
private lemma primitive_aux (A : Matrix ι ι ℤ_[p]) (D : Matrix ι κ ℤ_[p]) (c y : ι → ℤ_[p]) (t : κ → ℤ_[p])
    (h : (fun i => (c i : ℚ_[p])) =
      (A.map PadicInt.Coe.ringHom) *ᵥ (fun i => (y i : ℚ_[p])) - (fun i => (y i : ℚ_[p])) +
      (D.map PadicInt.Coe.ringHom) *ᵥ (fun i => (t i : ℚ_[p]))) :
    c = A *ᵥ y - y + D *ᵥ t := by
  refine funext fun i => Subtype.ext ?_
  rw [Pi.add_apply, Pi.sub_apply, PadicInt.coe_add, PadicInt.coe_sub,
    coe_vec A, coe_vec D]
  exact congrFun h i

omit [DecidableEq ι] in
private lemma cocycle_aux (A : Matrix ι ι ℤ_[p]) (c y z : ι → ℤ_[p])
    (h : (fun i => (c i : ℚ_[p])) =
      (A.map PadicInt.Coe.ringHom) *ᵥ (fun i => (y i : ℚ_[p])) + (fun i => (z i : ℚ_[p]))) :
    c = A *ᵥ y + z := by
  refine funext fun i => Subtype.ext ?_
  rw [Pi.add_apply, PadicInt.coe_add, coe_vec A]
  exact congrFun h i

lemma cocycle (g k) :
    C s v (g*k) x = (s.ρ g) *ᵥ C s v k x + C s v g x := by
  have h := (works x.val).cocycle g (GS.pi S k)
  refine cocycle_aux _ _ _ _ ?_
  change x.val.val.val.2.1 (GS.pi S (g*k)) = _
  rw [map_mul]
  exact h

lemma primitive (u : ↥S) (σ) :
    C s v (u.val.loc.galMap σ) x =
      s.ρ (u.val.loc.galMap σ) *ᵥ Y s v u x - Y s v u x + s.δ u σ *ᵥ T s v x := by
  exact primitive_aux _ _ _ _ _ ((works x.val).primitive u σ)

end Notes
end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
