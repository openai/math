module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Ground
import Mathlib.Analysis.Normed.Field.Instances

/-!
# Field seminorms and their completions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

section Tools

variable {A : Type*} [CommRing A] {K F : Type*}
  [NormedField K] [NormedField F]

/-- Continuous extension, by closing the graph. -/
lemma extend_complete [CompleteSpace K] [CompleteSpace F] (f : A →+* K) (g : A →+* F)
    (hf : DenseRange f) (h : ∀ a, ‖g a‖ = ‖f a‖) :
    ∃ i : K →+* F, (∀ x, ‖i x‖ = ‖x‖) ∧ ∀ a, i (f a) = g a := by
  let S := (f.prod g).range.topologicalClosure
  have : CompleteSpace S := (Subring.isClosed_topologicalClosure _).completeSpace_coe
  have he (x : S) : ‖x.val.2‖ = ‖x.val.1‖ :=
    closure_minimal (s := ((f.prod g).range : Set (K × F))) (by rintro _ ⟨a,rfl⟩; exact h a)
      (isClosed_eq continuous_snd.norm continuous_fst.norm) x.property
  let p := (RingHom.fst K F).comp S.subtype
  have hp : Isometry p := AddMonoidHomClass.isometry_of_norm _ fun x => by
    exact (max_eq_left (he x).le).symm
  let lifts (a) : S := ⟨_, Subring.le_topologicalClosure _ ⟨a,rfl⟩⟩
  have surj : Function.Surjective p := fun x =>
    closure_minimal (by rintro _ ⟨a,rfl⟩; exact ⟨lifts a, rfl⟩)
      hp.isClosedEmbedding.isClosed_range (hf x)
  let e := RingEquiv.ofBijective p ⟨hp.injective, surj⟩
  refine ⟨((RingHom.snd K F).comp S.subtype).comp e.symm.toRingHom, ?_, ?_⟩
  · intro x; exact (he _).trans (congrArg norm (e.apply_symm_apply x))
  · intro a; exact congrArg (fun x : S => x.val.2) (e.symm_apply_apply (lifts a))

@[instance_reducible]
def valuedVia (f : K →+* F) (h : ∀ a, ‖f a‖ = ‖a‖) : NormedAlgebra K F where
  toAlgebra := f.toAlgebra
  norm_smul_le x y := le_of_eq (by change ‖f x * y‖ = _; rw [norm_mul,h])

end Tools

structure WidgetPacket (q : Nat.Primes) (L : Type) [CommRing L] [Algebra ℂ L]
    (v : L → ℝ) where
  k : Type
  [field : NontriviallyNormedField k]
  [complete : CompleteSpace k]
  [ultra : IsUltrametricDist k]
  map : L →+* k
  norm (a : L) : ‖map a‖ = v a
  dense : DenseRange map
  scalar (c : ℂ) : v (algebraMap ℂ L c) = ‖atPlace q c‖

/-- A field seminorm at the chosen place. Used on Artinian ℂ-algebras.
Packaged as a function realizable by a dense map to a complete field. -/
structure Widget (q : Nat.Primes) (L : Type) [CommRing L] [Algebra ℂ L] where
  val : L → ℝ
  good : Nonempty (WidgetPacket q L val)

namespace Widget

variable {q : Nat.Primes} {L : Type} [CommRing L] [Algebra ℂ L]

instance : FunLike (Widget q L) L ℝ where
  coe v := v.val
  coe_injective := by rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl

@[ext] lemma ext {v w : Widget q L} (h : ∀ a, v a = w a) : v = w := DFunLike.ext _ _ h

variable (v : Widget q L)

opaque pkg : WidgetPacket q L v := Classical.choice v.good

/-- Completed field. -/
def K : Type := v.pkg.k

instance : NontriviallyNormedField v.K := v.pkg.field
instance : CompleteSpace v.K := v.pkg.complete
instance : IsUltrametricDist v.K := v.pkg.ultra

instance : NormedAlgebra (Cp q) v.K :=
  valuedVia ((v.pkg.map.comp (algebraMap ℂ L)).comp (atPlace q).symm.toRingHom) (fun a =>
    (v.pkg.norm _).trans ((v.pkg.scalar _).trans (congrArg norm ((atPlace q).apply_symm_apply a))))

instance : Algebra ℂ v.K := archAlgebra q _
instance : IsScalarTower ℂ (Cp q) v.K := archTower q _
instance : CharZero v.K := field_charZero q v.K

def pt : L →ₐ[ℂ] v.K where
  __ := v.pkg.map
  commutes' c := by
    change v.pkg.map _ = v.pkg.map (algebraMap ℂ L ((atPlace q).symm (atPlace q c)))
    rw [RingEquiv.symm_apply_apply]

lemma norm_pt (a) : ‖v.pt a‖ = v a := v.pkg.norm a
lemma dense : DenseRange v.pt := v.pkg.dense
lemma scalar (c) : v (algebraMap ℂ L c) = ‖atPlace q c‖ := v.pkg.scalar c

instance : MonoidWithZeroHomClass (Widget q L) L ℝ where
  map_mul v a b := by rw [← norm_pt, map_mul, norm_mul, norm_pt,norm_pt]
  map_one v := by rw [← norm_pt, map_one, norm_one]
  map_zero v := by rw [← norm_pt, map_zero,norm_zero]

lemma nonneg (a) : 0 ≤ v a := by rw [← norm_pt]; exact norm_nonneg _
@[simp] lemma neg (a) : v (-a) = v a := by rw [← norm_pt,map_neg,norm_neg,norm_pt]
lemma add (a b) : v (a+b) ≤ max (v a) (v b) := by
  simp only [← norm_pt,map_add]
  exact IsUltrametricDist.norm_add_le_max _ _
lemma sub (a b) : v (a-b) ≤ max (v a) (v b) := by
  rw [sub_eq_add_neg]
  exact (v.add _ _).trans_eq (by rw [neg])
lemma sub_rev (a b) : v (a-b) = v (b-a) := by rw [← neg, neg_sub]
lemma add_eq {a b} (h : v a ≠ v b) : v (a+b) = max (v a) (v b) := by
  simp only [← norm_pt, map_add] at h ⊢
  exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h

lemma pos_unit {a : L} (ha : IsUnit a) : 0 < v a :=
  (v.nonneg a).lt_of_ne ((ha.map v).ne_zero.symm)

def ker : Ideal L := RingHom.ker v.pt
instance : v.ker.IsPrime := RingHom.ker_isPrime _
lemma mem_ker {a} : a ∈ v.ker ↔ v a = 0 := by rw [← norm_pt,norm_eq_zero]; rfl

lemma artin_inv {R F : Type*} [CommRing R] [IsArtinianRing R] [Field F]
    (f : R →+* F) (z : F) (hz : z ∈ f.range) : z⁻¹ ∈ f.range := by
  by_cases h : z = 0
  · rw [h,inv_zero]; exact zero_mem _
  have : IsArtinianRing f.range := f.rangeRestrict_surjective.isArtinianRing
  obtain ⟨y,e⟩ := (IsArtinianRing.isField_of_isDomain f.range).mul_inv_cancel
    (show (⟨z,hz⟩ : f.range) ≠ 0 from mt (congrArg Subtype.val) h)
  have he : z⁻¹ = y := inv_eq_of_mul_eq_one_right (congrArg Subtype.val e)
  rw [he]
  exact y.property

section Of
variable (q) [IsArtinianRing L] {F : Type} [NormedField F]

open UniformSpace

theorem of_good (f : L →+* F) (hf : ∀ c, ‖f (algebraMap ℂ L c)‖ = ‖atPlace q c‖) :
    Nonempty (WidgetPacket q L fun a => ‖f a‖) := by
  let T := f.range.toSubfield (artin_inv f)
  let g : L →+* Completion T := Completion.coeRingHom.comp f.rangeRestrict
  have hu (x : L) : ‖g x‖ = ‖f x‖ := Completion.norm_coe _
  let : NontriviallyNormedField (Completion T) :=
    { (inferInstance : NormedField (Completion T)) with
      non_trivial := by
        obtain ⟨x,hx⟩ := NormedField.exists_one_lt_norm (Cp q)
        obtain ⟨c,rfl⟩ := (atPlace q).surjective x
        refine ⟨g (algebraMap _ _ c), ?_⟩
        rwa [hu,hf] }
  have : IsUltrametricDist (Completion T) := by
    rw [isUltrametricDist_iff_forall_norm_natCast_le_one]
    intro n
    rw [← map_natCast g, hu, ← map_natCast (algebraMap ℂ L), hf, map_natCast]
    exact isUltrametricDist_iff_forall_norm_natCast_le_one.mp inferInstance n
  exact ⟨{
    k := Completion T
    map := g
    norm := hu
    dense := Completion.denseRange_coe.mono (by
      rintro _ ⟨x,rfl⟩; obtain ⟨a,rfl⟩ := f.rangeRestrict_surjective x; exact ⟨a,rfl⟩)
    scalar := hf
  }⟩

/-- Constructor from a map to a normed field. -/
def make (f : L →+* F) (hf : ∀ c, ‖f (algebraMap ℂ L c)‖ = ‖atPlace q c‖) : Widget q L :=
  ⟨_, of_good q f hf⟩

variable [NormedAlgebra (Cp q) F] [Algebra ℂ F] [IsScalarTower ℂ (Cp q) F]

def of (f : L →ₐ[ℂ] F) : Widget q L :=
  make q f.toRingHom fun c => by
    rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, f.commutes, ← from_arch q F, norm_algebraMap']

lemma of_apply (f : L →ₐ[ℂ] F) (a) : of q f a = ‖f a‖ := rfl

end Of

section Extension

variable {F : Type*} [NormedField F]

lemma extend [CompleteSpace F] (g : L →+* F) (h : ∀ a, ‖g a‖ = v a) :
    ∃ i : v.K →+* F, (∀ x, ‖i x‖ = ‖x‖) ∧ ∀ a, i (v.pt a) = g a :=
  extend_complete v.pt.toRingHom g v.dense fun a => (h a).trans (v.norm_pt a).symm

lemma extend_alg [CompleteSpace F] [Algebra ℂ F]
    (g : L →ₐ[ℂ] F) (h : ∀ a, ‖g a‖ = v a) :
    ∃ i : v.K →ₐ[ℂ] F, (∀ x, ‖i x‖ = ‖x‖) ∧ ∀ a, i (v.pt a) = g a := by
  obtain ⟨i,hi,e⟩ := v.extend g.toRingHom h
  refine ⟨{ i with commutes' := fun c => ?_ }, hi, e⟩
  change i _ = _
  rw [← v.pt.commutes, e]
  exact g.commutes _

end Extension

variable {M : Type} [CommRing M] [Algebra ℂ M]

def comap [IsArtinianRing M] (f : M →ₐ[ℂ] L) : Widget q M :=
  /- make value defeq precomposition -/
  ⟨v ∘ f, by
    have he : v ∘ f = ⇑(of q (v.pt.comp f)) :=
      funext fun a => (v.norm_pt _).symm
    rw [he]
    exact (of q (v.pt.comp f)).good⟩

lemma comap_apply [IsArtinianRing M] (f : M →ₐ[ℂ] L) (a) : v.comap f a = v (f a) := rfl

end Widget

variable {q : Nat.Primes}
    {L M N : Type} [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M] [CommRing N] [Algebra ℂ N]

/-- Semilinearity condition on constants. -/
def Above (σ : Gq q) (f : L → M) : Prop :=
  ∀ c, f (algebraMap ℂ L c) = algebraMap ℂ M (atGal q σ c)

lemma above_one {f : L → M} (q : Nat.Primes) :
    Above (1 : Gq q) f ↔ ∀ c, f (algebraMap ℂ L c) = algebraMap ℂ M c := by
  simp [Above]

lemma Above.comp {σ τ : Gq q} {g : M → N} {f : L → M}
    (hg : Above σ g) (hf : Above τ f) : Above (σ * τ) (g ∘ f) := by
  intro c
  rw [Function.comp_apply, hf c, hg, map_mul]
  rfl

lemma Above.symm {σ : Gq q} {f : L ≃+* M} (hf : Above σ f) :
    Above σ⁻¹ (f.symm : M → L) := by
  intro c
  apply f.injective
  rw [RingEquiv.apply_symm_apply, hf, map_inv]
  simp

lemma norm_atGal (σ : Gq q) (c : ℂ) : ‖atPlace q (atGal q σ c)‖ = ‖atPlace q c‖ := by
  rw [atPlace_atGal, norm_gq]

namespace Widget

variable (v : Widget q L)

section Twist
variable {σ : Gq q} {H : Type*} [FunLike H M L] [RingHomClass H M L]
  [IsArtinianRing M] {f : H}

def twist (hf : Above σ f) : Widget q M :=
  let g := v.pt.toRingHom.comp (f : M →+* L)
  let w := make q g (fun c => by
    change ‖v.pt (f _)‖ = _
    rw [hf, norm_pt, v.scalar, norm_atGal])
  ⟨v ∘ f, by
    have he : v ∘ f = ⇑w := funext fun a => (v.norm_pt _).symm
    rw [he]
    exact w.good⟩

lemma twist_apply (hf : Above σ f) (a) : v.twist hf a = v (f a) := rfl
end Twist

section Prox
variable {T S : Type*}

/-- Two actions agree to residue precision at this field.
Normally applied to inertia semilinear operations; note for those we
require closeness only at unit scale, not all relative differences! -/
structure Prox (f g : T → L) : Prop where
  norm (a) : v (f a) = v (g a)
  near (a) : v (f a) ≤ 1 → v (f a - g a) < 1

variable {v} {f g k : T → L}

lemma Prox.refl (v : Widget q L) (f : T → L) : v.Prox f f :=
  ⟨fun _ => rfl, fun a _ => by simp⟩

lemma Prox.symm (h : v.Prox f g) : v.Prox g f := by
  refine ⟨fun a => (h.norm a).symm, fun a ha => ?_⟩
  rw [v.sub_rev]
  exact h.near _ ((h.norm a).trans_le ha)

lemma Prox.trans (h : v.Prox f g) (h' : v.Prox g k) : v.Prox f k := by
  refine ⟨fun a => (h.norm a).trans (h'.norm a), fun a ha => ?_⟩
  rw [← sub_add_sub_cancel (f a) (g a)]
  exact (v.add _ _).trans_lt (max_lt (h.near _ ha) (h'.near _ ((h.norm a).symm.trans_le ha)))

lemma Prox.comp (h : v.Prox f g) (m : S → T) : v.Prox (f ∘ m) (g ∘ m) :=
  ⟨fun _ => h.norm _, fun _ => h.near _⟩

end Prox

/-- Density without mentioning completion. -/
def Densifies {T : Type*} (f : T → L) : Prop :=
  ∀ a : L, ∀ ε > 0, ∃ b, v (f b - a) < ε

lemma densifies_iff {T : Type*} (f : T → L) :
    v.Densifies f ↔ DenseRange (v.pt ∘ f) := by
  constructor
  · intro h x
    refine closure_minimal ?_ isClosed_closure (v.dense x)
    rintro _ ⟨a,rfl⟩
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨b,hb⟩ := h a ε hε
    refine ⟨_, ⟨b,rfl⟩, ?_⟩
    rwa [dist_comm, dist_eq_norm, Function.comp_apply, ← map_sub, norm_pt]
  · intro h a ε hε
    obtain ⟨b,hb⟩ := h.exists_dist_lt (v.pt a) hε
    rw [dist_comm,dist_eq_norm,Function.comp_apply,← map_sub,norm_pt] at hb
    exact ⟨_,hb⟩

end Widget
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
