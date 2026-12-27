module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples.Back
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Symbol
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.RationalImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bridge

/-!
# Equivalence of geometric backing criteria

Definitional overlap on functors of points, plot topology, truncated path
space. Compare Galois condition using finite-cover detectability at every
modulus; convergence in weak path coordinates.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Back

open BSDSpec.Samples
open Common
open PathTest
open scoped Analytic

attribute [local instance] plotTopology

section
open CategoryTheory AlgebraicGeometry

variable {K : Type} [Field K] {X Y : Sch K}

abbrev data (X : Sch K) : Data K := ⟨X.pt, X.map⟩

abbrev model (m : X.Model) : Model (data X) :=
  ⟨m.obj, m.equiv, fun i h x => congrArg (·.left) (m.naturality i h x)⟩

abbrev schemeModel {A : Data K} (m : Model A) : SchemeModel (@A.pt) (@A.map) :=
  ⟨m.obj, m.equiv, fun i h x => Over.OverMorphism.ext (m.natural i h x)⟩

abbrev toModel (m : Model (data X)) : X.Model := schemeModel m

lemma realize {A : Data K} (h : Nonempty (Model A)) : ∃ X : Sch K, data X = A :=
  ⟨⟨A.pt, A.map, h.map schemeModel⟩, rfl⟩

abbrev hom (u : X ⟶ Y) : Hom (data X) (data Y) := ⟨u.app, u.naturality⟩
abbrev mor (u : Hom (data X) (data Y)) : X ⟶ Y := ⟨u.app, u.natural⟩

lemma has_iff (P : MorphismProperty Scheme) [P.RespectsIso] (u : X ⟶ Y) :
    Has P (hom u) ↔ P u.scheme.left := by
  constructor
  · rintro ⟨m,n,f,p,h⟩
    apply (Sch.prop_modelHom_iff P (toModel m) (toModel n) u).mp
    have e : Sch.modelHom (toModel m) (toModel n) u = f := by
      apply Sch.modelHom_ext
      intro S _ i x
      exact (Sch.modelHom_app _ _ _ _ _).trans (h i x).symm
    exact e.symm ▸ p
  · exact fun p => ⟨model X.model, model Y.model, u.scheme, p, Sch.modelHom_app _ _ _⟩

lemma curve_iff (X : Sch K) : Curve (data X) ↔ X.IsAffineCurve := by
  constructor
  · rintro ⟨m,h,i,j⟩
    exact ⟨(Sch.prop_model_iff (@IsAffineHom) (toModel m) X.model).mp h,
      (Sch.prop_model_iff (@SmoothOfRelativeDimension 1) (toModel m) X.model).mp i,
      (Sch.prop_model_iff (@GeometricallyConnected) (toModel m) X.model).mp j⟩
  · exact fun h => ⟨model X.model, h.affine, h.smoothDim, h.connected⟩

abbrev fe : MorphismProperty Scheme.{0} := @IsFinite ⊓ @Etale

abbrev cov (D : TruncPath.Cover X) : Cover (data X) :=
  ⟨data D.Y, hom D.f, (has_iff fe _).mpr ⟨D.fin,D.etale⟩⟩

lemma cov_surj (X : Sch K) : Function.Surjective (cov (X := X)) := by
  rintro ⟨A,f,h⟩
  obtain ⟨Y,rfl⟩ := realize (A := A) ⟨h.choose⟩
  obtain ⟨i,j⟩ := (has_iff fe (mor f)).mp h
  exact ⟨⟨Y,mor f,j,i⟩, rfl⟩

lemma cusp_iff (Z : Sch ℂ) (x : ℂ → Z.pts ℂ) :
    Cusp (data Z) x ↔ TruncPath.Cusp Z (Real.exp 1) x := by
  constructor
  · rintro ⟨C,U,j,f,v,⟨m,p⟩,h,h'⟩
    obtain ⟨A,rfl⟩ := realize ⟨m⟩
    obtain ⟨B,rfl⟩ := realize ⟨h.choose⟩
    exact ⟨A,B,mor j,mor f,v,⟨toModel m,p⟩,(has_iff _ (mor j)).mp h,h'⟩
  · rintro ⟨C,U,j,f,v,⟨m,p⟩,h,h'⟩
    exact ⟨data C,data U,hom j,hom f,v,⟨model m,p⟩,(has_iff _ j).mpr h,h'⟩

end

-- Definitional comparison of the two `diff` recursions
set_option smartUnfolding false

section
open TruncPath hiding P Arc cx Flag Cusp diff Cover

variable {T : Type} [TopologicalSpace T] {x y : T} {d : ℕ}

lemma W_eq_aux (n : ℕ) :
    (Submodule.span ℂ {v | ∃ l : List (Arc x x), l.length = n ∧ ∃ p : Arc x x,
      v = TruncPath.diff (cls ℂ d) l p}) = length n := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨l,hl,p,rfl⟩
    change _ ∈ length n
    cases n with
    | zero => trivial
    | succ n =>
      by_cases h : n ≤ d
      · rw [mem_length_succ h, ← diff_post]
        simp only [trunc_cls]
        exact order_cls _ _ _ hl _
      · rw [(order_cls ℂ d).mono (by omega : d+1 ≤ n+1) _ hl]
        exact Submodule.zero_mem _
  · set S : Submodule ℂ (TruncPath.P ℂ d x x) := Submodule.span ℂ _
    intro v hv
    apply (Submodule.Quotient.mk_eq_zero S).mp
    apply length_killed S.mkQ _ _ hv
    intro l hl p
    rw [diff_post]
    exact (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨l,hl,p,rfl⟩)

lemma W_eq (d : ℕ) (x : T) : W d x = length := funext W_eq_aux

abbrev flag (F : TruncPath.Flag d x) : Flag d x :=
  ⟨F, fun p => (append p).toLinearMap, fun _ _ => append_cls ..⟩

lemma flag_surj (x : T) (d : ℕ) : Function.Surjective (flag (x := x) (d := d)) := by
  rintro ⟨F,m,h⟩
  use F
  unfold flag
  congr 1
  funext y p
  change (append p).toLinearMap = m p
  ext q
  exact (append_cls ..).trans (h p q).symm

lemma split_iff (F : TruncPath.Flag d x) (K : Submodule ℂ (P d x x)) :
    (flag F).Split K ↔ Split length K (F x) := by
  rw [PathTest.Flag.Split, W_eq]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.disj,h.covers⟩⟩

lemma good_iff (Z : Sch ℂ) (u : Z.pts ℂ) (F : TruncPath.Flag d u) :
    Good (data Z) (flag F) ↔ GoodFil Z d u F := by
  constructor
  · intro h
    refine ⟨h.unit, ?_, ?_, ?_⟩
    · intro v p i
      have e := h.graded v p i
      rw [W_eq] at e
      exact e
    · intro D hd p h₁ h₂ K k
      exact h.interior D hd p.x p.q h₁ h₂ K ((split_iff F K).mpr k)
    · intro p h₁ h₂ K k
      exact h.cusp p.x p.q ((cusp_iff Z _).mpr h₁) h₂ K ((split_iff F K).mpr k)
  · intro h
    refine ⟨h.unit, ?_, ?_, ?_⟩
    · intro v p i
      rw [W_eq]
      exact h.graded v p i
    · intro D hd t p h₁ h₂ K k
      exact h.interior D hd ⟨t,p⟩ h₁ h₂ K ((split_iff F K).mp k)
    · intro t p h₁ h₂ K k
      exact h.cusp ⟨t,p⟩ ((cusp_iff Z _).mp h₁) h₂ K ((split_iff F K).mp k)

end

open TruncPath hiding P Arc cx Flag Cusp diff Cover
open Filter Topology

variable {X : Sch ℚ} {a b : X.pts ℚ} {d : ℕ}

abbrev approx (g : GalAbs ℚ) (p : RatArc X a b) : Filter (RatArc X a b) :=
  approach atlas (X := data X) (x := a) (y := b) g p

abbrev lifts (D : TruncPath.Cover (base X)) (e : Ω →+* ℂ) (p : RatArc X a b) :
    D.fiber (basept X a) → D.fiber (basept X b) → Prop :=
  Lifts atlas (X := data X) (x := a) (y := b) (cov D) e p

lemma lifts_eq (D : TruncPath.Cover (base X)) (e : Ω →+* ℂ) (p : RatArc X a b) :
    lifts D e p = D.Reaches (sent e p) := by
  funext v w
  apply propext
  unfold TruncPath.Cover.Reaches
  simp only [sent, Equiv.coe_fn_mk, send, Path.Homotopic.Quotient.cast_cast]
  constructor
  · rintro ⟨_,_,q,_,_,h⟩
    exact ⟨q,h⟩
  · rintro ⟨q,h⟩
    exact ⟨(sect X e).continuous, (D.arch e).continuous, q, _, _, h⟩

lemma approx_eq (g : GalAbs ℚ) (p : RatArc X a b) :
    approx g p = ⨅ D : TruncPath.Cover (base X),
      principal {q | D.Reaches (sent baseEmb p) = D.Reaches (sent (emb g) q)} := by
  simp only [← lifts_eq]
  exact (cov_surj (base X)).iInf_comp _ |>.symm

variable [X.IsAffineCurve]

lemma approx_neBot (g : GalAbs ℚ) (p : RatArc X a b) : (approx g p).NeBot := by
  classical
  have h (S : Finset (TruncPath.Cover (base X))) :
      ∃ q : RatArc X a b, Matches S.toList (sent baseEmb p) (sent (emb g) q) := by
    obtain ⟨q,h⟩ := exists_matches (sent baseEmb p) (emb g) S.toList
    obtain ⟨r,rfl⟩ := (sent (emb g)).surjective q
    exact ⟨r,h⟩
  choose q h using h
  suffices Tendsto q atTop (approx g p) from this.neBot
  rw [approx_eq]
  refine tendsto_iInf.mpr fun D => tendsto_principal.mpr ?_
  filter_upwards [eventually_finset_mem_atTop D] with S hD
  exact h S D (Finset.mem_toList.mpr hD)

lemma tendsto_gal (ℓ : Nat.Primes)
    (l : Module.Dual ℚ_[ℓ] (RatP X ℚ_[ℓ] d a b)) (g : GalAbs ℚ) (p : RatArc X a b) :
    Tendsto (fun q => l (cls _ _ q)) (approx g p)
      (𝓝 (l (galQ X d a b ℓ g (cls _ _ p)))) := by
  simp only [← extend_cls (R := ℤ_[ℓ]) ℚ_[ℓ], RatIntegral.gal_ext, approx_eq]
  refine Spool.tendsto_dual (fun n => ?_) l
  obtain ⟨D,y,-,det⟩ :=
    TruncPath.Cover.exists_detector (base X) d (ℓ.1^n) (basept X a) (emb g)
  refine Eventually.filter_mono (iInf_le _ D) (eventually_principal.mpr fun q h => ?_)
  have mh : Matches [D] (sent baseEmb p) (sent (emb g) q) :=
    fun _ i => List.mem_singleton.mp i ▸ h
  rw [RatIntegral.mod_eq, extend_cls, extend_cls]
  exact (RatFinite.of_walk det (mh.walk D (by simp) y)).symm

open P4.Symbol (prolong prolong_cls)

variable {ι : Type}

lemma tendsto_readout (ℓ : Nat.Primes) (t : RatP X ℚ d a b →ₗ[ℚ] (ι → ℚ))
    (g : GalAbs ℚ) (p : RatArc X a b) :
    Tendsto (fun q i => (t (cls _ _ q) i : ℚ_[ℓ])) (approx g p)
      (𝓝 (prolong ℚ_[ℓ] t (galQ X d a b ℓ g (cls _ _ p)))) := by
  simp only [tendsto_pi_nhds, ← prolong_cls]
  intro i
  exact tendsto_gal ℓ ((LinearMap.proj i).comp (prolong ℚ_[ℓ] t)) g p

omit [X.IsAffineCurve] in
lemma descend (r : ι → ℂ) (t : RatArc X a b → ι → ℚ)
    (k : RatP X ℂ d a b →ₗ[ℂ] (ι → ℂ))
    (h : ∀ p, k (cls _ _ p) = (fun i => (t p i : ℂ)) + r) :
    ∃ l : RatP X ℚ d a b →ₗ[ℚ] (ι → ℚ),
      t = (fun p => l (cls _ _ p)) ∧ k = prolong ℂ l + aug.smulRight r := by
  let inc : (ι → ℚ) →+ (ι → ℂ) :=
    ⟨⟨fun x i => x i, by ext; simp⟩, fun _ _ => by ext; simp⟩
  have hi : Function.Injective inc :=
    fun _ _ e => funext fun i => Rat.cast_injective (α := ℂ) (congrFun e i)
  have order : TruncPath.Order (d+1) (fun p => inc (t p)) := by
    convert (order_cls ℂ d).post (k - aug.smulRight r) using 1
    funext p; simp [h, inc]
  have o : TruncPath.Order (d+1) t := by
    intro l hl p
    apply hi
    rw [← diff_post, order l hl, map_zero]
  refine ⟨TruncPath.lift ℚ d t o, by ext; simp, ?_⟩
  ext p i
  simp [h, prolong_cls]

open scoped _root_.Matrix

variable {V : P4.Coeff}

lemma backing (s : P4.Symbol V) (B : s.Backing) :
    Nonempty (Backing atlas (markEquiv V s)) := by
  let k : RatP B.X ℂ B.d B.a B.b →ₗ[ℂ] (V.ι → ℂ) := prolong ℂ B.t + aug.smulRight s.arch
  have hk : B.F _ ≤ k.ker := fun x hx => LinearMap.mem_ker.mpr (B.fil x hx)
  refine ⟨{
    X := data B.X
    curve := (curve_iff B.X).mpr B.curve
    x := B.a
    y := B.b
    t := fun p => B.t (cls _ _ p)
    d := B.d
    f := flag B.F
    good := (good_iff (B.X.bc incQ) _ B.F).mpr B.good
    period := ⟨k, ?_, hk⟩
    realizable := approx_neBot (X := B.X)
    galois := ?_
  }⟩
  · change ∀ p, k (cls _ _ p) =
      (fun j => (B.t (cls _ _ p) j : ℂ)) + s.arch
    intro p; ext; simp [k, prolong_cls]
  · intro ℓ g p
    have h := tendsto_readout ℓ B.t g p
    rw [B.gal, aug_cls, one_smul, show prolong ℚ_[ℓ] B.t (cls _ _ p) =
      fun j => (B.t (cls _ _ p) j : ℚ_[ℓ]) from funext (prolong_cls _ _ _)] at h
    exact h

lemma gal_of_tendsto (s : P4.Symbol V) (t : RatP X ℚ d a b →ₗ[ℚ] (V.ι → ℚ))
    (ℓ : Nat.Primes) (g : GalAbs ℚ)
    (h : ∀ p, Tendsto (fun q j => (t (cls _ _ q) j : ℚ_[ℓ])) (approx g p)
      (𝓝 (V.actQ ℓ g *ᵥ (fun j => (t (cls _ _ p) j : ℚ_[ℓ])) + s.z ℓ g)))
    (x : RatP X ℚ_[ℓ] d a b) :
    prolong ℚ_[ℓ] t (galQ X d a b ℓ g x) =
      V.actQ ℓ g *ᵥ prolong ℚ_[ℓ] t x + aug x • s.z ℓ g := by
  induction x using TruncPath.P.inductionOn with
  | cls p =>
    have := approx_neBot g p
    rw [tendsto_nhds_unique (tendsto_readout ℓ t g p) (h p), aug_cls, one_smul,
      show prolong ℚ_[ℓ] t (cls _ _ p) = _ from funext (prolong_cls _ _ _)]
  | zero => simp
  | add _ _ hx hy =>
    simp only [map_add, hx, hy, Matrix.mulVec_add, add_smul]
    exact add_add_add_comm ..
  | smul _ _ hx => simp [hx, Matrix.mulVec_smul, smul_add, mul_smul]

lemma backing' (s : P4.Symbol V) : Backing atlas (markEquiv V s) → Nonempty s.Backing := by
  rintro ⟨A,h,x,y,t,n,f,hf,⟨k,hk,h0⟩,-,hg⟩
  obtain ⟨Z,rfl⟩ := realize ⟨h.choose⟩
  have : Z.IsAffineCurve := (curve_iff Z).mp h
  obtain ⟨F,rfl⟩ := flag_surj (TruncPath.cx Z x) n f
  obtain ⟨l,rfl,rfl⟩ := descend (X := Z) (a := x) (b := y) (d := n) s.arch t k hk
  exact ⟨{
    X := Z
    d := n
    a := x
    b := y
    F := F
    good := (good_iff (Z.bc incQ) _ F).mp hf
    t := l
    fil := fun _ hx => LinearMap.mem_ker.mp (h0 hx)
    gal := fun ℓ g => gal_of_tendsto s l ℓ g (hg ℓ g)
  }⟩

public theorem iff_backed (s : P4.Symbol V) :
    Backed atlas (markEquiv V s) ↔ s.Backed := by
  constructor
  · rintro ⟨r,c,⟨b⟩⟩
    exact ⟨r,c,backing' s b⟩
  · rintro ⟨r,c,⟨b⟩⟩
    exact ⟨r,c,backing s b⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Back
