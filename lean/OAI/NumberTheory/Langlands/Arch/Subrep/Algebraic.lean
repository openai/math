module

public import OAI.NumberTheory.Langlands.Arch.Subrep.ArchIndAPI
public import OAI.NumberTheory.Langlands.HilbRep.Proj
import OAI.NumberTheory.Langlands.Arch.Subrep.Coupling
import OAI.NumberTheory.Langlands.HilbRep.Smoothing
import OAI.NumberTheory.Langlands.HilbRep.SmoothPW
import OAI.NumberTheory.Langlands.HilbRep.Basic
import OAI.NumberTheory.Langlands.HilbRep.PeterWeyl
import OAI.NumberTheory.Langlands.MaxK
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Algebraicity by admissibility

We restrict the possible values of input multilinear maps to a compact-stable
finite dimensional seed. Iterating the mixed operator gives simultaneous
sequences with jointly finite orbit under the compact. Thus all values
lie in a fixed finite dimensional space by admissibility. A polynomial
kills the operator there and we conclude by cyclicity.
-/

noncomputable section

/-!
## Finite families into an admissible representation
-/

namespace OAI.NumberTheory.Langlands.Arch.Subrep

variable {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G] {π : HilbRep G}
  {K : Subgroup G} [CompactSpace K] {I : Type}

lemma fg_smooth (U : Submodule ℂ π.Smooth) (T : Submodule ℂ π) (hT : T.FG)
    (h : ∀ x ∈ U, π.sVal x ∈ T) : U.FG := by
  have : FiniteDimensional ℂ T := Module.Finite.iff_fg.mpr hT
  apply Module.Finite.iff_fg.mp
  exact FiniteDimensional.of_injective (π.sVal.toLinearMap.restrict h)
    fun _ _ e ↦ Subtype.ext (HilbRep.Smooth.ext (congrArg Subtype.val e))

lemma seq_finite (ha : (π.res K).Admissible)
    (W : Submodule ℂ (I → π.Smooth)) (hfg : W.FG)
    (hs : ∀ g ∈ K, ∀ x ∈ W, (fun i ↦ π.sρ g (x i)) ∈ W) :
    ∃ U : Submodule ℂ π.Smooth, U.FG ∧ ∀ x ∈ W, ∀ i, x i ∈ U := by
  have : FiniteDimensional ℂ W := Module.Finite.iff_fg.mpr hfg
  let V := EuclideanSpace ℂ (Fin (Module.finrank ℂ W))
  let e : V ≃L[ℂ] W := ContinuousLinearEquiv.ofFinrankEq (by simp [V])
  let k (g : K) : W →ₗ[ℂ] W :=
    { toFun := fun x ↦ ⟨_, hs g g.property x x.property⟩
      map_add' := fun x y ↦ Subtype.ext (funext fun i ↦ map_add (π.sρ g) (x.val i) (y.val i))
      map_smul' := fun r x ↦ Subtype.ext (funext fun i ↦ map_smul (π.sρ g) r (x.val i)) }
  let op (g : K) : V →L[ℂ] V :=
    e.symm.toContinuousLinearMap.comp ((k g).toContinuousLinearMap.comp e.toContinuousLinearMap)

  have hop (g : K) x i : (e (op g x)).val i = π.sρ g ((e x).val i) := by
    change (e (e.symm _)).val i = _
    rw [e.apply_symm_apply]
    rfl
  let σ : HilbRep K :=
    { V := V
      ρ := {
        toFun := op
        map_one' := ContinuousLinearMap.ext fun x ↦
          e.injective (Subtype.ext (funext fun i ↦ by simp [hop]))
        map_mul' := fun g h ↦ ContinuousLinearMap.ext fun x ↦
          e.injective (Subtype.ext (funext fun i ↦ by simp [hop])) }
      continuous_ρ x := by
        have : Continuous fun g ↦ k g (e x) :=
          continuous_induced_rng.mpr (continuous_pi fun i ↦ (π.continuous_sρ _).comp
            continuous_subtype_val)
        exact e.symm.continuous.comp this }
  have : FiniteDimensional ℂ σ := inferInstanceAs (FiniteDimensional ℂ V)
  let f (i : I) : σ →ₗ[ℂ] π :=
    π.sVal.toLinearMap.comp ((LinearMap.proj i).comp (W.subtype.comp e.toLinearEquiv.toLinearMap))
  have hf (i) : σ.Intertwines (π.res K) (f i) := fun g x ↦
    congrArg π.sVal (hop g x i)
  let b := Module.finBasis ℂ σ
  choose S hS hmem using fun k ↦ ha.exists_fg_of_intertwines σ (b k)
  let T := ⨆ k, S k
  refine ⟨T.comap π.sVal.toLinearMap, ?_, fun x hx i ↦ ?_⟩
  · exact fg_smooth _ T (Submodule.fg_iSup _ hS) (fun _ h ↦ h)
  · let y : σ := e.symm ⟨_,hx⟩
    have he : π.sVal (x i) = f i y := by
      change _ = π.sVal ((e (e.symm _)).val i)
      rw [e.apply_symm_apply]
    change π.sVal (x i) ∈ T
    rw [he, ← b.sum_repr y, map_sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [map_smul]
    exact T.smul_mem _ ((le_iSup S k) (hmem k _ (hf i)))

end OAI.NumberTheory.Langlands.Arch.Subrep

/-!
## A seed and smooth orbit density
-/

namespace OAI.NumberTheory.Langlands.Arch.Subrep

variable {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G] {π : HilbRep G}

def orb (S : Subgroup G) (v : π.Smooth) : Submodule ℂ π.Smooth :=
  Submodule.span ℂ (Set.range fun g : S ↦ π.sρ g v)

lemma mem_orb (S : Subgroup G) (v : π.Smooth) : v ∈ orb S v :=
  Submodule.subset_span ⟨1, by simp⟩

lemma stable_orb (S : Subgroup G) (v : π.Smooth) (g : G) (hg : g ∈ S) :
    ∀ w ∈ orb S v, π.sρ g w ∈ orb S v := by
  suffices orb S v ≤ (orb S v).comap (π.sρ g).toLinearMap from fun _ hw ↦ this hw
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨h,rfl⟩
  change π.sρ g (π.sρ h v) ∈ orb S v
  exact Submodule.subset_span ⟨⟨g,hg⟩ * h, by simp⟩

lemma dense_orb (hi : π.Irred) {v : π.Smooth} (hne : v ≠ 0) :
    Dense (orb ⊤ v : Set π.Smooth) := by
  refine π.dense_smooth (fun g ↦ stable_orb ⊤ v g trivial)
    (hi.dense (S := (orb ⊤ v).map π.sVal.toLinearMap) ?_ ?_)
  · rintro g _ ⟨w,hw,rfl⟩
    exact ⟨_,stable_orb ⊤ v g trivial w hw,rfl⟩
  · intro he
    have hm := he.le (show π.sVal v ∈ (orb ⊤ v).map π.sVal.toLinearMap from
      ⟨_,mem_orb _ v,rfl⟩)
    exact hne (HilbRep.Smooth.ext hm)

public lemma seed {K : Type} [RCLike K] [LocalFld K] [IsArch K] {n : ℕ}
    {σ : HilbRep (MGL n K)} (hi : σ.Irred) : Seed σ := by
  have := hi.nontrivial
  let S := MGL.maxK n K
  have hd := σ.denseRange_sVal.dense_image σ.sVal.continuous (σ.dense_smooth_kFinite S)
  obtain ⟨_, ⟨v, hv, rfl⟩, hn⟩ := hd.exists_mem_open
    (isOpen_ne_fun continuous_id (continuous_const (y := (0 : σ)))) (exists_ne 0)
  let T := Submodule.span ℂ (Set.range fun g : S ↦ σ.ρ g v)
  refine ⟨orb S v, fg_smooth _ T hv ?_, ?_, stable_orb S v⟩
  · suffices orb S v ≤ T.comap σ.sVal.toLinearMap from fun _ hw ↦ this hw
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g,rfl⟩
    change σ.sVal _ ∈ T
    exact Submodule.subset_span ⟨g,rfl⟩
  · intro he
    have : v = 0 := he.le (mem_orb _ _)
    exact hn (by simp [this])

end OAI.NumberTheory.Langlands.Arch.Subrep

/-!
## Annihilation on a finite stable subspace
-/

namespace OAI.NumberTheory.Langlands.Arch.Subrep

variable {V : Type} [AddCommGroup V] [Module ℂ V] (T : V →ₗ[ℂ] V)

lemma shifts_nil (x) : shifts T [] x = x := rfl

lemma shifts_cons (z l x) :
    shifts T (z :: l) x = T (shifts T l x) - z • shifts T l x := rfl

lemma shifts_append (l r x) :
    shifts T (l ++ r) x = shifts T l (shifts T r x) := by
  induction l with
  | nil => rfl
  | cons z l ih => rw [List.cons_append, shifts_cons, shifts_cons, ih]

lemma exists_killing (W : Submodule ℂ V) (hfg : W.FG) (h : ∀ x ∈ W, T x ∈ W) :
    ∃ l : List ℂ, l ≠ [] ∧ ∀ x ∈ W, shifts T l x = 0 := by
  induction hn : Module.finrank ℂ W using Nat.strong_induction_on generalizing W with
  | h n ih =>
    have : FiniteDimensional ℂ W := Module.Finite.iff_fg.mpr hfg
    rcases subsingleton_or_nontrivial W with hs|hs
    · refine ⟨[0], by simp, fun x hx ↦ ?_⟩
      rw [show x = 0 from congrArg Subtype.val (hs.elim ⟨_,hx⟩ 0), map_zero]
    obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue (T.restrict h)
    let f := (shifts T [z]).comp W.subtype
    have hk : f.ker ≠ ⊥ := by
      obtain ⟨x,hx,hne⟩ := hz.exists_hasEigenvector
      have : x ∈ f.ker := sub_eq_zero.mpr (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx))
      intro he; rw [he] at this; exact hne this
    have hd : Module.finrank ℂ f.range < n := by
      have : Nontrivial f.ker := Submodule.nontrivial_iff_ne_bot.mpr hk
      rw [← hn, ← f.finrank_range_add_finrank_ker]
      exact Nat.lt_add_of_pos_right Module.finrank_pos
    have hh : ∀ x ∈ f.range, T x ∈ f.range := by
      rintro _ ⟨x,rfl⟩
      refine ⟨⟨T x,h _ x.property⟩, ?_⟩
      change _ = T (T x - z • x.val)
      rw [map_sub, map_smul]
      rfl
    obtain ⟨l, -, hl⟩ := ih _ hd f.range (Module.Finite.iff_fg.mp inferInstance) hh rfl
    refine ⟨l ++ [z], by simp, fun x hx ↦ ?_⟩
    rw [shifts_append]
    exact hl _ ⟨⟨_,hx⟩, rfl⟩

lemma exists_killing_of_fg (W : Submodule ℂ V) (hfg : W.FG) :
    ∃ l : List ℂ, l ≠ [] ∧ ∀ x, (∀ r, shifts T r x ∈ W) → shifts T l x = 0 := by
  let U := ⨅ r, W.comap (shifts T r)
  have hu x : x ∈ U ↔ ∀ r, shifts T r x ∈ W := Submodule.mem_iInf _
  have hs : ∀ x ∈ U, T x ∈ U := by
    intro x hx
    refine (hu _).mpr fun r ↦ ?_
    have h := (hu x).mp hx (r ++ [(0 : ℂ)])
    rw [shifts_append, shifts_cons, shifts_nil, zero_smul, sub_zero] at h
    exact h
  obtain ⟨l, hne, hl⟩ := exists_killing T U (hfg.of_le (fun _ hx ↦ (hu _).mp hx [])) hs
  exact ⟨l, hne, fun x hx ↦ hl x ((hu _).mpr hx)⟩

end OAI.NumberTheory.Langlands.Arch.Subrep

/-!
## Finite orbits in coupling space
-/

namespace OAI.NumberTheory.Langlands.Arch.Subrep

open scoped InnerProductSpace
open Matrix Function

variable {K : Type} [RCLike K] [LocalFld K] [IsArch K] {n : ℕ}
  (π : HilbRep (MGL n K))

variable (I : Type) [Fintype I] [DecidableEq I]

def mapsIn (W : Submodule ℂ π.Smooth) : Submodule ℂ (Maps π I) where
  carrier := {f | ∀ u, f u ∈ W}
  zero_mem' _ := W.zero_mem
  add_mem' hf hg u := W.add_mem (hf u) (hg u)
  smul_mem' c _ hf u := W.smul_mem c (hf u)

variable {π I}

omit [LocalFld K] [IsArch K] in
lemma expand (f : Maps π I) (u) :
    f u = ∑ s : I → Idx n K, (∏ i, (frame n K).repr (u i) (s i)) • f (frame n K ∘ s) := by
  simpa only [Module.Basis.sum_repr, MultilinearMap.map_smul_univ] using!
    f.map_sum (fun i b ↦ (frame n K).repr (u i) b • frame n K b)

variable {W : Submodule ℂ π.Smooth}

omit [LocalFld K] [IsArch K] in
lemma fg_mapsIn (hw : W.FG) : (mapsIn π I W).FG := by
  let T : mapsIn π I W →ₗ[ℂ] (I → Idx n K) → W :=
    { toFun := fun f s ↦ ⟨_, f.property (frame n K ∘ s)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : FiniteDimensional ℂ W := Module.Finite.iff_fg.mpr hw
  refine Module.Finite.iff_fg.mp (FiniteDimensional.of_injective T ?_)
  intro f g he
  apply Subtype.ext
  apply MultilinearMap.ext; intro u
  rw [expand _ u, expand _ u]
  exact Finset.sum_congr rfl fun s _ ↦ congrArg (_ • ·) (congrArg Subtype.val (congrFun he s))

variable (π) in
def record (u : I → Col n K) : Maps π I →ₗ[ℂ] List ℂ → π.Smooth where
  toFun f l := Q π l f u
  map_add' _ _ := funext fun l ↦ by simp
  map_smul' _ _ := funext fun l ↦ by simp

def records (I : Type) [Fintype I] [DecidableEq I] (W : Submodule ℂ π.Smooth) :=
  ⨆ s : I → Idx n K, (mapsIn π I W).map (record π (frame n K ∘ s))

lemma record_mem {f : Maps π I} (hf : f ∈ mapsIn π I W) (u) :
    record π u f ∈ records I W := by
  have he : record π u f =
      ∑ s : I → Idx n K, (∏ i, (frame n K).repr (u i) (s i)) • record π (frame n K ∘ s) f := by
    funext l
    rw [Finset.sum_apply]
    exact expand (Q π l f) u
  rw [he]
  refine Submodule.sum_mem _ fun s _ ↦ Submodule.smul_of_tower_mem _ _ ?_
  exact Submodule.mem_iSup_of_mem s ⟨_, hf, rfl⟩

def doAct (g : MGL n K) (f : Maps π I) : Maps π I :=
  ((π.sρ g).restrictScalars ℝ).toLinearMap.compMultilinearMap <|
    f.compLinearMap fun _ ↦ g⁻¹.val.mulVecLin.restrictScalars ℝ

omit [Fintype I] [DecidableEq I] in
lemma doAct_cov (g : MGL n K) (f : Maps π I) (u) :
    π.sρ g (f u) = doAct g f (act g u) := by
  change _ = π.sρ g (f (act g⁻¹ (act g u)))
  rw [show act g⁻¹ (act g u) = u by funext i; simp [act, mulVec_mulVec]]


lemma records_stable (hs : Stable π W) (g) (hg : g ∈ MGL.maxK n K) :
    ∀ x ∈ records I W, (fun l ↦ π.sρ g (x l)) ∈ records I W := by
  let op : (List ℂ → π.Smooth) →ₗ[ℂ] List ℂ → π.Smooth :=
    LinearMap.pi fun l ↦ (π.sρ g).toLinearMap.comp (LinearMap.proj l)
  suffices records I W ≤ (records I W).comap op from fun _ hx ↦ this hx
  refine iSup_le fun s ↦ ?_
  rintro _ ⟨f, hf, rfl⟩
  have he : op (record π (frame n K ∘ s) f) =
      record π (act g (frame n K ∘ s)) (doAct g f) :=
    funext fun l ↦ Q_cov π g (doAct_cov g f) l _
  rw [Submodule.mem_comap, he]
  exact record_mem (f := doAct g f) (fun u ↦ hs g hg _ (hf (act g⁻¹ u))) _

lemma records_fg (hw : W.FG) : (records I W).FG :=
  Submodule.fg_iSup _ fun _ ↦ (fg_mapsIn hw).map _


lemma killing_maps (hw : W.FG) (hs : Stable π W)
    (ha : (π.res (MGL.maxK n K)).Admissible) :
    ∃ l, l ≠ [] ∧ ∀ f ∈ mapsIn π I W, Q π l f = 0 := by
  obtain ⟨U, hu, he⟩ := seq_finite ha (records I W) (records_fg hw) (records_stable hs)
  obtain ⟨l, hn, hl⟩ := exists_killing_of_fg (L π) (mapsIn π I U) (fg_mapsIn hu)
  exact ⟨l, hn, fun f hf ↦ hl f (fun r u ↦ he _ (record_mem hf u) r)⟩

end OAI.NumberTheory.Langlands.Arch.Subrep

/-!
## Filtered algebraicity theorem
-/

namespace OAI.NumberTheory.Langlands.Arch.Subrep

open scoped InnerProductSpace
open Matrix

variable {K : Type} [RCLike K] [LocalFld K] [IsArch K] {n : ℕ}
  (π : HilbRep (MGL n K))

variable {I : Type} [Fintype I] [DecidableEq I]
  (φ : MultilinearMap ℝ (fun _ : I ↦ Col n K) ℝ)

lemma continuous_Q (l u) :
    Continuous fun v : π.Smooth ↦ Q π l (φ.smulRight v) u := by
  induction l generalizing u with
  | nil => exact continuous_const.smul continuous_id
  | cons z l ih =>
    simp only [Q_cons, _root_.sub_apply, _root_.smul_apply, L_apply]
    exact (continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦
      (D π _).continuous.comp (ih _)).sub ((ih u).const_smul z)

def testQ (l : List ℂ) (u : I → Col n K) : π.Smooth →L[ℂ] π.Smooth where
  toFun v := Q π l (φ.smulRight v) u
  map_add' v w := by
    rw [show φ.smulRight (v+w) = φ.smulRight v + φ.smulRight w from
      MultilinearMap.ext fun x ↦ smul_add (φ x) v w, map_add]
    rfl
  map_smul' c v := by
    rw [show φ.smulRight (c • v) = c • φ.smulRight v from
      MultilinearMap.ext fun x ↦ smul_comm (φ x) c v, map_smul]
    rfl
  cont := continuous_Q π φ _ _


variable {π}

lemma extend_killing (hi : π.Irred) {W : Submodule ℂ π.Smooth}
    (hne : W ≠ ⊥) {l} (hl : ∀ f ∈ mapsIn π I W, Q π l f = 0) (v) :
    Q π l (φ.smulRight v) = 0 := by
  obtain ⟨w, hw, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  apply MultilinearMap.ext; intro u
  let T := testQ π φ l u
  change v ∈ T.ker
  refine closure_minimal (s := (orb ⊤ w : Set π.Smooth)) ?_ T.isClosed_ker (dense_orb hi hn v)
  change orb ⊤ w ≤ T.ker
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨g,-⟩,rfl⟩
  let f := φ.smulRight (π.sρ g w)
  have hh : doAct g⁻¹ f ∈ mapsIn π I W := by
    intro x
    change π.sρ g⁻¹ (φ _ • π.sρ g w) ∈ W
    rw [show ∀ r : ℝ, π.sρ g⁻¹ (r • π.sρ g w) = r • π.sρ g⁻¹ (π.sρ g w)
          from fun _ ↦ map_smul ((π.sρ g⁻¹).restrictScalars ℝ) _ _]
    apply Submodule.smul_of_tower_mem
    change (π.sρ g⁻¹ * π.sρ g) w ∈ W
    rw [← map_mul, inv_mul_cancel, map_one]
    exact hw
  change Q π l f u = 0
  have he := Q_cov π g⁻¹ (doAct_cov _ f) l u
  rw [hl _ hh] at he
  rw [show Q π l f u = (π.sρ g * π.sρ g⁻¹) (Q π l f u) by
    rw [← map_mul, mul_inv_cancel, map_one]; rfl]
  change π.sρ g (π.sρ g⁻¹ _) = 0
  rw [he, _root_.zero_apply, map_zero]


public theorem algebraic (hi : π.Irred) (ha : (π.res (MGL.maxK n K)).Admissible) :
    Algebraic π := by
  obtain ⟨W, hw, hn, hs⟩ := seed hi
  refine algebraic_of_Q fun i ↦ ?_
  obtain ⟨l, hne, hl⟩ := killing_maps (I := TailIdx K i) hw hs ha
  exact ⟨l, hne, fun φ ↦ extend_killing φ hi hn hl⟩

end OAI.NumberTheory.Langlands.Arch.Subrep
