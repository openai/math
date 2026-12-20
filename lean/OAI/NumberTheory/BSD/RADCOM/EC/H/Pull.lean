module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Zero
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Chart
public import Mathlib.SetTheory.Cardinal.Finite
import OAI.NumberTheory.BSD.RADCOM.EC.H.Comparison

/-!
# Functoriality and basic vanishing for bundle cohomology

On admissible spaces:
* pullback composition, base-change composition, compatibility,
  action on bundle maps.
* Vanishing for `n ≥` cardinality of any atlas.
* Affine acyclicity.
* Annihilation by powers for a class vanishing on a basic open.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}
variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]
variable {ι κ : Type}


variable {n : ℕ}

namespace Bundle

variable (V : Bundle X m)

lemma H_subsingleton {T : ι → X.Sub} (h : Atlas T) (hn : Nat.card ι ≤ n) :
    Subsingleton (V.H n) :=
  have := h.finite
  have := Cech.subsingleton_of_card_le V T hn
  (Cech.toH_bijective V h n).2.subsingleton

lemma acyclic_of_affine (h : X.IsAffine) : V.Acyclic :=
  have := h.admissible
  Cech.exactCover_of_affine h V (Cech.basic_fam X)

lemma H_bounded [X.Admissible] : ∃ N, ∀ n, N ≤ n → Subsingleton (V.H n) :=
  ⟨_,fun _ => V.H_subsingleton (Cech.atlas_fam X)⟩

section

variable [X.Admissible] [Y.Admissible] [Z.Admissible]

open Cech

lemma Hpull_id (x : V.H n) : V.Hpull (𝟙 X) n x = x := by
  rw [← toH_fam x, ← toH_pull (basic_fam X), pull_id]
  rfl

lemma Hpull_Hpull (u : Y ⟶ X) (v : Z ⟶ Y) (x : V.H n) :
    (V.pull u).Hpull v n (V.Hpull u n x) = V.Hpull (v ≫ u) n x := by
  have h := basic_fam X
  rw [← toH_fam x, ← toH_pull h, ← toH_pull (basic_pull h u), ← toH_pull h]
  exact congrArg (toH _ _ _) (pull_pull u v x)

lemma Hbase_id (x : V.H n) : V.Hbase (.id A) n x = x := by
  rw [← toH_fam x, ← toH_base (basic_fam X), Cech.base_id]
  rfl

lemma Hbase_Hbase (φ : A →+* B) (ψ : B →+* C) (x : V.H n) :
    (V.base φ).Hbase ψ n (V.Hbase φ n x) = V.Hbase (ψ.comp φ) n x := by
  have h := basic_fam X
  rw [← toH_fam x, ← toH_base h, ← toH_base (basic_base h φ), ← toH_base h]
  exact congrArg (toH _ _ _) (base_base φ ψ x)

lemma Hbase_Hpull (φ : A →+* B) (u : Y ⟶ X) (x : V.H n) :
    (V.pull u).Hbase φ n (V.Hpull u n x) = (V.base φ).Hpull (u.base φ) n (V.Hbase φ n x) := by
  have h := basic_fam X
  rw [← toH_fam x, ← toH_pull h, ← toH_base h,
    ← toH_base (basic_pull h u), ← toH_pull (basic_base h φ)]
  exact congrArg (toH _ _ _) (base_pull φ u x)

variable {V} {W : Bundle X p} {a : Matrix p m X.Fn}

lemma Hpull_Hmap (u : Y ⟶ X) (ha : a ∈ V.hom W) (x : V.H n) :
    W.Hpull u n (Hmap ha n x) = Hmap (comap_mem u ha) n (V.Hpull u n x) := by
  have h := basic_fam X
  rw [← toH_fam x, ← toH_map h, ← toH_pull h, ← toH_pull h,
    ← toH_map (basic_pull h u), pull_map]

lemma Hbase_Hmap (φ : A →+* B) (ha : a ∈ V.hom W) (x : V.H n) :
    W.Hbase φ n (Hmap ha n x) = Hmap (extend_mem φ ha) n (V.Hbase φ n x) := by
  have h := basic_fam X
  rw [← toH_fam x, ← toH_map h, ← toH_base h, ← toH_base h,
    ← toH_map (basic_base h φ), base_map]

omit [X.Admissible] [Y.Admissible] in
lemma Hpull_congr {u v : Y ⟶ X} (e : u = v) (x : V.H n) :
    Hcongr (congrArg V.pull e) n (V.Hpull u n x) = V.Hpull v n x := by subst v; rfl

end

lemma Hpull_bijective [X.Admissible] (e : Y ≅ X) (n : ℕ) :
    Bijective (V.Hpull e.hom n) := by
  have e1 := Cech.pull_bijective_iso V (Cech.fam X) e n
  have e2 := Cech.toH_bijective (V.pull e.hom)
    (Cech.atlas_pull (Cech.atlas_fam X) (.iso e)) n
  exact (congrArg Bijective (funext (V.pullModel e.hom n).eqn)).mpr (e2.comp e1)

def HpullEquiv [X.Admissible] (e : Y ≅ X) (n : ℕ) :
    V.H n ≃ₗ[A] (V.pull e.hom).H n :=
  LinearEquiv.ofBijective _ (V.Hpull_bijective e n)

lemma HpullEquiv_apply [X.Admissible] (e : Y ≅ X) (x : V.H n) :
    V.HpullEquiv e n x = V.Hpull e.hom n x := rfl

lemma kill_pow [X.Admissible] {L : Line X} {s : X.Fn} (hs : s ∈ L.sects)
    (x : V.H n) (h : V.Hpull (L.D hs).ι n x = 0) :
    ∃ k : ℕ, Hmap (Bundle.smul_mem (Line.pow_mem hs k) V.one_mem) n x = 0 := by
  have bij := Cech.toH_bijective (V.pull (L.D hs).ι)
    (Cech.atlas_pull (Cech.atlas_fam X) (.D hs)) n
  have hz : Cech.cPull V (Cech.fam X) (L.D hs).ι n x = 0 :=
    bij.1 (by rw [map_zero,Cech.toH_pull (Cech.basic_fam X),Cech.toH_fam,h])
  obtain ⟨k,hk⟩ := Cech.clear_pow (Cech.basic_fam X) hs x hz
  exact ⟨k,hk.eq_zero _⟩

end Bundle

namespace Line

variable (L : Line X)

lemma H_subsingleton {T : ι → X.Sub} (h : Atlas T) (hn : Nat.card ι ≤ n) :
    Subsingleton (L.H n) := L.bundle.H_subsingleton h hn

lemma acyclic_of_affine (h : X.IsAffine) : L.Acyclic := L.bundle.acyclic_of_affine h

lemma H_bounded [X.Admissible] : ∃ N, ∀ n, N ≤ n → Subsingleton (L.H n) := L.bundle.H_bounded

variable {M : Line X} {s : X.Fn}

section

variable [X.Admissible] [Y.Admissible] [Z.Admissible]

lemma Hpull_id (x : L.H n) : L.Hpull (𝟙 X) n x = x :=
  L.bundle.Hpull_id x

lemma Hpull_Hpull (u : Y ⟶ X) (v : Z ⟶ Y) (x : L.H n) :
    (L.pull u).Hpull v n (L.Hpull u n x) = L.Hpull (v ≫ u) n x :=
  L.bundle.Hpull_Hpull u v x

lemma Hbase_id (x : L.H n) : L.Hbase (.id A) n x = x :=
  L.bundle.Hbase_id x

lemma Hbase_Hbase (φ : A →+* B) (ψ : B →+* C) (x : L.H n) :
    (L.base φ).Hbase ψ n (L.Hbase φ n x) = L.Hbase (ψ.comp φ) n x :=
  L.bundle.Hbase_Hbase φ ψ x

lemma Hbase_Hpull (φ : A →+* B) (u : Y ⟶ X) (x : L.H n) :
    (L.pull u).Hbase φ n (L.Hpull u n x) = (L.base φ).Hpull (u.base φ) n (L.Hbase φ n x) :=
  L.bundle.Hbase_Hpull φ u x

end

lemma Hpull_congr {u v : Y ⟶ X} (e : u = v) (x : L.H n) :
    Hcongr (congrArg L.pull e) n (L.Hpull u n x) = L.Hpull v n x := by subst v; rfl

lemma Hpull_bijective [X.Admissible] (e : Y ≅ X) (n : ℕ) :
    Bijective (L.Hpull e.hom n) := L.bundle.Hpull_bijective e n

def HpullEquiv [X.Admissible] (e : Y ≅ X) (n : ℕ) : L.H n ≃ₗ[A] (L.pull e.hom).H n :=
  L.bundle.HpullEquiv e n

lemma HpullEquiv_apply [X.Admissible] (e : Y ≅ X) (x : L.H n) :
    L.HpullEquiv e n x = L.Hpull e.hom n x := rfl

variable {L}

lemma comap_mem_sub (u : Y ⟶ X) (hs : s ∈ (M-L).sects) :
    u.comap s ∈ (M.pull u - L.pull u).sects :=
  (M-L).comap_mem u hs

lemma extend_mem_sub (φ : A →+* B) (hs : s ∈ (M-L).sects) :
    X.extend φ s ∈ (M.base φ - L.base φ).sects :=
  (M-L).extend_mem φ hs

lemma Hpull_Hmap [X.Admissible] [Y.Admissible] (u : Y ⟶ X)
    (hs : s ∈ (M-L).sects) (x : L.H n) :
    M.Hpull u n (Hmap hs n x) = Hmap (comap_mem_sub u hs) n (L.Hpull u n x) :=
  Bundle.Hpull_Hmap u (bundle_hom hs) x

lemma Hbase_Hmap [X.Admissible] (φ : A →+* B) (hs : s ∈ (M-L).sects) (x : L.H n) :
    M.Hbase φ n (Hmap hs n x) = Hmap (extend_mem_sub φ hs) n (L.Hbase φ n x) :=
  Bundle.Hbase_Hmap φ (bundle_hom hs) x

variable (L)

lemma mem_add_sub (hs : s ∈ M.sects) : s ∈ (M + L - L).sects := by
  rwa [add_sub_cancel_right]

lemma kill_pow [X.Admissible] (hs : s ∈ M.sects) (x : L.H n)
    (h : L.Hpull (M.D hs).ι n x = 0) :
    ∃ k : ℕ, Hmap (L.mem_add_sub (Line.pow_mem hs k)) n x = 0 := by
  obtain ⟨k,hk⟩ := L.bundle.kill_pow hs x h
  let hf : s^k • 1 ∈ L.bundle.hom (k • M + L).bundle := by
    rw [← twist_bundle]
    exact Bundle.smul_mem (Line.pow_mem hs k) L.bundle.one_mem
  refine ⟨k,?_⟩
  rw [Hmap, Bundle.Hmap_congr _ hf]
  · exact hk
  · exact Matrix.ext fun _ _ => (mul_one _).symm

end Line
end OAI.NumberTheory.BSD.RADCOM.AG
