module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Plane.PlanePerp

/-!
# Symmetric Satake cell representative as balanced witness
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Plane

open Satake Matrix IsLocalRing

variable {n r : ℕ} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
local notation "𝓞" => integers K
local notation "κ" => resField K
local notation "ι" => algebraMap (integers K) K

def Stamp (p : ℕ) (x : Plane n r κ) (b : MGL n K) : Prop :=
  ∃ B C : Matrix (Fin n) (Fin n) 𝓞, B.map ι = b.val ∧ B * C = p ∧
    Balanced x (B.map (residue 𝓞)) (C.map (residue 𝓞))

variable (c : Cell n K r) (b : MGL n K)

private lemma integral (h : colLattice b = c.lattice) :
    ∃ B : Matrix (Fin n) (Fin n) 𝓞, B.map ι = b.val := by
  have col (j : Fin n) : (fun i => b.val i j) ∈ c.lattice := by
    rw [← h]
    refine ⟨Pi.single j 1,?_⟩
    change b.val *ᵥ extend n ι (Pi.single _ _) = _
    have w : extend n ι (Pi.single j 1) = Pi.single j 1 := by
      funext i
      change ι _ = _
      by_cases e : i = j <;> simp [e]
    rw [w]; ext; simp
  choose v _ hv using col
  exact ⟨Matrix.of (fun i j => v j i), Matrix.ext fun i j => congrFun (hv j) i⟩

private lemma lattice (h : colLattice b = c.lattice)
    (B : Matrix (Fin n) (Fin n) 𝓞) (hB : B.map ι = b.val) (v : Fin n → 𝓞) :
    extend n (residue 𝓞) v ∈ c.sub ↔ ∃ w, B *ᵥ w = v := by
  have inj : Function.Injective (extend n ι) :=
    fun _ _ e => funext fun i => Subtype.ext (congrFun e i)
  have act (w) : b.val *ᵥ extend n ι w = extend n ι (B *ᵥ w) := by
    rw [← hB, extend_mulVec]
  constructor
  · intro e
    have t : extend n ι v ∈ c.lattice := ⟨v,e,rfl⟩
    rw [← h] at t
    obtain ⟨w,hw⟩ := t
    exact ⟨w,inj ((act _).symm.trans hw)⟩
  · rintro ⟨w,rfl⟩
    have t : extend n ι (B *ᵥ w) ∈ colLattice b := ⟨w,act w⟩
    rw [h] at t
    obtain ⟨v,hv,e⟩ := t
    rw [← (inj e : v = _)]
    exact hv

local notation "res" => residue (integers K)

theorem stamp (hr : r ≤ n) (h : colLattice b = c.lattice) (hs : b.valᵀ = b.val)
    (p : ℕ) (hp : (p : κ) = 0) :
    Stamp p (turnCell hr c) b := by
  obtain ⟨B,hB⟩ := integral c b h
  have e : (res).mapMatrix (p : Matrix (Fin n) (Fin n) 𝓞) = 0 := by
    rw [map_natCast, ← nsmul_one, ← Nat.cast_smul_eq_nsmul κ, hp, zero_smul]
  have get (j : Fin n) : ∃ w, B *ᵥ w = fun i => (p : Matrix (Fin n) (Fin n) 𝓞) i j := by
    rw [← lattice c b h B hB]
    have g (i) : res ((p : Matrix (Fin n) (Fin n) 𝓞) i j) = 0 :=
      Matrix.ext_iff.mpr e i j
    exact (show extend n res _ = 0 from funext g).symm ▸ c.sub.zero_mem
  choose f hf using get
  let C := Matrix.of fun i j => f j i
  have bc : B * C = p := Matrix.ext fun i j => congrFun (hf j) i
  have sym : (B.map res)ᵀ = B.map res := by
    rw [← hB] at hs
    exact Matrix.ext fun i j => congrArg res (Subtype.ext (Matrix.ext_iff.mpr hs i j))
  have sur : Function.Surjective (extend n res) := by
    intro v
    choose w hw using fun i => residue_surjective (v i)
    exact ⟨w,funext hw⟩

  have im (x) : x ∈ c.sub ↔ ∃ y, B.map res *ᵥ y = x := by
    constructor
    · obtain ⟨v,rfl⟩ := sur x
      rw [lattice c b h B hB]
      rintro ⟨w,rfl⟩
      exact ⟨_,extend_mulVec ..⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨w,rfl⟩ := sur y
      rw [extend_mulVec, lattice c b h B hB]
      exact ⟨w,rfl⟩
  have ker (x) : x ∈ (turnCell hr c).kernel ↔ B.map res *ᵥ x = 0 :=
    perp_image _ _ sym im x
  have nil : B.map res * C.map res = 0 :=
    (map_mul (res).mapMatrix B C).symm.trans ((congrArg _ bc).trans e)
  exact ⟨B,C,hB,bc,fun _ => (ker _).mp,fun _ => (ker _).mpr (by
    rw [mulVec_mulVec,nil,zero_mulVec])⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Plane
