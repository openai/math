module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GS

/-!
# The condition of being a Kummer cocycle

Here we only describe explicit representatives; constructions of the
classes in continuous cohomology are separate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
open CategoryTheory

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    (G : GS K) (p : Nat.Primes) (n : ℕ)

/-- The function `z` is the Kummer cocycle of `x` at `p`, for some choice
of compatible division points. -/
def IsKummer (x : G.pts K) (z : GalAbs K → G.Tp p) : Prop :=
  ∃ t : ℕ → G.pts (AlgebraicClosure K),
    t 0 = G.extend K (AlgebraicClosure K) x ∧
    (∀ k, (p : ℕ) • t (k+1) = t k) ∧
    ∀ σ k, z σ k = σ • t k - t k

/-- The function `z` is the Kummer cocycle of `x` modulo `n`, for some
choice of division point. -/
def IsKummerMod (x : G.pts K) (z : GalAbs K → ntors (G.pts (AlgebraicClosure K)) n) :
    Prop :=
  ∃ t : G.pts (AlgebraicClosure K),
    n • t = G.extend K (AlgebraicClosure K) x ∧
    ∀ σ, (z σ).val = σ • t - t

variable (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

/-- The function `z` is the Kummer cocycle of `x` at `p` over `L`, viewed
in the Tate module over `K` via `i`. -/
def IsKummerLoc (x : G.pts L) (z : GalAbs L → G.Tp p) : Prop :=
  ∃ t : ℕ → G.pts (AlgebraicClosure L),
    t 0 = G.extend L (AlgebraicClosure L) x ∧
    (∀ k, (p : ℕ) • t (k+1) = t k) ∧
    ∀ σ k, G.mapPts i (z σ k) = σ.restrictScalars K • t k - t k

/-- The function `z` is the Kummer cocycle of `x` modulo `n` over `L`,
viewed over `K` via `i`. -/
def IsKummerModLoc (x : G.pts L) (z : GalAbs L → ntors (G.pts (AlgebraicClosure K)) n) :
    Prop :=
  ∃ t : G.pts (AlgebraicClosure L),
    n • t = G.extend L (AlgebraicClosure L) x ∧
    ∀ σ, G.mapPts i (z σ).val = σ.restrictScalars K • t - t

lemma isKummerLoc_iff (x : G.pts L) (z : GalAbs L → G.Tp p) :
    G.IsKummerLoc p i x z ↔
      (G.bc (algebraMap K L)).IsKummer p x (fun σ => Tate.map (G.mapPts i) (z σ)) :=
  Iff.rfl

lemma isKummerModLoc_iff (x : G.pts L)
    (z : GalAbs L → ntors (G.pts (AlgebraicClosure K)) n) :
    G.IsKummerModLoc n i x z ↔
      (G.bc (algebraMap K L)).IsKummerMod n x (fun σ => ntors.map n (G.mapPts i) (z σ)) :=
  Iff.rfl

section Integral
variable {G p i} {H : GS K}
variable {x : G.pts K} {z : GalAbs K → G.Tp p}

lemma IsKummer.proj (h : G.IsKummer p x z) (k : ℕ) :
    G.IsKummerMod ((p : ℕ)^k) x (fun σ => Tate.proj k (z σ)) := by
  obtain ⟨t, h0, hp, hz⟩ := h
  refine ⟨t k, ?_, fun σ => hz σ k⟩
  induction k with
  | zero => rw [pow_zero, one_smul, h0]
  | succ k ih => rw [pow_succ, mul_smul, hp, ih]

lemma IsKummer.map (h : G.IsKummer p x z) (u : G ⟶ H) :
    H.IsKummer p (u.onPts _ x) (fun σ => u.onTp p (z σ)) := by
  obtain ⟨t, h0, hp, hz⟩ := h
  refine ⟨fun k => u.onPts _ (t k), ?_, ?_, ?_⟩
  · dsimp only; rw [h0]; exact u.onPts_mapPts _ _
  · intro k; rw [← map_nsmul, hp]
  · intro σ k; rw [onTp_apply, hz, map_sub, u.onPts_smul]

lemma isKummer_zero : G.IsKummer p 0 0 :=
  ⟨0, by simp, by simp, by simp⟩

lemma IsKummer.add {x' : G.pts K} {z' : GalAbs K → G.Tp p}
    (h : G.IsKummer p x z) (h' : G.IsKummer p x' z') :
    G.IsKummer p (x+x') (z+z') := by
  obtain ⟨t, h0, hp, hz⟩ := h
  obtain ⟨t', h0', hp', hz'⟩ := h'
  refine ⟨t + t', by simp [h0, h0'], by simp [smul_add, hp, hp'], fun σ k => ?_⟩
  rw [Pi.add_apply, Pi.add_apply, Tate.add_apply, hz, hz', smul_add]
  abel

lemma IsKummer.neg (h : G.IsKummer p x z) : G.IsKummer p (-x) (-z) := by
  obtain ⟨t, h0, hp, hz⟩ := h
  refine ⟨-t, by simp [h0], by simp [hp], fun σ k => ?_⟩
  rw [Pi.neg_apply, Pi.neg_apply, Tate.neg_apply, hz, smul_neg]
  abel

lemma IsKummer.sub {x' : G.pts K} {z' : GalAbs K → G.Tp p}
    (h : G.IsKummer p x z) (h' : G.IsKummer p x' z') :
    G.IsKummer p (x-x') (z-z') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg

lemma isKummer_coboundary (a : G.Tp p) :
    G.IsKummer p 0 (fun σ => G.ρT p σ a - a) :=
  ⟨a, by simp, a.step, fun _ _ => rfl⟩

end Integral

section IntegralLoc
variable {G p i} {H : GS K}
variable {x x' : G.pts L} {z z' : GalAbs L → G.Tp p}

lemma IsKummerLoc.proj (h : G.IsKummerLoc p i x z) (k : ℕ) :
    G.IsKummerModLoc ((p : ℕ)^k) i x (fun σ => Tate.proj k (z σ)) :=
  (isKummerModLoc_iff ..).mpr (((isKummerLoc_iff ..).mp h).proj k)

lemma IsKummerLoc.map (h : G.IsKummerLoc p i x z) (u : G ⟶ H) :
    H.IsKummerLoc p i (u.onPts _ x) (fun σ => u.onTp p (z σ)) := by
  obtain ⟨t, h0, hp, hz⟩ := h
  refine ⟨fun k => u.onPts _ (t k), ?_, ?_, ?_⟩
  · dsimp only; rw [h0]; exact u.onPts_mapPts _ _
  · intro k; rw [← map_nsmul, hp]
  · intro σ k
    rw [onTp_apply, ← u.onPts_mapPts, hz, map_sub, u.onPts_smul]

lemma isKummerLoc_zero : G.IsKummerLoc p i 0 0 := by
  rw [isKummerLoc_iff]
  simpa only [Pi.zero_apply, map_zero] using! isKummer_zero

lemma IsKummerLoc.add (h : G.IsKummerLoc p i x z) (h' : G.IsKummerLoc p i x' z') :
    G.IsKummerLoc p i (x+x') (z+z') := by
  rw [isKummerLoc_iff] at *
  simpa only [Pi.add_apply, map_add] using! h.add h'

lemma IsKummerLoc.neg (h : G.IsKummerLoc p i x z) : G.IsKummerLoc p i (-x) (-z) := by
  rw [isKummerLoc_iff] at *
  simpa only [Pi.neg_apply, map_neg] using! h.neg

lemma IsKummerLoc.sub (h : G.IsKummerLoc p i x z) (h' : G.IsKummerLoc p i x' z') :
    G.IsKummerLoc p i (x-x') (z-z') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg

end IntegralLoc

section Finite
variable {G n} {H : GS K}
variable {x x' : G.pts K} {z z' : GalAbs K → ntors (G.pts (AlgebraicClosure K)) n}

lemma IsKummerMod.map (h : G.IsKummerMod n x z) (u : G ⟶ H) :
    H.IsKummerMod n (u.onPts _ x) (fun σ => ntors.map n (u.onPts _) (z σ)) := by
  obtain ⟨t, h0, hz⟩ := h
  refine ⟨u.onPts _ t, ?_, fun σ => ?_⟩
  · rw [← map_nsmul, h0]; exact u.onPts_mapPts _ _
  · rw [ntors.map_val, hz, map_sub, u.onPts_smul]

lemma isKummerMod_zero : G.IsKummerMod n 0 0 :=
  ⟨0, by simp, by simp⟩

lemma IsKummerMod.add (h : G.IsKummerMod n x z) (h' : G.IsKummerMod n x' z') :
    G.IsKummerMod n (x+x') (z+z') := by
  obtain ⟨t, h0, hz⟩ := h
  obtain ⟨t', h0', hz'⟩ := h'
  refine ⟨t + t', by rw [smul_add, h0, h0', map_add], fun σ => ?_⟩
  rw [Pi.add_apply, AddSubgroup.coe_add, hz, hz', smul_add]
  abel

lemma IsKummerMod.neg (h : G.IsKummerMod n x z) : G.IsKummerMod n (-x) (-z) := by
  obtain ⟨t, h0, hz⟩ := h
  refine ⟨-t, by simp [h0], fun σ => ?_⟩
  rw [Pi.neg_apply, AddSubgroup.coe_neg, hz, smul_neg]
  abel

lemma IsKummerMod.sub (h : G.IsKummerMod n x z) (h' : G.IsKummerMod n x' z') :
    G.IsKummerMod n (x-x') (z-z') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg

end Finite

section FiniteLoc
variable {G n i} {H : GS K}
variable {x x' : G.pts L} {z z' : GalAbs L → ntors (G.pts (AlgebraicClosure K)) n}

lemma IsKummerModLoc.map (h : G.IsKummerModLoc n i x z) (u : G ⟶ H) :
    H.IsKummerModLoc n i (u.onPts _ x) (fun σ => ntors.map n (u.onPts _) (z σ)) := by
  obtain ⟨t, h0, hz⟩ := h
  refine ⟨u.onPts _ t, ?_, fun σ => ?_⟩
  · rw [← map_nsmul, h0]; exact u.onPts_mapPts _ _
  · rw [ntors.map_val, ← u.onPts_mapPts, hz, map_sub, u.onPts_smul]

lemma isKummerModLoc_zero : G.IsKummerModLoc n i 0 0 := by
  rw [isKummerModLoc_iff]
  simpa only [Pi.zero_apply, map_zero] using! isKummerMod_zero

lemma IsKummerModLoc.add (h : G.IsKummerModLoc n i x z) (h' : G.IsKummerModLoc n i x' z') :
    G.IsKummerModLoc n i (x+x') (z+z') := by
  rw [isKummerModLoc_iff] at *
  simpa only [Pi.add_apply, map_add] using! h.add h'

lemma IsKummerModLoc.neg (h : G.IsKummerModLoc n i x z) : G.IsKummerModLoc n i (-x) (-z) := by
  rw [isKummerModLoc_iff] at *
  simpa only [Pi.neg_apply, map_neg] using! h.neg

lemma IsKummerModLoc.sub (h : G.IsKummerModLoc n i x z) (h' : G.IsKummerModLoc n i x' z') :
    G.IsKummerModLoc n i (x-x') (z-z') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg

end FiniteLoc

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
