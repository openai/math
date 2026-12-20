module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Probe
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Code

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable (n : ℕ) [NeZero n]

private def enumFiber (t : Tor2) :
    Fin (n^4) ≃ ∀ i, ↥(Γ.zfiber (n : ℤ) (t i)) :=
  Fintype.equivOfCardEq (by
    simp [Fintype.card_pi, Γ.card_zfiber (Nat.cast_ne_zero.mpr (NeZero.ne n))]
    ring)

/-- Enumerate torsion lifts above t. -/
@[no_expose] def branch (t : Tor2) (i : Fin (n^4)) : Tor2 :=
  fun j => (enumFiber n t i j).val

private lemma mem_fiber {x y : Γ} :
    y ∈ Γ.zfiber (n : ℤ) x ↔ n • y = x := by
  rw [Γ.mem_zfiber (Nat.cast_ne_zero.mpr (NeZero.ne n)), natCast_zsmul]

lemma branch_spec (t : Tor2) (i : Fin (n^4)) : n • branch n t i = t :=
  funext fun j => (mem_fiber n).mp (enumFiber n t i j).property

lemma branch_injective (t : Tor2) : Function.Injective (branch n t) :=
  fun _ _ h => (enumFiber n t).injective (funext fun j => Subtype.ext (congrFun h j))

lemma branch_surjective_to {t x : Tor2} (h : n • x = t) :
    ∃ i, branch n t i = x := by
  refine ⟨(enumFiber n t).symm (fun j => ⟨_,(mem_fiber n).mpr (congrFun h j)⟩),?_⟩
  funext j
  simp [branch]

private def companion (w : BVec) : BVec := by
  classical
  exact if h : IsCoprime (w 0) (w 1) then (exists_perp_dot_one h).choose else 0

private lemma companion_spec {w : BVec} (h : IsCoprime (w 0) (w 1)) :
    perp w ⬝ᵥ companion w = 1 := by
  rw [companion, dite_eq_left h]
  exact (exists_perp_dot_one h).choose_spec

lemma pathT_injective (a : Tor2) {w : BVec} (h : IsCoprime (w 0) (w 1)) :
    Function.Injective (pathT a w) := by
  rcases h with ⟨u,v,hu⟩
  have e : ![u,v] ⬝ᵥ w = 1 := by simp [dotProduct, Fin.sum_univ_two, hu]
  intro x y h
  have := congrArg (rowT 0 ![u,v]) h
  rwa [rowT_pathT, rowT_pathT, e, one_smul, one_smul, add_right_inj] at this

private def enumGrid : Fin (n^2) ≃ Γ.grid n :=
  (Fintype.equivFinOfCardEq (Γ.card_grid n)).symm

variable (a : Tor2) (w : BVec)

/-- Starts of the upstairs paths above the base path (a,w). -/
@[no_expose] def start (c : Fin (n^2)) : Tor2 :=
  pathT (branch n a 0) (companion w) (enumGrid n c).val

lemma start_spec (c : Fin (n^2)) : n • start n a w c = a := by
  rw [start, nsmul_pathT, branch_spec,
    Γ.mem_grid.mp (enumGrid n c).property, pathT_zero]

private lemma exists_slot (c : Fin (n^2)) (s : Γ) :
    ∃ i, branch n (pathT a w (n • s)) i = pathT (start n a w c) w s := by
  exact branch_surjective_to n (by rw [nsmul_pathT, start_spec])

/-- On upstairs path c at parameter s, which branch? -/
@[no_expose] def slot (c : Fin (n^2)) (s : Γ) : Fin (n^4) :=
  (exists_slot n a w c s).choose

lemma branch_slot (c : Fin (n^2)) (s : Γ) :
    branch n (pathT a w (n • s)) (slot n a w c s) = pathT (start n a w c) w s :=
  (exists_slot n a w c s).choose_spec

variable {w}

lemma slot_inj (hw : IsCoprime (w 0) (w 1))
    {c d : Fin (n^2)} {s t : Γ} (hst : n • s = n • t)
    (he : slot n a w c s = slot n a w d t) : c = d ∧ s = t := by
  have h : pathT (start n a w c) w s = pathT (start n a w d) w t := by
    rw [← branch_slot, ← branch_slot, hst, he]
  have hc := congrArg (rowT 0 (perp w)) h
  simp only [rowT_pathT, perp_dot_self, zero_smul, add_zero, start,
    companion_spec hw, one_smul, add_right_inj] at hc
  obtain rfl := (enumGrid n).injective (Subtype.ext hc)
  exact ⟨rfl,pathT_injective _ hw h⟩

lemma slot_bijective (hw : IsCoprime (w 0) (w 1)) (r : Γ) :
    Function.Bijective
      (fun p : Fin (n^2) × Γ.zfiber n r => slot n a w p.1 p.2.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro p q h
    have h₁ := (mem_fiber n).mp p.2.property
    have h₂ := (mem_fiber n).mp q.2.property
    obtain ⟨e,f⟩ := slot_inj n a hw (h₁.trans h₂.symm) h
    exact Prod.ext e (Subtype.ext f)
  · simp [Γ.card_zfiber (Nat.cast_ne_zero.mpr (NeZero.ne n))]
    ring

lemma covers_slot (hw : IsCoprime (w 0) (w 1)) (r : Γ) (i : Fin (n^4)) :
    ∃ c s, n • s = r ∧ slot n a w c s = i := by
  obtain ⟨p,h⟩ := (slot_bijective n a hw r).surjective i
  exact ⟨p.1,p.2.val,(mem_fiber n).mp p.2.property,h⟩

/--
Gauges from a family of path measurements at fixed dual parameters y
to upstairs measurements indexed by individual branch points.
`to_code` asserts that the resulting upstairs measurements on any one
component lie in the expected section code. Using dimensions and
injectivity one can then identify whole measurement spaces.
-/
structure GaugeCover (L : Line surf) (n : ℕ) [NeZero n] where
  y : Fin (n^4) → Tor2
  F : Tor2 → Matrix (Fin (n^4)) (Fin (n^4)) KB
  unitF (t) : IsUnit (F t)
  to_code {H d} (h : IsTwist H d) (hd : 0 < d) (a : Tor2) (w : BVec)
      (j : Fin (n^4)) (l : Fin d.toNat) (c : Fin (n^2)) :
    (fun s =>
      F (pathT a w (n • s)) (slot n a w c s) j *
        pathRow a w H d (n • s) () l (torspt (y j))) ∈
    code (L.pull (path (start n a w c) w) + H.pull (stepM 0 n))

class CoverFacts : Prop where
  exists_cover {L : Line surf} (h : IsMat L 0) (n : ℕ) [NeZero n] :
    Nonempty (GaugeCover L n)

end OAI.NumberTheory.BSD.RADCOM.C11EC
