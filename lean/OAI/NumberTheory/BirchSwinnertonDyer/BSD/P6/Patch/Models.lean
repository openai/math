module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Problems
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Field
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Screens
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Transfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.ThinLocal

/-!
# Models on tours

Models on patched systems (tours), with or without extra marked primes.
Over the constant grid, transfer between actual and patched models.
Behavior of Plücker determinants on enlarging the ramification set.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Function

variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R A : Type} [CommRing R] [CommRing A]
variable {S S' B B' : Finset Tape} {ρ : RepMat G ι R}

section

/-- A model for the primal problem in a tour. -/
structure Flat (S : Finset Tape) (ρ : RepMat G ι R)
    (D : Screen R (G × ι)) : Prop where
  size : D.Size (Fintype.card ι)
  realizes : D.Realizes (flatP S ρ)

/-- A model with witnesses for local triviality at a marked list of primes. -/
structure Marked (S : Finset Tape) (ρ : RepMat G ι R)
    (B : Finset Tape) (D : Screen R (Marks B ι)) : Prop where
  size : D.Size (Fintype.card ι)
  realizes : D.Realizes (markP S ρ B)

variable {D : Screen R (G × ι)} {E : Screen R (Marks B ι)}

theorem Flat.accepts (h : Flat S ρ D)
    {M : Type} [AddCommGroup M] [Module R M] (z : G → ι → M) :
    D.Accepts (uncurry z) ↔ Primal S ρ z :=
  h.realizes _

theorem Marked.accepts (h : Marked S ρ B E)
    {M : Type} [AddCommGroup M] [Module R M] (z : Marks B ι → M) :
    E.Accepts z ↔ Primal S ρ (path z) ∧ ∀ q : B, Spur ρ (path z) q (token z q) :=
  h.realizes _

theorem Flat.map (h : Flat S ρ D) {φ : R →+* A} (hs : Surjective φ) :
    Flat S (pushM φ ρ) (D.map φ) :=
  ⟨h.size, Screen.Realizes.flatP_map h.realizes hs⟩

theorem Marked.map (h : Marked S ρ B E) {φ : R →+* A} (hs : Surjective φ) :
    Marked S (pushM φ ρ) B (E.map φ) :=
  ⟨h.size, Screen.Realizes.markP_map h.realizes hs⟩

theorem Flat.credit [IsDomain R] (h : Flat S ρ D)
    {D' : Screen R (G × ι)} (h' : Flat S ρ D') {L : Type} [Fintype L]
    (e : Fintype.card L = Fintype.card ι)
    {z : L → G × ι → R} {a : R} (hc : D'.Credit z a) :
    ∃ b, D.Credit z b :=
  D'.credit_accepts D (e.symm ▸ h'.size) (e.symm ▸ h.size)
    (fun z hz => (h'.realizes z).mpr ((h.realizes z).mp hz)) hc

variable [TopologicalSpace R] [Tight R] [Algebra ℤ_[p] R]

theorem Tour.exists_flat (h : Tour p S ρ) : ∃ D, Flat S ρ D := by
  obtain ⟨D, hd⟩ := h.exists_flatP
  exact ⟨D, hd.1, hd.2⟩

theorem Tour.exists_marked (h : Tour p S ρ) (b : Qualified p S B) :
    ∃ E, Marked S ρ B E := by
  obtain ⟨E, he⟩ := h.exists_markP b
  exact ⟨E, he.1, he.2⟩

/-- By transpose, the volume ideal of a flat model via the dual problem. -/
theorem Flat.dual (d : Flat S ρ D) (h : Tour p S ρ) :
    ∃ E : Screen R (Marks (opposite p S ∅) ι),
      E.Realizes (markQ p S (twin p ρ) (opposite p S ∅)) ∧ E.fitt = D.volume := by
  obtain ⟨W, hw, he⟩ := h.transpose_flatP d.size d.realizes
  exact ⟨_, he, rfl⟩

/-- By transpose, the volume ideal in the marked problem. -/
theorem Marked.dual (d : Marked S ρ B E) (h : Tour p S ρ) (b : Qualified p S B) :
    ∃ F : Screen R (Marks (opposite p S B) ι),
      F.Realizes (markQ p S (twin p ρ) (opposite p S B)) ∧ F.fitt = E.volume := by
  obtain ⟨W, hw, he⟩ := h.transpose_markP b d.size d.realizes
  exact ⟨_, he, rfl⟩

end

section

/-! ## Constant grid -/

variable {s : Finset Primes} {σ : RepMat Γ ι R} {D : Screen R (Γ × ι)}

/-- Enlarging a screen along blur on G. -/
@[instance_reducible] def Screen.fog (D : Screen R (Γ × ι)) :
    Screen R (G × ι) :=
  D.restrict (Prod.map blur id) (D.sharp_of_surjective _ (by
    rintro ⟨g, i⟩
    exact ⟨(still g, i), Prod.ext (blur_still g) rfl⟩))

omit [Fintype ι] [DecidableEq ι] in
theorem Screen.credit_fog {L : Type} [Fintype L] (z : L → Γ × ι → R) (a : R) :
    D.fog.Credit (fun i => z i ∘ Prod.map blur id) a ↔ D.Credit z a := by
  refine ⟨fun h u => ?_, fun h v => h (Prod.map blur id ∘ v)⟩
  have e : Prod.map blur id ∘ (Prod.map still id ∘ u) = u :=
    funext fun i => Prod.ext (blur_still _) rfl
  rw [← e]
  exact h _

variable [TopologicalSpace R] [Tight R] [Algebra ℤ_[p] R]

theorem Model.flat (d : Model s σ D) (h : Ready s σ) (hp : p ∈ s) :
    Flat (grid s) (blurM σ) D.fog := by
  refine ⟨d.size, Screen.RealizesFinite.realizes ?_ rises_flatP⟩
  intro M _ _ _ z
  change D.fog.Accepts z ↔ Primal _ _ (curry z)
  rw [h.primal_iff hp, Screen.fog, Screen.accepts_restrict]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨curry y, (d.finite _).mp hy, rfl⟩
  · rintro ⟨x, hx, he⟩
    exact ⟨_, (d.finite x).mpr hx, congrArg uncurry he.symm⟩

open IsLocalRing

/-- Conversely, the constant-grid model yields an actual model by
restricting coordinates along still. Sharpness can already be seen
on the residue field. -/
theorem Ready.model (h : Ready s σ) (hp : p ∈ s) :
    ∃ D, Model s σ D := by
  obtain ⟨F, f⟩ := (h.tour hp).exists_flat
  have e (M : Type) [AddCommGroup M] [Module R M] [Finite M]
      (z : G × ι → M) (hz : F.Accepts z) :
      SmallRel s σ (curry z ∘ still) ∧ curry z = (curry z ∘ still) ∘ blur := by
    obtain ⟨x, hx, he⟩ := (h.primal_iff hp).mp ((f.accepts (curry z)).mp hz)
    rw [he, show (x ∘ blur) ∘ still = x from funext fun g => congrArg x (blur_still g)]
    exact ⟨hx, rfl⟩
  have hs : F.Sharp (Prod.map still id) := by
    apply (F.sharp_local _ (residue R)).mpr
    intro z hz he
    rw [show z = uncurry (curry z) from rfl, (e _ z hz).2,
      show curry z ∘ still = 0 from congrArg curry he]
    rfl
  refine ⟨F.restrict _ hs, f.size, ?_⟩
  intro M _ _ _ z
  rw [Screen.accepts_restrict]
  constructor
  · rintro ⟨y, hy, he⟩
    rw [← show curry y ∘ still = z from congrArg curry he]
    exact (e M y hy).1
  · intro hz
    refine ⟨_, (f.accepts _).mpr (primal_blur hz), ?_⟩
    exact funext fun x => congrFun (congrArg z (blur_still x.1)) x.2

end

/-!
## Enlargement

Only one direction of the comparison is needed: on transposed
models the old solution with new witnesses solving a Frobenius equation
lifts to a new solution, hence a Fitting ideal inclusion.
-/

omit [DecidableEq ι] in
theorem act_block {M : Type} [AddCommGroup M] [Module R M] {J : Type} [Fintype J] [DecidableEq J]
    (N : J → Matrix ι ι R) (x : ι × J → M) (i : ι) (j : J) :
    act (Matrix.blockDiagonal N) x (i, j) = act (N j) (fun i => x (i, j)) i := by
  simp [act, bill, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, ite_smul]

variable [TopologicalSpace R] [Tight R]

private theorem add_places (h : Tour p S ρ) (e : S ⊆ S') (eb : B ⊆ B')
    (ha : ∀ q ∈ B' \ B, Away q S)
    {E : Screen R (Marks B ι)} {E' : Screen R (Marks B' ι)}
    (d : E.Realizes (markQ p S ρ B)) (d' : E'.Realizes (markQ p S' ρ B')) :
    E'.fitt ≤ E.fitt * Ideal.span {∏ q ∈ B' \ B, (1 - ρ (frob q)⁻¹).det} := by
  let C := B' \ B
  let N := Matrix.blockDiagonal (fun q : C => ρ (frob q)⁻¹ - 1)
  let w : ι × C → Marks B ι := fun (i, q) => .inl ((frob q)⁻¹, i)
  refine le_trans (b := (E.addendum w N).fitt) ?_ ?_
  · let old (q : B) : B' := ⟨q, eb q.2⟩
    let extra (q : C) : B' := ⟨q, (Finset.mem_sdiff.mp q.2).1⟩
    apply Screen.fitt_le_of_project _ _
      (Sum.elim (Sum.map id (Prod.map old id)) (fun (i, q) => .inr (extra q, i)))
    intro M _ _ z hz
    obtain ⟨hb, he⟩ := (E.accepts_addendum ..).mp hz
    let y := z ∘ Sum.inl
    obtain ⟨hn, ht⟩ := (d y).mp hb
    let v (q : C) (i) := z (.inr (i, q))
    have seek (q : C) : Spur ρ (path y) q (v q) := by
      have away := ha q q.2
      rw [hn.toTrail.spur_iff_inv_quiet h.light (.frob _) (h.quiet _ away)]
      refine ⟨hn.quiet _ away, funext fun i => (congrFun he.symm (i, q)).trans ?_⟩
      rw [act_block, sub_act, one_act]
      rfl
    let u (q : B') := if t : q.val ∈ B then token y ⟨q, t⟩ else
      v ⟨q, Finset.mem_sdiff.mpr ⟨q.2, t⟩⟩
    refine ⟨marks (path y) u, (d' _).mpr ⟨hn.mono e, fun q => ?_⟩, ?_⟩
    · rw [path_marks, token_marks]; unfold u
      split
      · rename_i hq; exact ht ⟨q, hq⟩
      · rename_i hq; exact seek ⟨q, Finset.mem_sdiff.mpr ⟨q.2, hq⟩⟩
    · apply funext
      rintro ((_ | ⟨q, i⟩) | ⟨i, q⟩)
      · rfl
      · change u (old q) i = _
        unfold u; rw [_root_.dite_eq_left (show (old q).val ∈ B from q.2)]; rfl
      · change u (extra q) i = _
        unfold u; rw [_root_.dite_eq_right (show (extra q).val ∉ B from (Finset.mem_sdiff.mp q.2).2)]
  · rw [Screen.fitt_addendum]
    refine mul_le_mul_right (Ideal.span_singleton_le_span_singleton.mpr ?_) _
    rw [Matrix.det_blockDiagonal, ← Finset.prod_attach]
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun q _ => ?_)
    rw [← neg_sub 1, Matrix.det_neg]
    exact dvd_mul_left ..

variable [Algebra ℤ_[p] R] {D D' : Screen R (G × ι)}

theorem Flat.volume_le (d' : Flat S' ρ D') (d : Flat S ρ D)
    (h : Tour p S ρ) (v : Valid p S') (e : S ⊆ S') :
    D'.volume ≤ Ideal.span {∏ q ∈ S' \ S, (1 - twin p ρ (frob q)⁻¹).det} * D.volume := by
  obtain ⟨E, g, e₁⟩ := d.dual h
  obtain ⟨E', g', e₂⟩ := d'.dual (h.mono v e)
  have eb : opposite p S ∅ ⊆ opposite p S' ∅ := by
    intro q hq
    rw [mem_opposite] at hq ⊢
    exact ⟨e hq.1, hq.2⟩
  have sd : opposite p S' ∅ \ opposite p S ∅ = S' \ S := by
    ext q
    simp only [Finset.mem_sdiff, mem_opposite, Finset.notMem_empty]
    have := h.valid.mem
    grind
  rw [← e₁, ← e₂, mul_comm, ← sd]
  exact add_places h.twin e eb (by
    rw [sd]
    exact fun q hq => v.away (Finset.mem_sdiff.mp hq).1 e (Finset.mem_sdiff.mp hq).2) g g'

/-- Upon enlarging the grid, Plücker divisibility with the new Euler
factors. -/
theorem Flat.enlarge [IsDomain R] [UniqueFactorizationMonoid R]
    (d' : Flat S' ρ D') (d : Flat S ρ D)
    (h : Tour p S ρ) (v : Valid p S') (e : S ⊆ S')
    {L : Type} [Fintype L] (l : Fintype.card L = Fintype.card ι) :
    ∃ a, ∀ u : L → G × ι,
      D'.psi u = a * ((∏ q ∈ S' \ S, (1 - twin p ρ (frob q)⁻¹).det) * D.psi u) :=
  D'.compare_le D (l.symm ▸ d'.size) (l.symm ▸ d.size)
    (fun z hz => (d'.accepts (curry z)).mpr (((d.accepts (curry z)).mp hz).mono e))
    (d'.volume_le d h v e)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
