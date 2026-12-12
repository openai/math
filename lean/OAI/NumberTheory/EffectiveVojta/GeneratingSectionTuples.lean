module

public import OAI.NumberTheory.EffectiveVojta.ProjectiveHeights
public import OAI.NumberTheory.EffectiveVojta.Patch.CoordinateRing
import OAI.NumberTheory.EffectiveVojta.InterpretingHeights

/-!
# Local frames for generating sections

A polynomial tuple on a principal open satisfies `LocalLaws` for the
projective map of a generating system exactly when it gives the
sections in some frame on that open. We also characterize generation
by the span of the germs at each point.
-/

public section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Transcendence.Geo.SectionCoordinates
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)

namespace OAI.NumberTheory.EffectiveVojta

variable {Y : Scheme.{0}}

/-- Equivalence for the condition in `Generator.gen`. -/
theorem exists_generates_iff {L : Y.Modules} (line : IsLine L)
    {ι : Type} (s : ι → Γ(L, ⊤)) (y : Y) :
    (∃ i, Generates L (s i) y trivial) ↔
      Submodule.span (O y) (Set.range fun i => germ L (s i) y trivial) = ⊤ := by
  let b := ((lineFacts Y).coords L line).some
  refine (exists_congr fun i => generates_iff b (s i) y trivial).trans ?_
  rw [← Submodule.map_eq_top_iff (e := b y), Submodule.map_span, ← Set.range_comp]
  exact PSpace.unimod_iff.symm

variable (G : Generator Y)

private theorem stalk {L : Y.Line} (e : G.L ≅ sheaf L) (y : Y) (v : Fin G.n → Y.Os y) :
    PSpace.Rep (G.map.pt (Y.ptOs y)) v ↔
      ∃ w : Y.Os y, IsUnit w ∧ ∀ i, v i * w = raw e (G.s i) y := by
  rw [G.defines, G.valueLists_eq e, Set.mem_ofPred]
  simp only [List.ofFn_inj, Scheme.pt.eval_ptOs]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨_, u⁻¹.isUnit, fun i => ?_⟩
    beta_reduce
    rw [mul_comm u.val, mul_assoc, u.mul_inv, mul_one]
  · rintro ⟨_, ⟨u, rfl⟩, h⟩
    refine ⟨u⁻¹, funext fun i => ?_⟩
    rw [mul_comm, ← h, mul_assoc, u.mul_inv, mul_one]

/-- Representing via a tuple on an open means giving all the sections
there in a frame. -/
private theorem tuple
    {U : Y.Opens} (f : Fin G.n → Γ(Y, U)) {v : Fin G.n → Y.Raw}
    (h : ∀ i, Corr (v i) (f i)) :
    (∀ y ∈ U, PSpace.Rep (G.map.pt (Y.ptOs y)) (fun i => v i y)) ↔
    ∃ t : Γ(G.L, U),
      (∀ y hy, Generates G.L t y hy) ∧
      ∀ i, f i • t = G.L.presheaf.map (homOfLE le_top).op (G.s i) := by
  obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp G.line
  simp_rw [stalk G e, raw_generates e]

  have rel (t : Γ(G.L, U)) (i : Fin G.n) :
      f i • t = G.L.presheaf.map (homOfLE le_top).op (G.s i) ↔
      ∀ y ∈ U, v i y * raw e t y = raw e (G.s i) y := by
    rw [show (_ = _) ↔ (∀ y hy, G.L.presheaf.germ U y hy _ = G.L.presheaf.germ U y hy _)
      from ⟨fun he _ _ => congrArg _ he,
        TopCat.Presheaf.section_ext ⟨_, Scheme.Modules.isSheaf G.L⟩ U _ _⟩]
    refine forall_congr' fun y => forall_congr' fun hy => ?_
    rw [germ_smul, TopCat.Presheaf.germ_res_apply, ← (coord e y).injective.eq_iff, map_smul,
      raw_coord, raw_coord, ← h i y hy]
    rfl
  simp_rw [rel]
  constructor
  · intro H
    choose! w hu eq using H
    -- The frame candidate w is regular on U, since locally it's sᵢ/fᵢ for some i.
    have reg : L.RegOn U w := by
      intro y hy
      obtain ⟨i, hi⟩ := (G.generates e).exists_isUnit y
      rw [← eq y hy i] at hi
      refine OAI.NumberTheory.Transcendence.LineBundle.RegAt.of_mul ?_ (((h i).reg _ hy).line)
        (isUnit_of_mul_isUnit_left hi)
      rw [one_mul]
      exact (raw_reg e (G.s i) y).congr
        (Filter.eventually_of_mem (U.isOpen.mem_nhds hy) fun z hz => (eq z hz i).symm)
    obtain ⟨t, ht⟩ := lift_section e reg
    exact ⟨t, fun y hy => ht y hy ▸ hu y hy,
      fun i y hy => ht y hy ▸ eq y hy i⟩
  · rintro ⟨_, hu, eq⟩ y hy
    exact ⟨_, hu y hy, fun i => eq i y hy⟩

variable {K : Type} [Field K] {ρ : Y ⟶ Sp K}

/-- Ordinary section presentation criterion, exact. -/
theorem LocalLaw.good_iff (a : Patch ρ) (α : K) (l : LocalLaw G.n) :
    l.Good a α G.map (Equiv.refl _) ↔
    ∃ t : Γ(G.L, l.domain a α),
      (∀ y hy, Generates G.L t y hy) ∧ ∀ i,
        (Y.presheaf.map (homOfLE (show l.domain a α ≤ a.U from inf_le_left)).op
            (a.substitution ((l.ps i).val α a.n))) • t =
          G.L.presheaf.map (homOfLE le_top).op (G.s i) := by
  refine tuple G _ (v := fun i => a.eval ((l.ps i).val α a.n)) ?_
  intro i y hy
  rw [Y.germOs_res]
  exact a.corr_substitution _ _ _

end OAI.NumberTheory.EffectiveVojta
