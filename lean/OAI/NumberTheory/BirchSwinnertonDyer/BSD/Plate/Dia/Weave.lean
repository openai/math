module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Graded
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.InflateBij
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Mixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Gact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGChange
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Stable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalCup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.AlgForm

/-!
# Building a realization on diagram cohomology, given its de Rham form
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ Sing CategoryTheory
open scoped _root_.Topology Common.Analytic

variable {R S : Type} [CommRing R] [CommRing S]

namespace Dia

variable (D : Dia (QP R)) (b : R →+* Qbar)

/-- Compatibility with Hodge structure and Galois action. -/
structure Weave (X : Rzn ((D.pt (arch b)).B ℚ)) : Prop where
  mh : X.H = (D.MHS (arch b)).comap ((D.pt (arch b)).inflate ℂ)
  gal (g x) : (D.pt (arch b)).inflate ℚ_[2] (X.ρ g x) =
    D.gact b ℚ_[2] g ((D.pt (arch b)).inflate ℚ_[2] x)

theorem makeWeave
    (p : Submodule alg (ℂ ⊗[ℚ] ((D.pt (arch b)).B ℚ)))
    (form : IsAlgForm p)
    (fin : Module.Finite ℚ ((D.pt (arch b)).B ℚ)) :
    ∃ X : Rzn ((D.pt (arch b)).B ℚ), X.D = p ∧ D.Weave b X := by
  let e := LinearEquiv.ofBijective _ (D.inflate_bijective ℚ_[2] (arch b))
  let ρ (g : GalAbs ℚ) := e.symm.toLinearMap ∘ₗ
    (D.gact_linear b ℚ_[2] g).map ∘ₗ e.toLinearMap
  have act (g x) : e (ρ g x) = D.gact b ℚ_[2] g (e x) :=
    e.apply_symm_apply _
  refine ⟨⟨p,(D.MHS (arch b)).comap ((D.pt (arch b)).inflate ℂ),ρ,
    fin,form,?_,?_,?_,?_⟩, rfl, rfl, act⟩
  · exact Hodge.Good.comap (D.MH_good (arch b)) _ (D.inflate_bijective ..)
  · refine LinearMap.ext fun x => e.injective ?_
    rw [act, D.gact_one]
    rfl
  · filter_upwards [D.eventually_gact_mul b] with z h
    refine LinearMap.ext fun x => e.injective ?_
    rw [Module.End.mul_apply, act, act, act, h]
  · intro x f
    exact D.continuousAt_gact b 2 (f ∘ₗ e.symm.toLinearMap) (e x)

namespace Weave

variable {D b} {X : Rzn ((D.pt (arch b)).B ℚ)}

theorem reflects (h : D.Weave b X) :
    X.H.Reflects (D.MHS (arch b)) ((D.pt (arch b)).inflate ℂ) := by
  rw [h.mh]
  exact Hodge.reflects_comap ..

theorem graded (h : D.Weave b X)
    (d : ∀ i, ∀ x ∈ X.D,
      (((D.pt (arch b)).B ℚ).partLinear ℚ i).baseChange ℂ x ∈ X.D) :
    X.Graded where
  part i := {
    d := d i
    mh := h.reflects.cancel
      ((((D.MH (arch b)).into_part i).comp h.reflects.into).congr
        (fun x => (inflate_part _ ℂ i x).symm))
    gal := Eventually.of_forall fun g x => by
      apply inflate_injective
      rw [inflate_part, h.gal, h.gal, inflate_part, DG.Hom.part_apply, sub_zero]
  }

theorem acts_fixer (h : D.Weave b X) : X.Acts (fixer b) := by
  intro g k hg hk
  refine LinearMap.ext fun x => inflate_injective _ _ ?_
  rw [Module.End.mul_apply, h.gal, h.gal, h.gal]
  exact D.gact_mul b _ (D.fixer_le_venue b hg) (D.fixer_le_venue b hk) _

theorem bar (h : D.Weave b X) :
    X.H.Into X.H.swap (changeV (starRingEnd ℂ)) :=
  h.reflects.swap.cancel
    (((D.MH_real (arch b)).comp h.reflects.into).congr
      (fun x => (inflate_changeV _ (starRingEnd ℂ) x).symm))

theorem conj (h : D.Weave b X)
    (hb : (starRingEnd ℂ).comp (arch b) = arch b)
    (hc : ∀ i, ∀ x ∈ (D.MH (arch b)).F i,
      (D.ptConj hb).hom.B ℂ ((D.pt (arch b)).extB (starRingEnd ℂ) x) ∈
        (D.MH (arch b)).F i) :
    X.IsRealOp ((D.ptConj hb).hom.B ℚ).overQ where
  gal := by
    refine LinearMap.ext fun x => inflate_injective _ _ ?_
    rw [h.gal, inflate_B, D.gact_conj b _ hb]
  filtration i x hx := by
    apply (h.reflects.f i _).mp
    rw [inflate_B, inflate_changeV]
    exact hc i _ ((h.reflects.f i x).mpr hx)

theorem hom {E : Dia (QP R)} {i} (f : D.Hom E i)
    {Y : Rzn ((E.pt (arch b)).B ℚ)}
    (h : D.Weave b X) (k : E.Weave b Y)
    (d : ∀ x ∈ Y.D, ((f.pt (arch b)).B ℚ).overQ.baseChange ℂ x ∈ X.D) :
    Y.Hom X ((f.pt (arch b)).B ℚ).overQ (seat b) where
  d := d
  mh := h.reflects.cancel
    (((f.MH_pull (arch b)).comp k.reflects.into).congr
      (fun x => (inflate_B ℂ _ x).symm))
  gal := by
    filter_upwards [eventually_gact_naturality b f] with g hg x
    apply inflate_injective
    rw [inflate_B, k.gal, h.gal, inflate_B, hg]

theorem bc (a : R →+* S) (t : S →+* Qbar)
    {X Y : Rzn ((D.pt (arch (t.comp a))).B ℚ)}
    (h : D.Weave (t.comp a) X) (k : (D.bc a).Weave t Y) (d : X.D ≤ Y.D) :
    X.Hom Y LinearMap.id (seat t) where
  d x hx := by rw [LinearMap.baseChange_id]; exact d hx
  mh := by
    rw [LinearMap.baseChange_id]
    have eq : X.H = Y.H := h.mh.trans k.mh.symm
    rw [eq]
    exact Hodge.into_id _
  gal := by
    rw [LinearMap.baseChange_id]
    filter_upwards [D.eventually_gact_bc a t] with g hg x
    apply inflate_injective
    refine (h.gal g x).trans (Eq.trans ?_ (k.gal g x).symm)
    rw [hg]
    rfl

end Weave

theorem inflate_ptCup (E : Dia (QP R)) (r : R →+* ℂ) (K : Type) [Field K] [CharZero K]
    (x y) :
    ((D.tensor E).pt r).inflate K (ext₂ K (D.ptCup E r ℚ).overQ x y) =
      D.ptCup E r K ((D.pt r).inflate K x) ((E.pt r).inflate K y) :=
  inflate_bilinear K _ (D.ptCup_bilinear E r K).map (D.extB_ptCup E r _) x y

variable {D b}

theorem Weave.pair {E : Dia (QP R)}
    {X : Rzn ((D.pt (arch b)).B ℚ)}
    {Y : Rzn ((E.pt (arch b)).B ℚ)}
    {Z : Rzn (((D.tensor E).pt (arch b)).B ℚ)}
    (h : D.Weave b X) (k : E.Weave b Y) (l : (D.tensor E).Weave b Z)
    (d : ∀ x y, x ∈ X.D → y ∈ Y.D → ext₂ ℂ (D.ptCup E (arch b) ℚ).overQ x y ∈ Z.D) :
    X.Pair Y Z (D.ptCup E (arch b) ℚ).overQ (seat b) where
  d := d
  mh := l.reflects.cancel_cup
    ((((D.MH_product E (arch b)).pre_left h.reflects.into).pre_right k.reflects.into).congr
      (fun x y => (D.inflate_ptCup E _ ℂ x y).symm))
  gal := by
    filter_upwards [D.eventually_gact_ptCup E b] with g hg x y
    apply inflate_injective
    rw [inflate_ptCup, h.gal, k.gal, l.gal, inflate_ptCup, hg]


variable (D b)

local notation "incl" => qbarComplex.toRingHom

/-- Transporting the form from periods. -/
private theorem period_form
    {A M V : Type} [AddCommGroup A] [Module Qbar A] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup V] [Module ℂ V]
    {p : A → M} (bp : IsBC incl p) (i : V ≃ₗ[ℂ] M) :
    ∃ d : Submodule alg V, IsAlgForm d ∧ ∀ x, x ∈ d ↔ i x ∈ Set.range p := by
  let r : Submodule alg M := {
    carrier := Set.range p
    zero_mem' := ⟨_,bp.sl.map_zero⟩
    add_mem' := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨_,bp.map_add x y⟩
    smul_mem' := by
      rintro z _ ⟨x,rfl⟩
      obtain ⟨c,rfl⟩ := qbarAlg.surjective z
      exact ⟨_,bp.map_smul c x⟩
  }
  have hr : IsAlgForm r := by
    refine ⟨bp.span, fun σ => ?_⟩
    have sl : IsSL (σ.ring.comp incl) p := by
      rw [show σ.ring.comp incl = incl from RingHom.ext fun x => σ.commutes (qbarAlg x)]
      exact bp.sl
    obtain ⟨f,hf⟩ := bp.liftableₛₗ σ.ring sl.map
    exact ⟨f, by rintro _ ⟨a,rfl⟩; exact hf a⟩
  exact ⟨_, hr.comap_equiv i, fun _ => Iff.rfl⟩

/-- Build a realization matching all three structures. -/
theorem weave_period
    {A : DG} [Module Qbar A]
    (p : A.Hom ((D.pt (arch b)).B ℂ)) (bp : IsBC incl p)
    (fin : Module.Finite ℚ ((D.pt (arch b)).B ℚ)) :
    ∃ X : Rzn ((D.pt (arch b)).B ℚ),
      X.Graded ∧ D.Weave b X ∧
      ∀ x, x ∈ X.D ↔ (D.pt (arch b)).inflate ℂ x ∈ Set.range p := by
  obtain ⟨d,hd,mem⟩ := period_form bp (LinearEquiv.ofBijective _ (D.inflate_bijective ..))
  obtain ⟨X,rfl,h⟩ := D.makeWeave b d hd fin
  change ∀ x, x ∈ X.D ↔ (D.pt (arch b)).inflate ℂ x ∈ Set.range p at mem
  refine ⟨X, h.graded ?_, h, mem⟩
  intro i x hx
  obtain ⟨y,hy⟩ := (mem x).mp hx
  rw [mem, inflate_part, ← hy, DG.Hom.part_apply]
  exact ⟨_,rfl⟩

variable {D b} in
theorem Weave.rationalF
    {X : Rzn ((D.pt (arch b)).B ℚ)} (h : D.Weave b X)
    {s : Set ((D.pt (arch b)).B ℂ)}
    (mem : ∀ x, x ∈ X.D ↔ (D.pt (arch b)).inflate ℂ x ∈ s)
    (gen : ∀ i, (D.MHS (arch b)).F i ≤
      Submodule.span ℂ (s ∩ ((D.MHS (arch b)).F i : Set _))) :
    X.RationalF := by
  intro i
  apply le_antisymm (Submodule.span_le.mpr (fun _ hx => hx.2))
  intro x hx
  have a := gen i ((h.reflects.f i _).mpr hx)
  let e := LinearEquiv.ofBijective _ (D.inflate_bijective ℂ (arch b))
  rw [← e.symm_apply_apply x]
  change e x ∈ _ at a
  generalize e x = y at *
  refine Submodule.span_induction ?_ ?_ ?_ ?_ a
  · rintro y ⟨hy,hf⟩
    apply Submodule.subset_span
    exact ⟨(mem _).mpr ((e.apply_symm_apply y).symm ▸ hy),
      (h.reflects.f i _).mp ((e.apply_symm_apply y).symm ▸ hf)⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro _ _ _ _ u v; rw [map_add]; exact Submodule.add_mem _ u v
  · intro _ _ _ u; rw [map_smul]; exact Submodule.smul_mem _ _ u

end Dia

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
