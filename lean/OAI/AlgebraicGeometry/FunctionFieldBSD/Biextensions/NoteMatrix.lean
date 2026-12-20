module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.Note
import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.TickForm
import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.TwillLift

/-!
# Constructing ink notes from a given basis
-/

noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp DualNumber

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
  {X Y : AGp (Sp k)} {s : k →+* R} {t : k →+* S}

namespace InkNote

variable {ι : Type} [Fintype ι]
    {B : Biext X Y} (U : X.UVE)
    (b : Y.TanBasis ι)

-- Keep transports opaque: direct cast triggers expensive reduction of base points.
private lemma exists_lift {α β : Type} (p : α → β) (hp : Function.Bijective p)
    (P : β → Type) (f : ∀ x, P (p x)) :
    ∃ g : ∀ y, P y, ∀ x, g (p x) = f x :=
  ⟨_, Equiv.piCongrLeft_apply_apply P (Equiv.ofBijective p hp) f⟩

private lemma exists_basisAll :
    ∃ g : ∀ u : (Sp k).pt R, Module.Basis ι R (Y.Tan u),
      ∀ s : k →+* R, g (Sp.pt s) = b.basis s :=
  exists_lift Sp.pt Sp.ptEquiv.symm.bijective (fun u => Module.Basis ι R (Y.Tan u)) b.basis

private def basisAll (u : (Sp k).pt R) : Module.Basis ι R (Y.Tan u) :=
  (exists_basisAll b).choose u

private lemma basisAll_sp (s : k →+* R) :
    basisAll b (Sp.pt s) = b.basis s :=
  (exists_basisAll b).choose_spec s

private def staff : Staff Y ι where
  b s := (basisAll b s).map (Y.lieTan s).symm
  natural := by
    intro R S _ _ _ _ s t φ h i
    obtain ⟨s,rfl⟩ : ∃ s', Sp.pt s' = s := ⟨_, Sp.pt_toRingHom _⟩
    obtain ⟨t,rfl⟩ : ∃ t', Sp.pt t' = t := ⟨_, Sp.pt_toRingHom _⟩
    apply (Y.lieTan _).injective
    rw [← tanMap_lieTan]
    simp [basisAll_sp, b.tanMap_basis]

private lemma dual_staff [IsLocalRing R] (s : k →+* R) (i : ι) :
    ((staff b).b (Sp.pt s) i).dualPt = (b.basis s i).pt := by
  rw [← pt_lieTan]; simp [staff, basisAll_sp]

variable {b U}
section
variable {W : Twill B (staff b)} (f : W.FromUVE U) [IsLocalRing R] [IsLocalRing S]

private def form (e : U.E.atPt s) : Y.TanAt s →ₗ[R] R :=
  (b.basis s).constr R (W.note (f.fn s e))

private lemma form_basis (e : U.E.atPt s) (i : ι) :
    form f e (b.basis s i) = W.note (f.fn s e) i :=
  (b.basis s).constr_basis R _ _

private def make : InkNote B U where
  val := form f
  move φ h e v := by
    obtain ⟨l,hl⟩ := TickForm.linear_gap B φ (U.p.pt _ e)
    rw [← hl]
    refine DFunLike.congr_fun (f := (form f _).comp (Y.tanMapPt φ h))
      (g := l + φ.toSemilinearMap.comp (form f e)) ?_ v
    apply (b.basis _).ext
    intro i
    rw [LinearMap.comp_apply, tanMapPt, b.tanMap_basis, form_basis,
      LinearMap.add_apply, LinearMap.comp_apply, form_basis, f.naturality, mapPt, W.move, f.p_fn,
      Warp.shift, dual_staff, hl]
    rfl
  add e e' v := by
    obtain ⟨l,hl⟩ := TickForm.linear_l B (U.p.pt _ e) (U.p.pt _ e')
    rw [← hl]
    refine DFunLike.congr_fun (g := l + form f e + form f e') ?_ v
    apply (b.basis _).ext
    intro i
    simp only [form_basis, map_add, LinearMap.add_apply, W.note_add, f.p_fn, Warp.sway, dual_staff, hl]

end

public lemma exists_note [IsLocallyNoetherian (Sp k)]
    (B : Biext X Y) (U : X.UVE) (b : Y.TanBasis ι) :
    ∃ (n : InkNote B U) (Q : Matrix (Fin U.n) ι k),
      ∀ {R : Type} [CommRing R] [IsLocalRing R] (s : k →+* R)
        (w : Fin U.n → R) (v : Y.TanAt s),
        n.val (U.i _ w) v = w ⬝ᵥ (Q.map s).mulVec (b.coord s v) := by
  classical
  obtain ⟨W⟩ := Twill.nonempty B (staff b)
  obtain ⟨f⟩ := W.nonempty_fromUVE U
  refine ⟨make f, f.Q, ?_⟩
  intro R _ _ s w v
  refine DFunLike.congr_fun
    (g := dotProductBilin R R w ∘ₗ ((f.Q.map s).mulVecLin ∘ₗ (b.coord s).toLinearMap))
    ?_ v
  apply (b.basis s).ext
  intro i
  change form f (U.i _ w) (b.basis s i) = w ⬝ᵥ (f.Q.map s).mulVec (b.coord s (b.basis s i))
  have bb : b.coord s (b.basis s i) = Pi.single i 1 := by
    ext j
    simp [b.coord_basis, Pi.single_apply, eq_comm]
  rw [form_basis, f.kernel, bb, Matrix.mulVec_single_one]
  rfl

end InkNote

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
