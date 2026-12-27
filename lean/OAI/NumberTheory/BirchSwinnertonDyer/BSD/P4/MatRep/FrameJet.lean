module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.FrameBridge

/-!
# De Rham jets of frames

`X.jet i B v`: frame coordinates of a de Rham vector v, as a column over
BDR⁺. Use for legs below the frame frequency, or for filtration-zero
vectors at arbitrary legs.

`X.jets i B b`: same for a family of vectors. Invertible over BDR⁺
for a de Rham basis at low legs.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Hodge Disk Module
open scoped _root_.Matrix

variable {p : Nat.Primes} {ι κ : Type} [Fintype ι] [DecidableEq ι]
  {X : LocalRep p ι} {B : MIso ι ι (Mer p)} {i j : ℤ}

namespace IsFrame

lemma tests (h : X.IsFrame j B) : X.FrameTests j B := (isFrame_iff ..).mp h

lemma low [Fintype κ] [DecidableEq κ] (h : X.IsFrame j B)
    {M : MIso ι κ (BDR p)} (hM : X.IsPeriods M) (hi : i < j) :
    (B.map (Mer.eval p i)).SameLattice (incPlus p) M :=
  h.tests.low hM hi

lemma high (h : X.IsFrame j B) (hi : j ≤ i) :
    (B.map (Mer.eval p i)).Descends (incPlus p) :=
  h.tests.high hi

end IsFrame

section

variable (X) (i) (B)

private lemma exists_jet :
    ∃ F : DR (base p) X.V →ₗ[ℚ_[p]] (ι → BDRPlus p), ∀ v w, incPlus p ∘ w =
      (B.map (Mer.eval p i)).inv *ᵥ Periods.col p v.val → F v = w := by
  let f := (IsScalarTower.toAlgHom ℚ_[p] (BDRPlus p) (BDR p)).toLinearMap
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (BDRPlus.inj p))
  let F : DR (base p) X.V →ₗ[ℚ_[p]] (ι → BDRPlus p) := {
    toFun := fun v => g ∘ ((B.map (Mer.eval p i)).inv *ᵥ Periods.col p v.val)
    map_add' := fun _ _ => by
      rw [D.val_add, map_add, Matrix.mulVec_add]
      exact funext fun _ => map_add g ..
    map_smul' := fun c v => by
      have s : Periods.col p (c • v.val) = c • Periods.col p v.val := rfl
      rw [D.val_smul, s, Matrix.mulVec_smul]
      exact funext fun _ => map_smul g ..
  }
  refine ⟨F, fun v w h => funext fun x => ?_⟩
  change g ((_ *ᵥ _) x) = _
  rw [← h]
  exact DFunLike.congr_fun hg _

/-- The inverse de Rham jet, for a vector.
Use when B is a frame at frequency above leg i (or with a Fil⁰ vector). -/
@[no_expose] def jet (i : ℤ) (B : MIso ι ι (Mer p)) :
    DR (base p) X.V →ₗ[ℚ_[p]] (ι → BDRPlus p) :=
  (X.exists_jet B i).choose

/-- Matrix of jets. -/
def jets (i : ℤ) (B : MIso ι ι (Mer p)) (b : κ → DR (base p) X.V) : Matrix ι κ (BDRPlus p) :=
  Matrix.of fun s t => X.jet i B (b t) s

lemma jets_col (i : ℤ) (B : MIso ι ι (Mer p)) (b : κ → DR (base p) X.V) (t) :
    (X.jets i B b).col t = X.jet i B (b t) := rfl

end

lemma jet_eq {v : DR (base p) X.V} {w}
    (h : incPlus p ∘ w = (B.map (Mer.eval p i)).inv *ᵥ Periods.col p v.val) :
    X.jet i B v = w :=
  (X.exists_jet B i).choose_spec _ _ h

variable (p) in
lemma jet_trivCris (i : ℤ) :
    (triv ℤ_[p] (Gp p) Unit).jet i 1 (Cris.toDR (base p) _ (trivCris p)) = fun _ => 1 := by
  apply jet_eq
  rw [MIso.map_one, MIso.inv_one, Matrix.one_mulVec]
  exact (funext fun _ => map_one _).trans (col_trivCris p).symm

omit [Fintype ι] [DecidableEq ι] in
private lemma mulVec_lift {M : Matrix ι κ (BDR p)} [Fintype κ]
    (h : M.Descends (incPlus p)) {w : κ → BDRPlus p}
    {v : κ → BDR p} (hw : incPlus p ∘ w = v) :
    ∃ a, incPlus p ∘ a = M *ᵥ v := by
  obtain ⟨M,rfl⟩ := h
  rw [← hw]
  exact ⟨M *ᵥ w, funext ((incPlus p).map_mulVec _ _)⟩

namespace IsFrame

variable (h : X.IsFrame j B)
include h

lemma map_jet (hi : i < j) (v : DR (base p) X.V) :
    incPlus p ∘ X.jet i B v = (B.map (Mer.eval p i)).inv *ᵥ Periods.col p v.val := by
  suffices ∃ w, incPlus p ∘ w = (B.map (Mer.eval p i)).inv *ᵥ Periods.col p v.val from
    this.elim fun _ e => by rw [jet_eq e]; exact e
  have d := h.tests.isDR
  obtain ⟨b,_⟩ := d.exists_adapted
  rw [d.lambda_repr b v, Matrix.mulVec_mulVec]
  exact mulVec_lift (h.low (d.isPeriods b) hi).val
    (w := algebraMap _ _ ∘ b.repr v) (funext fun _ =>
      (IsScalarTower.algebraMap_apply ℚ_[p] (BDRPlus p) (BDR p) _).symm)

lemma map_jet_fil {v : DR (base p) X.V} (hv : v ∈ DR.fil (base p) X.V 0) (i : ℤ) :
    incPlus p ∘ X.jet i B v = (B.map (Mer.eval p i)).inv *ᵥ Periods.col p v.val := by
  rcases lt_or_ge i j with h'|h'
  · exact h.map_jet h' v
  have s := (Periods.mem_fil_iff_col 0 _).mp hv
  simp only [BDR.mem_fil_zero, BDR.mem_plus] at s
  choose w hw using s
  obtain ⟨_,e⟩ := mulVec_lift (h.high h').inv (w := w) (v := Periods.col p v.val) (funext hw)
  rw [jet_eq e]
  exact e

variable {B' : MIso ι ι (Mer p)} {T : Matrix ι ι (AInf p)}

omit h in
lemma jet_transition' {v : DR (base p) X.V}
    (hv : incPlus p ∘ X.jet i B v =
      (B.map (Mer.eval p i)).inv *ᵥ Periods.col p v.val)
    (hT : T.map (Mer.of p) = B'.inv * B.val) :
    T.map (legPlus p i) *ᵥ X.jet i B v = X.jet i B' v := by
  have e : (T.map (legPlus p i)).map (incPlus p) = (T.map (Mer.of p)).map (Mer.eval p i) :=
    Matrix.ext fun _ _ => (Mer.eval_of ..).symm
  symm
  apply jet_eq
  refine (funext ((incPlus p).map_mulVec _ _)).trans ?_
  rw [e, hT, Matrix.map_mul, ← MIso.inv_map, ← MIso.val_map, hv,
    ← Matrix.mulVec_mulVec, MIso.val_inv_mulVec]

lemma jet_transition (hi : i < j) (hT : T.map (Mer.of p) = B'.inv * B.val)
    (v : DR (base p) X.V) :
    T.map (legPlus p i) *ᵥ X.jet i B v = X.jet i B' v :=
  jet_transition' (h.map_jet hi v) hT

lemma jet_transition_fil (hT : T.map (Mer.of p) = B'.inv * B.val)
    {v : DR (base p) X.V} (hv : v ∈ DR.fil (base p) X.V 0) (i : ℤ) :
    T.map (legPlus p i) *ᵥ X.jet i B v = X.jet i B' v :=
  jet_transition' (h.map_jet_fil hv i) hT

variable [Fintype κ] [DecidableEq κ]
  {Y : LocalRep p κ} {C : MIso κ κ (Mer p)} {A : Matrix κ ι ℤ_[p]}

lemma jet_map (hi : i < j) (hA : X.IsEquivariant Y A) {T : Matrix κ ι (AInf p)}
    (hT : T.map (Mer.of p) = C.inv * A.map (algebraMap _ (Mer p)) * B.val)
    (v : DR (base p) X.V) :
    T.map (legPlus p i) *ᵥ X.jet i B v = Y.jet i C (DR.map (base p) hA.Vhom v) := by
  have e : (T.map (legPlus p i)).map (incPlus p) = (T.map (Mer.of p)).map (Mer.eval p i) :=
    Matrix.ext fun _ _ => (Mer.eval_of ..).symm
  have a : (A.map (algebraMap _ (Mer p))).map (Mer.eval p i) =
      A.map (algebraMap _ (BDR p)) :=
    Matrix.ext fun _ _ => Mer.eval_algebraMap ..
  symm
  apply jet_eq
  refine (funext ((incPlus p).map_mulVec _ _)).trans ?_
  rw [e, hT, Matrix.map_mul, Matrix.map_mul, ← MIso.inv_map, a, ← MIso.val_map,
    h.map_jet hi, ← Matrix.mulVec_mulVec, MIso.val_inv_mulVec, ← Matrix.mulVec_mulVec,
    ← hA.col_map (K := base p) (k := .dr) v]

lemma map_jets (hi : i < j) (b : Basis κ ℚ_[p] (DR (base p) X.V)) :
    (X.jets i B b).map (incPlus p) =
      (B.map (Mer.eval p i)).inv * (h.tests.isDR.lambda b).val := by
  rw [IsDR.val_lambda]
  exact Matrix.ext_col fun t => h.map_jet hi _

/-- Inverse-jet isomorphism. -/
def jetIso (h : X.IsFrame j B) (hi : i < j) (b : Basis κ ℚ_[p] (DR (base p) X.V)) :
    MIso ι κ (BDRPlus p) :=
  (h.low (h.tests.isDR.isPeriods b) hi).descends.lift

lemma map_jetIso (hi : i < j) (b : Basis κ ℚ_[p] (DR (base p) X.V)) :
    (h.jetIso hi b).map (incPlus p) =
      (B.map (Mer.eval p i)).symm * h.tests.isDR.lambda b :=
  MIso.Descends.map_lift _

lemma val_jetIso (hi : i < j) (b : Basis κ ℚ_[p] (DR (base p) X.V)) :
    (h.jetIso hi b).val = X.jets i B b := by
  apply Matrix.map_injective (f := incPlus p) (BDRPlus.inj p)
  beta_reduce
  rw [h.map_jets hi b, ← MIso.val_map, h.map_jetIso]
  rfl

lemma isUnit_jets (hi : i < j) (b : Basis ι ℚ_[p] (DR (base p) X.V)) :
    IsUnit (X.jets i B b) :=
  h.val_jetIso hi b ▸ (h.jetIso hi b).isUnit_val

end IsFrame

lemma jet_repr [Fintype κ] (X : LocalRep p ι) (i : ℤ) (B : MIso ι ι (Mer p))
    (b : Basis κ ℚ_[p] (DR (base p) X.V)) (v : DR (base p) X.V) :
    X.jet i B v = X.jets i B b *ᵥ (algebraMap _ _ ∘ b.repr v) := by
  conv_lhs => rw [← b.sum_repr v, _root_.map_sum]
  funext s
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [map_smul, Pi.smul_apply, Algebra.smul_def]; exact mul_comm ..

lemma IsFrame.comp_jet_injective (h : X.IsFrame j B) (hi : i < j)
    {R : Type*} [CommRing R] [Nontrivial R] (f : BDRPlus p →+* R) :
    Function.Injective (fun v => f ∘ X.jet i B v) := by
  obtain ⟨b,_⟩ := h.tests.isDR.exists_adapted
  let F := f.comp (algebraMap ℚ_[p] (BDRPlus p))
  let M := (h.jetIso hi b).map f
  have t (v) : f ∘ X.jet i B v = M.toLinearEquiv (F ∘ b.repr v) := by
    rw [X.jet_repr i B b, ← h.val_jetIso hi b]
    exact funext (f.map_mulVec _ _)
  intro v v' e
  beta_reduce at e
  rw [t, t, M.toLinearEquiv.injective.eq_iff] at e
  exact b.repr.injective (Finsupp.ext fun i => F.injective (congrFun e i))

lemma IsFrame.jet_injective (h : X.IsFrame j B) (hi : i < j) :
    Function.Injective (X.jet i B) :=
  h.comp_jet_injective hi (RingHom.id _)

lemma IsFrame.jet_phi (h : X.IsFrame j B) (hi : i < j)
    (n : ℤ) (v : DR (base p) X.V) :
    X.jet (i+n) (B.map (Mer.phi p n)) v = X.jet i B v := by
  apply jet_eq
  rw [MIso.map_map, Mer.eval_comp_phi, add_sub_cancel_right, h.map_jet hi]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
