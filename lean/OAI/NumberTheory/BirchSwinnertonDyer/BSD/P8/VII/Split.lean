module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Regulator
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Sel.Sel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Eval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelativeFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Foam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Float


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

noncomputable section

open CategoryTheory Function Common BSDSpec.Abelian BSDSpec.P8.VII

section

variable {K : Type} [Field K] [NumberField K] [Places K]
variable {X Y : GS K} [X.LocallyFiniteType] [Y.LocallyFiniteType]

private def push (x : X.Sha) : (X ⟶ Y) →+ Y.Sha :=
  .mk' (fun f => f.onSha x) fun f g => by rw [GS.onSha_add]; rfl

variable {A : AV K}

lemma Sharp.odd (h : Sharp A) : Odd (Nat.card A.Sha) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro d
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' 2 d
  have e : (2:ℕ) • x = 0 := by rw [← hx, addOrderOf_nsmul_eq_zero]
  rw [h.vanishes x e, addOrderOf_zero] at hx
  contradiction

lemma GramPol.square_odd (s : GramPol A) (h : Sharp A) :
    ∃ b : ℕ, Odd b ∧ Nat.card A.Sha = b ^ 2 := by
  obtain ⟨b, hb⟩ := s.square
  exact ⟨b, (Nat.odd_mul.mp (hb ▸ h.odd)).1, hb.trans (sq b).symm⟩

private lemma unit_sharp (h : Sharp A) (d : ℕ) (hd : ∃ m : ℕ, d = 2^m) :
    Bijective fun x : A.Sha => d • x := by
  obtain ⟨m, rfl⟩ := hd
  refine Finite.injective_iff_bijective.mp ?_
  induction m with
  | zero => simp [Function.Injective]
  | succ m ih =>
    intro x y e
    dsimp only at e
    rw [pow_succ', mul_smul, mul_smul] at e
    exact ih (h.vanishes.injective e)

private lemma push_degree (d : ℕ) (x : X.Sha) :
    push x (d • 𝟙 X) = d • x := by
  rw [map_nsmul]
  congr 1
  change GS.NatHom.onSha (𝟙 X) x = x
  rw [GS.onSha_id]
  rfl

end

namespace Split

variable {K F : Type} [Field K] [Field F] {A : AV K}

variable [Algebra K F] [NumberField K] [Places K] [NumberField F] [Places F] [IsGalois K F]
variable {χ : BSDSpec.P8.VII.Char Gal(F/K)}

local notation "G" => Gal(F/K)
local notation "U" => upper A F
local notation "d₀" => Module.finrank K F
local notation "i₀" => algebraMap K F


local notation "W" => Weil F A

variable (T : Family A F)

private abbrev e : (W).Sha ≃+ (U).Sha :=
  (U).toGS.resSha K

private def rise (χ) : (T χ).B.Sha →+ (U).Sha :=
  (T χ).φ.hom.onSha.comp ((T χ).B.shaBc i₀)

private def fall (χ) : (U).Sha →+ (T χ).B.Sha :=
  (T χ).trace.onSha.comp e.symm.toAddMonoidHom

omit [IsGalois K F] in
private lemma rise_eq (χ x) : rise T χ x = e ((T χ).β.onSha x) := by
  change (T χ).φ.hom.onSha ((T χ).B.shaBc i₀ x) = _
  rw [← (T χ).β_eval, GS.onSha_comp, AddMonoidHom.comp_apply]
  exact (congrArg ((U).resEval K).onSha (GS.shaBc_natural _ i₀ (T χ).β x).symm).trans
    ((U).resSha_apply_bc K _).symm

private def rotate (g : G) : (U).Sha →+ (U).Sha :=
  A.deckSha g.toAlgHom

omit [IsGalois K F] in
private lemma rise_rotate (g : G) (χ x) :
    rotate g (rise T χ x) = (χ g : ℤ) • rise T χ x := by
  refine (GS.deckSha_natural _ (T χ).φ.hom g.toAlgHom ((T χ).B.shaBc i₀ x)).trans ?_
  refine (congrArg ((T χ).φ.hom.mapOver g.toAlgHom).onSha
    ((T χ).B.deckSha_shaBc g.toAlgHom x)).trans ?_
  change push ((T χ).B.shaBc i₀ x) ((T χ).φ.hom.gal g) = _
  rw [(T χ).gal, map_zsmul]
  rfl

private lemma fall_rise [DecidableEq (BSDSpec.P8.VII.Char G)] (χ ψ x) :
    fall T ψ (rise T χ x) = if h : χ = ψ then h ▸ (Nat.card G • x) else 0 := by
  change (T ψ).trace.onSha (e.symm _) = _
  rw [rise_eq, AddEquiv.symm_apply_apply, ← AddMonoidHom.comp_apply, ← GS.onSha_comp]
  change push x _ = _
  split
  · subst ψ; rw [Form.β_trace, push_degree]
  · rw [Form.β_trace_zero _ _ ‹_›, map_zero]

omit [IsGalois K F] in
private lemma rotate_e (g : G) (x : (W).Sha) :
    rotate g (e x) = e (push x (label A g)) := by
  refine (congrArg (rotate g) ((U).resSha_apply_bc K x)).trans ?_
  refine Eq.trans ?_ ((U).resSha_apply_bc K (push x (label A g))).symm
  refine ((W).deckSha_natural ((U).resEval K) g.toAlgHom ((W).shaBc i₀ x)).trans ?_
  refine (congrArg (((U).resEval K).mapOver g.toAlgHom).onSha
    ((W).deckSha_shaBc g.toAlgHom x)).trans ?_
  have h : ((U).toGS.resEval K).mapOver g.toAlgHom =
      (label A g).baseChange F ≫ (U).toGS.resEval K := A.toGS.resEval_gal g
  rw [h, GS.onSha_comp, AddMonoidHom.comp_apply]
  exact congrArg ((U).toGS.resEval K).onSha (GS.shaBc_natural _ i₀ (label A g) x).symm

private lemma rise_fall (χ x) : rise T χ (fall T χ x) = sweep rotate χ x := by
  obtain ⟨x,rfl⟩ := e.surjective x
  change rise T χ ((T χ).trace.onSha (e.symm (e x))) = _
  rw [AddEquiv.symm_apply_apply, rise_eq, ← AddMonoidHom.comp_apply, ← GS.onSha_comp]
  change e (push x _) = _
  rw [Form.trace_β, map_sum, map_sum, sweep_apply]
  simp only [map_zsmul, rotate_e]

private def ascend : (∀ χ, (T χ).B.Sha) →+ (U).Sha :=
  .mk' (fun x => ∑ χ, rise T χ (x χ)) fun x y => by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]

private lemma left (x) (ψ) :
    fall T ψ (ascend T x) = Nat.card G • x ψ := by
  classical
  change fall T ψ (∑ χ, _) = _
  rw [map_sum, Fintype.sum_eq_single ψ, fall_rise, dite_eq_left rfl]
  intro χ h
  rw [fall_rise, dite_eq_right h]

private lemma right (b : Binary G) (x) :
    ascend T (fun χ => fall T χ x) = Nat.card G • x := by
  have a : Acts (rotate (A := A) (F := F)) :=
    ⟨b, fun y => congr($(A.toGS.deckSha_id (K := F)) y),
      fun g h => A.toGS.deckSha_comp h.toAlgHom g.toAlgHom⟩
  change ∑ χ, rise T χ (fall T χ x) = _
  simp_rw [rise_fall]
  exact a.sum_sweep x

private lemma iso (r : Firm A F) : Bijective (ascend T) := by
  constructor
  · intro x y h
    funext ψ
    apply (unit_sharp (r.formSharp (T ψ)) _ r.b.card).injective
    exact (left T x ψ).symm.trans ((congrArg (fall T ψ) h).trans (left T y ψ))
  intro y
  obtain ⟨x,rfl⟩ := (unit_sharp r.upperSharp _ r.b.card).surjective y
  exact ⟨_, right T r.b x⟩

private def split (r : Firm A F) : (∀ χ, (T χ).B.Sha) ≃+ (U).Sha :=
  AddEquiv.ofBijective _ (iso T r)

open Classical in
private lemma via (r : Firm A F) (χ) (x) :
    split T r (Pi.single χ x) = rise T χ x := by
  change (∑ ψ, rise T ψ ((Pi.single χ x : ∀ ψ, (T ψ).B.Sha) ψ)) = _
  rw [Fintype.sum_eq_single χ, Pi.single_eq_same]
  intro ψ h
  rw [Pi.single_eq_of_ne h, map_zero]
private def reidentify (A : AV K) {i j : K →+* F} (h : i = j) :
    (A.bc i).toGS ⟶ (A.bc j).toGS :=
  eqToHom (congrArg A.toGS.bc h)

omit [NumberField K] [Places K] [NumberField F] [Places F] [Algebra K F] [IsGalois K F] in
private lemma reidentify_spec {i j : K →+* F} (h : i = j) :
    (reidentify A h).spec = eqToHom (congrArg A.spec.bc h) := by
  subst j
  rfl

omit [IsGalois K F] [NumberField K] [Places K] in
private lemma foam_eq (g : F →+* F) {i} (h : g.comp i₀ = i) (x) :
    A.foam g h x = (reidentify A h).onSha ((U).shaBc g x) := by
  subst i
  exact congr($(GS.onSha_id) _).symm

lemma card_sha (r : Firm A F) : Nat.card (U).Sha = ∏ χ, Nat.card (T χ).B.Sha :=
  (Nat.card_congr (split T r).symm.toEquiv).trans Nat.card_pi

variable (r : Firm A F) (C : Completions K) (D : Completions F)
open Classical

private def splitSel : (∀ χ, Sel (T χ).B.spec C ⊤) ≃+ Sel (U).spec D ⊤ :=
  (AddEquiv.piCongrRight fun _ => Sel.toSha _ C).trans
    ((split T r).trans (Sel.toSha _ D).symm)

private lemma toSha_split (χ) (x) :
    Sel.toSha _ D (splitSel T r C D (Pi.single χ x)) =
      split T r (Pi.single χ (Sel.toSha _ C x)) := by
  rw [splitSel, AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  congr 1
  funext ψ
  rw [AddEquiv.piCongrRight_apply]
  by_cases h : ψ = χ
  · subst ψ; rw [Pi.single_eq_same, Pi.single_eq_same]
  rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

private lemma maps_split (χ) :
    Sel.Maps i₀ (T χ).φ.hom.spec (fun x => splitSel T r C D (Pi.single χ x)) :=
  (Sel.maps_sha_iff ..).mpr fun x => (toSha_split T r C D χ x).trans (via ..)

private lemma action (g : G) :
    ∃ f : Sel (U).spec D ⊤ →+ Sel (U).spec D ⊤,
      Sel.Maps g.toAlgHom.toRingHom (reidentify A g.toAlgHom.comp_algebraMap).spec f ∧
      ∀ χ x, f (splitSel T r C D (Pi.single χ x)) =
        (χ g : ℤ) • splitSel T r C D (Pi.single χ x) := by
  let a := Sel.toSha (U).toGS D
  let f := a.symm.toAddMonoidHom.comp ((rotate g).comp a.toAddMonoidHom)
  have w x : a (f x) = rotate g (a x) := a.apply_symm_apply _
  refine ⟨f, (Sel.maps_sha_iff ..).mpr fun x => (w x).trans
    (foam_eq g.toAlgHom.toRingHom g.toAlgHom.comp_algebraMap _), fun χ x => ?_⟩
  apply a.injective
  rw [w, map_zsmul]
  dsimp only [a]
  rw [toSha_split, via, rise_rotate]

end Split

open Split

variable {A : AV ℚ} {F : Type} [Field F] [NumberField F] [Places F]
  [IsGalois ℚ F]

lemma Firm.splitting (r : Firm A F) (t : Twists A.spec F)
    (C : Completions ℚ) (D : Completions F) : Splitting A.spec F t C D := by
  let T : Family A F := fun χ => model A (t χ)
  refine ⟨splitSel T r C D, fun χ => maps_split T r C D χ, fun g => ?_⟩
  obtain ⟨f, h, e⟩ := action T r C D g
  rw [reidentify_spec] at h
  exact ⟨f, h, e⟩

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
