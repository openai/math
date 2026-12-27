module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Domain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QLength

/-!
# Invert the arithmetic test row

For the negative step. An arithmetic matrix which at one finite prime
has a right inverse: its cokernel on the generic wire has finite entropy,
by finite entropy in QForm-rank zero.
Apply this to `Y` mapping the summand for an arithmetic idempotent `S`
into the *free* wire. If the domain of the local inverse is mobile,
digit growth erases the cokernel; and by detection we reach invertibility
in `QForm`. See `inverse_past`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat Real Filter
open scoped ENNReal

open Limits

variable {r : Realization} {p : Nat.Primes}

abbrev qfc (r : Realization) (p : Nat.Primes) :=
  (QForm.adicFunctor r.sat p).mapEndRingHom r.W.toQ

lemma qfc_injective : Function.Injective (qfc r p) :=
  fun _ _ h => QForm.adicMap_injective p h

/-- The subring of finite operators whose action comes from some
`QForm` arrow from `W` to itself.

By injectivity of both realization maps, this really is a joint ring
of both kinds of arrows. Thus *all* matrix equations with entries here
can simply be read in `QForm` too — commutations, idempotent identities,
triangle identities, contraction formulas for inserting a column
into evaluation, etc. -/
def past (r : Realization) (p : Nat.Primes) : Subring (r.F p) :=
  (qfc r p).range.comap (r.fc p)

lemma af_past : (r.af p).range ≤ past r p := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, (r.fc_af p x).symm⟩

lemma sends_of_past {x : r.F p} (h : x ∈ past r p) :
    ∃ g, Sends x g := by
  obtain ⟨f, hf : qfc r p _ = r.fc p _⟩ := h
  unfold Sends
  rw [← hf]
  exact ⟨_, QForm.toAdic_naturality p f.coeHom⟩

namespace Coker

section
universe u
variable {P : Probe.{u}} [P.Saturated] (F : QForm P ⥤ P.RAb) (W : QForm P)
  (i : Type) [Fintype i]

abbrev bp := ⨁ fun _ : i => W

def sumOut : F.obj (bp W i) ⟶ (F.obj W).vec i :=
  piLift fun a => F.map (biproduct.π _ a)

instance [F.Additive] : IsIso (sumOut F W i) := by
  classical
  refine ⟨∑ a, coord _ a ≫ F.map (biproduct.ι (fun _ => W) a), ?_, ?_⟩
  · rw [Preadditive.comp_sum]
    simp only [sumOut, coord, piLift_proj_assoc, ← F.map_comp]
    rw [← F.map_sum, biproduct.total, F.map_id]
  · exact pi_ext fun a => by
      rw [Category.assoc, sumOut, piLift_proj, Preadditive.sum_comp]
      simp only [Category.assoc, ← F.map_comp, biproduct.ι_π]
      simp
      rw [Finset.sum_eq_single a]
      · simp [coord]
      · intro b _ h; simp [h]
      · simp

variable {W i} {j : Type} [Fintype j]

def mat (f : j → i → (W ⟶ W)) : bp W i ⟶ bp W j :=
  biproduct.lift fun a => ∑ b, biproduct.π _ b ≫ f a b

lemma square [F.Additive] (f : j → i → (W ⟶ W)) {m : Matrix j i (End (F.obj W))}
    (h : ∀ a b, F.map (f a b) = (m a b).coeHom) :
    F.map (mat f) ≫ sumOut F W j = sumOut F W i ≫ vecMat m := by
  refine pi_ext fun a => ?_
  rw [Category.assoc, Category.assoc, sumOut, piLift_proj, ← F.map_comp, mat,
    biproduct.lift_π, F.map_sum, show proj _ a = coord (F.obj W) a from rfl,
    vecMat_coord, Preadditive.comp_sum]
  simp only [sumOut, F.map_comp, h, coord, piLift_proj_assoc]

lemma finite_cost {X Y : QForm P} (f : X ⟶ Y) (h0 : QForm.rank (cokernel f) = 0) :
    h ⊤ (Part.image ⊤ ((QForm.genericFunctor P).map f)) < ⊤ := by
  let F := QForm.genericFunctor P
  let g := F.map (cokernel.π f)
  have e : Part.image ⊤ (F.map f) = Part.preimage ⊥ g :=
    (exact_iff_part _).mp ((ShortComplex.exact_cokernel f).map F)
  rw [e]
  exact lt_of_le_of_lt ((h_preimage_le ⊤ ⊥ g).trans (h_le_entropy ..))
    (lt_top_iff_ne_top.mpr ((QForm.entropy_ne_top _).mpr h0))

end

universe u
variable {P : Probe.{u}} [P.Saturated] {X Y : QForm P} {W : Lat P}
local notation "F" => QForm.adicFunctor P p

lemma descend (f : X ⟶ Y) [Epi f] (g : X ⟶ W.toQ) {z}
    (h : (F).map g = (F).map f ≫ z) : ∃ g', (F).map g' = z := by
  have e : kernel.ι f ≫ g = 0 := by
    apply QForm.adicMap_injective p
    change (F).map _ = (F).map _
    rw [Functor.map_comp, h, ← Functor.map_comp_assoc, kernel.condition, Functor.map_zero, zero_comp,
      Functor.map_zero]
  refine ⟨Abelian.epiDesc f g e, ?_⟩
  rw [← cancel_epi ((F).map f), ← Functor.map_comp, Abelian.comp_epiDesc, h]

lemma inc (G : QForm P ⥤ P.RAb) [G.Additive] (X : QForm P) {i : Type}
    [Fintype i] (a : i) :
    G.map (biproduct.ι (fun _ => X) a) ≫ sumOut G X i = basis _ a := by
  classical
  refine pi_ext fun b => ?_
  rw [Category.assoc, sumOut, piLift_proj, ← G.map_comp, biproduct.ι_π,
    show proj _ b = coord (G.obj X) b from rfl, basis_coord]
  rcases eq_or_ne a b with rfl|h
  · simp
  · simp [h, h.symm]

lemma descendEntry {i j : Type} [Fintype i] [Fintype j] (f : X ⟶ bp W.toQ j) [Epi f]
    (g : X ⟶ bp W.toQ i) (z)
    (h : (F).map g ≫ sumOut _ _ _ = (F).map f ≫ sumOut _ _ _ ≫ z)
    (a : i) (b : j) :
    ∃ g', (F).map g' = basis _ b ≫ z ≫ coord _ a := by
  obtain ⟨g', hg'⟩ := descend f (g ≫ biproduct.π _ a)
    (z := sumOut _ _ _ ≫ z ≫ coord _ a) (p := p) (by
      have t := h =≫ coord _ a
      rw [Category.assoc, Category.assoc, Category.assoc] at t
      rw [Functor.map_comp, ← t, sumOut, coord, piLift_proj])
  refine ⟨biproduct.ι (fun _ => W.toQ) b ≫ g', ?_⟩
  rw [Functor.map_comp, hg', ← Category.assoc, inc]

end Coker
open Coker

variable
  {i j : Type} [Fintype i] [Fintype j]
  {Y : Matrix j i r.AQ} {R : Matrix i j (r.F p)}

def qar (Y : Matrix j i r.AQ) : bp r.W.toQ i ⟶ bp r.W.toQ j :=
  mat fun a b => (r.W.actAQ (Y a b)).coeHom.toQ

@[reassoc]
lemma finite_square (p : Nat.Primes) (Y : Matrix j i r.AQ) :
    (QForm.adicFunctor _ p).map (qar Y) ≫ sumOut _ _ _ =
      sumOut _ _ _ ≫ vfin (Y.map (r.af p)) :=
  square _ _ (fun a b => congrArg End.coeHom (r.fc_af p (Y a b)).symm)

lemma split_rank_zero [DecidableEq j] (right : Y.map (r.af p) * R = 1) :
    QForm.rank (cokernel (qar Y)) = 0 := by
  apply (QForm.epi_realizeMap_iff_rank_zero (.finite p) _).mp
  let F := QForm.adicFunctor r.sat p
  change Epi (F.map (qar Y))
  let v : (F.obj r.W.toQ).vec i ⟶ (F.obj r.W.toQ).vec j := vfin (Y.map (r.af p))
  have : Epi v := epi_of_epi_fac (f := vfin R) (h := 𝟙 _) (by
    change vfin R ≫ vfin _ = _
    rw [← vfin_mul, right, vfin_one])
  have e : F.map (qar Y) ≫ sumOut F _ _ = sumOut F _ _ ≫ v := finite_square ..
  rw [← (IsIso.comp_inv_eq _).mpr e.symm]
  infer_instance

lemma finite_cost_of_split [DecidableEq j] (right : Y.map (r.af p) * R = 1) :
    h ⊤ (Part.image ⊤ (rat Y)) < ⊤ := by
  let F := QForm.genericFunctor r.sat
  have e : F.map (qar Y) ≫ sumOut F _ _ = sumOut F _ _ ≫ rat Y :=
    square F _ (fun _ _ => rfl)
  have h := lt_of_le_of_lt (h_image_le _ _ (sumOut F _ _))
    (finite_cost _ (split_rank_zero right))
  rwa [Part.image_top, ← Part.image_comp, e, Part.image_comp, Part.image_top] at h

lemma returns_of_coker [r.World] [DecidableEq j]
    (right : Y.map (r.af p) * R = 1)
    {k : Type} {g : Matrix k j (r.F p)}
    (comp : Returns (g * Y.map (r.af p)))
    (mob : Mobile (domain g)) :
    Returns g := by
  refine (returns_iff _).mpr (digit_of_finite (domain_rational _) mob ?_)
  refine lt_of_le_of_lt (h_anti_right _ ?_) (finite_cost_of_split right)
  rw [Part.image_le_iff]
  obtain ⟨f, hf⟩ := comp
  intro U x _
  refine (domain_iff ..).mpr ⟨f x, ?_⟩
  rw [← comp_apply, hf, vfin_mul, ← Category.assoc, ← rat_ad]
  rfl

lemma past_of_epi [Epi (qar Y)] {S : Matrix i i r.AQ}
    (left : R * Y.map (r.af p) = S.map (r.af p)) (a : i) (b : j) :
    R a b ∈ past r p := by
  obtain ⟨g, hg⟩ := descendEntry (p := p) (qar Y) (qar S) (vfin R)
    (by rw [finite_square, finite_square_assoc, ← vfin_mul, left]) a b
  exact ⟨g, hg.trans (vfin_ext ..)⟩

lemma epi_of_returns [DecidableEq j] (right : Y.map (r.af p) * R = 1)
    (ret : Returns R) : Epi (qar Y) := by
  obtain ⟨g, hg⟩ := ret
  have : Epi (rat Y) := epi_of_epi_fac (f := g) (h := 𝟙 _) (by
    rw [← cancel_mono (ad _ p _), Category.assoc, rat_ad, ← Category.assoc, hg, Category.assoc,
      ← vfin_mul, right, vfin_one, Category.comp_id, Category.id_comp])
  let G := QForm.genericFunctor r.sat
  have e : G.map (qar Y) ≫ sumOut G _ _ = sumOut G _ _ ≫ rat Y :=
    square G _ (fun _ _ => rfl)
  rw [← G.epi_map_iff_epi, ← (IsIso.comp_inv_eq _).mpr e.symm]
  infer_instance

/-- Invert the arithmetic test row *in the rational category*. `S` is the
arithmetic projector on the source. The inverse columns at p are `R`.

The domain H on which `R` is rational contains the rational image of
`Y`, since the composite is arithmetic; in fact equals it by right
inversion. So a priori only finite cost to impose (rank of the cokernel
is zero). Mobility of the axes that return + digit growth → zero cost.
Thus `R` returns on the entire rational wire, `Y` is epi there and hence
epi in `QForm`. Now its inverse on the projector summand lies there
too: just descend `S` across `Y`, which we can check at p as it is an
equation into lattice. -/
theorem inverse_past [r.World] [DecidableEq j] {S : Matrix i i r.AQ}
    (right : Y.map (r.af p) * R = 1)
    (left : R * Y.map (r.af p) = S.map (r.af p))
    (mob : Mobile (domain R)) (a : i) (b : j) :
    R a b ∈ past r p := by
  have ret := returns_of_coker right (g := R) (by rw [left]; exact returns_map ..) mob
  have := epi_of_returns right ret
  exact past_of_epi left a b

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
