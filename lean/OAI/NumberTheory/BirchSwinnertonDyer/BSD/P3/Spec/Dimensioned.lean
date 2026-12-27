module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Dimensioned
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.SiteAlphabet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.WorldDimension

/-!
# Dimension behind the alphabet loss
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec
open BSDSpec Laurent Probe
open _root_.CategoryTheory CategoryTheory Limits Filter

namespace Dimensions
section

variable {C : Type} [SmallCategory C] (K : Kit C) {X Y : C}

private abbrev inc (X : C) := K.ι (𝟙 X)

private lemma inc_silent (X : C) : K.silent (inc K X) := by
  simpa using K.silent_fiber (𝟙 X)

private lemma silent_iff (f : X ⟶ Y) :
    K.silent f ↔ ∃ g, g ≫ inc K Y = f := by
  constructor
  · exact fun h => K.lift_exists _ f (by simpa using h)
  · rintro ⟨g, rfl⟩
    exact K.silent_pre _ (inc_silent K _)

private lemma quiet_iff (X : C) :
    K.quiet X ↔ IsIso (inc K X) := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := (silent_iff K (𝟙 X)).mp h
    exact ⟨g, (cancel_mono (inc K X)).mp (by rw [Category.assoc,hg]; simp), hg⟩
  · intro
    exact (silent_iff K (𝟙 X)).mpr ⟨_, IsIso.inv_hom_id (inc K X)⟩

private lemma quiet_pair (hx : K.quiet X) (hy : K.quiet Y) : K.quiet (K.prod X Y) := by
  have id : 𝟙 (K.prod X Y) = K.pair K.fst K.snd := by apply K.prod_ext <;> simp
  unfold Kit.quiet
  rw [id]
  exact K.silent_pair (K.silent_tgt _ hx) (K.silent_tgt _ hy)

private def fiber (f : X ⟶ Y) : PullbackCone f (inc K Y) :=
  let h := (silent_iff K _).mp (K.silent_fiber f)
  PullbackCone.mk (K.ι f) h.choose h.choose_spec.symm

private def isLimit (f : X ⟶ Y) : IsLimit (fiber K f) := by
  apply PullbackCone.isLimitAux'
  intro t
  let a : t.pt ⟶ (fiber K f).pt :=
    K.lift f t.fst ((silent_iff K _).mpr ⟨_,t.condition.symm⟩)
  have ha : a ≫ (fiber K f).fst = t.fst := K.lift_ι ..
  refine ⟨a,ha,?_,?_⟩
  · rw [← cancel_mono (inc K Y), Category.assoc, ← (fiber K f).condition,
      ← Category.assoc, ha, t.condition]
  · have : Mono (fiber K f).fst := K.mono_ι f
    exact fun _ hb _ => (cancel_mono _).mp (hb.trans ha.symm)

/-- Rephrase the fibers in the kit by pullbacks over the quiet parts. -/
private abbrev source (D : K.RealDim) : QuietSource where
  C := C
  hom := K.nonempty_hom
  term := K.term
  terminal := IsTerminal.ofUniqueHom K.exit fun _ _ => K.term_unique ..
  pair _ _ := BinaryFan.mk K.fst K.snd
  product _ _ := BinaryFan.isLimitMk
    (fun t => K.pair t.fst t.snd)
    (fun _ => K.pair_fst ..)
    (fun _ => K.pair_snd ..)
    fun _ _ a b => K.prod_ext (a.trans (K.pair_fst ..).symm) (b.trans (K.pair_snd ..).symm)
  q X := K.fiber (𝟙 X)
  inc := inc K
  mono X := K.mono_ι _
  quiet_q X := (quiet_iff K _).mp (K.quiet_unitFiber X)
  quiet_term := (quiet_iff K _).mp K.quiet_term
  quiet_pair X Y := by rw [← quiet_iff, ← quiet_iff, ← quiet_iff]; exact quiet_pair K
  factors f h := (silent_iff K _).mp (K.silent_src f ((quiet_iff K _).mpr h))
  fiber := fiber K
  pullback := isLimit K
  δ := D.δ
  nonneg := D.nonneg
  iso := D.iso
  quiet X h := D.quiet ((quiet_iff K _).mpr h)
  prod := D.prod
  le_add := D.fiber

end

/-- Ultrapower probe. -/
theorem dimensioned {P : Probe.{0}} (D : P.k.RealDim)
    (δ_loss : ∀ {X Y} (f : X ⟶ Y), P.loss f = ENNReal.ofReal (D.loss f))
    (B : P.up.Stone) : (site B).Dimensioned := by
  refine ⟨source P.k D, hyperfilter ℕ, Nat.hyperfilter_le_atTop, ⟨{
    seq := ⟨Up.val, Up.mkObj, fun _ => rfl, fun _ => rfl⟩
    join := Up.arrow
    onto := fun _ _ f => ⟨_, Up.arrow_run f⟩
    join_eq _ _ := Up.arrow_eq
    id := Up.arrow_id
    comp := Up.arrow_comp
    silent := fun a => (Up.silent_arrow a).trans <|
      eventually_congr <| Eventually.of_forall fun _ => silent_iff P.k _
    loss := fun a => ?_
  }⟩⟩
  change Tendsto (fun n => ENNReal.ofReal (D.loss (a n))) _
    (nhds (P.up.loss (Up.arrow a)))
  rw [Up.loss_arrow, Up.scale_one]
  simp_rw [← δ_loss]
  exact ((hyperfilter ℕ).map _).le_nhds_lim

end Dimensions

/-- Behind the tests of the alphabet: saturation of a real-dimensional probe category. -/
public theorem alphabet_dimensioned (C : P4.Context) : (alphabet C).S.Dimensioned := by
  obtain ⟨D,h⟩ := C.R.dimensioned
  exact Dimensions.dimensioned D h _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec
