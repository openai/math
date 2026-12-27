module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr.Glow

/-!
# Density and local lifting
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr

open CategoryTheory Limits Opposite Probe
open BSDSpec.Zephyr hiding Pre
open BSDSpec.Laurent
open scoped ENNReal

abbrev Way {P Q : Probe.{0}} (F : P.C ⥤ Q.C) := Breeze (atm P) (atm Q) F

namespace Way
variable {P Q : Probe.{0}} {F : P.C ⥤ Q.C}
  {U V W : P.C} {R S T : Q.C} (b : Way F)
include b

lemma silent_map {a : U ⟶ V} (h : P.k.silent a) : Q.k.silent (F.map a) :=
  b.silent _ h

lemma quiet_obj (h : P.k.quiet U) : Q.k.quiet (F.obj U) := by
  simpa [Kit.quiet] using b.silent_map h

lemma loss_map (a : U ⟶ V) : Q.loss (F.map a) = P.loss a := b.loss _

lemma loc_lift (a : F.obj U ⟶ F.obj V) :
    Loc (U := U) (fun f => ∃ g, F.map f ≫ a = F.map g) where
  silent f hf := ⟨_, b.unique _ _ (Q.k.silent_post _ (b.silent_map hf)) (b.silent_map (silent_hush ..))⟩
  zero f := by
    by_contra h
    obtain ⟨W, g, hg, j, e⟩ := b.lift (F.map f ≫ a) _ (pos_iff_ne_zero.mpr h)
    refine (hg.not_ge (cost_le g (fun k => ⟨k ≫ j, ?_⟩)))
    simp [e]

lemma loc_detect {a d : U ⟶ V} (e : F.map a = F.map d) :
    Loc (fun f => f ≫ a = f ≫ d ∨ P.k.silent (f ≫ a) ∧ P.k.silent (f ≫ d)) where
  silent _ h := .inr ⟨P.k.silent_post _ h, P.k.silent_post _ h⟩
  zero f := by
    by_contra h
    obtain ⟨W, g, hg, he⟩ := b.detect (f ≫ a) (f ≫ d) (by simp [e]) _ (pos_iff_ne_zero.mpr h)
    refine hg.not_ge (cost_le g (fun k => ?_))
    simp only [Category.assoc]
    rcases he with e|⟨x, y⟩
    · exact .inl (by rw [e])
    · exact .inr ⟨P.k.silent_pre _ x, P.k.silent_pre _ y⟩

lemma test_dense {x y : ℝ≥0∞}
    (h : ∀ U (a : F.obj U ⟶ T), x ≤ Q.loss a + y) : x ≤ y := by
  rw [← tsub_eq_zero_iff_le]
  by_contra he
  obtain ⟨U, a, ha⟩ := b.dense T _ (pos_iff_ne_zero.mpr he)
  exact ha.not_ge (tsub_le_iff_right.mpr (h U a))

lemma cost_eq (p : ∀ {T}, (T ⟶ F.obj U) → Prop)
    (stable : ∀ {T} (a : T ⟶ F.obj U), p a → Persistent p a) :
    cost p = cost (U := U) (fun f => p (F.map f)) := by
  refine le_antisymm (le_cost (fun f h => (cost_le _ h).trans_eq (b.loss_map f))) ?_
  refine le_cost (fun {T} a ha => b.test_dense (T := T) (fun V d => ?_))
  let l := b.loc_lift (d ≫ a)
  refine le_trans ?_ (Q.loss_comp d a)
  conv_rhs => rw [← zero_add (Q.loss _), ← l.cost_zero]
  rw [← tsub_le_iff_right]
  apply le_cost
  rintro W f ⟨g, e⟩
  rw [tsub_le_iff_right, ← b.loss_map]
  refine (cost_le g ?_).trans ?_
  · rw [← e, ← Category.assoc]
    exact stable _ ha _
  · rw [← b.loss_map, ← e]
    exact Q.loss_comp ..

lemma loc_down {p : ∀ {T}, (T ⟶ F.obj U) → Prop} (hp : Loc p) :
    Loc (U := U) (fun f => p (F.map f)) where
  silent f h := hp.silent _ (b.silent_map h)
  zero f := by
    let l := (hp.res (F.map f)).persistent
    rw [← nonpos_iff_eq_zero, ← l.cost_zero, b.cost_eq _ (fun _ h _ k => h.res k)]
    apply cost_mono
    intro W g hg V k
    simpa using hg (F.map k)

/-- Test local truth on the image, refining in the source. -/
lemma test (p : ∀ {R}, (R ⟶ T) → Prop)
    (stable : ∀ {R} (a : R ⟶ T), p a → Persistent p a)
    (h : ∀ U (a : F.obj U ⟶ T), Loc (U := U) (fun f => p (F.map f ≫ a))) :
    Loc p where
  silent {R} a ha := by
    obtain ⟨_, _, hp, _⟩ := (h P.k.term (hush _ _)).small ENNReal.zero_lt_top
    have eq : ∀ {S} (d : S ⟶ T), hush R S ≫ d = a :=
      fun _ => b.unique _ _ (Q.k.silent_post _ (silent_hush ..)) ha
    simpa only [eq] using stable _ hp (hush R _)
  zero {R} a := by
    refine nonpos_iff_eq_zero.mp (b.test_dense (T := R) (fun U d => ?_))
    refine (cost_le_restrict _ d).trans (add_le_add le_rfl ?_)
    rw [← (h U (d ≫ a)).cost_zero]
    refine le_cost fun f hf => (cost_le (F.map f) ?_).trans_eq (b.loss_map f)
    exact stable _ (by rwa [Category.assoc])

lemma loc_up {p : ∀ {T}, (T ⟶ F.obj U) → Prop}
    (stable : ∀ {T} (a : T ⟶ F.obj U), p a → Persistent p a)
    (hp : Loc (U := U) (fun f => p (F.map f))) :
    Loc p := by
  refine b.test p stable (fun V a => (b.loc_lift a).bind ?_)
  rintro W f ⟨g, e⟩
  exact (hp.res g).mono fun _ hk => by simpa [e] using hk

end Way

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr
