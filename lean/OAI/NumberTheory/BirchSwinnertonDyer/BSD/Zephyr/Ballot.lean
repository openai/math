module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr.Current

/-!
# Restriction preserves the sheaf condition and is fully faithful
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr

open CategoryTheory Limits Opposite Probe
open BSDSpec.Zephyr hiding Pre
open BSDSpec.Laurent
open scoped ENNReal

variable {P Q : Probe.{0}}

/-- Restriction. -/
def down (F : P.C ⥤ Q.C) (X : Q.Pre) : P.Pre where
  val U := X (F.obj U)
  res a := X.res (F.map a)
  res_id x := by simp
  res_comp _ _ _ := by simp

def downHom (F : P.C ⥤ Q.C) {X Y : Q.Pre} (f : X.Hom Y) :
    (down F X).Hom (down F Y) := ⟨fun x => f x, fun _ _ => f.natural ..⟩

namespace Way
variable {F : P.C ⥤ Q.C}
  {U V W : P.C} {R S T : Q.C} (b : Way F)
include b

variable {X : Q.Pre}

lemma separate (hx : X.IsSheaf) {x y : X (F.obj U)}
    (e : Loc (U := U) (fun f => X.res (F.map f) x = X.res (F.map f) y)) : x = y :=
  hx.sep (b.loc_up (fun a ha _ k => by simp [ha]) e)

lemma sep (hx : X.IsSheaf) {x y : X T}
    (e : ∀ U (a : F.obj U ⟶ T), X.res a x = X.res a y) : x = y :=
  hx.sep (b.test _ (fun a ha _ k => by simp [ha]) (fun _ _ => Loc.pure fun _ => e ..))

/-- To glue on T, suffice it to give a partial matching family on
arrows from the image, locally inhabited. Only need stability for
further restriction along F(f) (not all target arrows). -/
lemma glue (hx : X.IsSheaf)
    (p : ∀ U, (F.obj U ⟶ T) → X (F.obj U) → Prop)
    (stable : ∀ U a x, p U a x → ∀ {V} (f : V ⟶ U), p V (F.map f ≫ a) (X.res (F.map f) x))
    (single : ∀ U a x y, p U a x → p U a y → x = y)
    (parts : ∀ U (a : F.obj U ⟶ T), Loc (U := U) (fun f => ∃ x, p _ (F.map f ≫ a) x)) :
    ∃ x : X T, ∀ U a y, p U a y → X.res a x = y := by
  let q {R} (a : R ⟶ T) (x : X R) :=
    ∃ U d y, p U d y ∧ ∃ k : R ⟶ F.obj U, k ≫ d = a ∧ X.res k y = x
  have st {R} (a : R ⟶ T) x (h : q a x) {S} (l : S ⟶ R) : q (l ≫ a) (X.res l x) := by
    obtain ⟨U, d, y, hy, k, rfl, rfl⟩ := h
    exact ⟨U, d, y, hy, l ≫ k, Category.assoc .., X.res_comp ..⟩
  have self U a x (h : p U a x) : q a x :=
    ⟨U, a, x, h, 𝟙 _, Category.id_comp _, X.res_id _⟩
  have refined U (a : F.obj U ⟶ T) x (h : q a x) :
      Loc (U := U) (fun f => p _ (F.map f ≫ a) (X.res (F.map f) x)) := by
    obtain ⟨V, d, y, hy, k, rfl, rfl⟩ := h
    apply (b.loc_lift k).mono
    rintro _ f ⟨g, e⟩
    rw [← Category.assoc, ← X.res_comp, e]
    exact stable _ _ _ hy _
  have un {R} (a : R ⟶ T) x y (j : q a x) (k : q a y) : x = y :=
    b.sep hx fun U l => b.separate hx
      (((refined _ _ _ (st _ _ j l)).and (refined _ _ _ (st _ _ k l))).mono
        (fun _ h => single _ _ _ _ h.1 h.2))
  have cover : Loc (fun a => ∃ x, q a x) :=
    b.test _ (fun _ h _ k => ⟨_, st _ _ h.choose_spec k⟩)
      (fun U a => (parts U a).mono fun _ h => ⟨_, self _ _ _ h.choose_spec⟩)
  obtain ⟨x, e⟩ := hx.glue q @st @un cover
  exact ⟨x, fun _ _ _ h => e _ _ (self _ _ _ h)⟩

lemma sheaf (hx : X.IsSheaf) : (down F X).IsSheaf where
  sep := b.separate hx
  glue {U} p stable single parts := by
    let q V a x := ∃ f : V ⟶ U, F.map f = a ∧ p f x
    have st V a x (h : q V a x) {W} (g : W ⟶ V) :
        q W (F.map g ≫ a) (X.res (F.map g) x) := by
      obtain ⟨f, rfl, hx⟩ := h
      exact ⟨_, F.map_comp .., stable _ _ hx g⟩
    -- For uniqueness we have detection modulo silencers. Now *all*
    -- silent pieces come from pulling back the same section at ι.
    let i := P.k.ι (𝟙 U)
    have hi : P.k.silent i := by simpa using P.k.silent_fiber (𝟙 U)
    obtain ⟨z, hz⟩ := parts.silent i hi
    have zero {V} (f : V ⟶ U) (hf : P.k.silent f) :
        p f (X.res (hush (F.obj V) _) z) := by
      obtain ⟨l, rfl⟩ := P.k.lift_exists (𝟙 U) f (by simpa using hf)
      rw [b.unique _ _ (silent_hush ..)
        (b.silent_map (P.k.silent_tgt l (P.k.quiet_unitFiber _)))]
      exact stable _ _ hz l
    have un V a x y (j : q V a x) (k : q V a y) : x = y := by
      obtain ⟨f, rfl, j⟩ := j
      obtain ⟨g, e, k⟩ := k
      refine b.separate hx ((b.loc_detect e.symm).mono ?_)
      intro W l h
      have j1 := stable _ _ j l
      have k1 := stable _ _ k l
      rcases h with e|⟨s, t⟩
      · rw [e] at j1
        exact single _ _ _ j1 k1
      · exact (single _ _ _ j1 (zero _ s)).trans (single _ _ _ (zero _ t) k1)
    have cover V (a : F.obj V ⟶ F.obj U) :
        Loc (U := V) (fun f => ∃ x, q _ (F.map f ≫ a) x) := by
      apply (b.loc_lift a).bind
      rintro W f ⟨g, e⟩
      apply (parts.res g).mono
      rintro _ l ⟨x, h⟩
      exact ⟨x, _, by simp [e], h⟩
    obtain ⟨x, e⟩ := b.glue hx q st un cover
    exact ⟨x, fun _ _ h => e _ _ _ ⟨_, rfl, h⟩⟩

lemma assemble (hx : X.IsSheaf) (y : ∀ U, (F.obj U ⟶ T) → X (F.obj U))
    (stable : ∀ U a V (f : V ⟶ U), y V (F.map f ≫ a) = X.res (F.map f) (y U a)) :
    ∃ x : X T, ∀ U a, X.res a x = y U a := by
  obtain ⟨x, e⟩ := b.glue hx (fun U a x => y U a = x)
    (by rintro U a z rfl; exact fun f => stable ..)
    (fun _ _ _ _ j k => j.symm.trans k)
    (fun _ _ => Loc.pure fun _ => ⟨_, rfl⟩)
  exact ⟨x, fun _ _ => e _ _ _ rfl⟩

lemma hom {Y : Q.Pre} (hy : Y.IsSheaf) : Function.Bijective (downHom F (X := X) (Y := Y)) := by
  constructor
  · intro f g e
    refine Pre.ext _ _ fun x => b.sep hy fun U a => ?_
    rw [f.natural, g.natural]
    exact congrArg (·.app (X.res a x)) e
  · intro f
    have sol T (x : X T) : ∃ y : Y T, ∀ U a, Y.res a y = f.app (U := U) (X.res a x) :=
      b.assemble hy _ (fun _ _ _ g => by
        rw [X.res_comp]
        exact (f.natural g _).symm)
    choose k hk using sol
    refine ⟨⟨k _, ?_⟩, Pre.ext _ _ fun {U} x => ?_⟩
    · intro T R a x
      exact b.sep hy fun U d => by rw [← Y.res_comp, hk, hk, X.res_comp]
    · have e := hk _ x U (𝟙 _)
      rw [X.res_id, Y.res_id] at e
      exact e

end Way

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr
