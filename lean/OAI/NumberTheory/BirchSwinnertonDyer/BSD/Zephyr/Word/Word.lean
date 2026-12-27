module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr.Glow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sheafify

/-!
# Reduced representables
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr

open CategoryTheory Limits Opposite Probe
open BSDSpec.Zephyr hiding Pre
open BSDSpec.Laurent
open scoped ENNReal

variable {P : Probe.{0}} {U V W : P.C}

namespace Word

/-- Local presentation by a generator, detecting equality locally modulo silencers. -/
structure Cut (X : Glow P) (x : X U) : Prop where
  localize {V : P.C} (y : X V) : Loc (fun g => ∃ f, X.res f x = X.res g y)
  detect {V : P.C} (f g : V ⟶ U) : X.res f x = X.res g x →
    Loc (fun h => h ≫ f = h ≫ g ∨ P.k.silent (h ≫ f) ∧ P.k.silent (h ≫ g))

def blunt (V U : P.C) : Setoid (V ⟶ U) where
  r f g := f = g ∨ P.k.silent f ∧ P.k.silent g
  iseqv := by
    constructor
    · exact fun _ => .inl rfl
    · exact Or.imp Eq.symm And.symm
    · rintro f g h (rfl | ⟨hf, _⟩) e
      · exact e
      · rcases e with rfl|⟨_, hh⟩ <;> exact .inr ⟨hf, by assumption⟩

/-- First identify silencers. -/
def raw (U : P.C) : P.Pre where
  val V := Quotient (blunt V U)
  res g := Quotient.map (fun f => g ≫ f) (by
    rintro a b (rfl|⟨ha, hb⟩)
    · exact .inl rfl
    · exact .inr ⟨P.k.silent_pre _ ha, P.k.silent_pre _ hb⟩)
  res_id := fun x => Quotient.inductionOn x (by simp)
  res_comp g f x := Quotient.inductionOn x (by simp)

def quoteMap (f : V ⟶ U) : (raw U) V := Quotient.mk _ f
def token (f : V ⟶ U) : (raw U).sheafify V := (raw U).unit (quoteMap f)

lemma res_token (g : W ⟶ V) (f : V ⟶ U) :
    (raw U).sheafify.res g (token f) = token (g ≫ f) :=
  (raw U).unit.natural _ _

lemma loc (y : (raw U).sheafify V) :
    Loc (fun g => ∃ f, token f = (raw U).sheafify.res g y) :=
  ((raw U).locIso_unit.surj y).mono (by
    rintro W g ⟨w, e⟩
    obtain ⟨f, rfl⟩ := Quotient.exists_rep w
    exact ⟨f, e⟩)

/-- Then sheafify. -/
def glow (U : P.C) : Glow P where
  toPre := (raw U).sheafify.toPre
  sheaf := (raw U).sheafify.sheaf
  red V h := by
    refine ⟨⟨⟨token (hush V U)⟩, ?_⟩⟩
    intro y
    obtain ⟨f, e⟩ := (loc y).now_quiet h
    rw [Pre.res_id] at e
    exact e.symm.trans (congrArg (raw U).unit.app (Quotient.sound
      (show (blunt V U).r f (hush V U) from
        .inr ⟨P.k.silent_src _ h, silent_hush ..⟩)))

def gen (U : P.C) : glow U U := token (𝟙 U)

lemma res_gen (f : V ⟶ U) : (glow U).res f (gen U) = token f := by
  simpa using! res_token f (𝟙 U)

lemma cut (U : P.C) : Cut (glow U) (gen U) where
  localize y := by
    simp_rw [res_gen]
    exact loc y
  detect f g e := by
    rw [res_gen, res_gen] at e
    exact ((raw U).locIso_unit.inj e).mono fun _ h => Quotient.exact h

/-- Represents the sections among reduced sheaves. -/
def Corep (X : Glow P) (x : X U) : Prop :=
  ∀ Y : Glow P, Function.Bijective (fun f : X.Hom Y => f x)

variable {X Y : Glow P}

def preLift (x : X U) : Pre.Hom (raw U) X.toPre where
  app := Quotient.lift (fun f => X.res f x) (by
    rintro f g (rfl|⟨hf, hg⟩)
    · rfl
    · rw [X.res_silent hf, X.res_silent hg])
  natural a y := Quotient.inductionOn y (fun f => (X.res_comp a f x).symm)

lemma corep (U : P.C) : Corep (glow U) (gen U) := by
  intro Y
  constructor
  · intro f g e
    refine Pre.ext _ _ fun y => Y.sheaf.sep (((cut U).localize y).mono ?_)
    rintro V a ⟨b, hb⟩
    rw [f.natural, g.natural, ← hb, ← f.natural, ← g.natural]
    exact congrArg _ e
  · intro y
    obtain ⟨f, hf⟩ := (raw U).locIso_unit.desc_exists Y.sheaf (preLift y)
    exact ⟨f, (hf (quoteMap (𝟙 U))).trans (Y.res_id y)⟩

lemma Corep.cut {x : X U} (hx : Corep X x) : Cut X x := by
  obtain ⟨f, hf⟩ := (hx (glow U)).2 (gen U)
  obtain ⟨g, hg⟩ := (corep U X).2 x
  have inv : g.comp f = Pre.Hom.id _ :=
    (hx X).1 ((congrArg g.app hf).trans hg)
  change f x = gen U at hf
  change g (gen U) = x at hg
  constructor
  · intro V y
    apply ((Word.cut U).localize (f y)).mono
    rintro W a ⟨b, e⟩
    use b
    have : g (f y) = y := congrArg (·.app y) inv
    rw [← hg, g.natural, e, ← g.natural, this]
  · intro V a b e
    apply (Word.cut U).detect
    rw [← hf, f.natural, f.natural, e]

lemma nat_corep_iff (x : X U) :
    (∀ Y, (atm P).Light P.top Y →
     Function.Bijective (fun f : X.presheaf ⟶ Y => f.app _ x)) ↔ Corep X x := by
  have same (Y : Glow P) :
      Function.Bijective (fun f : X.presheaf ⟶ Y.presheaf => f.app _ x) ↔
        Function.Bijective (fun f : X.Hom Y => f x) := by
    let e : (X.presheaf ⟶ Y.presheaf) ≃ X.Hom Y :=
      ⟨Pre.ofNat, Pre.Hom.toNat, fun _ => rfl, fun _ => rfl⟩
    exact Function.Bijective.of_comp_iff (fun f : X.Hom Y => f x) e.bijective
  exact ⟨fun h Y => (same Y).mp (h _ Y.light),
    fun h Y hy => (same (Glow.ofLight Y hy)).mpr (h _)⟩

end Word

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr
