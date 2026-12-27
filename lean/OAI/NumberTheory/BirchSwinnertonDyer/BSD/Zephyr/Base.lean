module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr.Glow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Kit.RealDim

/-!
# The Probe associated with a quiet source
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr

open CategoryTheory Limits Opposite Probe
open BSDSpec.Zephyr hiding Pre
open BSDSpec.Laurent
open scoped ENNReal

variable (Q : QuietSource) {U V W : Q.C}

namespace Base

lemma silent_pre (f : U ⟶ V) {g : V ⟶ W} :
    (quiet Q).silent g → (quiet Q).silent (f ≫ g) := by
  rintro ⟨h, rfl⟩
  exact ⟨f ≫ h, Category.assoc ..⟩

lemma silent_post {f : U ⟶ V} (g : V ⟶ W) :
    (quiet Q).silent f → (quiet Q).silent (f ≫ g) := by
  rintro ⟨h, rfl⟩
  rw [Category.assoc]
  exact silent_pre _ h (Q.factors _ (Q.quiet_q _))

def fst (U V : Q.C) : (Q.pair U V).pt ⟶ U := (Q.pair U V).fst
def snd (U V : Q.C) : (Q.pair U V).pt ⟶ V := (Q.pair U V).snd

def pair (f : W ⟶ U) (g : W ⟶ V) : W ⟶ (Q.pair U V).pt :=
  (Q.product U V).lift (BinaryFan.mk f g)

@[simp] lemma pair_fst (f : W ⟶ U) (g : W ⟶ V) :
    pair Q f g ≫ fst Q U V = f :=
  (Q.product U V).fac (BinaryFan.mk f g) ⟨.left⟩

@[simp] lemma pair_snd (f : W ⟶ U) (g : W ⟶ V) :
    pair Q f g ≫ snd Q U V = g :=
  (Q.product U V).fac (BinaryFan.mk f g) ⟨.right⟩

lemma prod_ext {f g : W ⟶ (Q.pair U V).pt} (h1 : f ≫ fst Q U V = g ≫ fst Q U V)
    (h2 : f ≫ snd Q U V = g ≫ snd Q U V) : f = g :=
  (Q.product U V).hom_ext (by rintro ⟨_ | _⟩ <;> assumption)

lemma silent_pair {f : W ⟶ U} {g : W ⟶ V} :
    (quiet Q).silent f → (quiet Q).silent g → (quiet Q).silent (pair Q f g) := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩
  have e : pair Q (a ≫ Q.inc U) (b ≫ Q.inc V) =
      pair Q a b ≫ pair Q (fst Q _ _ ≫ Q.inc U) (snd Q _ _ ≫ Q.inc V) := by
    apply prod_ext
    · rw [pair_fst, Category.assoc, pair_fst, ← Category.assoc, pair_fst]
    · rw [pair_snd, Category.assoc, pair_snd, ← Category.assoc, pair_snd]
  rw [e]
  exact silent_pre _ _ (Q.factors _ (Q.quiet_pair _ _ (Q.quiet_q _) (Q.quiet_q _)))

attribute [local instance] QuietSource.mono

abbrev kit : Kit Q.C where
  nonempty_hom := Q.hom
  term := Q.term
  term_unique := Q.terminal.hom_ext
  prod U V := (Q.pair U V).pt
  fst := fst Q _ _
  snd := snd Q _ _
  pair := pair Q
  pair_fst := pair_fst Q
  pair_snd := pair_snd Q
  prod_ext := prod_ext Q
  silent := (quiet Q).silent
  silent_pre := silent_pre Q
  silent_post := silent_post Q
  silent_pair := silent_pair Q
  silent_term := Q.factors _ Q.quiet_term
  fiber f := (Q.fiber f).pt
  ι f := (Q.fiber f).fst
  mono_ι f := (IsPullback.of_isLimit (Q.pullback f)).mono_fst_of_mono
  silent_fiber f := ⟨_, (Q.fiber f).condition.symm⟩
  lift_exists f g h := by
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb, _⟩ := PullbackCone.IsLimit.lift' (Q.pullback f) g a ha.symm
    exact ⟨b, hb⟩
  quiet_unitFiber X := by
    let f : (Q.fiber (𝟙 X)).pt ⟶ Q.q X := (Q.fiber (𝟙 X)).snd
    have : IsIso f := (IsPullback.of_isLimit (Q.pullback _)).isIso_snd_of_isIso
    rw [← IsIso.hom_inv_id f]
    exact silent_pre Q _ (Q.factors _ (Q.quiet_q X))

abbrev dim : (kit Q).RealDim where
  δ := Q.δ
  nonneg := Q.nonneg
  iso := Q.iso
  prod := Q.prod
  fiber := Q.le_add
  quiet := by
    rintro X ⟨a, e⟩
    exact Q.quiet X ⟨a, (cancel_mono (Q.inc X)).mp (by simp [e]), e⟩

end Base
open Base

abbrev probe := (dim Q).probe

lemma top_eq {J} (h : (quiet Q).Topology J) : J = (probe Q).top := by
  ext U s
  exact (h U s).trans (topology (probe Q) U s).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr
