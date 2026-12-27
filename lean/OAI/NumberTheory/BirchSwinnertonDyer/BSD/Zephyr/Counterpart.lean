module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr.Word.Cut.Heat

/-!
# Pointed tests and loss density
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr

open CategoryTheory Limits Opposite Probe
open BSDSpec.Zephyr hiding Pre
open BSDSpec.Laurent
open scoped ENNReal

namespace ReelRead
variable {Q : QuietSource} (R : Reel Q (probe Q).top)
attribute [local instance] Reel.full Reel.faithful

def obj (X : R.D) : Glow (probe Q) :=
  Glow.ofLight (R.read.obj X) (R.finite X).1

variable {X Y Z : R.D} {U V : (probe Q).C}

def send (f : X ⟶ Y) : (obj R X).Hom (obj R Y) :=
  Pre.ofNat (R.read.map f)

def gen (U : (probe Q).C) : obj R (R.j.obj U) U := R.gen U

@[simp] lemma send_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : obj R X U) :
    send R (f ≫ g) x = send R g (send R f x) := by
  unfold send
  rw [Functor.map_comp]
  rfl

def read (f : R.j.obj U ⟶ X) : obj R X U := send R f (gen R U)

lemma eval : Function.Bijective (fun f : R.j.obj U ⟶ X => read R f) :=
  (R.represent U _ (R.finite X).1).comp
    (f := R.read.map) ⟨R.read.map_injective, R.read.map_surjective⟩

lemma cut (U : (probe Q).C) : Word.Cut (obj R (R.j.obj U)) (gen R U) :=
  ((Word.nat_corep_iff _).mp (R.represent U)).cut

@[simp] lemma read_comp (f : R.j.obj U ⟶ X) (g : X ⟶ Y) :
    read R (f ≫ g) = send R g (read R f) := send_comp R f g _

lemma read_j (a : U ⟶ V) :
    read R (R.j.map a) = (obj R _).res a (gen R V) :=
  (R.natural a).symm

lemma res_read (f : R.j.obj U ⟶ X) (a : V ⟶ U) :
    (obj R X).res a (read R f) = read R (R.j.map a ≫ f) := by
  rw [read_comp, read_j]
  exact (send R f).natural a _

lemma read_zero : read R (0 : R.j.obj U ⟶ X) = (obj R X).base U := by
  obtain ⟨f, hf⟩ := (eval R).2 ((obj R X).base U)
  change read R f = _ at hf
  simpa [hf] using read_comp R f (0 : X ⟶ X)

lemma mono (g : X ⟶ Y) [Mono g] (U) : Function.Injective ((send R g).app (U := U)) := by
  intro x y h
  obtain ⟨a, rfl⟩ := (eval R).2 x
  obtain ⟨b, rfl⟩ := (eval R).2 y
  rw [← read_comp, ← read_comp] at h
  rw [show a = b from (cancel_mono g).mp ((eval R).1 h)]

lemma prod (X Y : R.D) : (obj R (X ⨯ Y)).entropy = (obj R X).entropy + (obj R Y).entropy := by
  apply Glow.pair (send R prod.fst) (send R prod.snd)
  intro U
  constructor
  · intro x y h
    obtain ⟨a, rfl⟩ := (eval R).2 x
    obtain ⟨b, rfl⟩ := (eval R).2 y
    simp only [← read_comp, Prod.mk.injEq] at h
    rw [show a = b from prod.hom_ext ((eval R).1 h.1) ((eval R).1 h.2)]
  · rintro ⟨x, y⟩
    obtain ⟨a, rfl⟩ := (eval R).2 x
    obtain ⟨b, rfl⟩ := (eval R).2 y
    refine ⟨read R (prod.lift a b), ?_⟩
    dsimp only
    rw [← read_comp, ← read_comp, prod.lift_fst, prod.lift_snd]

lemma ker_lift (f : X ⟶ Y) (U) (x : obj R X U)
    (h : send R f x = (obj R Y).base U) : ∃ z, send R (kernel.ι f) z = x := by
  obtain ⟨a, rfl⟩ := (eval R).2 x
  rw [← read_comp, ← read_zero] at h
  exact ⟨read R (kernel.lift f a ((eval R).1 h)), by rw [← read_comp, kernel.lift_ι]⟩

lemma ker_base (f : X ⟶ Y) (U) (y : obj R (kernel f) U) :
    send R f (send R (kernel.ι f) y) = (obj R Y).base U := by
  obtain ⟨a, rfl⟩ := (eval R).2 y
  rw [← read_comp, ← read_comp, Category.assoc, kernel.condition, comp_zero, read_zero]

lemma finite (X : R.D) : (obj R X).entropy ≠ ∞ := by
  rw [← Glow.entropy_eq]
  exact (R.finite X).2.ne

lemma dim (X : R.D) : R.δ X = (obj R X).entropy.toReal := by
  rw [← Glow.entropy_eq]
  rfl

lemma iso (e : X ≅ Y) : R.δ X = R.δ Y := by
  rw [dim, dim, le_antisymm (Glow.entropy_sub _ (mono R e.hom)) (Glow.entropy_sub _ (mono R e.inv))]

lemma dim_prod (X Y : R.D) : R.δ (X ⨯ Y) = R.δ X + R.δ Y := by
  rw [dim, dim, dim, prod, ENNReal.toReal_add (finite R _) (finite R _)]

lemma dim_j (U) : R.δ (R.j.obj U) = Q.δ U := by
  rw [dim, (cut R U).entropy, ENNReal.toReal_ofReal (Q.nonneg _)]

lemma fiber (f : X ⟶ Y) : 0 ≤ R.δ Y - R.δ X + R.δ (kernel f) := by
  have h : (obj R X).entropy ≤ (obj R Y).entropy + (obj R (kernel f)).entropy :=
    (obj R X).entropy_le fun _ x => (Glow.fiber _ _ (ker_lift R f) x).trans
      (add_le_add ((obj R Y).heat_le _) le_rfl)
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite R _, finite R _⟩) h
  rw [ENNReal.toReal_add (finite R _) (finite R _), ← dim, ← dim, ← dim] at this
  linarith

lemma heat_finite (x : obj R X U) : (obj R X).heat x ≠ ∞ :=
  ne_top_of_le_ne_top (finite R _) ((obj R X).heat_le x)

/-- Loss of the arrow classified by x. -/
lemma heat_loss (f : R.j.obj U ⟶ X) :
    (obj R X).heat (read R f) + R.atm.loss f = (obj R X).entropy := by
  have h := (cut R U).ker _ _ (mono R _) (ker_base R f) (ker_lift R f)
  change _ = _ + (obj R X).heat (read R f) at h
  have e := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (finite R _) (heat_finite R _), ← dim, ← dim] at e
  change _ + ENNReal.ofReal _ = _
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.add_ne_top.mpr ⟨heat_finite R _, ENNReal.ofReal_ne_top⟩) (finite R _)).mp
  rw [ENNReal.toReal_add (heat_finite R _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (fiber R f), ← dim]
  linarith

lemma breeze : Breeze (atm (probe Q)) R.atm R.j where
  unique _ _ ha hb := Eq.trans ha (Eq.symm hb)
  silent {_ V} f h := (eval R).1 (show read R _ = read R 0 by
    rw [read_j, read_zero]
    exact (obj R _).res_silent h _)
  loss {_ V} f := by
    apply (ENNReal.add_right_inj (heat_finite R (read R (R.j.map f)))).mp
    rw [heat_loss, read_j, (cut R V).entropy]
    exact ((cut R V).heat_loss f).symm
  dense X ε h := by
    by_contra! hf
    apply not_le_of_gt (ENNReal.lt_add_right (finite R X) h.ne')
    refine (obj R X).entropy_add_le fun U x => ?_
    obtain ⟨f, rfl⟩ := (eval R).2 x
    exact (add_le_add le_rfl (hf _ f)).trans_eq (heat_loss R f)
  lift {_ V} a ε h := by
    obtain ⟨W, f, ⟨g, e⟩, hf⟩ := ((cut R V).localize (read R a)).small h
    rw [res_read, ← read_j] at e
    exact ⟨W, f, hf, g, (eval R).1 e.symm⟩
  detect {_ V} f g e ε h := by
    obtain ⟨W, a, eq, ha⟩ := ((cut R V).detect f g (by rw [← read_j, ← read_j, e])).small h
    exact ⟨W, a, ha, eq⟩

end ReelRead
open ReelRead

theorem counterpart : Counterpart := by
  rintro Q J h
  obtain rfl := top_eq _ h
  intro R
  exact ⟨fun _ => ENNReal.toReal_nonneg, fun _ _ => iso R, dim_prod R,
    fun _ _ => fiber R, dim_j R, breeze R⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr
