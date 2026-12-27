module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Geo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Show.Show
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ExactDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.EtBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Prism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cohom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Projection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Localization
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ProjectD

/-!
# Open immersions vs proper maps

The key operation `exchange_open`: factoring a push over an
open of the base. This gives compatibility with refinement
of compactifications. Used also *while proving* proper base change.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

namespace BSD.Moon.Box.Show

variable {I : Type*} [Quiver I] {X Y Z W : Land} {p : Nat.Primes}
  {f : X ⟶ Y} {A : Show I X}

/-- Open-closed triangle with endomorphism compatibility. -/
lemma localization {j : Y ⟶ X} {i : Z ⟶ X}
    (hj : Op j) (hi : Cl i) (e : Set.range i = (Set.range j)ᶜ) (A : Box X) :
    ∃ c, Triangle (lev hj.et A) (runit i A) c ∧
      ∀ t : A ⟶ A, Deg 0 t → rm i (pb i t) ≫ c = c ≫ lm hj.et (pb j t) := by
  exact ⟨_, loc_triangle hj hi e A, fun _ d => (locδ_nat₀ hj hi e d).symm⟩

lemma good_lt (hf : Et f) {A : Box X} (h : Primary p A) :
    Primary p (left hf A) :=
  (cocartLeft hf _).primary h

lemma good_rt (f : X ⟶ Y) {A : Box X} (h : Primary p A) :
    Primary p (R f A) :=
  h.R f

lemma Good.lt (h : Good p A) (hf : Et f) : Good p (A.lt hf) :=
  fun i => good_lt hf (h i)

lemma Good.rt (h : Good p A) (f : X ⟶ Y) : Good p (A.rt f) :=
  fun i => good_rt f (h i)

lemma lt_over (A : Show I X) {g : Z ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z}
    (hf : Et f) (sq : PB a b f g) :
    (A.lt hf).over g ≈₀ (A.over a).lt (hf.bc sq) :=
  Sim.symm ⟨fun i => lbc sq.w hf (hf.bc sq) (A.obj i), fun _ => deg_lbc ..,
    fun _ => isIso_lbc sq .., fun _ => (lbc_nat ..).symm⟩

lemma lt_over_self (A : Show I X) (hf : Op f) :
    (A.lt hf.et).over f ≈₀ A :=
  Sim.symm ⟨fun i => lunit hf.et (A.obj i), fun _ => deg_lunit ..,
    fun _ => isIso_lunit_op hf .., fun _ => (lunit_nat ..).symm⟩

/-- Supported on the image: disjoint pullbacks vanish. -/
def Held (B : Show I Y) (f : X ⟶ Y) : Prop :=
  ∀ ⦃Z : Land⦄ (g : Z ⟶ Y), (∀ z x, f x ≠ g z) → ∀ i, IsZero (pull g (B.obj i))

lemma held_lt (A : Show I X) (hf : Et f) : Held (A.lt hf) f := by
  intro Z g h i
  change IsZero (pull g (left hf (A.obj i)))
  rw [isZero_iff]
  exact fun z _ _ => ⟨0, leftCoord_ext hf (x := g z) (fun x e => (h z x e).elim)⟩

/-- For an object supported on an open, we can recover it
from its restriction, via extension by zero. -/
lemma Held.recover {B : Show I Y} (h : Held B f) (hf : Op f) :
    (B.over f).lt hf.et ≈₀ B := by
  refine ⟨fun i => lev hf.et (B.obj i), fun _ => deg_lev .., ?_,
    fun _ => lev_nat ..⟩
  obtain ⟨Z,g,hg,e⟩ := hf.complement
  have z := h g (fun y x w => Set.ext_iff.mp e (g y) |>.mp ⟨y,rfl⟩ ⟨x,w⟩)
  intro i
  obtain ⟨_, t, -⟩ := localization hf hg e (B.obj i)
  exact t.les.isIso_iff.mpr (isZero_R (z i) g)

/-- Proper base change propagates support through commutative squares. -/
lemma Held.rt {j : Z ⟶ X} {s : Z ⟶ W} {k : W ⟶ Y}
    (h : Held A j) (hf : Proper f) (bc : PBC p f)
    (w : j ≫ f = s ≫ k) (ha : Good p A) : Held (A.rt f) k := by
  intro Y' g ne i
  obtain ⟨X',a,b,sq⟩ := hf.ft.pb g
  have nea (x : X'.Pt) (z : Z.Pt) (e : j z = a x) : False :=
    ne (b x) (s z) ((atPt w z).symm.trans ((congrArg (fun x => f x) e).trans (atPt sq.w x)))
  change IsZero (pull g (R f (A.obj i)))
  have := (bc (ha i) sq).isIso
  exact (isZero_R (h a nea i) b).of_iso (asIso (bcMap sq.w (A.obj i)))

/-- Given a proper map f satisfying PBC, an open k in the target,
and s an arrow to this open, factored upstairs by an open immersion j
into f's domain, we can push by j then f as follows:
factor s over that open by pulling f back (equality e below);
push along this factorization; then use extension by zero along k. -/
lemma exchange_open {j : Z ⟶ X} {s : Z ⟶ W} {k : W ⟶ Y}
    {B : Show I Z} (hj : Op j) (hf : Proper f) (bc : PBC p f)
    (hk : Op k) (w : j ≫ f = s ≫ k) (ha : Good p B) :
    ∃ (T : Land) (i : Z ⟶ T) (b : T ⟶ W) (hi : Op i), Proper b ∧ i ≫ b = s ∧
      (B.lt hj.et).rt f ≈₀ ((B.lt hi.et).rt b).lt hk.et := by
  obtain ⟨T,a,b,sq⟩ := hf.ft.pb k
  obtain ⟨i,rfl,e⟩ := sq.exists_lift j s w
  have ho := hk.bc sq.flip
  have hi := hj.of_comp ho.et
  refine ⟨T, i, b, hi, hf.bc sq, e, ?_⟩
  have h := (held_lt B hj.et).rt hf bc w (ha.lt _)
  apply (h.recover hk).symm.trans
  apply Sim.lt
  apply (rt_over bc sq (ha.lt _)).trans
  apply Sim.rt
  exact (((lt_lt B hi.et ho.et).symm.over a).trans (lt_over_self _ ho))

/-- Extension by zero followed by finite pushforward when the
composite is étale. -/
lemma lt_rt_finite {g : Y ⟶ Z} (A : Show I X)
    (hf : Et f) (hg : FinMap g) (h : Et (f ≫ g)) :
    (A.lt hf).rt g ≈₀ A.lt h := by
  exact (via_rt (f := g) (C := A.lt h) (A := A.lt hf)
    (fun i => projectD rfl hg.thin.sepMap hf h (A.obj i))
    (fun i => project_cart rfl hf h hg.thin (A.obj i))
    (fun _ => projectD_nat ..)).symm

lemma lt_finite (A : Show I X) (hf : Et f) (h : FinMap f) :
    A.lt hf ≈₀ A.rt f :=
  (lt_rt_finite A (.id X) h hf).symm.trans ((lt_id A).rt f)

/-- Refinement lemma: if the composite is open, we just get
extension by zero. -/
lemma refinement {g : Y ⟶ Z}
    (hf : Op f) (hg : Proper g) (bc : PBC p g) (h : Op (f ≫ g))
    (ha : Good p A) :
    (A.lt hf.et).rt g ≈₀ A.lt h.et := by
  obtain ⟨T, i, b, hi, hb, e, t⟩ :=
    exchange_open hf hg bc h (s := 𝟙 X) rfl ha
  have c : Cl (i ≫ b) := e.symm ▸ Cl.id X
  have fin := (c.of_comp hb.sepMap).finMap
  apply t.trans
  apply Sim.lt
  calc
    _ ≈₀ (A.rt i).rt b := (lt_finite A hi.et fin).rt _
    _ ≈₀ A.rt (i ≫ b) := rt_rt ..
    _ ≈₀ A := by rw [e]; exact rt_id A


lemma good_self : Good p (selfShow (X := X) (Primary p)) :=
  fun i => i.good

/-- Refined dévissage triangle. -/
lemma refined_triangle {i : W ⟶ X} {k : Y ⟶ Z} {q : Z ⟶ X}
    (hi : Cl i) (hk : Op k) (hq : Proper q) (hj : Op (k ≫ q))
    (e : Set.range i = (Set.range (k ≫ q))ᶜ) (bc : PBC p q)
    {A : Box X} (ha : Primary p A) :
    ∃ (a : R q (left hk.et (pull (k ≫ q) A)) ⟶ A)
      (b : A ⟶ R i (pull i A)) (c : _), Triangle a b c := by
  obtain ⟨t,s,-⟩ := localization hj hi e A
  obtain ⟨u,du,iso,-⟩ := (refinement hk hq bc hj good_self).symm
  let j : Cast (Primary (X := Y) p) := ⟨pull (k ≫ q) A, ha.pull _⟩
  let v : left hj.et j.i ⟶ R q (left hk.et j.i) := u j
  have : IsIso v := iso j
  refine ⟨inv v ≫ lev hj.et A, runit i A, t ≫ v, ?_⟩
  exact s.equiv v (𝟙 _) (𝟙 _) (by simp) (by simp) (by simp)
    (du j) (deg_id _) (deg_id _)

end BSD.Moon.Box.Show

end OAI.NumberTheory.BirchSwinnertonDyer
