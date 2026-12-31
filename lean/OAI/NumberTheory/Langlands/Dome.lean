module

public import OAI.NumberTheory.Langlands.Vase
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.PalisadeShelter

/-!
# Year sky
 
Selecting widths (Season) and an observation (Pose).
One sky for each pair; to compare widths via highness.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac

open PIT Supply Place
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}
open Timbral Vista


namespace Rise

def shell (x : Rise l y I) (t : Timbral m) (i) :=
  (t.actor (x.dBand i) x.cabin).op

instance instCentral (i) : (x.shell t i).Central :=
  inferInstanceAs (t.actor (x.dBand i) x.cabin).op.Central

instance (i) : QLinear (x.shell t i).C :=
  (t.yearLens _ _).qLinear

abbrev Season.dome (j : x.Season) (t : Timbral m) (U : UFrame I) :
    Sky (x.shell t) U j.level :=
  j.ridgeAir t U

namespace Pose

variable (z : x.Pose v)

abbrev halo (_ : I) := z.lens.A

abbrev dome (j : x.Season) (U : UFrame I) : Sky z.halo U j.level :=
  z.air j U

abbrev rawF (i) : AF (x.shell t i).N (z.halo i).N := (z.probe i).F
abbrev ray (i) : (x.shell t i).Spree (z.halo i) (z.rawF i) :=
  (z.probe i).readout

lemma rises (j : x.Season) (U : UFrame I) :
    (j.dome t U).Rises (z.dome j U) (fun i => (z.ray i).scale) :=
  ⟨1, .of_forall fun i => by rw [one_mul]; exact (z.check i _).le⟩

end Pose


namespace Season

variable {k : x.Season}

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] in
lemma factor_eq (j : x.Season) (i) :
    j.factor i = (j.level i).1 / x.W i := by
  cases j
  · exact (div_self (Cloud.normalize (x.W₀ i)).2.ne').symm
  · rfl

lemma high (t : Timbral m) (U : UFrame I) (h : k.level ≤ j.level) :
    High (j.dome t U) (k.dome t U) where
  wide := h
  factor := .of_forall fun i => by
    change j.factor i / _ = k.factor i / _
    rw [factor_eq, factor_eq, div_right_comm, div_self (j.level i).2.ne',
      div_right_comm _ (x.W i) (k.level i), div_self (k.level i).2.ne']

end Season

namespace Pose

lemma high (z : x.Pose v) (U : UFrame I)
    {k : x.Season} (h : k.level ≤ j.level) :
    High (z.dome j U) (z.dome k U) where
  wide := h
  factor := by
    filter_upwards [(Season.high t U h).factor] with i e
    have hs : 0 < (z.probe i).readout.scale :=
      pos_of_mul_pos_right (by rw [z.check i]; exact j.pos i) (z.positive i _ (j.pos i)).le
    change z.adjust i (j.factor i) / _ = z.adjust i (k.factor i) / _
    apply mul_right_cancel₀ hs.ne'
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, z.check, z.check]
    exact e

end Pose

end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bulk

open Filter
open scoped Ac

variable {I : Type} {U : UFrame I} {C D : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  [∀ i, Abel (D i)] [∀ i, Measured (D i)]
  {m : Bulk U C} {n : Bulk U D}

/-- Divide factors by u. -/
def den (m : Bulk U C) (u : I → {x : ℝ // 0 < x}) : Bulk U C where
  factor i := m.factor i / (u i)
  nonneg i := div_nonneg (m.nonneg i) (u i).2.le

lemma Rises.den {s} (h : m.Rises n s) (u) :
    (m.den u).Rises (n.den u) s := by
  obtain ⟨a,h⟩ := h
  refine ⟨a, ?_⟩
  filter_upwards [h] with i e
  dsimp only [Bulk.den]
  rw [div_mul_eq_mul_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right e (u i).2.le

end OAI.NumberTheory.Langlands.LatticeModifications.Bulk

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise
open Filter LatticeModifications
open scoped Ac _root_.Topology

open PIT Supply Place
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}
open Timbral Vista


variable (rd : x.RawD s r)
variable (Y : I → PIT.Grade)

namespace RawD

def watchtower : Depot (x.shell t) where
  wall i := (rd.jD i).coat.B.v (Y i)
  wire i := ((x.engine s r).R i).v (Y i)
  slot i := cameoPad (rd.jD i).coat (Y i)

/-- The ceiling at one grade, observed. -/
def rime (z : x.Pose v) (i) (w : Width) :=
  ((z.probe i).film w).wash _ <|
    let coat := (rd.jD i).coat
    let F := ((t.root (x.dBand i) x.cabin).armor.eye w).eval
    (F.map (coat.π.app (Y i))).pull ((F.map (coat.i.app (Y i))).push ⊤)

lemma wetTop_eq (z : x.Pose v) (W : I → Width) (i) :
    (rd.watchtower Y).wetTop z.ray W i = rd.rime Y z i (W i) := by
  let F := ((t.root (x.dBand i) x.cabin).armor.eye (W i)).eval
  let coat := (rd.jD i).coat
  let wash := ((z.probe i).film (W i)).wash (coat.B.v (Y i))
  change wash _ = wash _
  apply congrArg wash
  exact (cameo_fit coat F (Y i)).top.symm.trans (coat.cameo_pull F _ _)

variable (z : x.Pose v)

def crack (i) {W w : Width} (h : w ≤ W) :=
  gap ((z.lens.A.broaden h).sub (rd.rime Y z i w))
    ((z.lens.A.reduce h _).push (rd.rime Y z i W))

def Still (j : x.Season) (U : UFrame I) (u : I → {x : ℝ // 0 < x}) : Prop :=
  ∀ w : I → Width, ∀ h : w ≤ j.level,
    Tendsto (fun i => (z.dome j U).factor i * rd.crack Y z i (h i) / (u i)) U.f (𝓝 0)

variable (u : I → {x : ℝ // 0 < x})

theorem still
    (s : Shelter ((rd.watchtower Y).ceiling z.ray ((z.rises j U).den u))) :
    rd.Still Y z j U u := by
  intro w h
  have e := ((rd.watchtower Y).protect z.ray ((z.rises j U).den u)
    (.of_forall fun i => (z.probe i).scalar) s.time_taut).deficit h
  apply e.congr
  intro i
  rw [wetTop_eq, wetTop_eq]
  exact div_mul_eq_mul_div ..

end RawD

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise
