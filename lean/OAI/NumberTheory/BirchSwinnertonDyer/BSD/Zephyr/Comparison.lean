module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Zephyr.Zephyr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr.Relative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.BaseSite

/-!
# Reduced sheaves and costs
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr

open _root_.CategoryTheory CategoryTheory Limits Opposite Probe
open BSDSpec.Zephyr hiding Pre
open BSDSpec.Laurent
open scoped ENNReal

open P3.Spec

variable {P Q : Probe.{0}}

def homEquiv (X Y : P.Pre) : X.Hom Y ≃ (X.presheaf ⟶ Y.presheaf) :=
  ⟨Pre.Hom.toNat, Pre.ofNat, fun _ => rfl, fun _ => rfl⟩

namespace Way
variable {F : P.C ⥤ Q.C} (b : Way F)

include b in
lemma hom_nat (X Y : Q.Pre) (hy : Y.IsSheaf) :
    Function.Bijective (fun f : X.presheaf ⟶ Y.presheaf => F.op.whiskerLeft f) :=
  ((homEquiv (down F X) (down F Y)).bijective.comp
    ((b.hom hy).comp (homEquiv X Y).symm.bijective))

lemma recover (G : Glow P) :
    Nonempty (F.op ⋙ (b.extended G).presheaf ≅ G.presheaf) := by
  let e := (counit F G.toPre).toNat
  have he (U) : IsIso (e.app U) := by
    rw [isIso_iff_bijective]
    exact b.counit_bijective G _
  have h := NatIso.isIso_of_isIso_app e
  let iso := asIso e
  exact ⟨iso⟩

include b in
lemma restricts [P.Saturated] [Q.Saturated] (A : P.Stone) (B : Q.Stone) :
    Restricts (site A) (site B) F where
  cost _ s := b.cost_eq _ (fun _ h _ k => s.downward_closed h k)
  cover _ s := ⟨b.loc_down, b.loc_up (fun _ h _ k => s.downward_closed h k)⟩
  sheaf X h := (down F (Pre.ofPresheaf X)).isSheaf_iff.mp
    (b.sheaf ((Pre.isSheaf_iff _).mpr h))
  hom X Y h := b.hom_nat (Pre.ofPresheaf X) (Pre.ofPresheaf Y) ((Pre.isSheaf_iff _).mpr h)
  reduced X h := (b.restrict (Glow.ofLight X h)).light
  recover Y h :=
    let G := Glow.ofLight Y h
    ⟨_, (b.extended G).light, b.recover G⟩
  entropy X h :=
    let G := Glow.ofLight X h
    G.entropy_eq.trans ((b.entropy G).trans (b.restrict G).entropy_eq.symm)
  rel X p q := b.rel_eq (Pre.ofPresheaf X) p q

end Way

public theorem comparison : Comparison := by
  intro S T
  obtain ⟨_, _, A, rfl⟩ := fromSite S
  obtain ⟨_, _, B, rfl⟩ := fromSite T
  exact fun _ b => Way.restricts b A B

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr
