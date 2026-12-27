module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Product
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr.Glow

/-!
# Finite-entropy reduced sheaves are closed under finite limits
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr

open CategoryTheory Limits Opposite Probe
open BSDSpec.Zephyr hiding Pre
open BSDSpec.Laurent
open scoped ENNReal

variable {P : Probe.{0}} (X Y : Glow P)

namespace Glow

variable (P) in
def one : Glow P where
  val _ := Unit
  res _ _ := ()
  res_id _ := rfl
  res_comp _ _ _ := rfl
  sheaf := ⟨fun _ => rfl, fun _ _ _ _ => ⟨(), fun _ _ _ => rfl⟩⟩
  red _ _ := ⟨⟨⟨()⟩, fun _ => rfl⟩⟩

variable (P) in
lemma finite_one : (one P).entropy < ∞ := by
  refine lt_of_le_of_lt ((one P).entropy_le ?_) ENNReal.zero_lt_top
  exact fun U _ => le_trans (cost_le (𝟙 U) rfl) (P.loss_id _).le

abbrev prod : Glow P where
  toPre := X.toPre.prod Y.toPre
  sheaf := X.sheaf.prod Y.sheaf
  red _ h := ⟨⟨⟨(X.base _, Y.base _)⟩, fun _ => Prod.ext (X.eq_quiet h ..) (Y.eq_quiet h ..)⟩⟩

lemma prod_eq : (X.prod Y).entropy = X.entropy + Y.entropy :=
  pair (Pre.fst _ _) (Pre.snd _ _) (fun _ => Function.bijective_id)

variable {X Y} (f g : X.Hom Y)

abbrev eqPre : P.Pre where
  val U := {x : X U // f x = g x}
  res a x := ⟨X.res a x.1, by rw [← f.natural, ← g.natural, x.2]⟩
  res_id _ := Subtype.ext (X.res_id _)
  res_comp _ _ _ := Subtype.ext (X.res_comp ..)

def eqMap : Pre.Hom (eqPre f g) X.toPre := ⟨Subtype.val, fun _ _ => rfl⟩

lemma eqSheaf : (eqPre f g).IsSheaf where
  sep h := Subtype.ext (X.sheaf.sep (h.mono fun _ e => congrArg Subtype.val e))
  glue p s u l := by
    obtain ⟨x, hx⟩ := X.sheaf.glue_map (eqMap f g) p s u l
    refine ⟨⟨x, Y.sheaf.sep (l.mono ?_)⟩, fun a y h => Subtype.ext (hx a y h)⟩
    rintro V a ⟨y, h⟩
    rw [f.natural, g.natural, hx a y h]
    exact y.2

abbrev eqGlow : Glow P where
  toPre := eqPre f g
  sheaf := eqSheaf ..
  red U h := ⟨⟨⟨⟨X.base U, by rw [map_base, map_base]⟩⟩, fun _ => Subtype.ext (X.eq_quiet h ..)⟩⟩

lemma eq_le : (eqGlow f g).entropy ≤ X.entropy :=
  entropy_sub (eqMap f g) (fun _ _ _ => Subtype.ext)

end Glow

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr
