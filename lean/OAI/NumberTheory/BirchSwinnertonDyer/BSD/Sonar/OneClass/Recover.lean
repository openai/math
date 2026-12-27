module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.OneClass.OneClass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass.Listen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass.Fill
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass.Models
import OAI.NumberTheory.BirchSwinnertonDyer.Exhibit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Key.Residual

/-!
# Recognition on a single class: assembly

Recover character data for the competitor from listening on the class;
then apply the isogeny-class and rigidity results.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass


open Common CategoryTheory BSDSpec.Sonar.OneClass
open P8.Quintic P6.Three89
open BSDSpec.Quintic (FieldData Model Kernel)

local notation "Y" => Fiber.A F1

lemma iso [NumberField H] (d : FieldData H) (F A B : AV ℚ)
    (m : Model F.spec) (n : Kernel d F.spec A.spec)
    (c : Gal(H/ℚ)) (hc : c ≠ 1) (h : Matches A.spec B.spec c) :
    Nonempty (A.toGS ≅ B.toGS) := by
  let ℓ : Nat.Primes := ⟨2, Nat.prime_two⟩
  let := padicComplex ℓ
  have full : Full F1 := P8.Key.surj_F1
  obtain ⟨e⟩ := geometric_tate ℓ (charts m Fiber.shape n Fiber.kernel)
  have ha := Representation.char_iso e
  obtain ⟨i,r⟩ := reads_of_matches A B c h
  obtain ⟨a⟩ := recover F1 i ℓ A full fun g _ => congrFun ha g
  have hp : (Nat.card Gal(H/ℚ)).Prime := by
    rw [IsGalois.card_aut_eq_finrank, finrank_H]
    exact Nat.prime_five
  refine (recover F1 i ℓ B full ?_).map fun b => a.symm ≪≫ b
  intro g hg
  rw [← ha]
  symm
  rcases hg with ne | rfl
  · obtain ⟨_, ha,hg⟩ := prime_power hp hc ne
    exact r.character _ _ ha hg
  · exact r.one _

public theorem recognizes : Recognizes := by
  intro H' _ _ d F A hF hA m n c B hc hB h
  obtain rfl := field_eq d
  exact (iso d hF.av hA.av hB.av m n c hc h).map GS.specIso

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass
