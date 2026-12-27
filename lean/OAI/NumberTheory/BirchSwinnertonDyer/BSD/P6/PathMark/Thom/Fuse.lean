module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Skyway
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Lantern

/-!
# Extend the orientation over the top-rank portion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
open Common Plate M

open CategoryTheory Character

lemma fetch_post {A : Type} [Category A] {D E S : Dia A}
    (c : S.Coda 0) (f : D ⟶ᵈ E) (g : E ⟶ᵈ S) :
    (c.fetch g).fetch f = c.fetch (f ≫ᵈ g) := by
  apply Dia.Hom.ext
  simp [Dia.Coda.fetch, Dia.Hom.bare]

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth)
variable {r : ℕ} {T U : Dia (Bfun R r)}

local notation "G" => VI.gl R r
local notation "B₀" => BT k a ha r

abbrev bulb (c : T.Coda 0) : M (lamp k a ha T) point :=
  (trunk k a ha T).inv ≫ᵐ c.outro B₀

lemma bulb_pure (c : T.Coda 0) : (bulb k a ha c).Pure (2*r) r :=
  (flip_pure k a ha T).comp₀ (c.pure_outro _)

lemma bulb_smul (q : ℤ) (c : T.Coda 0) :
    bulb k a ha (q • c) = q • bulb k a ha c := by
  simp [bulb,Dia.Coda.outro, Dia.Coda.send, Dia.Coda.atObj]

lemma bulb_nat (c : U.Coda 0) (g : T ⟶ᵈ U) :
    ((through k a ha (g.map G)).restrict a ha).m ≫ᵐ bulb k a ha c =
      bulb k a ha (c.fetch g) := by
  let q := QT k a ha r
  let f := (through k a ha (g.map G)).restrict a ha
  have m : (g.map q).m.Moves f.m (lampView k a ha T).ι.m (lampView k a ha U).ι.m := by
    rw [Moves, ← Dia.Hom.m_post, ← Dia.Hom.m_post]
    have e := congrArg (fun u => u.map (QP.restrictFunctor a ha))
      (Banner.through₀ (hyp k a ha) (g.map G))
    rw [Dia.Hom.map_post,Dia.Hom.map_post] at e
    exact congrArg Dia.Hom.m e.symm
  have n : (g.map B₀).m.Moves f.m (trunk k a ha T) (trunk k a ha U) :=
    (((rank_E k a ha r).classifies_nat (classifiesQ k a ha r) g).β _).comp m
  have u := (attach_horiz k a ha T).1
  have v := (attach_horiz k a ha U).1
  rw [bulb,bulb, Dia.Coda.fetch_outro]
  rw [← u.cancel_inv_hom (f.m ≫ᵐ _), n.flip.after,v.cancel_hom_inv]

abbrev cabin (T : Dia (Bfun R r)) := space k a ha (T.map G)
abbrev climb {d} (y : T.Intro (-d)) := family k a ha (y.tag G)
abbrev gate {d} (y : T.Intro (-d)) : cabin k a ha T ⟶ᵈ climb k a ha y :=
  (arrow k a ha (y.tag G)).ι

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
