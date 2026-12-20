module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.AGpAPI
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Extension

/-! # Compact cohomology naturality lemmas -/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Cx

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

open La Sel
variable {S : Site} {T : Bool → Site}
variable {A B D A' B' D' : Pocket S T} {i j : ℤ}


abbrev hc (f : A.Hom B) (i : ℤ) : A.C.H i →+ B.C.H i := f.C.H i

lemma hc_id : hc (Pocket.Hom.id A) i = AddMonoidHom.id _ := by simp [hc]

lemma hc_comp (g : B.Hom D) (f : A.Hom B) :
    hc (g.comp f) i = (hc g i).comp (hc f i) := by simp [hc]

lemma hc_nsmul (n : ℕ) :
    hc (n • Pocket.Hom.id A) i = nsmulAddMonoidHom n := by
  induction n with
  | zero => simp [hc]; ext; simp
  | succ n ih =>
    unfold hc at *
    rw [succ_nsmul, Pocket.Hom.add_C, Cx.Hom.add_H, ih]
    ext; simp [succ_nsmul]

variable {f : A.Hom B} {g : B.Hom D} {f' : A'.Hom B'} {g' : B'.Hom D'}

lemma hc_nat (h : Pocket.ShortExact f g) (h' : Pocket.ShortExact f' g')
    (a : A.Hom A') (b : B.Hom B') (c : D.Hom D')
    (e₁ : b.comp f = f'.comp a) (e₂ : g'.comp b = c.comp g)
    (e : i + 1 = j) (x : D.C.H i) :
    h'.C.δ e (hc c i x) = hc a j (h.C.δ e x) :=
  h.C.naturality h'.C a.C b.C c.C
    (by rw [← Pocket.Hom.comp_C, ← e₁, Pocket.Hom.comp_C])
    (by rw [← Pocket.Hom.comp_C, e₂, Pocket.Hom.comp_C]) e x


variable {p : ℕ} [Fact p.Prime]

abbrev HC (X : AGp (Sp (G p))) (i : ℤ) := X.pocket.C.H i

variable {X Y Z X' Y' Z' : AGp (Sp (G p))}

abbrev HCmap (a : X ⟶ X') (i : ℤ) := hc a.pocket i

lemma HCmap_id : HCmap (𝟙 X) i = AddMonoidHom.id _ := hc_id

lemma HCmap_comp (a : X ⟶ Y) (b : Y ⟶ Z) :
    HCmap (a ≫ b) i = (HCmap b i).comp (HCmap a i) := by
  unfold HCmap; rw [AGp.comp_pocket, hc_comp]

lemma HCmap_nsmul (n : ℕ) :
    HCmap (n • 𝟙 X) i = nsmulAddMonoidHom n := hc_nsmul n

lemma HCmap_add (a b : X ⟶ Y) :
    HCmap (a + b) i = HCmap a i + HCmap b i := by simp [HCmap, hc]

variable {s : X ⟶ Y} {t : Y ⟶ Z} {s' : X' ⟶ Y'} {t' : Y' ⟶ Z'}

lemma HCnat (h : AGp.Extension s t) (h' : AGp.Extension s' t')
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (e₁ : s ≫ b = a ≫ s') (e₂ : b ≫ t' = t ≫ c)
    (e : i + 1 = j) (x : HC Z i) :
    h'.pocket.C.δ e (HCmap c i x) = HCmap a j (h.pocket.C.δ e x) :=
  hc_nat h.pocket h'.pocket a.pocket b.pocket c.pocket
    (by rw [← AGp.comp_pocket, e₁, AGp.comp_pocket])
    (by rw [← AGp.comp_pocket, e₂, AGp.comp_pocket]) e x

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
