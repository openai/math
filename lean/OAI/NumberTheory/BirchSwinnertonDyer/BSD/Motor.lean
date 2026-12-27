module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Ribbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.IndBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.UpCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered
public import OAI.NumberTheory.BirchSwinnertonDyer.ProbeSubobject
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ShiftFee

/-!
# Actual scalar motors

Bundle core wide systems and wirings with basic laws, so as to expose
the basic API while avoiding reducibility issues in the kernel and
keeping the dependency tree relatively small at the public level.

`Curr` is the abelian category used for mesh-level constructions;
`Book` for their pro-system.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Box

open _root_.CategoryTheory CategoryTheory
variable {A B : Type*} [Category* A] [Category* B]

lemma IsSum.post [Preadditive A] [Preadditive B] {X Y Z : A} {l : X ⟶ Z} {r : Y ⟶ Z}
    (h : IsSum l r) (F : A ⥤ B) [F.Additive] : IsSum (F.map l) (F.map r) := by
  obtain ⟨p,q,lp,lq,rp,rq,e⟩ := h
  exact ⟨F.map p,F.map q,by rw [← F.map_comp,lp,F.map_id],
    by rw [← F.map_comp,lq,F.map_zero],
    by rw [← F.map_comp,rp,F.map_zero],
    by rw [← F.map_comp,rq,F.map_id],
    by rw [← F.map_comp,← F.map_comp,← F.map_add,e,F.map_id]⟩

lemma IsSum.atObj [Preadditive B] {X Y Z : A ⥤ B} {l : X ⟶ Z} {r : Y ⟶ Z}
    (h : IsSum l r) (a : A) : IsSum (l.app a) (r.app a) :=
  h.post ((evaluation ..).obj a)

end BSD.P2.Box

namespace BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat P4

abbrev Curr (C : Context) := C.R.P.up.RAb
abbrev Book (C : Context) := Pro (Curr C)

open Common

section
/-! Bundle the hypotheses for scalar restriction. -/

variable {C : Context} {D E F : Sheet C} {a b c : Spokes}

structure Pass (D E : Sheet C) (a b : Spokes) : Prop where
  sheet : D ≤ E
  star : a ≤ b
  src : Valid C a
  trg : Valid C b

lemma Pass.refl (D : Sheet C) (h : Valid C a) : Pass D D a a :=
  ⟨le_rfl, le_rfl, h, h⟩

lemma Pass.trans (h : Pass D E a b) (k : Pass E F b c) : Pass D F a c :=
  ⟨h.sheet.trans k.sheet, h.star.trans k.star, h.src, k.trg⟩

lemma Pass.ofWheel {n n'} {a : Wheel C n} {b : Wheel C n'}
    (d : D ≤ E) (e : a.val ≤ b.val) : Pass D E a.val b.val :=
  ⟨d,e,a.valid,b.valid⟩

end

structure Motor (C : Context) where
  /- Wiring at arbitrary discrete coefficients. -/
  W (D : Sheet C) : ModuleCat.{0} ℤ ⥤ Curr C
  inc {D E} (d : D ≤ E) : W D ⟶ W E
  additive (D) : (W D).Additive
  finiteLimits (D) : PreservesFiniteLimits (W D)
  leftAdjoint (D) : (W D).IsLeftAdjoint
  inc_refl (D) : inc (le_refl D) = 𝟙 _
  inc_inc {D E F} (d : D ≤ E) (e : E ≤ F) : inc d ≫ inc e = inc (d.trans e)
  split {i} {D E F : Sheet C} (h : Sheet.Split i D E F) :
    P2.Box.IsSum (inc h.left) (inc h.right)
  /- Actual wide systems at finite coefficients. -/
  wide (D : Sheet C) (a : Spokes) (M : FAb) : Wide (Place ℚ) (Curr C)
  ceil (D a M) : (wide D a M).ceil = (D.ribbon a).ceil C
  floor (D a M) : (wide D a M).floor = (D.ribbon a).floor C
  coeff (D a) {M N} (f : M ⟶ N) : wide D a M ⟶ wide D a N
  shift (D E a b M) : wide D a M ⟶ wide E b M
  coeff_fits (D a) {M N} (f : M ⟶ N) : (coeff D a f).Fits 1
  coeff_id (D a M) : coeff D a (𝟙 M) = 𝟙 _
  coeff_comp (D a) {K M N} (f : K ⟶ M) (g : M ⟶ N) :
    coeff D a (f ≫ g) = coeff D a f ≫ coeff D a g
  coeff_add (D a) {M N} (f g : M ⟶ N) :
    coeff D a (f + g) = coeff D a f + coeff D a g
  coeff_shift (D E a b) {M N} (f : M ⟶ N) :
    coeff D a f ≫ shift D E a b N = shift D E a b M ≫ coeff E b f
  fits {D E a b} (h : Pass D E a b) (M) : (shift D E a b M).Fits (a.shiftFee b)
  shift_refl (D) {a} (h : Valid C a) (M) : shift D D a a M = 𝟙 _
  shift_shift {D E F a b c} (h : Pass D E a b) (k : Pass E F b c) (M) :
    shift D E a b M ≫ shift E F b c M = shift D F a c M

end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
