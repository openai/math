module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Planar
public import OAI.NumberTheory.Langlands.RankBand
public import OAI.NumberTheory.Langlands.Price.Rank
public import OAI.NumberTheory.Langlands.TriCat.TriBiprod
public import OAI.NumberTheory.Langlands.PriceCuts
public import OAI.NumberTheory.Langlands.Price.D
public import OAI.NumberTheory.Langlands.Price.CompareDefs
import OAI.NumberTheory.Langlands.Price.RCost
import OAI.NumberTheory.Langlands.Price.Display
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Incoming masks via left mesh

To see joint near-surjectivity in a price floor, check it on a negative
mesh of probes. Highness on those probes means vanishing low-rank on
the cone bounds a whole tail mass there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open ArithmeticGeometry.Langlands

open CategoryTheory Limits Filter UpperHalfPlane
open LatticeModifications Replay Slot
open scoped Ac


open Preadditive

variable {C D : TriCat.{0}} {P : Price C} {Q : Price D} {f : ℝ}
  {X Y : C} {M : Type}

/-- Finitely many cards cover up to arbitrary setback in rank. -/
def Dense (P : Price C) (f : ℝ) {X Y : C} (a : M → (X ⟶ Y)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s : Finset M,
    ∀ ⦃Z⦄ (g : Y ⟶ Z), (∀ m ∈ s, a m ≫ g = 0) → P.rk f g ≤ ε

local instance (C : TriCat.{0}) : HasFiniteBiproducts C := by
  have : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

private lemma rowKill {s : Finset M} {a : M → (X ⟶ Y)} {Z : C}
    {g : Y ⟶ Z} (t : C.tri (biproduct.desc fun i : s => a i) g)
    {m : M} (h : m ∈ s) : a m ≫ g = 0 := by
  simpa using (biproduct.ι_desc_assoc (fun i : s => a i) ⟨m,h⟩ g).symm.trans
    (by rw [t.comp, comp_zero])

private lemma extBip {J : Type} [Fintype J] {x : J → C}
    {F : C ⥤ D} [F.Additive] {Z : D} {g : F.obj (⨁ x) ⟶ Z}
    (h : ∀ j, F.map (biproduct.ι x j) ≫ g = 0) : g = 0 := by
  rw [← Category.id_comp g, ← F.map_id, ← biproduct.total]
  simp [sum_comp, h, -biproduct.total]

lemma Dense.map {a : M → (X ⟶ Y)} (h : Dense P f a) {p c : ℝ}
    {F : C ⥤ D} (e : TriCat.Exact F) (hc : 0 < c)
    (bd : ∀ ⦃U V⦄ (g : U ⟶ V), Q.rk p (F.map g) ≤ c * P.rk f g) :
    Dense Q p (fun m => F.map (a m)) := by
  have := e.additive
  intro ε pos
  obtain ⟨s,k⟩ := h (ε / c) (by positivity)
  refine ⟨s, fun Z u z => ?_⟩
  obtain ⟨V,g,t⟩ := C.cone (biproduct.desc fun i : s => a i)
  obtain ⟨j,rfl⟩ := (e t).desc (k := u) (extBip fun i => by
    rw [← Category.assoc, ← F.map_comp, biproduct.ι_desc, z _ i.property])
  refine (Q.rk_comp_le_left ..).trans ((bd g).trans ?_)
  exact (le_div_iff₀' hc).mp (k g fun m hm => rowKill t hm)

lemma rank_le_tail (P : Price C) {f r : ℝ} (fr : f+1 ≤ r) (X : C) :
    P.r f X ≤ P.mass (P.lower r X) := by
  obtain ⟨h,-,u,g,t⟩ := P.cut r X
  calc
    _ = _ := (P.rk_add f t).symm
    _ ≤ _ + _ := add_le_add (P.rk_le_source ..) (P.rk_le_target ..)
    _ ≤ _ := by
      rw [P.r_ge (P.high_ge (P.high_mono h fr)), zero_add]
      exact P.r_le_mass_any ..

lemma tail_le_rank (h : P.Ge 0 X) :
    P.mass (P.lower (7/8) X) ≤ 16 * P.r (-1/16) X := by
  obtain ⟨hi,lo,u,g,t⟩ := P.cut (7/8) X
  have band : P.Icc 0 (7/8) (P.lower (7/8) X) :=
    ⟨P.ge_right t.ext h (P.high_ge hi) (by norm_num), lo⟩
  refine (P.mass_le_r16 (p := -1/16) (by norm_num; exact band)).trans ?_
  rw [← P.rk_epi_of_high t (P.high_mono hi (show (-1:ℝ)/16 ≤ _ by norm_num))]
  gcongr
  exact P.rk_le_source ..

structure Entry (P : Price C) {X Y : C} (a : M → (X ⟶ Y)) : Prop where
  source : P.Ge 0 X
  target : P.Ge 0 Y
  dense : Dense P (-1/16) a

private lemma row_est {a : M → (X ⟶ Y)}
    {s : Finset M} {V : C} {g : Y ⟶ V}
    (t : C.tri (biproduct.desc fun i : s => a i) g)
    {F : C ⥤ D} (e : TriCat.Exact F)
    (hx : Q.Ge 0 (F.obj X)) (hy : Q.Ge 0 (F.obj Y))
    {ε : ℝ} (k : ∀ ⦃Z⦄ (u : F.obj Y ⟶ Z),
      (∀ m ∈ s, F.map (a m) ≫ u = 0) → Q.rk (-1/16) u ≤ ε) :
    Q.mass (Q.lower (7/8) (F.obj V)) ≤ 16 * ε := by
  have := e.additive
  have hi : Q.Ge 0 (F.obj (⨁ fun _ : s => X)) :=
    fun p hp => Q.high_of_orth fun Z hz f => extBip fun _ => Q.orth (hx hp) hz _
  refine (tail_le_rank (Q.ge_right (e t).ext hy hi (by norm_num))).trans ?_
  rw [← Q.rk_epi_of_high (p := -1/16) (e t) (hi (by norm_num))]
  gcongr
  apply k
  intro m hm
  rw [← F.map_comp, rowKill t hm, F.map_zero]

lemma dense_mesh {S : RatSlot} {d b} (B : Boxes S d b) {z : ℍ} {x : ℝ}
    (ff : f ≤ -7/32) (angle : d * (1 - Slot.angle z x) ≤ 1/16)
    {U V : S.Act} {a : M → (U ⟶ V)}
    (h : ∀ t : ℚ, x - 1 < t → Entry S.Q (fun m => (S.Γ t).map (a m))) :
    Dense (S.P z) f a := by
  classical
  intro ε ep
  obtain ⟨W, near, recov⟩ := B.recover_lower z x zero_lt_one
    (show 0 < (1:ℝ) / 32 by norm_num)
  let c := b.recover z x 1 (1/32)
  have cp : 0 < c := b.recover_pos ..
  let δ := (ε / c) / 16
  have dp : 0 < δ := by unfold δ; positivity
  have atw (w : W) : Entry S.Q (fun m => (S.Γ w).map (a m)) :=
    h w (by linarith [(abs_lt.mp (near _ w.property)).1])
  choose m k using fun w : W => (atw w).dense _ dp
  let s := Finset.univ.biUnion m
  obtain ⟨L,g,t⟩ := S.Act.cone (biproduct.desc fun i : s => a i)
  refine ⟨s, fun Z u van => ?_⟩
  obtain ⟨j,rfl⟩ := t.desc (k := u) (by ext i; simp [van _ i.property])
  refine ((S.P z).rk_comp_le_left ..).trans (((S.P z).rk_le_target ..).trans ?_)
  have : c * (16 * δ) ≤ ε := by unfold δ; apply le_of_eq; field_simp
  refine le_trans ?_ ((recov L (7/8) (show 0 ≤ 16 * δ by positivity) ?_).trans this)
  · exact rank_le_tail _ (by linarith) _
  · intro w hw
    let v : W := ⟨w,hw⟩
    exact row_est t (B.exact w) (atw v).source (atw v).target fun Z g van =>
      k v g fun i hi => van i (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hi⟩)

lemma Dense.incoming {G : Sweep.Grid} {S T : RatSlot} {E : Edge G S T 0}
    {V : S.Act} {m : M → (E.S ⟶ E.S)}
    (h : Dense (T.P I) f fun i => E.β.app V ≫ (m i).app V)
    (η : ℝ) (pos : 0 < η) :
    ∃ s : Finset (E.S ⟶ E.S), (s : Set _) ⊆ Set.range m ∧ Incoming E f V s η := by
  classical
  obtain ⟨s,k⟩ := h _ pos
  refine ⟨s.image m, ?_, fun W u z => k u fun i hi => ?_⟩
  · simp
  · rw [Category.assoc]; exact z _ (Finset.mem_image_of_mem m hi)


lemma dense_display {a : M → (X ⟶ Y)} {F : C ⥤ D} (d : P.Display Q F) :
    Dense Q f (fun m => F.map (a m)) ↔ Dense P f a := by
  constructor
  · have := d.exact.additive
    intro h ε pos
    obtain ⟨s,k⟩ := h ε pos
    refine ⟨s, fun Z g z => ?_⟩
    rw [← d.rk]
    exact k _ fun m hm => by rw [← F.map_comp, z m hm, F.map_zero]
  · exact fun h => h.map d.exact zero_lt_one fun U V g => by rw [d.rk, one_mul]

lemma entry_display {a : M → (X ⟶ Y)} {F : C ⥤ D} (d : P.Display Q F) :
    Entry Q (fun m => F.map (a m)) ↔ Entry P a :=
  ⟨fun e => ⟨d.ge_iff.mp e.source,d.ge_iff.mp e.target,(dense_display d).mp e.dense⟩,
    fun e => ⟨d.ge_iff.mpr e.source,d.ge_iff.mpr e.target,(dense_display d).mpr e.dense⟩⟩

lemma Dense.iso {a : M → (X ⟶ Y)} (h : Dense P f a)
    {U V} {b : M → (U ⟶ V)} (i : X ≅ U) (j : Y ≅ V)
    (sq : ∀ m, a m ≫ j.hom = i.hom ≫ b m) : Dense P f b := by
  intro ε pos
  obtain ⟨s,k⟩ := h ε pos
  refine ⟨s, fun W g z => ?_⟩
  have hh := k (j.hom ≫ g) fun m hm => by
    rw [← Category.assoc, sq, Category.assoc, z _ hm, comp_zero]
  simpa using (P.rk_comp_le_right f j.inv _).trans hh

lemma Entry.iso {a : M → (X ⟶ Y)} (h : Entry P a)
    {U V} {b : M → (U ⟶ V)} (i : X ≅ U) (j : Y ≅ V)
    (sq : ∀ m, a m ≫ j.hom = i.hom ≫ b m) : Entry P b :=
  ⟨fun _ l => P.high_iso (h.source l) i, fun _ l => P.high_iso (h.target l) j,
    h.dense.iso i j sq⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera
