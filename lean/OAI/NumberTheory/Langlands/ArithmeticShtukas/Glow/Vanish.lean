module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Data
import OAI.NumberTheory.Langlands.Price.Hrank
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Price.IntegralBasic
import OAI.NumberTheory.Langlands.Cuts.CohExact
import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart
import OAI.NumberTheory.Langlands.Price.IntegralDegree
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.Price.Rank
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Inducting the ghost vanishing down the path

- Lift ghost joint epic property from seeds to the stable cone
  and then by approximation to all high cutoffs.
- By induction, after the jump and degree-zero evaluation, high cutoffs
  in the target already land in the image of the path arrow.
  The bridge enables comparison with the previous step's cutoff.
- Read this as a bound on the evaluated tail.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open CategoryTheory CategoryTheory.Limits UpperHalfPlane
open scoped Ac

variable {C D E : TriCat.{0}}

namespace Shutter

variable {b : Shutter D E} {Q : Price E} {Good : D → Prop}
  {J : C ⥤ D} {S T : D ⥤ E} {X Y Z : D}

local notation "o" => (-1/2 : ℝ)

private lemma nat (Q : Price E) (g : S ⟶ T) (f : X ⟶ Y) :
    Q.Hmap o (g.app X) ≫ₐ Q.Hmap o (T.map f) =
      Q.Hmap o (S.map f) ≫ₐ Q.Hmap o (g.app Y) := by
  rw [← Q.Hmap_comp, ← g.naturality, Q.Hmap_comp]

private lemma Shines.pre (h : b.Shines Q Good J X) (f : X ⟶ Y)
    {U} {q : Mor (Q.H o (b.T.obj Y)) U}
    (ha : Q.Hmap o (b.β.app Y) ≫ₐ q = 0)
    (hb : ∀ S, Live Q Good S → ∀ g : S ⟶ b.T,
      (∀ Z, g.app (J.obj Z) = 0) → Q.Hmap o (g.app Y) ≫ₐ q = 0) :
    Q.Hmap o (b.T.map f) ≫ₐ q = 0 := by
  apply h
  · rw [← Mor.seq_assoc, nat, Mor.seq_assoc, ha, Mor.seq_zero]
  · intro S hs g hg
    rw [← Mor.seq_assoc, nat, Mor.seq_assoc, hb S hs g hg, Mor.seq_zero]

private def Right (b : Shutter D E) (Q : Price E) (Good : D → Prop)
    (J : C ⥤ D) (X : D) : Prop :=
  (∀ S, Live Q Good S → Q.High o (S.obj X)) ∧ b.Shines Q Good J X

private lemma Fresh.right (hb : b.Fresh Q Good J) :
    StableCone (b.Right Q Good J) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X hx
    refine ⟨fun S hs => Q.high_zero _ (hs.1.isZero hx), fun _ q _ _ => ?_⟩
    exact IsZeroA.eq_from (Q.H_zero_high _ (Q.high_zero _ (b.exactT.isZero hx))) q
  · rintro X Y Z ⟨f,g,t⟩ hx hz
    refine ⟨fun S hs => Q.high_ext (hs.1 t).ext (hx.1 _ hs) (hz.1 _ hs), ?_⟩
    intro U q ha h
    have kill := hx.2.pre f ha h
    have ex := Q.Hmap_exact o (b.exactT t)
    have epi (S) (hs : Live Q Good S) : (Q.Hmap o (S.map g)).Epic :=
      Q.Hmap_epic o (hs.1 t) (hx.1 _ hs)
    let k := ex.desc (epi _ hb.tgt) q kill
    have hk : Q.Hmap o (b.T.map g) ≫ₐ k = q := ex.seq_desc _ _ _
    have hk' : k = 0 := by
      apply hz.2
      · apply (epi _ hb.src).cancel.mp
        rw [← Mor.seq_assoc, ← nat, Mor.seq_assoc, hk, ha, Mor.seq_zero]
      · intro S hs a ha
        apply (epi _ hs).cancel.mp
        rw [← Mor.seq_assoc, ← nat, Mor.seq_assoc, hk, h _ hs a ha, Mor.seq_zero]
    rw [← hk, hk', Mor.seq_zero]
  · intro X Y t hx
    have hy (S) (hs : Live Q Good S) := (Q.high_susp (t.map hs.1)).mpr (hx.1 _ hs)
    exact ⟨fun S hs => Q.high_mono (hy S hs) (by norm_num),
      fun _ q _ _ => IsZeroA.eq_from (Q.H_zero_high o (hy _ hb.tgt)) q⟩

/-- Transfer shining to the high cut by approximation. -/
lemma Fresh.high (hb : b.Fresh Q Good J) (hi : Q.IsIntegral)
    {R : Price D} (gen : Generates R Good)
    (up : ∀ Z, R.High 1 Z → Q.High 0 (b.T.obj Z))
    {M} (m : 0 < M) (cost : ∀ Z, Q.mass (b.T.obj Z) ≤ M * R.mass Z)
    (hy : R.High (-1/3) Y) : b.Shines Q Good J Y := by
  have lift : Good ≤ b.Right Q Good J := by
    intro X hx
    refine ⟨fun S hs => ?_, hb.shines X hx⟩
    have h := hi (-1) _ (by simpa using hs.2 _ hx)
    exact h (by norm_num)
  let := hi.iMeasured
  intro U q ha h
  apply hi.faithful_iHeart.rk_eq_zero.mp
  apply le_antisymm _ ((Q.sine o).rk_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hp
  rw [zero_add]
  obtain ⟨X,Z,⟨f,g,t⟩,hx,hz⟩ := gen _ hb.right lift _ hy (ε/M) (div_pos hp m)
  calc
    (Q.sine o).rk q ≤ (Q.sine o).rk (Q.Hmap o (b.T.map g)) := by
      apply (Q.sine o).rk_le_of_ker_le
      rw [← (Q.Hmap_exact o (b.exactT t)).range]
      exact Mor.range_le_ker_iff.mpr (hx.2.pre f ha h)
    _ ≤ Q.sine o (Q.H o (b.T.obj Z)) := (Q.sine o).rk_le_tgt _
    _ ≤ Q.J 0 (b.T.obj Z) := hi.iMeasured_zeroth.length_le_J _
    _ ≤ Q.mass (b.T.obj (R.lower 1 Z)) := by
      have c := R.cut 1 Z
      rw [Price.J, Int.cast_zero, neg_zero,
        Q.mass_lower_of_ext_high (c.ext.map b.exactT) (up _ c.high)]
      exact Q.mass_lower_le ..
    _ ≤ M * _ := cost _
    _ ≤ ε := (le_div_iff₀' m).mp hz

lemma rk_zero_iff (hi : Q.IsIntegral) {U V} (f : U ⟶ V) :
    Q.rk o f = 0 ↔ Q.Hmap o f = 0 :=
  (Q.sine_rk_Hmap o f) ▸ hi.faithful_iHeart.rk_eq_zero

/-- If the joint arrow vanishes off an ideal, here after `u`, only the beta row is needed. -/
lemma Shines.erase (sh : b.Shines Q Good J Y) (hi : Q.IsIntegral)
    {K : C} (u : Y ⟶ J.obj K)
    {U} (q : b.T.obj (J.obj K) ⟶ U)
    (h : Q.rk o (b.A.map u ≫ b.β.app (J.obj K) ≫ q) = 0) :
    Q.rk o (b.T.map u ≫ q) = 0 := by
  rw [rk_zero_iff hi] at h ⊢
  apply sh
  · rw [← Q.Hmap_comp, ← Category.assoc, ← b.β.naturality, Category.assoc]
    exact h
  · intro S _ g hg
    rw [← Q.Hmap_comp, ← Category.assoc, ← g.naturality,
      hg, comp_zero, zero_comp, Q.Hmap_zero]

end Shutter

namespace Bridge

variable {a : Bow C} {b : Bow D} {J : C ⥤ D} {F : D ⥤ E} (L : Bridge a b J F)
  {V : TriCat.{0}} {G : E ⥤ V}
  {R : Price D} {P : Price E} {Q : Price V}
  {X Y Z : C} {K : D} {p δ : ℝ} {Good : D → Prop}

local notation "o" => (-1/2 : ℝ)

private def side (Y) : F.obj (b.T.obj (J.obj Y)) ≅ F.obj (J.obj (a.T.obj Y)) :=
  L.T.app Y

private def face (Y) : F.obj (b.A.obj (J.obj Y)) ≅ F.obj (J.obj (a.A.obj Y)) :=
  L.A.app Y

/-- The high cut has image already from `f` in degree zero. -/
def Catches (R : Price D) (Q : Price V) (J : C ⥤ D) (F : D ⥤ E) (G : E ⥤ V)
    (f : X ⟶ Y) (p : ℝ) : Prop :=
  ∀ ⦃K⦄, R.High p K → ∀ (u : K ⟶ J.obj Y) ⦃Z⦄ (g : Y ⟶ Z), f ≫ g = 0 →
    Q.rk o (G.map (F.map (u ≫ J.map g))) = 0

/-- One side is a boundary, hence so is the matching arrow on display. -/
private lemma boundary (hj : TriCat.Exact J) (hf : TriCat.Exact F)
    (f : X ⟶ Y) (g : a.T.obj Y ⟶ Z)
    (h : a.A.map f ≫ a.β.app Y ≫ g = 0) :
    F.map (b.A.map (J.map f)) ≫ F.map (b.β.app (J.obj Y)) ≫
      (L.side Y).hom ≫ F.map (J.map g) = 0 := by
  have nat : F.map (b.A.map (J.map f)) ≫ (L.face Y).hom =
      (L.face X).hom ≫ F.map (J.map (a.A.map f)) := L.A.hom.naturality f
  have comm : F.map (b.β.app (J.obj Y)) ≫ (L.side Y).hom =
      (L.face Y).hom ≫ F.map (J.map (a.β.app Y)) := L.comm Y
  rw [← Category.assoc (F.map (b.β.app _)), comm, Category.assoc,
    ← Category.assoc, nat, Category.assoc,
    ← F.map_comp, ← F.map_comp, ← J.map_comp, ← J.map_comp,
    h, hj.map_zero, hf.map_zero, comp_zero]

section
variable (hj : TriCat.Exact J) (hf : R.Display P F) (hg : TriCat.Exact G)
  (hi : Q.IsIntegral)
  (pass : ∀ ⦃Y Z⦄ (f : Y ⟶ Z), Q.rk o (G.map (F.map f)) = 0 →
    Q.rk o (G.map (F.map (b.A.map f))) = 0)
  (sh : ∀ ⦃K⦄, R.High (-1/3) K →
    (shutter b (F ⋙ G) (hf.exact.comp hg)).Shines Q Good J K)

include L hj hf pass hi sh

private lemma overlap {f : X ⟶ Y} (ih : Catches R Q J F G f p) (hp : -1/3 ≤ p)
    (hk : R.High p K) (u : K ⟶ J.obj Y)
    (g : a.T.obj Y ⟶ Z) (h : a.A.map f ≫ a.β.app Y ≫ g = 0) :
    Q.rk o (G.map (F.map (b.T.map u) ≫ (L.side Y).hom ≫ F.map (J.map g))) = 0 := by
  rw [G.map_comp]
  apply (sh (R.high_mono hk hp)).erase hi u
  change Q.rk o (G.map (F.map (b.A.map u)) ≫ G.map (F.map (b.β.app _)) ≫ G.map _) = 0
  obtain ⟨_, t, tri⟩ := C.cone f
  have caught := pass _ (ih hk u t tri.comp)
  obtain ⟨z,hz⟩ := (hf.exact (b.exactA (hj tri))).desc (L.boundary hj hf.exact f g h)
  rw [← G.map_comp (F.map (b.β.app _)), ← hz, ← G.map_comp, ← Category.assoc,
    ← F.map_comp, ← b.A.map_comp, G.map_comp]
  exact le_antisymm ((Q.rk_comp_le_left ..).trans caught.le) (Q.rk_nonneg ..)

variable (slide : R.Sends R b.T δ)
include slide

private lemma next {f : X ⟶ Y} (ih : Catches R Q J F G f p) (hp : -1/3 ≤ p) :
    Catches R Q J F G (a.A.map f ≫ a.β.app Y) (p + δ) := by
  intro K hk u Z g h
  rw [Category.assoc] at h
  obtain ⟨ha,hb,i,j,t⟩ := R.cut p (J.obj Y)
  -- On display, after matching, u lifts through T applied to the previous high cutoff.
  have kill : (F.map u ≫ (L.side Y).inv) ≫ F.map (b.T.map j) = 0 :=
    P.orth (hf.high hk) (hf.low (slide.low hb)) _
  obtain ⟨l,hl⟩ := (hf.exact (b.exactT t)).lift kill
  have over := L.overlap hj hf hg hi pass sh ih hp ha i g h
  rw [F.map_comp, ← (L.side Y).inv_hom_id_assoc (F.map (J.map g)),
    ← Category.assoc, ← hl, Category.assoc, G.map_comp]
  exact le_antisymm ((Q.rk_comp_le_right ..).trans over.le) (Q.rk_nonneg ..)

/-- Ghost arrows catch the whole path for high cutoffs (induction). -/
lemma vanish (hd : 0 ≤ δ) (j : ℕ) :
    Catches R Q J F G ((a^j).β.app X) (-1/3 + δ*j) := by
  induction j with
  | zero =>
    rw [pow_zero]
    intro _ _ u _ g h
    change 𝟙 _ ≫ g = 0 at h
    rw [Category.id_comp] at h
    rw [h, hj.map_zero, comp_zero, hf.exact.map_zero, hg.map_zero, Q.rk_zero]
  | succ j ih =>
    rw [pow_succ, Bow.mul_beta, Nat.cast_succ, mul_add, mul_one, ← add_assoc]
    exact L.next hj hf hg hi pass sh slide ih
      (le_add_of_nonneg_right (mul_nonneg hd (Nat.cast_nonneg _)))

end

private lemma charge (hi : Q.IsIntegral) {A B L} {u : A ⟶ B} {v : B ⟶ L}
    (t : V.tri u v) (h : Q.High (-1) A) :
    Q.J 0 B ≤ Q.rk o u + Q.mass L := by
  have j0 (X) : Q.J 0 X = Q.r o X + Q.J 1 X := by
    let := hi.iMeasured
    rw [← Q.sine_H]
    exact hi.iMeasured_zeroth.J_zero X
  have j1 : Q.J 1 B = Q.J 1 L :=
    Q.mass_lower_of_ext_high t.ext (by simpa using h)
  rw [j0, j1, ← Q.rk_add o t, add_assoc]
  exact add_le_add le_rfl
    ((add_le_add (Q.rk_le_target o v) le_rfl).trans ((j0 L).symm.le.trans (Q.J_le_mass ..)))

/-- Evaluate the mass of the degree-zero and lower phases.
Only the rank of the path is incurred, plus the error from the cut. -/
lemma Catches.tail {f : X ⟶ Y} (caught : Catches R Q J F G f p)
    (hj : TriCat.Exact J) (hf : TriCat.Exact F) (hg : TriCat.Exact G) (hi : Q.IsIntegral)
    (up : ∀ K, R.High p K → Q.High (-1) ((F ⋙ G).obj K)) :
    Q.mass (Q.lower 0 ((F ⋙ G).obj (J.obj Y))) ≤
      Q.rk o ((F ⋙ G).map (J.map f)) +
      Q.mass ((F ⋙ G).obj (R.lower p (J.obj Y))) := by
  obtain ⟨h, _, u, v, t⟩ := R.cut p (J.obj Y)
  have ex := hf.comp hg
  have dol := charge hi (ex t) (up _ h)
  rw [Price.J, Int.cast_zero, neg_zero] at dol
  refine dol.trans (add_le_add ?_ le_rfl)
  obtain ⟨_, g, tri⟩ := C.cone f
  have vanish : Q.rk o ((F ⋙ G).map (u ≫ J.map g)) = 0 := caught h u g tri.comp
  rw [(F ⋙ G).map_comp] at vanish
  have bound := Q.rk_le_comp_add o ((F ⋙ G).map u) ((F ⋙ G).map (J.map g))
  rw [vanish, zero_add, ← Q.rk_add o (ex (hj tri)), add_le_add_iff_right] at bound
  exact bound

end Bridge

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
