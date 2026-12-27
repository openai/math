module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Ranks

/-!
Spectator calculus. If a subobject avoids an axis (is preserved by
all endo-slides in that axis), its size scales under cuts along
that axis in the same proportions as volume. This yields some
distributive laws as well.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type*}

attribute [local instance 2000] Preorder.smallCategory

open SharedCat
open BirchSwinnertonDyer.CategoryTheory.Subobject
open _root_.CategoryTheory.Subobject hiding inf inf_le_left inf_le_right le_inf sup sInf sInf_le le_sInf sSup sSup_le le_sSup
variable [Abelian C]


variable [Length C] [Length.Complete C]

variable {V : Net (I → Pole) C} {o : I → ℝ} {B : I → Pole}
  {i j k : I} {p q r : Pole}
  {X Y : Subobject (V.obj B)}

/-- The subobject avoids axis i. -/
def Avoids (V : Net (I → Pole) C) (B) (i : I) (X : Subobject (V.obj B)) : Prop :=
  ∀ f, MapsTo (slide (ls i B) (ls i B) f) X X

namespace Avoids

section
omit [Length C] [Length.Complete C]

theorem bot [Length C] [Length.Complete C]
    (V : Net (I → Pole) C) (B i) : Avoids V B i ⊥ := fun _ => .bot ..

theorem top [Length C] [Length.Complete C]
    (V : Net (I → Pole) C) (B i) : Avoids V B i ⊤ := fun _ => .top ..

theorem sup [Length C] [Length.Complete C] {V : Net (I → Pole) C} {B : I → Pole} {i : I}
    {X Y : Subobject (V.obj B)} (h : Avoids V B i X) (g : Avoids V B i Y) :
    Avoids V B i (X ⊔ Y) := fun f => (h f).sup (g f)

theorem inf [Length C] [Length.Complete C] {V : Net (I → Pole) C} {B : I → Pole} {i : I}
    {X Y : Subobject (V.obj B)} (h : Avoids V B i X) (g : Avoids V B i Y) :
    Avoids V B i (X ⊓ Y) := fun f => (h f).inf (g f)

end

theorem iInf {J : Sort*} {f : J → Subobject (V.obj B)} (h : ∀ j, Avoids V B i (f j)) :
    Avoids V B i (⨅ j, f j) := fun _ => .iInf fun j => h j _

theorem iSup {J : Sort*} {f : J → Subobject (V.obj B)} (h : ∀ j, Avoids V B i (f j)) :
    Avoids V B i (⨆ j, f j) := fun _ => .iSup fun j => h j _

end Avoids

variable (V B)

omit [Length C] [Length.Complete C] in
theorem avoids_cut [Length C] [Length.Complete C] (V : Net (I → Pole) C) (B : I → Pole)
    {i j : I} {p : Pole} (ij : i ≠ j) (hp : 0 ≤ p) :
    Avoids V B i (cut V B j hp) :=
  fun f => cut_slide ij.symm _ _ f hp

theorem avoids_query (ij : i ≠ j) (ik : i ≠ k) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Avoids V B i (query V B j k hp hq) :=
  (avoids_cut V B ij hp).sup (avoids_cut V B ik hq)

theorem avoids_pairKernel (ij : i ≠ j) (ik : i ≠ k) (p : Profile) :
    Avoids V B i (pairKernel V B j k p) :=
  .iInf fun _ => .iInf fun _ => .iInf fun _ => avoids_query V B ij ik _ _

variable {V B} [Finite I]

namespace Avoids

variable (hx : Avoids V B i X)
include hx

theorem scale (k : BoxLaw o V) :
    ∃ c, ∀ {p} (hp : 0 ≤ p), size (X ⊓ cut V B i hp) =
      c * (mass (B i) + o i - mass p)⁺ := by
  let T (q : Pole) : Subobject (V.obj (put i B q)) :=
    ⨆ f, push (slide (ls i B) (lp i B q) f) X
  have n : ∀ {p q} f,
      MapsTo (slide (lp i B p) (lp i B q) f) (T p) (T q) := by
    intro p q f
    change push _ (⨆ _, _) ≤ _
    rw [push_iSup]
    refine iSup_le fun g => ?_
    rw [← push_comp,slide_comp]
    exact le_iSup (fun h => push (slide (ls i B) (lp i B q) h) X) _
  obtain ⟨c,e⟩ := k.size_axis i B T n
  refine ⟨c, fun {p} hp => ?_⟩
  let g := sub_le_self (B i) hp
  have := (k.on_axis i).split g
  have l : pull (V.go (lower_le B i hp)) X = T (B i-p) := by
    rw [show V.go (lower_le B i hp) =
      slide (lp i B _) (ls i B) ((axis V i).go g) from (slide_go ..).symm]
    refine pull_slide _ _ _ ?_ (fun f => ?_)
    · change push _ (⨆ _, _) ≤ _
      rw [push_iSup]
      refine iSup_le fun f => ?_
      rw [← push_comp,slide_comp]
      exact hx _
    · exact le_iSup (fun h => push (slide (ls i B) (lp i B _) h) X) f
  have := k.mono (lower_le B i hp)
  rw [inf_comm,cut,← push_pull,size_push_of_mono,l]
  exact (e _).trans (by rw [width_sub])

theorem mod_cut (k : BoxLaw o V) (hp : 0 ≤ p) :
    dirDist X (cut V B i hp) = size X *
      (min (mass (B i) + o i)⁺ (mass p) / (mass (B i) + o i)⁺) := by
  obtain ⟨c,e⟩ := hx.scale k
  have e0 : size X = c * (mass (B i) + o i)⁺ := by simpa using e (le_refl 0)
  have nn := map_nonneg mass hp
  rw [dirDist,e,e0,Measured.pos_sub _ _ nn,mul_sub,sub_sub_cancel,mul_assoc]
  by_cases z : (mass (B i) + o i)⁺ = 0
  · rw [z,min_eq_left nn,zero_mul]
  · rw [mul_div_cancel₀ _ z]

theorem gap (hy : Avoids V B i Y) (k : BoxLaw o V) (hp : 0 ≤ p) :
    dirDist X (Y ⊔ cut V B i hp) = dirDist X Y *
      (min (mass (B i) + o i)⁺ (mass p) / (mass (B i) + o i)⁺) := by
  rw [dirDist_eq_size_sup_sub X Y, sub_mul, ← (hx.sup hy).mod_cut k hp,
      ← hy.mod_cut k hp,dirDist_sup, add_sub_cancel_left,sup_comm Y]

theorem gap_le (hy : Avoids V B i Y) (k : BoxLaw o V) (hp : 0 ≤ p)
    (w : 0 < mass (B i) + o i) {d}
    (h : dirDist X Y ≤ d * (mass (B i) + o i)) :
    dirDist X (Y ⊔ cut V B i hp) ≤ d * mass p := by
  rw [hx.gap hy k hp,posPart_eq_self.mpr w.le]
  have nn := map_nonneg mass hp
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (min_le_right ..) w.le)
    (dirDist_nonneg ..)).trans ?_
  refine (mul_le_mul_of_nonneg_right h (div_nonneg nn w.le)).trans ?_
  rw [mul_assoc,mul_div_cancel₀ _ w.ne']

theorem sup_inf (hy : Avoids V B i Y) (k : BoxLaw o V) (hp : 0 ≤ p) :
    (cut V B i hp ⊔ X) ⊓ (cut V B i hp ⊔ Y) = cut V B i hp ⊔ (X ⊓ Y) := by
  symm
  refine eq_of_le_of_size_eq (le_inf (sup_le_sup le_rfl inf_le_left)
    (sup_le_sup le_rfl inf_le_right)) ?_
  rw [sup_comm _ X, sup_comm _ Y,sup_comm _ (X ⊓ Y),
    ← size_add_dirDist, (hx.inf hy).mod_cut k hp,
    ← add_left_inj (dirDist (X ⊔ cut V B i hp) (Y ⊔ cut V B i hp)), size_inf_add_dirDist,
    dirDist_sup_of_le _ le_sup_right,hx.gap hy k hp,
    ← size_add_dirDist,hx.mod_cut k hp,
    add_assoc,← add_mul,size_inf_add_dirDist]

theorem of_disjoint (hy : Avoids V B i Y) (k : BoxLaw o V) (hp : 0 ≤ p)
    (d : Disjoint X Y) : X ⊓ (cut V B i hp ⊔ Y) ≤ cut V B i hp :=
  (inf_le_inf le_sup_right le_rfl).trans (le_of_eq (by rw [hx.sup_inf hy k hp,d.eq_bot,sup_bot_eq]))

end Avoids

variable (B)

theorem BoxLaw.query_meet (v : BoxLaw o V)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hp : 0 ≤ p) (hq : 0 ≤ q) {r' : Pole} (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    (query V B i j hp hq ⊔ cut V B k hr) ⊓ (query V B i j hp hq ⊔ cut V B k hr') =
      query V B i j hp hq ⊔ cut V B k (show 0 ≤ r ⊔ r' from hr.trans le_sup_left) := by
  simp only [query,sup_assoc]
  rw [((avoids_cut V B ij hq).sup (avoids_cut V B ik hr)).sup_inf
      ((avoids_cut V B ij hq).sup (avoids_cut V B ik hr')) v hp,
    (avoids_cut V B jk hr).sup_inf (avoids_cut V B jk hr') v hq,
    v.cut_inf]

variable {B} {J : Type*} [Fintype J]

theorem BoxLaw.query_meet_sum (v : BoxLaw o V)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    {f : J → Pole} (fn : 0 ≤ f) (off : Pairwise fun s t => Off (f s) (f t))
    (le : ∀ s, X ≤ query V B i j hp hq ⊔ cut V B k (fn s)) :
    X ≤ query V B i j hp hq ⊔ cut V B k (Finset.sum_nonneg
      (s := Finset.univ) fun s _ => fn s) :=
  sum_of_off fn off (fun hr => X ≤ query V B i j hp hq ⊔ cut V B k hr) (by simp)
    (fun hr hr' a b => (le_inf a b).trans (v.query_meet B ij ik jk hp hq hr hr').le) le _


/-!
## Independence along an axis
-/

omit [Length C] [Length.Complete C] [Finite I] in
theorem BoxLaw.cut_bot [Length C] [Length.Complete C]
    {V : Net (I → Pole) C} {o : I → ℝ} {B : I → Pole} {i : I} {p : Pole}
    [Finite I] (v : BoxLaw o V) (hp : 0 ≤ p)
    (w : mass (B i) + o i ≤ mass p) :
    cut V B i hp = ⊥ := by
  rw [cut,image_eq_bot_iff]
  refine (v.zero _ i ?_).eq_of_src _ _
  rw [lower_self,width_sub]; exact sub_nonpos.mpr w

theorem BoxLaw.detect (v : BoxLaw o V)
    {f : J → Pole} (fn : 0 ≤ f) (off : Pairwise fun s t => Off (f s) (f t))
    (w : mass (B i) + o i ≤ mass (∑ s, f s))
    (le : ∀ s, X ≤ cut V B i (fn s)) : X = ⊥ :=
  bot_unique ((v.le_cut_sum fn off le).trans (v.cut_bot _ w).le)

omit [Length C] [Length.Complete C] [Finite I] in
theorem BoxLaw.cut_join [Length C] [Length.Complete C]
    {V : Net (I → Pole) C} {o : I → ℝ} {B : I → Pole} {i : I} {p q : Pole}
    [Finite I] (v : BoxLaw o V) (h : Off p q)
    (w : mass (p+q) ≤ mass (B i) + o i) :
    cut V B i h.left ⊔ cut V B i h.right = ⊤ := by
  obtain ⟨c,vc⟩ := v.length
  let m : Measured o c V := ⟨v,vc⟩
  have k := size_inf_add_size_sup (cut V B i h.left) (cut V B i h.right)
  have a : 0 ≤ mass (B i) + o i - mass p :=
    sub_nonneg.mpr ((mass.monotone' (le_add_of_nonneg_right h.right)).trans w)
  have b : 0 ≤ mass (B i) + o i - mass q :=
    sub_nonneg.mpr ((mass.monotone' (le_add_of_nonneg_left h.left)).trans w)
  rw [v.cut_inf,cut_congr V h.sup_eq_add (hq := add_nonneg h.left h.right),
    m.size_cut,m.size_cut,m.size_cut,
    posPart_eq_self.mpr a,posPart_eq_self.mpr b,posPart_eq_self.mpr (sub_nonneg.mpr w),
    map_add] at k
  rw [← size_eq_len_iff,vc _,vol_one o B i,posPart_eq_self.mpr
    ((map_nonneg mass h.left).trans (sub_nonneg.mp a))]
  exact (eq_sub_of_add_eq' k).trans (by ring)

/-- Independent tests: on one axis they use disjoint decrements
fitting within the width. -/
theorem BoxLaw.independent (v : BoxLaw o V)
    {f : J → Pole} (fn : 0 ≤ f) (off : Pairwise fun s t => Off (f s) (f t))
    (w : mass (∑ s, f s) ≤ mass (B i) + o i)
    {Z : J → Subobject (V.obj B)} (test : ∀ s, cut V B i (fn s) ≤ Z s)
    (h : ∀ s, X ≤ Z s) :
    ∑ s, (len (V.obj B) - size (Z s)) ≤ len (V.obj B) - size X := by
  classical
  suffices ∀ u : Finset J, ∑ s ∈ u, (len (V.obj B) - size (Z s)) =
      len (V.obj B) - size (u.inf Z) by
    rw [this]
    exact sub_le_sub_left (size_mono (Finset.le_inf (fun s _ => h s))) _
  intro u
  induction u using Finset.induction with
  | empty => simp
  | @insert s u ns ih =>
    rw [Finset.sum_insert ns,ih, Finset.inf_insert]
    let x := Off.sum_right (S := u) (f := f) (fn s) fun t g => off (by rintro rfl; exact ns g)
    have k : Z s ⊔ u.inf Z = ⊤ := by
      apply top_unique
      rw [← v.cut_join x ((show mass (f s + ∑ t ∈ u, f t) ≤ mass (∑ t, f t) from ?_).trans w)]
      · exact sup_le_sup (test s) <| Finset.le_inf fun t g =>
          (cut_anti V (Finset.single_le_sum (fun j _ => fn j) g)).trans (test t)
      · rw [← Finset.sum_insert ns]
        exact mass.monotone' (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun j _ _ => fn j))
    have e := size_inf_add_size_sup (Z s) (u.inf Z)
    rw [k,size_top] at e
    linarith only [e]

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
