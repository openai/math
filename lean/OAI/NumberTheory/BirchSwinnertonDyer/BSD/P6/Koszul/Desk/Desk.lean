module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.JumpBody
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.JetReal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul.Draft

/-!
# Desk model of finite jet systems

We identify a finite jet system with a real residual matrix as used in the
motion test. The desk has room for the input (real constant) and the unknown
(complex jet). Here we give the finite identities, to be used later at
asymptotic precision.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul.Desk

open _root_.CategoryTheory CategoryTheory Limits Preadditive
open P3 P3.Vol Jensen Motion Precision

variable {P : Probe} (W : Ban ℝ P) (m : Type) [Finite m] (l : ℕ)

abbrev Slot (m : Type) (l : ℕ) := m × JetIx l
abbrev Layout (m : Type) (l : ℕ) := Unit ⊕ Slot m l
abbrev Box := W.pow (Layout m l)
abbrev Spool := Entire.of (W.complex.pow m)

abbrev single : m → Ban ℝ P := fun _ => W.complex.real
abbrev roll : Fin l → Ban ℝ P := fun _ => Ban.pi (single W m)
abbrev Drum := Ban.pi (roll W m l)
abbrev sheet : Layout m l → Ban ℝ P := fun _ => W

def inject (s : Slot m l) : W ⟶ Drum W m l :=
  reι W s.2.2 ≫ Ban.ι (single W m) s.1 ≫ Ban.ι (roll W m l) s.2.1

def project (s : Slot m l) : Drum W m l ⟶ W :=
  Ban.π (roll W m l) s.2.1 ≫ Ban.π (single W m) s.1 ≫ reπ W s.2.2

def p : Box W m l ⟶ W := Ban.π _ (.inl ())
def u : W ⟶ Box W m l := Ban.ι (sheet W m l) (.inl ())
def v : Drum W m l ⟶ Box W m l :=
  Ban.liftPi (Sum.elim (fun _ => 0) (project W m l))
def q : Box W m l ⟶ Drum W m l :=
  Ban.descPi (Sum.elim (fun _ => 0) (inject W m l))

theorem up : u W m l ≫ p W m l = 𝟙 _ :=
  Ban.ι_π_self ..

theorem uq : u W m l ≫ q W m l = 0 :=
  Ban.ι_descPi ..

theorem vp : v W m l ≫ p W m l = 0 :=
  Ban.liftPi_π ..

theorem vπ (s : Slot m l) :
    v W m l ≫ Ban.π _ (.inr s) = project W m l s :=
  Ban.liftPi_π ..

theorem ιq (s : Slot m l) :
    Ban.ι (sheet W m l) (.inr s) ≫ q W m l = inject W m l s :=
  Ban.ι_descPi ..

theorem project_ext {A : Ban ℝ P} {f g : A ⟶ Drum W m l}
    (h : ∀ s, f ≫ project W m l s = g ≫ project W m l s) :
    f = g := by
  refine Ban.pi_ext (X := roll W m l) (fun i =>
    Ban.pi_ext (X := single W m) (fun j => Ban.complex_ext (X := W) ?_ ?_))
  · simp only [Category.assoc]
    exact h (j,i,false)
  · simp only [Category.assoc]
    exact h (j,i,true)

theorem cross [DecidableEq m] (s t : Slot m l) :
    inject W m l s ≫ project W m l t = if s = t then 𝟙 _ else 0 := by
  obtain ⟨x,i,b⟩ := s
  obtain ⟨y,j,c⟩ := t
  simp only [inject, project, Category.assoc, Prod.mk.injEq]
  rw [← Category.assoc (Ban.ι (roll W m l) i)]
  by_cases h : i = j
  · subst j
    rw [Ban.ι_π_self, Category.id_comp, ← Category.assoc (Ban.ι (single W m) x)]
    by_cases h : x = y
    · subst y; rw [Ban.ι_π_self, Category.id_comp]
      cases b <;> cases c <;> simp [reι, reπ]
    · rw [Ban.ι_π_ne _ h]; simp [h]
  · rw [Ban.ι_π_ne _ h]; simp [h]

theorem qproject (t : Slot m l) :
    q W m l ≫ project W m l t = Ban.π (sheet W m l) (.inr t) := by
  classical
  apply Ban.pi_ext'
  rintro (⟨⟩ | s)
  · rw [← Category.assoc, show Ban.ι _ _ = u W m l from rfl, uq, zero_comp,
      u, Ban.ι_π_ne _ (by simp)]
  · rw [← Category.assoc, ιq, cross]
    by_cases h : s = t
    · subst t; rw [_root_.ite_eq_left rfl, Ban.ι_π_self]
    · rw [_root_.ite_eq_right h, Ban.ι_π_ne _ (by simpa)]

theorem vq : v W m l ≫ q W m l = 𝟙 _ := by
  refine project_ext _ _ _ fun t => ?_
  rw [Category.assoc, qproject, vπ, Category.id_comp]

theorem total : (p W m l ≫ u W m l) + (q W m l ≫ v W m l) = 𝟙 _ := by
  apply Ban.pi_ext
  rintro (⟨⟩ | t)
  · change _ ≫ p W m l = 𝟙 _ ≫ p W m l
    rw [add_comp, Category.assoc, Category.assoc, up, vp, comp_zero, add_zero,
      Category.id_comp, Category.comp_id]
  · rw [add_comp, Category.assoc, Category.assoc, vπ, qproject, u, Ban.ι_π_ne _ (by simp),
      comp_zero, zero_add, Category.id_comp]

section
variable [P.Saturated]

private theorem pi_bound {A : Ban ℝ P} {V : m → Ban ℝ P}
    {f : A ⟶ Ban.pi V} {t : ℝ} (h : ∀ i, ocost (f ≫ Ban.π _ i) t = 0) :
    ocost f t = 0 := by
  let := Fintype.ofFinite m
  exact nonpos_iff_eq_zero.mp ((Ban.ocost_pi_le f t).trans (by simp [h]))

private theorem split_bound {A : Ban ℝ P} {f : A ⟶ W.complex.real}
    (h : ∀ b, ocost (f ≫ reπ W b) 0 = 0) :
    ocost f (Real.log 2) = 0 := by
  have hp := Ban.ocost_prod_le (f ≫ W.complexIso.hom) 0
  rw [Category.assoc, Category.assoc, Ban.cIso_fst, Ban.cIso_snd,
    show W.re = reπ W false from rfl, show W.im = reπ W true from rfl,
    h, h, add_zero] at hp
  have hb := ocost_comp (f ≫ W.complexIso.hom) W.complexIso.inv 0 (Real.log 2)
  rw [Ban.ocost_complexIso_inv, zero_add, add_zero, Category.assoc, Iso.hom_inv_id,
    Category.comp_id] at hb
  exact nonpos_iff_eq_zero.mp (hb.trans hp)

theorem q_cost : ocost (q W m l) (Real.log 2) = 0 := by
  apply pi_bound
  intro i
  apply pi_bound
  intro j
  apply split_bound W
  intro b
  rw [Category.assoc, Category.assoc]
  change ocost (_ ≫ project W m l (j, i, b)) 0 = 0
  rw [qproject, Ban.ocost_π]

private theorem cc {A B C : Ban ℝ P} {f : A ⟶ B} {g : B ⟶ C}
    (hf : ocost f 0 = 0) (hg : ocost g 0 = 0) :
    ocost (f ≫ g) 0 = 0 := by simpa [hf,hg] using ocost_comp f g 0 0

theorem v_cost : ocost (v W m l) 0 = 0 := by
  apply pi_bound
  rintro (⟨⟩ | ⟨j,i,b⟩)
  · change ocost (_ ≫ p W m l) 0 = 0
    rw [vp, ocost_zero]
  · rw [vπ]
    refine cc (Ban.ocost_π ..) (cc (Ban.ocost_π ..) ?_)
    cases b <;> simp [reπ]

end

/-! ### Identifying the residual matrix -/

variable (a : W ⟶ W)

/-- Desk operator corresponding to membership test a and equation
with update T and forcing h. -/
def operator (T : Drum W m l ⟶ Drum W m l) (h : W ⟶ Drum W m l) :
    Box W m l ⟶ Box W m l :=
  𝟙 _ - ((p W m l ≫ a ≫ u W m l) +
    ((q W m l ≫ T) + (p W m l ≫ h)) ≫ v W m l)



theorem operator_p (T : Drum W m l ⟶ Drum W m l) (h : W ⟶ Drum W m l) :
    operator W m l a T h ≫ p W m l = p W m l ≫ (𝟙 _ - a) := by
  simp [operator, add_comp, sub_comp, vp, up, comp_sub]

theorem operator_π (T : Drum W m l ⟶ Drum W m l) (h : W ⟶ Drum W m l) (s : Slot m l) :
    operator W m l a T h ≫ Ban.π (sheet W m l) (.inr s) =
      Ban.π _ (.inr s) -
        ((q W m l ≫ T ≫ project W m l s) + (p W m l ≫ h ≫ project W m l s)) := by
  have hu : u W m l ≫ Ban.π _ (.inr s) = 0 := Ban.ι_π_ne _ (by simp)
  simp only [operator, sub_comp, Category.id_comp, add_comp, Category.assoc, hu, comp_zero,
    vπ, zero_add]

theorem matrix [DecidableEq m] [P.Saturated] (c r : ℂ) (T : Drum W m l ⟶ Drum W m l) (h : W ⟶ Drum W m l)
    (Mt : Matrix m m (End (Formal.of W))) (Mh : Matrix m Unit (End (Formal.of W)))
    (ht : ∀ i j, inject W m l j ≫ T ≫ project W m l i = jetMatrix Mt c r l i j)
    (hh : ∀ i, h ≫ project W m l i = (jetMatrix Mh c r l * baseInc (W := W) l) i ()) :
    operator W m l a T h =
      Ban.matrixPi (residual (show End W from a) Mt Mh c r l) := by
  apply (Ban.eq_matrixPi_iff ..).mpr
  rintro (⟨⟩ | i) (⟨⟩ | j)
  · change u W m l ≫ _ ≫ p W m l = _
    rw [operator_p, ← Category.assoc, up, Category.id_comp, Motion.residual,
      Matrix.fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.one_apply_eq]
    rfl
  · change _ ≫ _ ≫ p W m l = _
    rw [operator_p, ← Category.assoc, p, Ban.ι_π_ne _ (by simp), zero_comp]
    rfl
  · rw [operator_π, comp_sub, Ban.ι_π_ne _ (by simp), comp_add]
    change 0 - ((u W m l ≫ _) + (u W m l ≫ _)) = _
    rw [← Category.assoc, uq, zero_comp, zero_add, ← Category.assoc, up, Category.id_comp,
      zero_sub, hh]
    rfl
  · rw [operator_π, comp_sub, comp_add, ← Category.assoc, ιq, ht,
      ← Category.assoc _ (p W m l), p,
      Ban.ι_π_ne _ (show Sum.inr j ≠ Sum.inl () by simp), zero_comp, add_zero,
      Motion.residual, Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.one_apply]
    by_cases e : i = j
    · subst j; rw [_root_.ite_eq_left rfl, Ban.ι_π_self]; rfl
    · rw [_root_.ite_eq_right e, Ban.ι_π_ne _ (by simpa using Ne.symm e)]; rfl

/-! ### Entries of finite jet operators -/

open Germ

variable [P.Saturated] (Q : Idx)

abbrev Base := Entire.of W.complex
abbrev sp : m → Ban ℂ P := fun _ => W.complex

def give (j : m) : Base W ⟶ Spool W m :=
  Entire.const (Tame.of_ocost_zero (Ban.ocost_ι (sp W m) j))

def take (i : m) : Spool W m ⟶ Base W :=
  Entire.const (Tame.of_ocost_zero (Ban.ocost_π (sp W m) i))

/-- Realified jet maps at given length. -/
abbrev tape (X : Entire (Ban ℂ P)) (l : ℕ) := (JetObj l X.base).real

def realMap {X Y : Entire (Ban ℂ P)} (f : X ⟶ Y) :
    tape X l ⟶ tape Y l :=
  (jAt Q l f).real

theorem realMap_comp {X Y Z : Entire (Ban ℂ P)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    realMap l Q (f ≫ g) = realMap l Q f ≫ realMap l Q g := by
  rw [realMap, jAt_comp]; rfl

abbrev tapeBase : Fin l → Ban ℝ P := fun _ => W.complex.real

def injectOne (s : JetIx l) : W ⟶ Ban.pi (tapeBase W l) :=
  reι W s.2 ≫ Ban.ι (tapeBase W l) s.1

def projectOne (s : JetIx l) : Ban.pi (tapeBase W l) ⟶ W :=
  Ban.π (tapeBase W l) s.1 ≫ reπ W s.2

theorem inject_eq (s : Slot m l) :
    inject W m l s = injectOne W l s.2 ≫ realMap l Q (give W m s.1) := by
  rw [injectOne, realMap, give, jAt_const, Ban.mapPi_real]
  simp only [Ban.ι_real]
  change _ = (_ ≫ Ban.ι (tapeBase W l) s.2.1) ≫
    Ban.mapPi (fun _ => Ban.ι (single W m) s.1)
  rw [Category.assoc, Ban.ι_mapPi]
  rfl

theorem project_eq (s : Slot m l) :
    project W m l s = realMap l Q (take W m s.1) ≫ projectOne W l s.2 := by
  rw [projectOne, realMap, take, jAt_const]
  change _ = Ban.mapPi (fun _ : Fin l => Ban.π (single W m) s.1) ≫
    Ban.π (tapeBase W l) s.2.1 ≫ _
  rw [← Category.assoc, Ban.mapPi_π, Category.assoc]
  rfl

/-- Coefficient identification for scalar entire entries. -/
def ScalarMatch (f : Base W ⟶ Base W) (a : End (Formal.of W)) :=
  ∀ n, (a n).complex = f.series n

private theorem one {f : Base W ⟶ Base W} {a} (h : ScalarMatch W f a)
    (i j : JetIx l) :
    injectOne W l j ≫ realMap l Q f ≫ projectOne W l i =
      bigJet a Q.disk.c Q.disk.r l i j := by
  rw [injectOne, Category.assoc]
  have e := re_jet f.isEntire h Q.disk.c Q.disk.r i j
  rw [Ban.ι_real] at e
  exact e

def SquareMatch (T : Spool W m ⟶ Spool W m)
    (Mt : Matrix m m (End (Formal.of W))) : Prop :=
  ∀ i j, ScalarMatch W (give W m j ≫ T ≫ take W m i) (Mt i j)

def ColumnMatch (h : Base W ⟶ Spool W m)
    (Mh : Matrix m Unit (End (Formal.of W))) : Prop :=
  ∀ i, ScalarMatch W (h ≫ take W m i) (Mh i ())

def feed [NeZero l] : W ⟶ tape (Base W) l :=
  injectOne W l (0, false)

private theorem col [NeZero l] {h} {Mh} (hh : ColumnMatch W m h Mh) (i : Slot m l) :
    (feed W l ≫ realMap l Q h) ≫ project W m l i =
      (jetMatrix Mh Q.disk.c Q.disk.r l * baseInc (W := W) l) i () := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem ((), (0,false)) (Finset.mem_univ _)]
  · rw [project_eq W m l Q, Category.assoc,
      ← Category.assoc (realMap l Q h), ← realMap_comp]
    simp only [baseInc, Matrix.of_apply, Fin.val_zero, and_self, ↓reduceIte, mul_one]
    exact one W l Q (hh _) _ _
  · rintro ⟨⟨⟩,j,b⟩ _ h
    simp [baseInc, Fin.val_eq_zero_iff]
    exact fun h₁ h₂ => (h (by rw [h₁, h₂])).elim

private theorem nest {C : Type*} [Category C] {A B D : C}
    (f : A ⟶ B) (g : B ⟶ D) (t : D ⟶ D) (k : D ⟶ B) (p : B ⟶ A)
    (h : D ⟶ B) (b : B ⟶ B) (e : h = t ≫ k) (eb : b = g ≫ h)
    (a : A ⟶ A) (ha : f ≫ b ≫ p = a) :
    (f ≫ g) ≫ t ≫ (k ≫ p) = a := by
  simp only [← ha, eb, e, Category.assoc]

theorem residual_eq [DecidableEq m] [NeZero l] {T Mt h Mh}
    (ht : SquareMatch W m T Mt) (hh : ColumnMatch W m h Mh) :
    Ban.matrixPi (Motion.residual (show End W from a) Mt Mh Q.disk.c Q.disk.r l) =
      operator W m l a (realMap l Q T) (feed W l ≫ realMap l Q h) := by
  symm
  refine matrix _ _ _ _ _ _ _ _ _ _ ?_ (col W m l Q hh)
  intro i j
  rw [inject_eq W m l Q, project_eq W m l Q]
  exact nest _ _ _ _ _ _ _ (realMap_comp l Q T (take W m i.1))
    (realMap_comp l Q (give W m j.1) _) _
    (one W l Q (ht _ _) _ _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul.Desk
