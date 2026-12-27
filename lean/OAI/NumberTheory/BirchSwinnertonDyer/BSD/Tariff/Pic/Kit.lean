module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Screen.Large.Large

/-!
# Kummer on the big site

Use the étale comparison machinery (books) to work with the Kummer
sequence for a particular base even though multiplication by m on
G_m isn't locally surjective on the whole big site.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Pic

open CategoryTheory Limits AlgebraicGeometry
open BSDSpec.Abelian.Etale hiding FinH H reduce pre pull galois
open Comparator.Abelian.Etale (Sec res send send_res send_comp asExt asExt_send atX basic)
open Moon Screen

variable {X : Land} {A B C : Sh} {a b : Slide X}

/-- Map on coefficients over a slide, only on the test site of X. -/
abbrev Way (a : Slide X) (A B : Sh) :=
  Screen.Path a (Large.page X A).S (Large.page X B).S

def Hmap (n : ℕ) (u : Way a A B) : Large.H X A n →+ Large.H X B n :=
  transfer n u

lemma Hmap_seq (n) (u : Way a A B) (v : Way b B C) (x) :
    Hmap n (u.seq v) x = Hmap n v (Hmap n u x) :=
  (act n).seq u v x

lemma Hmap_id (n) (x : Large.H X A n) : Hmap n .id x = x :=
  (act n).id (F := Large.page X A) x

def coef (X : Land) (f : A ⟶ B) : Way (.id (X := X)) A B :=
  Large.path X f

lemma Hmap_coef_comp (n) (f : A ⟶ B) (g : B ⟶ C) (x) :
    Hmap n (coef X (f ≫ g)) x = Hmap n (coef X g) (Hmap n (coef X f) x) :=
  Hmap_seq n (coef X f) (coef X g) x

open Abelian in
lemma Hmap_coef (n) (f : A ⟶ B) (x) :
    Hmap n (coef X f) x = x.comp (Ext.mk₀ f) (add_zero n) := by
  induction n generalizing A B with
  | zero =>
    obtain ⟨t, rfl⟩ := asExt.surjective x
    apply (Large.page X B).gl.injective
    refine (transfer_gl (coef X f) _).trans ((Path.global_id ..).trans ?_)
    change send f (asExt.symm (asExt t)) = asExt.symm _
    rw [← asExt_send, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  | succ n ih =>
    let g : Large.I A ⟶ Large.I B := Injective.factorThru (f ≫ Large.inc B) (Large.inc A)
    have hg : Large.inc A ≫ g = f ≫ Large.inc B := Injective.comp_factorThru _ _
    let k : Large.quot A ⟶ Large.quot B := cokernel.map _ _ _ _ hg
    have hk : Large.π A ≫ k = g ≫ Large.π B := by simp [k, Large.π]
    let l : Lift (coef X f) := {
      mid := Large.path X g
      last := Large.path X k
      left := fun T s => congrArg (fun a => send (X := T.Y.scm) a s) hg
      right := fun T s => congrArg (fun a => send (X := T.Y.scm) a s) hk
    }
    let m : Large.seq A ⟶ Large.seq B :=
      ShortComplex.homMk _ _ _ hg.symm hk.symm
    obtain ⟨y, rfl⟩ := Large.onto A n x
    refine (transfer_δ n l y).trans ((congrArg (Large.δ B n) (ih k y)).trans ?_)
    change ((y.comp (Ext.mk₀ m.τ₃) (add_zero n)).comp (Large.ses B).extClass rfl) = _
    erw [Ext.comp_assoc _ _ _ _ (zero_add 1) rfl,
      ← (Large.ses A).extClass_naturality (Large.ses B) m]
    exact (Ext.comp_assoc _ _ _ rfl (add_zero 1) rfl).symm

open Abelian

lemma Hmap_zero (n) (x : Large.H X A n) : Hmap n (coef X (0 : A ⟶ B)) x = 0 := by
  rw [Hmap_coef, Ext.mk₀_zero, Ext.comp_zero]

lemma Hmap_multiple (n) (m : ℕ) (x : Large.H X A n) :
    Hmap n (coef X (m • 𝟙 A)) x = m • x := by
  induction m with
  | zero => rw [zero_smul, zero_smul, Hmap_zero]
  | succ m ih =>
    rw [succ_nsmul, succ_nsmul, Hmap_coef, Ext.mk₀_add, Ext.comp_add,
      ← Hmap_coef, ih, ← Hmap_coef]
    exact congrArg (_ + ·) (Hmap_id _ _)

lemma send_multiple {Y : Scheme.{0}} (m : ℕ) (s : Sec A Y) :
    send (m • 𝟙 A) s = m • s := by
  induction m with
  | zero => rw [zero_smul, zero_smul]; rfl
  | succ m ih => rw [succ_nsmul, succ_nsmul, ← ih]; rfl

lemma send_inj {Y : Scheme.{0}} (f : A ⟶ B) [Mono f] :
    Function.Injective (send (X := Y) f) :=
  (AddCommGrpCat.mono_iff_injective ((atX Y).map f)).mp inferInstance

lemma send_kernel (f : A ⟶ B) {Y : Scheme.{0}} (s : Sec A Y) :
    send f s = 0 ↔ s ∈ Set.range (send (kernel.ι f)) := by
  constructor
  · exact (ShortComplex.ab_exact_iff _).mp
      ((ShortComplex.kernelSequence_exact f).map_of_mono_of_preservesKernel (atX Y)
        (inferInstanceAs (Mono (kernel.ι f))) inferInstance) s
  · rintro ⟨_,rfl⟩; rw [← send_comp, kernel.condition]; rfl

private lemma Hmap_inj_of_local (n) (f : A ⟶ B) [Mono f] (h : (coef X f).Local) :
    Function.Injective (Hmap n (coef X f)) := by
  obtain ⟨w, hw⟩ := (Large.page X A).fills (coef X f) .id h (fun T _ he =>
    send_inj f (he.trans (map_zero _).symm))
  have hw : ((coef X f).seq w : Way .id A A) = .id := Screen.Path.ext hw
  have : Function.LeftInverse (Hmap n w) (Hmap n (coef X f)) := fun x =>
    (Hmap_seq ..).symm.trans ((congrArg (fun u => Hmap n u x) hw).trans (Hmap_id _ _))
  exact this.injective

private lemma Hmap_inj_third (S : ShortComplex Sh) (hS : S.ShortExact)
    (hg : Function.Surjective (send (X := X.scm) S.g)) :
    Function.Injective (Hmap 1 (coef X S.f)) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  rw [Hmap_coef] at hx
  obtain ⟨z, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x hx (zero_add _)
  obtain ⟨s, rfl⟩ := asExt.surjective z
  obtain ⟨t, rfl⟩ := hg s
  rw [asExt_send, Ext.comp_assoc _ _ _ _ (zero_add 1) rfl, hS.comp_extClass, Ext.comp_zero]

private lemma Hmap_kernel_aux (S : ShortComplex Sh) (seq : S.ShortExact)
    (i : S.X₃ ⟶ B) [Mono i] (f : S.X₂ ⟶ B) (w : S.g ≫ i = f)
    (hg : Function.Surjective (send (X := X.scm) f))
    (hl : (coef X f).Local) :
    Function.Injective (Hmap 1 (coef X S.f)) ∧
    Function.Exact (Hmap 1 (coef X S.f)) (Hmap 1 (coef X f)) := by
  constructor
  · refine Hmap_inj_third S seq (fun s => ?_)
    obtain ⟨t, ht⟩ := hg (send i s)
    exact ⟨t, send_inj i (by rw [← send_comp, w]; exact ht)⟩
  intro x
  constructor
  · intro hx
    have hh : (coef X i).Local := by
      intro T s y
      obtain ⟨Z,g,e,h,t,ht⟩ := hl T s y
      exact ⟨Z,g,e,h,send S.g t,
        (congrArg (fun a => send (X := Z.scm) a t) w).trans ht⟩
    have : Hmap 1 (coef X S.g) x = 0 := by
      apply Hmap_inj_of_local _ _ hh
      rw [map_zero, ← Hmap_coef_comp, w, hx]
    simp_rw [Hmap_coef] at this
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₂ _ seq x this
    exact ⟨y, (Hmap_coef _ _ _).trans hy⟩
  · rintro ⟨_,rfl⟩
    rw [← Hmap_coef_comp, ← w, S.zero_assoc, zero_comp, Hmap_zero]

/-- If f is surjective on sections over X and locally surjective on
the test site of X, then H¹ of its kernel is the kernel on H¹. -/
lemma Hmap_kernel (f : A ⟶ B) (hg : Function.Surjective (send (X := X.scm) f))
    (hl : (coef X f).Local) :
    Function.Injective (Hmap 1 (coef X (kernel.ι f))) ∧
    Function.Exact (Hmap 1 (coef X (kernel.ι f))) (Hmap 1 (coef X f)) := by
  have seq : (ShortComplex.cokernelSequence (kernel.ι f)).ShortExact := {
    exact := ShortComplex.cokernelSequence_exact _
    mono_f := inferInstanceAs (Mono (kernel.ι f))
  }
  exact @Hmap_kernel_aux X B _ seq (Abelian.factorThruCoimage f)
    (inferInstanceAs (Mono (Abelian.factorThruCoimage f))) f (Abelian.coimage.fac f) hg hl

abbrev mu (A : Sh) (m : ℕ) := kernel (m • 𝟙 A)

abbrev inc (A : Sh) (m : ℕ) : mu A m ⟶ A := kernel.ι (m • 𝟙 A)

/-- Kummer exactness and a generator of μ_m. -/
structure Lamp (X : Land) (A : Sh) (m : ℕ) where
  seed : Sec A X.scm
  kill : m • seed = 0
  inj (T : Test X) (y : T.Y.Pt) (k : ℕ) : k • res T.f.scm seed = 0 → m ∣ k
  cyclic (T : Test X) (s : Sec A T.Y.scm) (h : m • s = 0) (y : T.Y.Pt) :
    ∃ (Z : Land) (g : Z ⟶ T.Y), Et g ∧ y ∈ Set.range g ∧
      ∃ k : ℕ, res g.scm s = k • res (g ≫ T.f).scm seed
  divLocal (T : Test X) (s : Sec A T.Y.scm) (y : T.Y.Pt) :
    ∃ (Z : Land) (g : Z ⟶ T.Y), Et g ∧ y ∈ Set.range g ∧
      ∃ t, m • t = res g.scm s
  div (s : Sec A X.scm) : ∃ t, m • t = s

namespace Lamp

open Comparator.Abelian.Etale (res_comp)

variable {m : ℕ} (l : Lamp X A m)

lemma in_kernel : l.seed ∈ Set.range (send (inc A m)) :=
  (send_kernel ..).mp ((send_multiple _ _).trans l.kill)

lemma kills {Y : Scheme.{0}} (s : Sec (mu A m) Y) : m • send (inc A m) s = 0 := by
  rw [← send_multiple]
  exact (send_kernel ..).mpr ⟨_,rfl⟩

def lift : ZMod m →+ Sec (mu A m) X.scm :=
  ZMod.lift m ⟨.mk' (fun i => i • l.in_kernel.choose) (fun _ _ => add_smul ..), by
    change (m : ℤ) • l.in_kernel.choose = 0
    rw [natCast_zsmul]
    apply send_inj (inc A m)
    rw [map_nsmul, kills, map_zero]⟩

lemma lift_spec (k : ℕ) : send (inc A m) (l.lift k) = k • l.seed := by
  rw [← Int.cast_natCast k, lift, ZMod.lift_coe]
  change send _ ((k : ℤ) • l.in_kernel.choose) = _
  rw [natCast_zsmul, map_nsmul, l.in_kernel.choose_spec]

abbrev D (m : ℕ) := Large.lifted (.of (ZMod m))

def val : Screen.Path .id (konst X (D m)) (Large.page X (mu A m)).S where
  app T := ((res T.f.scm).comp l.lift).comp (.mk' ULift.down (fun _ _ => rfl))
  natural T _ g _ x := by
    change res (g ≫ T.f).scm _ = _
    rw [Land.comp_scm, res_comp]
    rfl

lemma val_spec (T : Test X) (k : ℕ) :
    send (inc A m) (l.val.app T (.up k)) = k • res T.f.scm l.seed := by
  change send _ (res _ (l.lift k)) = _
  rw [send_res, lift_spec, map_nsmul]

variable [NeZero m]

lemma rep (x : D m) : ∃ k : ℕ, (.up k : D m) = x :=
  ⟨_, congrArg ULift.up (ZMod.natCast_zmod_val x.down)⟩

def cyclicConst : Constant (D m) (Large.page X (mu A m)).S where
  val := l.val
  inj T y := by
    refine (injective_iff_map_eq_zero _).mpr (fun x hx => ?_)
    obtain ⟨k,rfl⟩ := rep x
    have e : m ∣ k := l.inj T y k ((l.val_spec T k).symm.trans
      ((congrArg (send (inc A m)) hx).trans (map_zero _)))
    exact congrArg ULift.up ((ZMod.natCast_eq_zero_iff _ _).mpr e)
  loc T s y := by
    obtain ⟨Z,g,e,hy,k,hk⟩ := l.cyclic T _ (kills s) y
    exact ⟨Z,g,e,hy,.up k, send_inj (inc A m)
      ((l.val_spec (T.pre g e) k).trans (hk.symm.trans (send_res ..).symm))⟩

abbrev CC (X : Land) (m : ℕ) : Constant (D m) (Large.page X (coeff m)).S :=
  Large.cpage X (.of (ZMod m))

def root : Way (.id (X := X)) (coeff m) A :=
  ((CC X m).compare l.cyclicConst).seq (coef X (inc A m))

lemma root_spec (T : Test X) (k : ℕ) :
    l.root.app T (basic k) = k • res T.f.scm l.seed :=
  (congrArg (send (inc A m)) ((CC X m).compare_pres l.cyclicConst T (.up k))).trans
    (l.val_spec T k)

lemma root_kummer : Function.Injective (Hmap 1 l.root) ∧
    ∀ x, m • x = 0 ↔ x ∈ Set.range (Hmap 1 l.root) := by
  let f := m • 𝟙 A
  have hg : Function.Surjective (send (X := X.scm) f) := by
    intro s
    obtain ⟨t,ht⟩ := l.div s
    exact ⟨t,(send_multiple ..).trans ht⟩
  have hl : (coef X f).Local := by
    intro T s y
    obtain ⟨Z,g,e,hy,t,ht⟩ := l.divLocal T s y
    exact ⟨Z,g,e,hy,t,(send_multiple ..).trans ht⟩
  obtain ⟨hi,he⟩ := Hmap_kernel f hg hl
  let e : Large.H X (coeff m) 1 ≃+ Large.H X (mu A m) 1 :=
    (CC X m).iso l.cyclicConst 1
  have eq : ⇑(Hmap 1 l.root) = ⇑(Hmap 1 (coef X (kernel.ι f))) ∘ e :=
    funext fun x => Hmap_seq 1 ((CC X m).compare l.cyclicConst) (coef X (inc A m)) x
  rw [eq]
  refine ⟨hi.comp e.injective, fun x => ?_⟩
  rw [Set.range_comp, e.surjective.range_eq, Set.image_univ, ← he]
  dsimp only [f]
  rw [Hmap_multiple]

lemma ext {u v : Way a (coeff m) B}
    (h : ∀ T (k : ℕ), u.app T (basic k) = v.app T (basic k)) :
    u = v :=
  (CC X m).loc.cancel (Large.page X B).sep (fun T x => by
    obtain ⟨k,rfl⟩ := rep x
    exact h T k)

lemma root_reduce_path {n : ℕ} [NeZero n] (l' : Lamp X A n) (h : m ∣ n)
    (t : ℕ) (ht : l.seed = t • l'.seed) :
    (coef X (red h)).seq l.root = l'.root.seq (coef X (t • 𝟙 A)) := by
  refine ext fun T k => ?_
  change l.root.app T (send (red h) (basic k)) =
    send (t • 𝟙 A) (l'.root.app T (basic k))
  rw [Comparator.Abelian.Etale.red_basic, map_natCast, send_multiple, root_spec, root_spec, ht,
    map_nsmul, smul_comm k t]

lemma root_slide_path (a : Slide X) (t : ℕ) (ht : l.seed = t • res a.f.scm l.seed) :
    (Large.slide _ a).seq l.root =
    (l.root.seq (Large.slide _ a)).seq (coef X (t • 𝟙 A)) := by
  refine ext fun T k => ?_
  change l.root.app T (basic k) = send (t • 𝟙 A) (l.root.app (T.post a) (basic k))
  rw [root_spec, root_spec, send_multiple]
  conv_lhs => rw [ht, map_nsmul, ← res_comp, ← Land.comp_scm, smul_comm k t]
  rfl

def pullOne {Y Z : Scheme.{0}} (f : Y ⟶ Z) :
    Ext.{1} (free.obj Z) A 1 →+ Ext.{1} (free.obj Y) A 1 :=
  (Ext.mk₀ (free.map f)).precomp _ (zero_add 1)

def spark : Large.H X (coeff m) 1 →+ Large.H X A 1 :=
  Hmap 1 l.root

lemma spark_reduce {n : ℕ} [NeZero n] (l' : Lamp X A n) (h : m ∣ n)
    (t : ℕ) (ht : l.seed = t • l'.seed) (x : Large.H X (coeff n) 1) :
    l.spark (x.comp (Ext.mk₀ (red h)) (add_zero 1)) = t • l'.spark x := by
  rw [spark, spark, ← Hmap_coef, ← Hmap_seq, l.root_reduce_path l' h t ht, Hmap_seq, Hmap_multiple]

lemma Hmap_slide (a : Slide X) (x) :
    Hmap 1 (Large.slide A a) x = pullOne a.f.scm x :=
  Large.transfer_eq A a 1 x

lemma spark_slide (a : Slide X) (t : ℕ) (ht : l.seed = t • res a.f.scm l.seed)
    (x : Large.H X (coeff m) 1) :
    l.spark (pullOne a.f.scm x) = t • pullOne a.f.scm (l.spark x) := by
  rw [spark, ← Hmap_slide, ← Hmap_seq, l.root_slide_path a t ht]
  refine (Hmap_seq 1 (l.root.seq (Large.slide _ a)) (coef X (t • 𝟙 A)) x).trans ?_
  rw [Hmap_multiple, Hmap_seq, Hmap_slide]

end Lamp
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Pic
