module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ProbeCore

/-!
# Scaled ultrapower probe category

Objects are sequences (not identified modulo eventual equality).
Arrows are germs of sequences; total representatives suffice as
probe Hom sets are nonempty. The loss function is scaled by arbitrary
finite nonnegative weights before taking the ultralimit, possibly
infinite.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter
open scoped ENNReal NNReal Topology

namespace BSD.Probe

universe u v

/-- Dependent germs of sequences. -/
def DSeq (F : Ultrafilter ℕ) (X : ℕ → Type u) : Type u :=
  Quotient (s := {
    r := fun (x y : ∀ n, X n) => ∀ᶠ n in F, x n = y n
    iseqv := {
      refl := fun _ => Eventually.of_forall fun _ => rfl
      symm := fun h => h.mono fun _ => Eq.symm
      trans := fun h g => (h.and g).mono fun _ e => e.1.trans e.2 } })

namespace DSeq

variable {F : Ultrafilter ℕ} {X : ℕ → Type u}

def mk (x : ∀ n, X n) : DSeq F X := Quotient.mk _ x

def run (x : DSeq F X) : ∀ n, X n := Quotient.out x

theorem mk_eq {x y : ∀ n, X n} : mk (F := F) x = mk y ↔ ∀ᶠ n in F, x n = y n :=
  Quotient.eq

@[simp] theorem mk_run (x : DSeq F X) : mk (run x) = x :=
  Quotient.out_eq x

theorem run_mk (F : Ultrafilter ℕ) (x : ∀ n, X n) :
    ∀ᶠ n in F, run (mk (F := F) x) n = x n :=
  mk_eq.mp (mk_run _)

theorem eq_iff {x y : DSeq F X} : x = y ↔ ∀ᶠ n in F, run x n = run y n := by
  rw [← mk_eq,mk_run,mk_run]

end DSeq

namespace Up

/-- Scaled ultralimit. -/
def scale (F : Ultrafilter ℕ) (w : ℕ → ℝ≥0) (a : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  limUnder F fun n => (w n : ℝ≥0∞) * a n

section Scale

variable {F : Ultrafilter ℕ} {w : ℕ → ℝ≥0} {a b : ℕ → ℝ≥0∞}

theorem tendsto_scale (F : Ultrafilter ℕ) (w : ℕ → ℝ≥0) (a : ℕ → ℝ≥0∞) :
    Tendsto (fun n => (w n : ℝ≥0∞) * a n) F (𝓝 (scale F w a)) :=
  (F.map _).le_nhds_lim

theorem scale_mono (h : ∀ᶠ n in F, a n ≤ b n) : scale F w a ≤ scale F w b :=
  le_of_tendsto_of_tendsto (tendsto_scale ..) (tendsto_scale ..)
    (h.mono fun _ e => mul_le_mul_right e _)

theorem scale_eq (h : ∀ᶠ n in F, a n = b n) : scale F w a = scale F w b :=
  le_antisymm (scale_mono (h.mono fun _ => Eq.le)) (scale_mono (h.mono fun _ => Eq.ge))

variable (F w)

@[simp] theorem scale_zero : scale F w (fun _ => 0) = 0 := by
  simp [scale]
  exact tendsto_const_nhds.limUnder_eq

theorem scale_add (a b : ℕ → ℝ≥0∞) :
    scale F w (fun n => a n + b n) = scale F w a + scale F w b := by
  apply Tendsto.limUnder_eq
  simpa only [mul_add] using (tendsto_scale F w a).add (tendsto_scale F w b)

@[simp] theorem scale_one (a : ℕ → ℝ≥0∞) :
    scale F (fun _ => 1) a = limUnder F a := by
  simp [scale]

end Scale

namespace Aux

structure Obj (P : Probe.{u}) (F : Ultrafilter ℕ) (w : ℕ → ℝ≥0) where
  val : ℕ → P.C

variable {P : Probe.{u}} {F : Ultrafilter ℕ} {w : ℕ → ℝ≥0} {U V W Z : Obj P F w}

instance : CoeFun (Obj P F w) (fun _ => ℕ → P.C) := ⟨Obj.val⟩

instance : Quiver (Obj P F w) :=
  ⟨fun U V => DSeq F (fun n => U n ⟶ V n)⟩

def arrow (f : ∀ n, U n ⟶ V n) : U ⟶ V := DSeq.mk f

def run (f : U ⟶ V) : ∀ n, U n ⟶ V n := DSeq.run f

theorem eq_iff {f g : U ⟶ V} : f = g ↔ ∀ᶠ n in F, run f n = run g n :=
  DSeq.eq_iff

instance : CategoryStruct (Obj P F w) where
  id _ := arrow fun _ => 𝟙 _
  comp f g := arrow fun n => run f n ≫ run g n

theorem run_arrow (f : ∀ n, U n ⟶ V n) : ∀ᶠ n in F, run (arrow f) n = f n :=
  DSeq.run_mk F f

theorem run_id (U : Obj P F w) : ∀ᶠ n in F, run (𝟙 U) n = 𝟙 _ :=
  run_arrow _

theorem run_comp (f : U ⟶ V) (g : V ⟶ W) :
    ∀ᶠ n in F, run (f ≫ g) n = run f n ≫ run g n :=
  run_arrow _

instance : SmallCategory (Obj P F w) where
  id_comp f := eq_iff.mpr (by
    filter_upwards [run_comp (𝟙 _) f, run_id _] with n h h'
    rw [h,h',Category.id_comp])
  comp_id f := eq_iff.mpr (by
    filter_upwards [run_comp f (𝟙 _), run_id _] with n h h'
    rw [h,h',Category.comp_id])
  assoc f g h := eq_iff.mpr (by
    filter_upwards [run_comp (f ≫ g) h, run_comp f (g ≫ h), run_comp f g, run_comp g h]
      with n a b c d
    rw [a,b,c,d,Category.assoc])

@[instance_reducible] def prod (U V : Obj P F w) : Obj P F w := ⟨fun n => P.k.prod (U n) (V n)⟩

def fst (U V : Obj P F w) : prod U V ⟶ U := arrow fun _ => P.k.fst
def snd (U V : Obj P F w) : prod U V ⟶ V := arrow fun _ => P.k.snd

def pair (f : U ⟶ V) (g : U ⟶ W) : U ⟶ prod V W :=
  arrow fun n => P.k.pair (run f n) (run g n)

theorem run_fst (U V : Obj P F w) : ∀ᶠ n in F, run (fst U V) n = P.k.fst := run_arrow _
theorem run_snd (U V : Obj P F w) : ∀ᶠ n in F, run (snd U V) n = P.k.snd := run_arrow _
theorem run_pair (f : U ⟶ V) (g : U ⟶ W) :
    ∀ᶠ n in F, run (pair f g) n = P.k.pair (run f n) (run g n) := run_arrow _

@[instance_reducible] def fiber (f : U ⟶ V) : Obj P F w := ⟨fun n => P.k.fiber (run f n)⟩
def ι (f : U ⟶ V) : fiber f ⟶ U := arrow fun n => P.k.ι (run f n)

theorem run_ι (f : U ⟶ V) : ∀ᶠ n in F, run (ι f) n = P.k.ι (run f n) := run_arrow _

@[instance_reducible] def kit (P : Probe.{u}) (F : Ultrafilter ℕ) (w : ℕ → ℝ≥0) : Kit (Obj P F w) where
  nonempty_hom _ _ := ⟨arrow fun _ => (P.k.nonempty_hom ..).some⟩

  term := ⟨fun _ => P.k.term⟩
  term_unique _ _ := eq_iff.mpr (Eventually.of_forall fun _ => P.k.term_unique ..)
  prod := prod
  fst := fst _ _
  snd := snd _ _
  pair := pair
  pair_fst f g := eq_iff.mpr (by
    filter_upwards [run_comp (pair f g) (fst _ _), run_pair f g, run_fst _ _] with n a b c
    rw [a,b,c]; exact P.k.pair_fst ..)
  pair_snd f g := eq_iff.mpr (by
    filter_upwards [run_comp (pair f g) (snd _ _), run_pair f g, run_snd _ _] with n a b c
    rw [a,b,c]; exact P.k.pair_snd ..)
  prod_ext {A X Y f g} e d := eq_iff.mpr (by
    filter_upwards [run_comp f (fst X Y), run_comp f (snd X Y),
      run_comp g (fst X Y), run_comp g (snd X Y), run_fst X Y, run_snd X Y] with n a b c k p q
    rw [e,c,p] at a; rw [d,k,q] at b
    exact P.k.prod_ext a.symm b.symm)
  silent f := ∀ᶠ n in F, P.k.silent (run f n)
  silent_pre {_ _ _} f {g} h := by
    filter_upwards [run_comp f g,h] with n e hg
    rw [e]; exact P.k.silent_pre _ hg
  silent_post {_ _ _ f} g h := by
    filter_upwards [run_comp f g,h] with n e hf
    rw [e]; exact P.k.silent_post _ hf
  silent_pair {_ _ _ f g} a b := by
    filter_upwards [run_pair f g,a,b] with n e hf hg
    rw [e]; exact P.k.silent_pair hf hg
  silent_term := Eventually.of_forall fun _ => P.k.silent_src _ P.k.quiet_term
  fiber := fiber
  ι := ι
  mono_ι f := ⟨fun g k h => eq_iff.mpr (by
    filter_upwards [run_comp g (ι f), run_comp k (ι f), run_ι f] with n a b e
    rw [h,b,e] at a
    exact (cancel_mono (P.k.ι _)).mp a.symm)⟩
  silent_fiber f := by
    filter_upwards [run_comp (ι f) f, run_ι f] with n a b
    rw [a,b]; exact P.k.silent_fiber _
  lift_exists {A X Y} f g h := by
    classical
    let l : ∀ n, A n ⟶ fiber f n := fun n =>
      if e : P.k.silent (run g n ≫ run f n) then P.k.lift _ _ e
      else (P.k.nonempty_hom ..).some
    refine ⟨arrow l, eq_iff.mpr ?_⟩
    filter_upwards [run_comp g f, h, run_comp (arrow l) (ι f), run_arrow l, run_ι f]
      with n e h a b c
    rw [e] at h
    rw [a,b,c]
    simp only [l,_root_.dite_eq_left h]
    exact P.k.lift_ι ..
  quiet_unitFiber X := by
    filter_upwards [run_id X] with n e
    apply P.k.silent_src
    change P.k.quiet (P.k.fiber (run (𝟙 X) n))
    rw [e]
    exact P.k.quiet_unitFiber _

end Aux
end Up


open Up Up.Aux in
/-- Probe ultrapower with a sequence of weights. -/
@[instance_reducible] def upScale (P : Probe.{u}) (F : Ultrafilter ℕ) (w : ℕ → ℝ≥0) : Probe.{u} where
  C := Obj P F w
  k := kit P F w
  loss f := scale F w fun n => P.loss (run f n)
  loss_iso {U V} e := by
    rw [← scale_zero F w]
    apply scale_eq
    filter_upwards [run_comp e.hom e.inv, run_comp e.inv e.hom,
      run_id U, run_id V] with n a b c d
    rw [e.hom_inv_id, c] at a
    rw [e.inv_hom_id, d] at b
    exact P.loss_iso ⟨_,_,a.symm,b.symm⟩
  loss_comp f g := by
    rw [←scale_add]
    apply scale_mono
    filter_upwards [run_comp f g] with n e
    rw [e]; exact P.loss_comp ..
  loss_pair f g := by
    rw [←scale_add]
    apply scale_eq
    filter_upwards [run_pair f g, run_comp (ι f) g, run_ι f] with n a b c
    change P.loss (run (pair f g) n) = _ + P.loss (run (ι f ≫ g) n)
    rw [a,b,c]
    exact P.loss_pair ..

abbrev up (P : Probe.{u}) : Probe.{u} := P.upScale (hyperfilter ℕ) (fun _ => 1)

namespace Up

variable {P : Probe.{u}} {F : Ultrafilter ℕ} {w : ℕ → ℝ≥0}
  {U V W : (P.upScale F w).C}

@[instance_reducible] def val (U : (P.upScale F w).C) : ℕ → P.C := Aux.Obj.val U
instance : CoeFun (P.upScale F w).C (fun _ => ℕ → P.C) := ⟨val⟩


@[instance_reducible] def mkObj (u : ℕ → P.C) : (P.upScale F w).C := ⟨u⟩

@[simp] theorem mkObj_apply (u : ℕ → P.C) (n : ℕ) :
    mkObj (F := F) (w := w) u n = u n := rfl

theorem obj_ext (h : ∀ n, U n = V n) : U = V :=
  congrArg mkObj (funext h)

def arrow (f : ∀ n, U n ⟶ V n) : U ⟶ V := Aux.arrow f

def run (f : U ⟶ V) : ∀ n, U n ⟶ V n := Aux.run f

theorem run_arrow (f : ∀ n, U n ⟶ V n) :
    ∀ᶠ n in F, run (arrow f) n = f n :=
  Aux.run_arrow f

@[simp] theorem arrow_run (f : U ⟶ V) : arrow (run f) = f :=
  DSeq.mk_run _

theorem arrow_eq {f g : ∀ n, U n ⟶ V n} :
    arrow f = arrow g ↔ ∀ᶠ n in F, f n = g n :=
  DSeq.mk_eq

theorem eq_iff {f g : U ⟶ V} :
    f = g ↔ ∀ᶠ n in F, run f n = run g n :=
  Aux.eq_iff

theorem run_id (U : (P.upScale F w).C) : ∀ᶠ n in F, run (𝟙 U) n = 𝟙 _ :=
  Aux.run_id U

theorem run_comp (f : U ⟶ V) (g : V ⟶ W) :
    ∀ᶠ n in F, run (f ≫ g) n = run f n ≫ run g n :=
  Aux.run_comp f g


theorem arrow_id (U : (P.upScale F w).C) : arrow (fun n => 𝟙 (U n)) = 𝟙 U := rfl

theorem arrow_comp (f : ∀ n, U n ⟶ V n) (g : ∀ n, V n ⟶ W n) :
    arrow (fun n => f n ≫ g n) = arrow f ≫ arrow g := by
  change arrow _ = arrow (fun n => run (arrow f) n ≫ run (arrow g) n)
  apply arrow_eq.mpr
  filter_upwards [run_arrow f,run_arrow g] with n a b
  rw [a,b]

theorem loss_eq (f : U ⟶ V) :
    (P.upScale F w).loss f = scale F w (fun n => P.loss (run f n)) := rfl

theorem loss_arrow (f : ∀ n, U n ⟶ V n) :
    (P.upScale F w).loss (arrow f) = scale F w (fun n => P.loss (f n)) :=
  scale_eq ((run_arrow f).mono fun _ e => congrArg _ e)

theorem silent_iff (f : U ⟶ V) :
    (P.upScale F w).k.silent f ↔ ∀ᶠ n in F, P.k.silent (run f n) := .rfl

theorem silent_arrow (f : ∀ n, U n ⟶ V n) :
    (P.upScale F w).k.silent (arrow f) ↔ ∀ᶠ n in F, P.k.silent (f n) := by
  rw [silent_iff]
  exact eventually_congr ((run_arrow f).mono fun _ e => by rw [e])

theorem quiet_iff (U : (P.upScale F w).C) :
    (P.upScale F w).k.quiet U ↔ ∀ᶠ n in F, P.k.quiet (U n) :=
  silent_arrow (fun n => 𝟙 (U n))

theorem prod_apply (U V : (P.upScale F w).C) (n : ℕ) :
    (P.upScale F w).k.prod U V n = P.k.prod (U n) (V n) := rfl

theorem term_apply (n : ℕ) : (P.upScale F w).k.term n = P.k.term := rfl

theorem fiber_apply (f : U ⟶ V) (n : ℕ) :
    (P.upScale F w).k.fiber f n = P.k.fiber (run f n) := rfl

theorem run_fst (U V : (P.upScale F w).C) :
    ∀ᶠ n in F, run ((P.upScale F w).k.fst (X := U) (Y := V)) n = P.k.fst :=
  Aux.run_fst U V

theorem run_snd (U V : (P.upScale F w).C) :
    ∀ᶠ n in F, run ((P.upScale F w).k.snd (X := U) (Y := V)) n = P.k.snd :=
  Aux.run_snd U V

theorem run_pair (f : U ⟶ V) (g : U ⟶ W) :
    ∀ᶠ n in F, run ((P.upScale F w).k.pair f g) n = P.k.pair (run f n) (run g n) :=
  Aux.run_pair f g

theorem run_ι (f : U ⟶ V) :
    ∀ᶠ n in F, run ((P.upScale F w).k.ι f) n = P.k.ι (run f n) :=
  Aux.run_ι f

/-- Eventual isomorphy suffices for isomorphy. -/
theorem iso (h : ∀ᶠ n in F, Nonempty (U n ≅ V n)) : Nonempty (U ≅ V) := by
  classical
  let f : ∀ n, U n ⟶ V n := fun n =>
    if e : Nonempty (U n ≅ V n) then e.some.hom else (P.k.nonempty_hom ..).some
  let g : ∀ n, V n ⟶ U n := fun n =>
    if e : Nonempty (U n ≅ V n) then e.some.inv else (P.k.nonempty_hom ..).some
  refine ⟨arrow f,arrow g,?_,?_⟩ <;> rw [← arrow_comp, ← arrow_id, arrow_eq] <;>
    exact h.mono fun _ hn => by simp [f,g,hn]

end Up
end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
