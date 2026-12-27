module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Kernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Thread

/-!
# Completing the boxes

Inverse limit on the tower of uniform depths on an event. Restrictions
cut down events; new activations may be immediately cut down too.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open P2 SharedCat
open scoped Cut Classical
universe v u
variable {I : Type} {p : Nat.Primes}


abbrev Event (p : Nat.Primes) := {K : Set (Phase p) // MeasurableSet K}

abbrev Runs (I : Type) (p : Nat.Primes) := Row I (Event p)

/-- Uniform depth. -/
def tide (p : Nat.Primes) (n : ℕ) : Stop p :=
  ⟨Duration.const p n, map_nonneg _ n.cast_nonneg⟩

lemma tide_mono : Monotone (tide p) :=
  fun _ _ h => (Duration.const p).monotone' (Nat.cast_le.mpr h)

lemma exists_tide (f : Stop p) : ∃ n, f ≤ tide p n := by
  obtain ⟨n,h⟩ := exists_nat_gt ‖f.1‖
  exact ⟨n,(le_abs_self _).trans (Duration.norm_le_iff.mp h.le)⟩

open Opposite
open scoped FastTower

/-- Finite stage. -/
def Row.stage (P : Runs I p) (n : ℕ) : Box I p :=
  ⟨P.active,fun i => portion (tide p n) (P.d i).1⟩

variable {P Q R : Runs I p} {D D' : T I p} {i : I} {n m : ℕ}

namespace Row

@[simp] lemma stage_active : (P.stage n).active = P.active := rfl

lemma stage_on : On ((P.stage n).d i) (P.d i).1 := portion_on

lemma stage_le (h : P ≤ Q) (n) : P.stage n ≤ Q.stage n :=
  ⟨h.1,fun hi => portion_subset (h.2 hi) (P.d _).2⟩

lemma step (P : Runs I p) (h : n ≤ m) : Press (P.stage m) (P.stage n) :=
  ⟨rfl, fun _ => portion_mono (tide_mono h)⟩

lemma deep {f : Stop p} (hf : On f (P.d i).1) (n : ℕ) :
    ∃ m, n ≤ m ∧ f ≤ (P.stage m).d i := by
  obtain ⟨k,h⟩ := exists_tide f
  refine ⟨max n k, le_max_left .., ?_⟩
  rw [← hf.portion_eq (P.d i).2]
  exact portion_mono (h.trans (tide_mono (le_max_right ..)))

lemma stage_eq (h : Q.d i = P.d i) : (Q.stage n).d i = (P.stage n).d i :=
  congrArg (fun a : Event p => portion (tide p n) a.1) h

end Row

lemma Press.stage (h : Press P Q) (n) : Press (P.stage n) (Q.stage n) :=
  ⟨h.axes,(Row.stage_le h.le n).2⟩

lemma Narrow.stage (h : Narrow i P Q) (n) : Narrow i (P.stage n) (Q.stage n) :=
  ⟨h.toPress.stage n,h.here,fun ne hi => Row.stage_eq (h.rest ne hi)⟩

lemma Wake.stage (h : Wake i P Q) (n) : Wake i (P.stage n) (Q.stage n) :=
  ⟨h.fresh,h.axes,fun hj => Row.stage_eq (h.old hj)⟩

structure Fork (i : I) (P Q R : Runs I p) : Prop where
  l : Narrow i P Q
  r : Narrow i P R
  union : (Q.d i).1 ∪ (R.d i).1 = (P.d i).1
  disjoint : Disjoint (Q.d i).1 (R.d i).1

lemma Fork.plus (h : Fork i P Q R) (n) :
    (Q.stage n).d i + (R.stage n).d i = (P.stage n).d i := by
  dsimp [Row.stage]
  rw [← portion_union (Q.d i).2 (R.d i).2 h.disjoint, h.union]

variable {C : Type u} [Category.{v} C]

namespace Ledger
variable (B : Ledger I p (Stop p) C)

def tower (P : Runs I p) (D : T I p) : ℕᵒᵖ ⥤ C where
  obj n := B.obj (P.stage n.unop) D
  map g := B.res (P.step (leOfHom g.unop)).le D
  map_id _ := B.tr_id ..
  map_comp _ _ := (B.tr_comp ..).symm

def tot (h : P ≤ Q) (d : D ≤ D') : B.tower P D ⟶ B.tower Q D' where
  app n := B.tr (Row.stage_le h n.unop) d
  naturality _ _ g := (B.tr_comp (P.step (leOfHom g.unop)).le _ _ _).trans
    (B.tr_comp _ _ (Q.step (leOfHom g.unop)).le _).symm

variable [HasCountableLimits C]

/-- The completed ledger. -/
def finish : Ledger I p (Event p) C where
  obj P D := limit (B.tower P D)
  tr h d := limMap (B.tot h d)
  tr_id P D := by
    have e : B.tot (le_refl P) (le_refl D) = 𝟙 _ := NatTrans.ext
      (funext fun n => B.tr_id (P.stage n.unop) D)
    rw [e]
    exact lim.map_id _
  tr_comp h d k e := by
    have eq : B.tot h d ≫ B.tot k e = B.tot (h.trans k) (d.trans e) := NatTrans.ext
      (funext fun n => B.tr_comp (Row.stage_le h n.unop) d (Row.stage_le k n.unop) e)
    rw [← eq]
    exact (lim.map_comp _ _).symm

def π (P : Runs I p) (D) (n) : B.finish.obj P D ⟶ B.obj (P.stage n) D :=
  limit.π (B.tower P D) (op n)

@[reassoc]
lemma tr_π (h : P ≤ Q) (d : D ≤ D') (n) :
    B.finish.tr h d ≫ B.π Q D' n = B.π P D n ≫ B.tr (Row.stage_le h n) d :=
  limMap_π (B.tot h d) (op n)

lemma finish_ext {A : C} {f g : A ⟶ B.finish.obj P D}
    (h : ∀ n, f ≫ B.π _ _ n = g ≫ B.π _ _ n) : f = g :=
  limit.hom_ext (F := B.tower P D) fun n => h n.unop

lemma iso_finish (h : P ≤ Q) (d : D ≤ D')
    (he : ∀ n, IsIso (B.tr (Row.stage_le h n) d)) : IsIso (B.finish.tr h d) := by
  have : ∀ n, IsIso ((B.tot h d).app n) := fun n => he n.unop
  have : IsIso (B.tot h d) := NatIso.isIso_of_isIso_app _
  exact inferInstanceAs (IsIso (lim.map (B.tot h d)))

@[reassoc]
lemma π_step (P : Runs I p) (D) (h : n ≤ m) :
    B.π P D m ≫ B.res (P.step h).le D = B.π P D n :=
  limit.w (B.tower P D) (homOfLE h).op

def lift {A : C} (f : ∀ n, A ⟶ B.obj (P.stage n) D)
    (hf : ∀ {n m} (h : n ≤ m), f m ≫ B.res (P.step h).le D = f n) :
    A ⟶ B.finish.obj P D :=
  limit.lift (B.tower P D)
    ⟨A, ⟨fun n => f n.unop,fun _ _ g =>
      (Category.id_comp _).trans (hf (leOfHom g.unop)).symm⟩⟩

@[reassoc]
lemma lift_π {A : C} (f : ∀ n, A ⟶ B.obj (P.stage n) D) (hf) (n) :
    B.lift f hf ≫ B.π P D n = f n := by
  exact limit.lift_π _ (op n)

lemma π_empty (he : P.active = ∅) (D) : IsIso (B.π P D 0) := by
  have k (n : ℕ) : P.stage 0 ≤ P.stage n := ⟨Subset.rfl,fun hi => (he ▸ hi).elim⟩
  refine ⟨B.lift (fun n => B.res (k n) D) (fun h => B.tr_comp ..),?_,?_⟩
  · apply B.finish_ext; intro n
    rw [Category.assoc,lift_π,Category.id_comp, ← B.π_step _ _ (Nat.zero_le n),
      Category.assoc,B.tr_comp,B.tr_id,Category.comp_id]
  · rw [lift_π]; exact B.tr_id ..

end Ledger

-- Uniform context hypotheses for transferred results.

variable [HasCountableLimits C] [Abelian C] [SubobjectComplete C]
section
variable [Fintype I] [LengthInf C] [LengthInf.Continuous C] [Replete C] [CountableAB4Star C]

namespace Sound
variable {B : Ledger I p (Stop p) C} {c : ℝ} (s : Sound B c)
include s

omit [Fintype I] s in
lemma ft
    {C : Type u} [Category.{v} C]
    [HasCountableLimits C] [Abelian C] [SubobjectComplete C]
    [Fintype I] [LengthInf C] [LengthInf.Continuous C] [Replete C] [CountableAB4Star C]
    {B : Ledger I p (Stop p) C} {c : ℝ} (s : Sound B c)
    (hd : Good P.active D) : FinTower (B.tower P D) :=
  fun n => s.finite (P := P.stage n.unop) hd

omit [Fintype I] s in
lemma length_empty
    {C : Type u} [Category.{v} C]
    [HasCountableLimits C] [Abelian C] [SubobjectComplete C]
    [Fintype I] [LengthInf C] [LengthInf.Continuous C] [Replete C] [CountableAB4Star C]
    {B : Ledger I p (Stop p) C} {c : ℝ} (s : Sound B c)
    (hd : Good P.active D) (he : P.active = ∅) :
    elen (B.finish.obj P D) = ENNReal.ofReal (c * ∏ i, wid D i) := by
  have := B.π_empty he D
  rw [elen_iso (asIso (B.π P D 0)), s.length hd]
  simp [Box.rate, he]

omit [Fintype I] s in
lemma epi_π
    {C : Type u} [Category.{v} C]
    [HasCountableLimits C] [Abelian C] [SubobjectComplete C]
    [Fintype I] [LengthInf C] [LengthInf.Continuous C] [Replete C] [CountableAB4Star C]
    {B : Ledger I p (Stop p) C} {c : ℝ} (s : Sound B c)
    (hd : Good P.active D) (n) : Epi (B.π P D n) :=
  Replete.epi_π (F := B.tower P D) (fun m => s.press_epi (P.step m.le_succ) hd) (op n)

lemma epi_finish (h : Press P Q) (hd : Good P.active D) : Epi (B.finish.res h.le D) :=
  (s.ft hd).epi (B.tot h.le le_rfl) fun n => s.press_epi (h.stage n.unop) hd

lemma fork (h : Fork i P Q R) (hd : Good P.active D) :
    IsCompl (kernelSubobject (B.finish.res h.l.le D))
      (kernelSubobject (B.finish.res h.r.le D)) :=
  (Thread.kernel (B.tot h.l.le le_rfl)).compl (Thread.kernel (B.tot h.r.le le_rfl))
    (s.ft hd) fun n => s.complementary (h.l.stage _) (h.r.stage _)
      (Row.stage_on.apart Row.stage_on h.disjoint) (h.plus n.unop) hd

omit [Fintype I] s in
lemma zero_finish
    {C : Type u} [Category.{v} C]
    [HasCountableLimits C] [Abelian C] [SubobjectComplete C]
    [Fintype I] [LengthInf C] [LengthInf.Continuous C] [Replete C] [CountableAB4Star C]
    {B : Ledger I p (Stop p) C} {c : ℝ} (s : Sound B c)
    (hd : Good P.active D) (i)
    (he : ∀ n, Box.rate (P.stage n) D i = 0) : IsZero (B.finish.obj P D) := by
  refine (IsZero.iff_id_eq_zero _).mpr (B.finish_ext fun n => ?_)
  have : IsZero (B.obj (P.stage n) D) := by
    rw [← elen_eq_zero, s.length_one hd i, he, zero_mul, ENNReal.ofReal_zero]
  exact this.eq_of_tgt ..

lemma blank (hd : Good P.active D) (hi : i ∈ P.active) (he : (P.d i).1 = ∅) :
    IsZero (B.finish.obj P D) :=
  s.zero_finish hd i (by simp [Box.rate,Row.stage,hi,he])

lemma empty_width (hd : Good P.active D) (hi : i ∉ P.active) (he : wid D i = 0) :
    IsZero (B.finish.obj P D) :=
  s.zero_finish hd i (by simp [Box.rate,hi,he])

lemma thread_image (hd : Good P.active D) (h : P ≤ Q) (d : D ≤ D') :
    Thread (B.tower Q D') (imageSubobject (B.finish.tr h d))
      (fun n => imageSubobject (B.tr (Row.stage_le h n.unop) d)) :=
  Thread.image (s.ft hd) (B.tot h d)

lemma thread_ideal (hd : Good P.active D) {e} (he : Internal P.active e) :
    Thread (B.tower P D) (B.finish.ideal P D e)
      (fun n => B.ideal (P.stage n.unop) D e) :=
  s.thread_image (hd.lower he) le_rfl (sub_le_self _ e.2)

variable {f : Stop p}

omit [Fintype I] s in
lemma finish_pin_mono
    {C : Type u} [Category.{v} C]
    [HasCountableLimits C] [Abelian C] [SubobjectComplete C]
    [Fintype I] [LengthInf C] [LengthInf.Continuous C] [Replete C] [CountableAB4Star C]
    {B : Ledger I p (Stop p) C} {c : ℝ} (s : Sound B c)
    (hd : Good P.active D) (hi : i ∈ P.active) (f) :
    Mono (B.finish.inc P D (pin i f)) := by
  refine Subobject.kernel_eq_bot_iff.mp
    ((Thread.kernel (B.tot (le_refl P) (sub_le_self D (pin i f).2))).bot_of_late fun n => ?_)
  obtain ⟨m,nm,k⟩ := Row.deep (P := P) (i := i) ((portion_on (f := f)).add
    (Row.stage_on (n := n.unop) (P := P))) n.unop
  exact ⟨op m, (homOfLE nm).op, s.pin_sense hd (P.step nm) hi (P.d _).2 Row.stage_on k⟩

omit [Fintype I] s in
lemma finish_pin_off
    {C : Type u} [Category.{v} C]
    [HasCountableLimits C] [Abelian C] [SubobjectComplete C]
    [Fintype I] [LengthInf C] [LengthInf.Continuous C] [Replete C] [CountableAB4Star C]
    {B : Ledger I p (Stop p) C} {c : ℝ} (s : Sound B c)
    {f : Stop p}
    (hd : Good P.active D) (hi : i ∈ P.active)
    (hf : On f (P.d i).1ᶜ) :
    IsIso (B.finish.inc P D (pin i f)) :=
  B.iso_finish _ _ fun _ => s.iso_apart hd hi (hf.apart Row.stage_on disjoint_compl_left)

omit [Fintype I] s in
lemma finish_pad
    {C : Type u} [Category.{v} C]
    [HasCountableLimits C] [Abelian C] [SubobjectComplete C]
    [Fintype I] [LengthInf C] [LengthInf.Continuous C] [Replete C] [CountableAB4Star C]
    {B : Ledger I p (Stop p) C} {c : ℝ} (s : Sound B c)
    (hd : Good P.active D) (hi : i ∈ P.active) {r : ℝ}
    (d : D ≤ D') (hr : 0 ≤ r) (he : D' = D + pad i r) :
    IsIso (B.finish.up P d) :=
  B.iso_finish _ d fun _ => s.iso_pad hd hi d hr he

lemma finish_pin (h : Wake i P Q) (hd : Good P.active D)
    (hf : On f (Q.d i).1) (hw : wid D i = mass f.1) :
    Interpolates (B.finish.res h.le D) (B.finish.ideal Q D (pin i f)) := by
  have ha := hd.move h.le
  have t := s.thread_ideal ha (Internal.pin (a := f) h.mem)
  constructor
  · refine (t.pull (B.tot h.le le_rfl)).bot_of_late fun n => ?_
    obtain ⟨m,nm,k⟩ := Row.deep hf n.unop
    exact ⟨op m, (homOfLE nm).op,
      (s.pin_deep (h.stage m) hd hw k).injects.le.trans bot_le⟩
  · exact (Thread.top _).le ((s.thread_image hd h.le le_rfl).sup t (s.ft ha))
      fun n => s.pin_cover (h.stage n.unop) hd hw

end Sound

end

variable {W V : Coloring} {X Y Z : Tile p W} {j k : I}
  {r t a b : ℝ} {E : Cut Seam}
open WeilGroup

namespace Tile

def event (X : Tile p W) : Event p := ⟨X.sector,X.measurable_sector⟩

lemma event_on (h : P.d i = X.event) : On ((P.stage n).d i) X.sector := by
  change On _ X.event.1
  rw [← h]; exact Row.stage_on

lemma hull_on (h : P.d i = X.event) : On ((P.stage n).d i) X.hull :=
  (event_on h).weaken X.sector_sub

lemma stop_on (X : Tile p W) (ha : 0 ≤ a) : On (X.stop ha) X.sector := by
  change (a • X.mark).Supported _
  filter_upwards [X.mark_supported, MeasureTheory.Lp.coeFn_smul a X.mark] with q h k
  intro n
  rw [k,Pi.smul_apply,h n,smul_zero]

lemma stop_mono (X : Tile p W) {ha : 0 ≤ a} {hb : 0 ≤ b} (h : a ≤ b) :
    X.stop ha ≤ X.stop hb := smul_le_smul_of_nonneg_right h X.mark_nonneg

lemma exists_stop {f : Stop p} (hf : On f X.sector) :
    ∃ n : ℕ, f ≤ X.stop n.cast_nonneg := by
  obtain ⟨b,hb,h⟩ := X.mark_lower
  obtain ⟨m,hm⟩ := exists_tide f
  obtain ⟨n,hn⟩ := exists_nat_gt ((m : ℝ) / b)
  refine ⟨n, ?_⟩
  rw [← hf.portion_eq X.measurable_sector]
  refine (portion_mono hm).trans ?_
  change Duration.indicator X.sector m ≤ (n : ℝ) • X.mark
  have hn' : (m : ℝ) ≤ n • b := by simpa using ((div_lt_iff₀ hb).mp hn).le
  rw [Nat.cast_smul_eq_nsmul]
  refine ((Duration.indicator X.sector).monotone' hn').trans ?_
  change Duration.indicator X.sector (n • b) ≤ _
  rw [map_nsmul]
  exact nsmul_le_nsmul_right h _

end Tile

namespace Ledger
variable (B : Ledger I p (Stop p) C)

/-- Radial kernel on a completion. -/
def rim (P) (D) (i j : I) (X Y : Tile p W) (r : ℝ) : Subobject (B.finish.obj P D) :=
  meetLimit (B.tower P D) (fun n => B.rad (P.stage n.unop) D i j X Y r)

lemma thread_rim (hi : i ∈ P.active) (hj : j ∈ P.active) :
    Thread (B.tower P D) (B.rim P D i j X Y r)
      (fun n => B.rad (P.stage n.unop) D i j X Y r) :=
  ⟨fun g => B.rad_forward (P.step (leOfHom g.unop)).le le_rfl hi hj,rfl⟩

lemma rim_mono (h : t ≤ r) : B.rim P D i j X Y r ≤ B.rim P D i j X Y t :=
  iInf_mono fun _ => Subobject.pull_mono _ (B.rad_mono h)

lemma rim_pull (f : W.Push V) :
    B.rim P D i j (X.push f) (Y.push f) r ≤ B.rim P D i j X Y r :=
  iInf_mono fun _ => Subobject.pull_mono _ (B.rad_pull f)

lemma rim_swap :
    B.rim P D i j X Y r = B.rim P D j i Y X r :=
  iInf_congr fun _ => congrArg _ B.rad_swap

lemma rim_shift (w : WeilGroup p) :
    B.rim P D i j (X.shift w) (Y.shift w) ((deck w).R * r) = B.rim P D i j X Y r :=
  iInf_congr fun _ => congrArg _ (B.rad_shift w)

lemma rim_forward (h : P ≤ Q) (d : D ≤ D') (hi : i ∈ P.active) (hj : j ∈ P.active) :
    (B.rim P D i j X Y r).push (B.finish.tr h d) ≤ B.rim Q D' i j X Y r :=
  Subobject.push_le_iff_le_pull.mpr ((B.thread_rim hi hj).le
    ((B.thread_rim (h.1 hi) (h.1 hj)).pull (B.tot h d))
    fun n => Subobject.push_le_iff_le_pull.mp (B.rad_forward (Row.stage_le h n.unop) d hi hj))

end Ledger

namespace Sound
variable [Fintype I] [LengthInf C] [LengthInf.Continuous C] [Replete C] [CountableAB4Star C]
variable {B : Ledger I p (Stop p) C} {c : ℝ} (s : Sound B c)
include s

lemma rim_thick (hd : Good P.active D)
    (hi : i ∈ P.active) (hj : j ∈ P.active)
    (hc : E.1.Compact) (ht : Thick X Y univ univ r E.1) :
    B.finish.ideal P D (seamCut i j E) ≤ B.rim P D i j X Y r :=
  (s.thread_ideal hd (.edge hi hj)).le (B.thread_rim hi hj) fun _ => B.thick hc ht

lemma rim_thin (hd : Good P.active D)
    (hi : i ∈ P.active) (hj : j ∈ P.active) (nij : i ≠ j)
    (hx : P.d i = X.event) (hy : P.d j = Y.event)
    (hc : E.1.Compact) (ht : Thin X Y univ r E.1) :
    B.rim P D i j X Y r ≤ B.finish.ideal P D (seamCut i j E) :=
  (B.thread_rim hi hj).le (s.thread_ideal hd (.edge hi hj))
    fun _ => s.thin hd hi hj nij (Tile.hull_on hx) isClosed_univ
      ((Tile.hull_on hy).inter .univ) hc ht

lemma finish_miss (hd : Good P.active D)
    (hi : i ∈ P.active) (hj : j ∈ P.active) (nij : i ≠ j)
    (hx : P.d i = X.event) (hy : P.d j = Y.event)
    (hc : E.1.Compact) (ht : Miss X.hull Y.hull E.1) :
    B.finish.ideal P D (seamCut i j E) = ⊤ :=
  (s.thread_ideal hd (.edge hi hj)).ext (Thread.top _)
    fun _ => s.miss hd hi hj nij X.closed_hull Y.closed_hull (Tile.hull_on hx) (Tile.hull_on hy) hc ht

lemma rim_mark (hd : Good P.active D)
    (hi : i ∈ P.active) (hj : j ∈ P.active) (nij : i ≠ j)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    B.rim P D i j X Y (a+b) ≤ B.finish.ideal P D (pin i (X.stop ha)) ⊔
      B.finish.ideal P D (pin j (Y.stop hb)) :=
  (B.thread_rim hi hj).le
    ((s.thread_ideal hd (.pin hi)).sup (s.thread_ideal hd (.pin hj)) (s.ft hd))
    fun _ => s.rad_mark hd hi hj nij ha hb

lemma rim_triangle (hd : Good P.active D)
    (hi : i ∈ P.active) (hj : j ∈ P.active) (hk : k ∈ P.active)
    (nij : i ≠ j) (nik : i ≠ k) (njk : j ≠ k)
    (hz : P.d k = Z.event) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    B.rim P D i j X Y (a+b) ≤ B.rim P D i k X Z a ⊔ B.rim P D j k Y Z b :=
  (B.thread_rim hi hj).le ((B.thread_rim hi hk).sup (B.thread_rim hj hk) (s.ft hd))
    fun _ => s.rad_triangle hd hi hj hk nij nik njk (Tile.hull_on hz) ha hb

lemma rim_pad (d : D ≤ D') (hd : Good P.active D)
    (hi : i ∈ P.active) (hj : j ∈ P.active) (hk : k ∈ P.active)
    (ht : 0 ≤ t) (h : D' = D + pad k t) :
    (B.rim P D i j X Y r).push (B.finish.up P d) = B.rim P D' i j X Y r :=
  ((B.thread_rim hi hj).push (s.ft hd) (B.tot le_rfl d)).ext (B.thread_rim hi hj)
    fun _ => s.rad_pad d hd hi hj hk ht h

omit [Fintype I] s in
private lemma off_level
    {C : Type u} [Category.{v} C]
    [HasCountableLimits C] [Abelian C] [SubobjectComplete C]
    {k : I}
    [Fintype I] [LengthInf C] [LengthInf.Continuous C] [Replete C] [CountableAB4Star C]
    {B : Ledger I p (Stop p) C} {c : ℝ} (s : Sound B c)
    (hk : k ∈ P.active)
    {f : Stop p} (hf : On f (P.d k).1ᶜ)
    (d : D ≤ D') (h : D = D' - (pin k f).1) (hd : Good P.active D') :
    Epi (B.up (P.stage n) d) := by
  cases h
  have : IsIso (B.up (P.stage n) d) :=
    s.iso_apart hd hk (hf.apart Row.stage_on disjoint_compl_left)
  infer_instance

lemma rim_off (hd : Good P.active D)
    (hi : i ∈ P.active) (hj : j ∈ P.active) (hk : k ∈ P.active)
    {f : Stop p} (hf : On f (P.d k).1ᶜ) :
    (B.rim P _ i j X Y r).push (B.finish.inc P D (pin k f)) = B.rim P D i j X Y r :=
  ((B.thread_rim hi hj).push (s.ft (hd.lower (.pin hk)))
    (B.tot le_rfl (sub_le_self D (pin k f).2))).ext (B.thread_rim hi hj) fun _ =>
      s.rad_onto le_rfl (sub_le_self D (pin k f).2) hd hi hj fun _ he =>
        s.off_level hk hf _ (sub_right_comm ..) (hd.lower he)

theorem finish_radial (h : Wake i P Q) (hj : j ∈ P.active) (hd : Good P.active D)
    (hr : 0 < r) (hx : Q.d i = X.event) (hy : P.d j = Y.event)
    (hw : wid D i = r * X.cost) :
    Interpolates (B.finish.res h.le D) (B.rim Q D i j X Y r) := by
  have t := B.thread_rim (X := X) (Y := Y) (D := D) (r := r) h.mem (h.le.1 hj)
  constructor
  · refine (t.pull (B.tot h.le le_rfl)).bot_of_late ?_
    rintro ⟨n⟩
    have hu : On (stake X Y r ((P.stage n).d j)) (Q.d i).1 := by rw [hx]; exact stake_on
    obtain ⟨m,nm,hs⟩ := Row.deep hu n
    have k := (h.stage n).set ((Q.stage m).d i)
    have cmp : Q.stage m ≤ (Q.stage n).set i ((Q.stage m).d i) := by
      refine ⟨Subset.rfl,fun {l} hl => ?_⟩
      by_cases e : l=i
      · simp [e]
      · rw [Row.set_ne e]; exact (Q.step nm).depth hl
    have v := s.radial_deep k hj hd hr (by rw [Row.set_d]; exact Tile.event_on hx)
      (Tile.hull_on hy) hw (by rwa [Row.set_d])
    refine ⟨op m, (homOfLE nm).op, ?_⟩
    change (B.rad (Q.stage m) D i j X Y r).pull (B.res (h.stage m).le D) ≤
      kernelSubobject (B.res (P.step nm).le D)
    rw [← Subobject.pull_bot, ← v.injects, ← Subobject.pull_comp, ← B.res_trans,
      B.res_trans (h.stage m).le cmp, Subobject.pull_comp]
    exact Subobject.pull_mono _ (Subobject.push_le_iff_le_pull.mp
      (B.rad_forward cmp le_rfl h.mem (h.le.1 hj)))
  · exact (Thread.top _).le ((s.thread_image hd h.le le_rfl).sup t (s.ft (hd.move h.le)))
      fun n => s.radial_cover (h.stage n.unop) hj hd hr (Tile.event_on hx) (Tile.hull_on hy) hw

/-- Rewriting preserves kernels not involving the new leaf. -/
theorem rim_lift (h : Wake i P Q) (hj : j ∈ P.active) (hd : Good P.active D)
    (hr : 0 < r) (hx : Q.d i = X.event) (hy : P.d j = Y.event)
    (hw : wid D i = r * X.cost) {l : I} {Z' : Tile p W}
    (hk : k ∈ P.active) (hl : l ∈ P.active) :
    B.rim Q D k l Z Z' t ≤ (B.rim P D k l Z Z' t).push (B.finish.res h.le D) ⊔ B.rim Q D i j X Y r :=
  (B.thread_rim (h.le.1 hk) (h.le.1 hl)).le
    (((B.thread_rim hk hl).push (s.ft hd) (B.tot h.le le_rfl)).sup
      (B.thread_rim h.mem (h.le.1 hj)) (s.ft (hd.move h.le)))
    fun n => s.lift_radial (h.stage n.unop) hj hd hr (Tile.event_on hx) (Tile.hull_on hy) hw hk hl

/-- Completeness with respect to the filtration by sums of high mark ideals. -/
theorem finish_fill (hd : Good P.active D) (ha : ∀ i, i ∈ P.active)
    (x : I → Tile p W) (hx : ∀ i, P.d i = (x i).event) :
    Subobject.Fill (fun n : ℕ => ⨆ i, B.finish.ideal P D (pin i ((x i).stop n.cast_nonneg))) := by
  let e (i : I) (n : ℕ) := pin i ((x i).stop n.cast_nonneg)
  have he i n : Internal P.active (e i n) := .pin (ha i)
  refine Thread.fill (fun n => Thread.iSup (s.ft hd) (fun i => s.thread_ideal hd (he i n))) ?_
  rintro ⟨m⟩
  change Subobject.Fill (fun n => ⨆ i, B.ideal (P.stage m) D (e i n))
  choose r hr using fun i => Tile.exists_stop (Tile.event_on (n := m) (hx i))
  refine fill_of_bot (fun _ _ h => iSup_mono fun i =>
    B.anti (pin_mono ((x i).stop_mono (Nat.cast_le.mpr h)))) (Finset.univ.sup r)
    (le_bot_iff.mp (iSup_le fun i => (s.killed hd (ha i) ?_).le))
  exact pin_mono ((hr i).trans ((x i).stop_mono
    (Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ i)))))

end Sound
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
