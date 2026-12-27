module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Antenna.Horn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Sill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Tune
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Bill

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# Long receptions over one bead

Set up log budget and width `2k` varying over a tail; precision a positive multiple
of `k`. This is light; exponential decay in the soft estimate will be exponential
in the weight sense of the specification. Conclude a taper estimate via pin transmission.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Libra.Dims
open _root_.CategoryTheory CategoryTheory Laurent Ports

lemma congr {P : Plaza} {L : Alphabet P} {B : Board L ℝ}
    {m : ℕ} {A : Set.Ici m → B.C} {D : B.C}
    {e f : ∀ k, A k ⟶ D} (h : Dims e) (hh : ∀ i, e i = f i) : Dims f :=
  funext hh ▸ h

end BSDSpec.Libra.Dims

namespace BSD.P5.Libra

set_option autoImplicit false
open _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log P2 P3 P3.Vol P4 P4.WX P4.Spec P4.Bead
open BSDSpec.Ports BSDSpec.Libra Antenna
open WX.Radio (ear)

variable {C : Context} (B : Bead C)

abbrev logLag {m : ℕ} (i : Set.Ici m) : ℝ := lg i.val

/-- The long reception window. -/
abbrev sched (m : ℕ) : WX C :=
  (hub C).pull (fun _ : Set.Ici m => B.x) (.basic logLag)

instance (m : ℕ) : Nonempty (sched B m).α :=
  inferInstanceAs (Nonempty (Set.Ici m))

variable (m : ℕ)

abbrev dp : (sched B m).Depth :=
  ⟨fun i => i.val,(sched B m).b.v_lin⟩

abbrev twice : (sched B m).Depth :=
  ⟨fun i => (↑(2 * i.val) : ℝ), by
    show ExpLin _ _
    push_cast
    exact (ExpLin.const ..).mul (dp B m).expLin⟩

abbrev antenna : Antenna (sched B m) where
  light := Budget.light_basic ..
  one := show Nat.card Unit = 1 by simp
  x := ()
  s := B.toSpec
  k := dp B m
  a := (P4.Places.const _ dyad).single (twice B m)
  nonneg i := width_nonneg _
  sky := Ctrl.ext (funext fun _ => width_arch _)

def rate := (B.beamCost C)⁻¹

lemma rate_pos : 0 < rate B :=
  inv_pos.mpr (B.beamCost_pos _)

abbrev precision (i : Set.Ici m) : ℝ := rate B * i.val

lemma radiant : (sched B m).Radiant (precision B m) :=
  ⟨(antenna B m).light, fun i => mul_nonneg (rate_pos B).le (by positivity),
    (ExpLin.const ..).mul (dp B m).expLin⟩

lemma long_enough (i) :
    (antenna B m).s.beamCost C * precision B m i ≤ (antenna B m).k i :=
  (mul_inv_cancel_left₀ (B.beamCost_pos C).ne' _).le

abbrev Late (Y : Primary) :=
  ∀ i : Set.Ici m, (staff B Y).N ≤ 2 * i.val

variable {m B} {X Y : Primary}

lemma tall (h : Late B m Y) :
    (antenna B m).High Y :=
  fun i => (sill B).high_hi _ (h i)

lemma roomy (h : Late B m Y) : (antenna B m).Room Y := by
  let u := antenna B m
  refine ⟨fun i => Nat.cast_nonneg _, ?_⟩
  intro i
  have e := (sched B m).north.set_eq u.a (-u.k)
  rw [u.sky, sub_zero, P4.Places.single_neg, ← sub_eq_add_neg] at e
  rw [← e]
  exact ((sill B).hi_far _ (h i)).half

section Fix
variable (hx : Late B m X) (hy : Late B m Y)

local notation "u" => antenna B m

lemma cheap
    (f : (u).page (tall hx) ⟶ (u).page (tall hy)) :
    (board C ℝ).Weigh logLag (fun _ => 0) (fun i => (dust C (f.raw i)).arch) := by
  let W := sched B m
  let g := W.toReal.map ((Glass.rat C.R).pushVP W |>.map f)
  have h := (VP.good_iff_concrete
    (W.toReal_concrete ((u).concrete (tall hx)))
    (W.toReal_concrete ((u).concrete (tall hy))) _).mp g.good
  apply (weigh_iff C).mpr
  show Weight _ _ (fun i => (Ban.evalEnd _).map (g.raw i))
  exact Ban.scaledWeight_evalRaw h.col h.row h.tame

/-- Pointwise pulse insertion on one page. -/
abbrev Broadcast (x : X.obj.ι) (y : Y.obj.ι) (φ : LocallyConstant ArchSector ℤ)
    (i : Set.Ici m)
    (f : ((staff B X).hi (hx i)).Map ((staff B Y).hi (hy i))) :=
  ∀ j : Y.obj.ι, f.arch ≫ (ear C).map ((u).pulse (tall hy) j i).real =
    if j = y then
      (ear C).map ((u).pulse (tall hx) x i).real ≫
        (ear C).map (((u).screen φ).raw i).real
    else 0

end Fix

section Ports
variable (B)

/-- Arch reading through a leg coordinate. -/
abbrev reading (Y : Primary) {τ} (r : (B.D Y τ).real ⟶ (B.S τ).real) (n : ℕ) :=
  (ear C).map ((B.bill Y τ (width n)).toReal ≫ r)

variable {B}

lemma mass_light (B : Bead C) {τ : ℕ} (hd : τ = 1 ∨ τ = 2) (z : ℂ) :
    Weight logLag 0 (fun _ : Set.Ici m => (ear C).map (B.cMass z τ)) := by
  have h : Weight 0 0 (fun x => (ear C).map ((B.toSpec.on C x).cMass z τ)) := by
    have h := (shows_cMass C B.toSpec z hd).good
    exact Ban.scaledWeight_evalRaw h.col h.row h.tame
  exact (h.reindex fun _ => B.x).mono (.const ..)

end Ports

open Limits

section Sweep
variable {test : ArchTest (staff B X) (staff B Y)}

/-- Carry through the finite Betti row sum. -/
lemma attenuation {P : Probe.{0}} [P.Saturated] {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Set.Ici m → Ban ℝ P} {F : Ban ℝ P} {δ : Set.Ici m → ℝ}
    (y : ι) (a : ι → ∀ i, A i ⟶ F) (b : ∀ i, A i ⟶ F) (c : ι → (F ⟶ F))
    (hab : ∀ j, Weight logLag δ (fun i => a j i - if j = y then b i else 0))
    (hc : ∀ j, Weight logLag 0 (fun _ : Set.Ici m => c j)) :
    Weight logLag δ (fun i => (∑ j, a j i ≫ c j) - b i ≫ c y) := by
  let e j i := (a j i - if j = y then b i else 0) ≫ c j
  have h (s : Finset ι) : Weight logLag δ (fun i => ∑ j ∈ s, e j i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact .zero
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact ((hab j).comp (hc j) |>.of_le fun _ => by simp).add ih
  refine (h Finset.univ).congr fun i => ?_
  simp [e, Preadditive.sub_comp, Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single y]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

variable (t : Taper test)

local notation "u" => antenna B t.m

/-- Taper cost for a complex mixture of Betti rows at either thickness. -/
lemma sweep {τ : ℕ} (hd : τ = 1 ∨ τ = 2)
    (x : X.obj.ι) (y : Y.obj.ι) (p : Y.obj.ι → ℂ)
    (φ : LocallyConstant ArchSector ℤ)
    (pulse : ∀ i, Broadcast t.hx t.hy x y φ i (t.f i)) :
    Dims (B := board C ℝ) (fun i : Set.Ici t.m =>
      Sub.sub ((t.f i).arch ≫ reading B Y (B.cRow Y p τ) (2*i.val))
      (reading B X (B.psi X x 2) (2*i.val) ≫
        (ear C).map (B.scope φ 2 ≫ narrow B hd ≫ B.cMass (p y) τ))) := by
  let first i := (t.f i).arch
  let a j i := first i ≫ (ear C).map ((B.bill Y τ (width (2*i.val))).toReal ≫ B.psi Y j τ)
  let b i : ((staff B X).hi (t.hx i)).arch ⟶ (ear C).obj (B.S τ).real :=
    (ear C).map ((B.bill X 2 (width (2*i.val))).toReal ≫ B.psi X x 2 ≫ B.scope φ 2 ≫ narrow B hd)
  let c j := (ear C).map (B.cMass (p j) τ)
  have hh j : Weight logLag (-precision B t.m)
      (fun i => a j i - if j = y then b i else 0) := by
    let f i := if j = y then 𝟙 (((staff B X).hi (t.hx i)).arch) else 0
    refine ((u).fade (tall t.hx) (tall t.hy) (radiant B t.m) (long_enough B t.m) hd
      x j φ f first ?_ ((weigh_iff C).mp t.tame) ?_).congr ?_
    · dsimp [f]
      split
      · exact .id
      · exact .zero
    · intro i
      refine (pulse i j).trans ?_
      dsimp [f]
      split
      · exact (Category.id_comp ..).symm
      · exact (zero_comp ..).symm
    · intro i
      change a j i - f i ≫ b i = _
      by_cases h : j = y <;> simp [f,h]
  have k := attenuation y a b c hh (fun j => mass_light B hd (p j))
  refine ⟨rate B,rate_pos B,(weigh_iff C).mpr (k.congr fun i => ?_)⟩
  unfold reading
  refine congrArg₂ Sub.sub ?_ ?_
  · rw [cRow, Preadditive.comp_sum, Functor.map_sum]
    refine Eq.trans ?_ (Preadditive.comp_sum ..).symm
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold a first c
    erw [Category.assoc, ← Functor.map_comp, Category.assoc]
  · unfold b c
    erw [← Functor.map_comp, ← Functor.map_comp]
    simp only [Category.assoc]

end Sweep

end BSD.P5.Libra

end OAI.NumberTheory.BirchSwinnertonDyer
