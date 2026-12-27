module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Logbook
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.Hom.ClosingNatural
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.New

/-! # Closing at finite primes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.OpenPort
open Depth P2 P3.Vol Log Wide Shore Laurent

local notation "Places" => Place ℚ

section
variable {P : Probe} [P.Saturated] {W : Lat P} {A B : Ocean W}
    {s t : Finset Places} {a b a' b' : Pole Places} {k k' : Places → ℤ}

abbrev litClose (A : Ocean W) (hs : arch ∈ s) (e : Closing s t a b k) :
    litY A t b (e.sub hs) ⟶ litY A s a hs :=
  (lit W).map (A.closeY hs e)

@[reassoc]
lemma litY_close (hs : arch ∈ s) (e : Closing s t a b k) (e' : Closing s t a' b' k')
    {f : A ⟶ B} (h : f.AllowsOff s a a') :
    litYMap t b b' (e.sub hs) f ≫ litClose B hs e' =
    litClose A hs e ≫ litYMap s a a' hs f := by
  unfold litYMap litClose
  rw [← Functor.map_comp,← Functor.map_comp,Atlantic.Hom.actY_closeY hs e e' h]

end

section
variable {R : Realization} {X Y : Shore R} {f : X ⟶ Y}
    {s t : Finset Places} {a b a' b' : Pole Places} {k k' : Places → ℤ}

abbrev archClose (X : Shore R) (hs : arch ∈ s) (e : Closing s t a b k) :
    archY X t b (e.sub hs) ⟶ archY X s a hs :=
  litClose (X.sea 0) hs e

variable (hs : arch ∈ s) (e : Closing s t a b k)

@[reassoc]
lemma rise_close {r : ℝ} (X : Shore R) (hr : 0 ≤ r) :
    archClose X hs e ≫ riseY X s a hs hr =
    riseY X t b (e.sub hs) hr ≫ litClose (X.sea r) hs e :=
  (litY_close hs e e (rise_off X hr)).symm

@[reassoc]
lemma archY_close (e' : Closing s t a' b' k') (h : f.Free s a a') :
    archYMap t b b' (e.sub hs) f ≫ archClose Y hs e' =
    archClose X hs e ≫ archYMap s a a' hs f := by
  by_cases y : Good Y
  swap
  · rw [archY_bad _ _ _ _ y,archY_bad _ _ _ _ y]; simp
  obtain ⟨r,hr,m,q⟩ := f.reaches_nonneg 0
  have := y.isoY r hr s hs a'
  rw [← cancel_mono (riseY Y s a' hs hr),Category.assoc,Category.assoc,
    rise_close,archY_rule'_assoc _ _ _ _ y hr q,archY_rule' _ _ _ _ y hr q]
  exact litY_close hs e e' (h.atRep q)

end


/-! ## Simultaneous closing -/

open P5.Delta

variable {S T : Finset Nat.Primes}

lemma closing_of (e : S ⊆ T) : Closing (opens S) (opens T) 0 0 0 :=
  ⟨opens_mono e,fun _ _ => rfl,by simp⟩

abbrev opened (q : New S T) : opens T :=
  ⟨.finite q.p,(finite_mem_opens _).mpr q.mem⟩

@[instance_reducible]
def newEquiv (S T) : New S T ≃ Closings (opens S) (opens T) :=
  Equiv.ofBijective
    (fun q => ⟨.finite q.p,(opened q).property,
      fun h => q.notMem ((finite_mem_opens _).mp h)⟩)
    (by
      constructor
      · intro q q' e
        exact New.ext (Place.finite.inj (congrArg Subtype.val e))
      rintro ⟨v,a,b⟩
      cases v with
      | infinite => exact (b (arch_mem_opens S)).elim
      | finite p =>
        simp at a b
        exact ⟨⟨p,a,b⟩,rfl⟩)

namespace Cove
variable {B : Basin} (c : Cove B)

@[instance_reducible] def enlarge (e : c.S ⊆ T) : Cove B :=
  { c with S := T,
           spaced := c.spaced.subset e,
           guarded := c.guarded.subset e,
           allowed m := (c.allowed m).subset e }

abbrev pondOpen (e : c.S ⊆ T) (Y : Entries c.S) : c.Systems (StaticCat B.R) :=
  (c.enlarge e).pondY (enlarging e Y)

abbrev pmOpen (e : c.S ⊆ T) (Y : Entries c.S) : c.Systems (WetCat B.R) :=
  (c.enlarge e).pmY (enlarging e Y)

abbrev pondOpenCoeff (e : c.S ⊆ T) {Y Z : Entries c.S} (f : Y ⟶ Z) :
    c.pondOpen e Y ⟶ c.pondOpen e Z :=
  (c.enlarge e).pondYCoeff (enlargingHom e f)

abbrev pmOpenCoeff (e : c.S ⊆ T) {Y Z : Entries c.S} (f : Y ⟶ Z) :
    c.pmOpen e Y ⟶ c.pmOpen e Z :=
  (c.enlarge e).pmYCoeff (enlargingHom e f)

section
variable (e : c.S ⊆ T) (Y : Entries c.S)

@[instance_reducible]
def pondClose : c.pondOpen e Y ⟶ c.pondY Y where
  app a := archClose ((c.bare Y.obj).obj a) (arch_mem_opens c.S) (closing_of e)
  naturality d := by
    unfold pondOpen
    rw [pondY_step, pondY_step]
    refine archY_close _ (closing_of e) (closing_of e)
      (f := (c.bare Y.obj).step d) ?_
    rw [← c.bound_step Y d]
    exact ((c.bound Y).step d).mem.free

@[reassoc]
lemma pondClose_natural {Y Z : Entries c.S} (f : Y ⟶ Z) :
    c.pondOpenCoeff e f ≫ c.pondClose e Z =
    c.pondClose e Y ≫ c.pondYCoeff f :=
  Pond.hom_ext fun a =>
    archY_close (arch_mem_opens c.S) (closing_of e) (closing_of e)
      (((c.bounds.map f).app a).mem.free)

lemma keepOpen : (c.pondOpen e Y).KeepsTime :=
  (c.enlarge e).keepY (enlarging e Y)

@[instance_reducible]
def pmClose : c.pmOpen e Y ⟶ c.pmY Y :=
  (c.keepOpen e Y).twistMap (c.keepY Y) (c.pondClose e Y)

@[reassoc]
lemma pmClose_natural {Y Z : Entries c.S} (f : Y ⟶ Z) :
    c.pmOpenCoeff e f ≫ c.pmClose e Z =
    c.pmClose e Y ≫ c.pmYCoeff f :=
  Pond.KeepsTime.twistMap_square (c.keepOpen e Y) (c.keepOpen e Z) (c.keepY Y) (c.keepY Z)
    (c.pondClose_natural e f)

end

variable (e : c.S ⊆ T) (q : New c.S T) (Y : Entries c.S)

abbrev pondHere :
    c.pondL Y.obj (.finite q.p) ⟶ c.pondOpen e Y :=
  (c.enlarge e).pondProj (enlarging e Y) (opened q)

@[reassoc]
lemma pondHere_natural {Y Z : Entries c.S} (f : Y ⟶ Z) :
    c.pondLCoeff (.finite q.p) f.hom ≫ c.pondHere e q Z =
    c.pondHere e q Y ≫ c.pondOpenCoeff e f :=
  (c.enlarge e).pondProj_natural (opened q) (enlargingHom e f)

def pondIntro : c.pondK q.notMem Y ⟶ c.pondOpen e Y :=
  c.pondKIn q.notMem Y ≫ c.pondHere e q Y

@[reassoc]
lemma pondIntro_natural {Y Z : Entries c.S} (f : Y ⟶ Z) :
    (c.pondKs q.notMem).map f ≫ c.pondIntro e q Z =
    c.pondIntro e q Y ≫ c.pondOpenCoeff e f := by
  unfold pondIntro
  rw [pondKIn_natural_assoc,Category.assoc,pondHere_natural]

@[instance_reducible]
def pmIntro : c.pmK q.notMem Y ⟶ c.pmOpen e Y :=
  (c.keepK q.notMem Y).twistMap (c.keepOpen e Y) (c.pondIntro e q Y)

@[reassoc]
lemma pmIntro_natural {Y Z : Entries c.S} (f : Y ⟶ Z) :
    c.pmKCoeff q.notMem f ≫ c.pmIntro e q Z =
    c.pmIntro e q Y ≫ c.pmOpenCoeff e f :=
  Pond.KeepsTime.twistMap_square (c.keepK q.notMem Y) (c.keepK q.notMem Z)
    (c.keepOpen e Y) (c.keepOpen e Z)
    (c.pondIntro_natural e q f)

end Cove
end BSD.P4.OpenPort

/-!
# Rise on the tail

Positive-slope lower bounds at all steps, slope determined
  by the least advance.
Needed for renewal in the good-place comparison.
-/

namespace BSD.P4
open P3.Stars Depth Wide Shore

namespace OpenPort.Cove
variable {B : Basin} (c : Cove B) {a b : c.Test}

abbrev star (a : c.Test) := (B.rock (c.bay a)).star

private lemma speed (e : c.Step a b) :
    let w := (c.star a).connector (c.star b)
    w.lo = e.lo ∧ w.hi = e.hi := by
  dsimp only
  by_cases h : (c.star a).root = (c.star b).root
  · rw [Aster.connector_same h,e.lo_same h,e.hi_same h,Spoke.lo_zero,Spoke.hi_zero]
    exact ⟨rfl,rfl⟩
  rw [Aster.connector_move h]
  have t : ((c.star b).spoke (c.star a).root).times = e.advances := by
    rw [e.advances_move h]
    ext x
    change (∃ _ : P2.GQ, 0 < b.wind a.center x) ↔ b.wind a.center x ≠ 0
    exact ⟨fun h => h.choose_spec.ne',fun h => ⟨1,((b.wind a.center).nonneg _).lt_of_ne h.symm⟩⟩
  exact ⟨congrArg sInf t,congrArg sSup t⟩

private lemma lower (w : Spoke) (h : w.lo ≤ w.hi) (Y : Primary)
    (v : Place ℚ) (x : ℝ) (hx : 0 ≤ x) :
    Real.exp w.lo * x - (w.overhead v + w.cost Y v) ≤
      ((w.primaryFee Y) v).edge x := by
  have a := w.primaryFee_le Y v (-x)
  rw [max_eq_left (mul_le_mul_of_nonpos_right (Real.exp_le_exp.mpr h)
    (neg_nonpos.mpr hx))] at a
  unfold Toll.edge
  linarith

variable {p : Nat.Primes}

private def charge (p : Nat.Primes) (Y : Primary) (s : Spoke) : ℝ :=
  s.overhead (.finite p) + s.cost Y (.finite p)

private def toll (p : Nat.Primes) (Y : Primary) (w : Window) : ℝ :=
  charge p Y (fun _ => w)

private lemma step_rise (hp : p ∉ c.S) (Y : Primary) (e : c.Step a b)
    (x : ℝ) (hx : 0 ≤ x) :
    ((c.bare Y).step e).Allows p x
      (if a.center = b.center then x
        else Real.exp e.lo * x - toll p Y (b.wind a.center)) := by
  have short := c.shortAt_of_out hp b
  cases e with
  | arr h =>
    let w := (c.star a).connector (c.star b)
    have s := c.speed (.arr h)
    have hw : w.lo ≤ w.hi := s.1.trans_le ((Pond.Step.lo_le_hi _).trans_eq s.2.symm)
    refine ((B.rock_valid (c.bay a)).allows_ferry (B.rock_valid (c.bay b))
      (B.rock_via h) Y p x).mono le_rfl (le_trans ?_ (lower w hw Y _ x hx))
    split
    · rename_i h
      dsimp only [w]
      rw [Aster.connector_same h]
      simp
    · rename_i h
      rw [← s.1]
      dsimp only [w]
      rw [Aster.connector_move h]
      exact le_rfl
  | cut s hs =>
    rw [ite_eq_left rfl]
    exact c.bareCut_allows Y short s x
  | inv s h =>
    rw [ite_eq_left h.center.symm]
    exact (B.rock_valid _).allows_unclip _ Y (B.rock_clip (h.incl c.domain_le)) short x
  | remove m j r h =>
    rw [ite_eq_left h.center]
    apply (B.fits_cRemove (c.paddle m) Y (h.incl c.domain_le)).carry_allows
    have z : B.fare (c.paddle m) (c.bay b) (c.bay a) j r (.finite p) = 0 :=
      Finsupp.single_eq_of_ne (fun eq => hp (c.allowed m p eq.symm))
    rw [z,sub_zero]

/-- Uniform loss in depth push given a finite palette of moving connectors;
no loss at fixed center. -/
lemma pmK_rise (hp : p ∉ c.S) (Y : Entries c.S) {W : Set Window} (hw : W.Finite) :
    let X := c.pmK hp Y
    ∃ q : ℝ, 0 ≤ q ∧ ∀ {a b} (e : c.Step a b),
      (a.center ≠ b.center → b.wind a.center ∈ W) →
      ∀ i j, (X.step e).mat i j ≠ 0 →
        Real.exp e.lo * (X.obj a).d j ≤ (X.obj b).d i +
          (if a.center = b.center then 0 else q) := by
  intro X
  obtain ⟨q,hq⟩ := (hw.image (toll p Y.obj)).bddAbove
  refine ⟨max 0 (q+1), le_max_left .., fun {a b} e he i j hij => ?_⟩
  let x := (X.obj a).d j
  have hx : 0 ≤ (x : ℝ) := Int.cast_nonneg (c.pmK_nonneg hp Y a j)
  have h := c.step_rise hp Y.obj e x hx
  by_cases k : a.center = b.center
  · rw [ite_eq_left k] at h ⊢
    rw [add_zero,e.lo_same k,Real.exp_zero,one_mul]
    exact Int.cast_le.mpr ((c.pmK_allows hp Y h) hij le_rfl)
  rw [ite_eq_right k] at h ⊢
  have w := hq (Set.mem_image_of_mem _ (he k))
  have low : (⌊Real.exp e.lo * x - q⌋ : ℝ) ≤ _ :=
    (Int.floor_le _).trans (sub_le_sub_left w _)
  have g := (c.pmK_allows hp Y (h.mono le_rfl low)) hij le_rfl
  calc
    _ ≤ ⌊Real.exp e.lo * x - q⌋ + (q+1) := by
      change Real.exp e.lo * x ≤ _
      linarith [Int.lt_floor_add_one (Real.exp e.lo * x - q)]
    _ ≤ _ := add_le_add (Int.cast_le.mpr g) (le_max_right ..)

end OpenPort.Cove

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
