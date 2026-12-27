module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Vessel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Program.Warm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.ShiftRaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.UL
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Fold


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open CAT H2 _root_.Filter Filter Set Function
open scoped Topology

section
universe u
variable (X : Type u) [Lattice X] [Zero X] [Shifted X] [MetricSpace X]

private structure Finish where
  Y : Type u
  [lattice : Lattice Y]
  [zero : Zero Y]
  [shifted : Shifted Y]
  [metric : MetricSpace Y]
  [based : Based Y]
  [loose : Loose Y]
  [tight : Tight Y]
  [complete : CompleteSpace Y]
  mass_eq : mass Y = mass X
  incl : X → Y
  izero : incl 0 = 0
  isup (x y) : incl (x ⊔ y) = incl x ⊔ incl y
  iinf (x y) : incl (x ⊓ y) = incl x ⊓ incl y
  ishift (t x) : incl (shift t x) = shift t (incl x)
  ivol (x) : vol (incl x) = vol x
  dense : DenseRange incl

variable [Loose X] [Tight X]
variable {Z : Type u} [Lattice Z] [Zero Z] [Shifted Z] [MetricSpace Z] [Loose Z] [Based Z]
  [CompleteSpace Z]

private theorem finishOfMap (f : X → Z) (cf : Continuous f) (mz : mass Z = mass X)
    (z : f 0 = 0) (sup : ∀ x y, f (x ⊔ y) = f x ⊔ f y) (inf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (sh : ∀ t x, f (shift t x) = shift t (f x)) (v : ∀ x, vol (f x) = vol x) :
    Nonempty (Finish X) := by
  let s := closure (range f)
  let : Lattice s := Subtype.lattice
    (fun _ _ a b => map_mem_closure₂ continuous_sup a b <| by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨_, sup x y⟩)
    (fun _ _ a b => map_mem_closure₂ continuous_inf a b <| by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨_, inf x y⟩)
  let : Zero s := ⟨⟨0, subset_closure ⟨_, z⟩⟩⟩
  have shs (t) : MapsTo (shift t) s s := by
    apply MapsTo.closure _ (by fun_prop)
    rintro _ ⟨x, rfl⟩; exact ⟨_, sh t x⟩
  let : Shifted s :=
    { mass := mass Z
      vol := fun x => vol x.1
      shift := fun t x => ⟨_, shs t x.2⟩
      mass_nonneg := mass_nonneg
      vol_mono := fun _ _ h => vol_mono h
      vol_modular := fun x y => vol_modular x.1 y.1
      shift_zero := fun x => Subtype.ext (shift_zero x.1)
      shift_shift := fun t u x => Subtype.ext (shift_shift t u x.1)
      vol_shift := fun t x => vol_shift t x.1
      shift_mono := fun h k => show (_ : Z) ≤ _ from shift_mono h k }
  have : Based s := ⟨vol_zero (X := Z)⟩
  have : Loose s := ⟨fun x y u a => dist_sq_sort x.1 y.1 u.1 a.1,
    fun t x y => dist_sq_shift t x.1 y.1⟩
  let i (x : X) : s := ⟨_, subset_closure (mem_range_self (f:=f) x)⟩
  have mi : Monotone i :=
    fun x y h => show f x ≤ f y from by
      simpa [sup_eq_right.mpr h] using ((sup x y).symm.le.trans' le_sup_left)
  have shi (t x) : i (shift t x) = shift t (i x) := Subtype.ext (sh t x)
  have d : DenseRange i := by
    intro x
    rw [closure_subtype, ← range_comp]; exact x.2
  have : Tight s := ⟨d.induction_on₂ isClosed_near
    fun x y => (near x y).map i (cf.subtype_mk _) mi shi⟩
  have : CompleteSpace s := isClosed_closure.completeSpace_coe
  exact ⟨⟨s, mz, i, Subtype.ext z, fun x y => Subtype.ext (sup x y),
    fun x y => Subtype.ext (inf x y), shi, v, d⟩⟩

private theorem finish [Based X] : Nonempty (Finish X) := by
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  let Z := UL l (0 : ℕ → X)
  have : CompleteSpace Z := UL.complete ⟨id, tendsto_id.mono_left (Ultrafilter.of_le _)⟩
  have : MassConv l (fun _ => X) := ⟨_, tendsto_const_nhds⟩
  let f (x : X) : Z := UL.mk _ _ (fun _ => x)
  have r (x) : UL.Rep (f x) (fun _ => x) :=
    UL.Bd.rep ⟨_, Eventually.of_forall fun _ => le_rfl (a := dist x 0)⟩
  have h : Isometry f := Isometry.of_dist_eq fun x y =>
    tendsto_nhds_unique ((r x).dist_lim (r y)) tendsto_const_nhds
  exact finishOfMap X f h.continuous
    (tendsto_nhds_unique (UL.mass_lim _) tendsto_const_nhds) rfl
    (fun x y => ((r x).sup (r y)).mk)
    (fun x y => ((r x).inf (r y)).mk)
    (fun t x => ((r x).shift t).mk)
    (fun x => tendsto_nhds_unique (r x).vol_lim_based tendsto_const_nhds)
end

variable {A : Slot} [Live A] {e : Env}

private structure Legal where
  P : Program e A → Prop
  zero : P 0
  warm {x} : P x → x.Warm
  sup {x y} : P x → P y → P (x ⊔ y)
  inf {x y} : P x → P y → P (x ⊓ y)
  sh {x} : P x → ∀ t, P (x.shift t)

namespace Legal
open Program

variable (L : Legal (A := A) (e := e)) {x y : Program e A}

private def rel : Setoid (Subtype L.P) where
  r x y := Same A.own x.1 y.1
  iseqv := ⟨fun x => .refl (L.warm x.2).pp, Same.symm, Same.trans⟩

private def X := Quotient L.rel

local instance : Lattice (Subtype L.P) := Subtype.lattice (fun _ _ => L.sup) (fun _ _ => L.inf)

private def mkq : Subtype L.P → L.X := Quotient.mk _

local instance : Zero L.X := ⟨L.mkq ⟨_, L.zero⟩⟩

local instance : Max L.X := ⟨Quotient.map₂ (· ⊔ ·) fun _ _ h _ _ => Same.sup h⟩
local instance : Min L.X := ⟨Quotient.map₂ (· ⊓ ·) fun _ _ h _ _ => Same.inf h⟩

local instance : Lattice L.X := Lattice.mk'
  (Quotient.ind₂ fun a b => congrArg L.mkq (sup_comm a b))
  (Quotient.ind fun a => Quotient.ind₂ fun b c => congrArg L.mkq (sup_assoc a b c))
  (Quotient.ind₂ fun a b => congrArg L.mkq (inf_comm a b))
  (Quotient.ind fun a => Quotient.ind₂ fun b c => congrArg L.mkq (inf_assoc a b c))
  (Quotient.ind₂ fun a b => congrArg L.mkq (sup_inf_self (a:=a) (b:=b)))
  (Quotient.ind₂ fun a b => congrArg L.mkq (inf_sup_self (a:=a) (b:=b)))

private theorem surj : Surjective L.mkq := Quotient.mk_surjective

private theorem monotone : Monotone L.mkq :=
  fun _ _ h => sup_eq_right.mp (congrArg L.mkq (sup_eq_right.mpr h))

private theorem le_lift {a b : L.X} (h : a ≤ b) :
    ∃ x y, x ≤ y ∧ L.mkq x = a ∧ L.mkq y = b := by
  obtain ⟨x, rfl⟩ := L.surj a
  obtain ⟨y, rfl⟩ := L.surj b
  exact ⟨x, x ⊔ y, le_sup_left, rfl, sup_eq_right.mpr h⟩

private def vq : L.X → ℝ :=
  Quotient.lift (fun x => (x.1.v A.own).std) fun _ _ h => congrArg _ (Same.v h)

private def liftShift (t : ℝ) (x : Subtype L.P) : Subtype L.P := ⟨_, L.sh x.2 t⟩

private def sq (t : ℝ) : L.X → L.X :=
  Quotient.map (L.liftShift t) fun _ _ h => Same.shift h t

private theorem cash_v (x) : e.cash (L.vq (L.mkq x)) = x.1.v A.own :=
  (L.warm x.2).finite.cash_std

private theorem strict : StrictMono L.vq := by
  intro a b h
  obtain ⟨x, y, l, rfl, rfl⟩ := L.le_lift h.le
  rw [← e.cash_lt, cash_v, cash_v]
  exact lt_of_le_of_ne (v_mono (L.warm x.2).pp (L.warm y.2).pp l)
    fun k => h.ne (Quotient.sound (Same.of_le (L.warm x.2).pp (L.warm y.2).pp l k))

local instance : Shifted L.X where
  mass := 1
  mass_nonneg := zero_le_one
  vol := L.vq
  shift := L.sq
  vol_mono := L.strict.monotone
  vol_modular a b := by
    obtain ⟨x, rfl⟩ := L.surj a
    obtain ⟨y, rfl⟩ := L.surj b
    change L.vq (L.mkq (x ⊓ y)) + L.vq (L.mkq (x ⊔ y)) = _
    apply e.cash_inj.mp
    simp only [map_add, cash_v]
    exact v_inf_sup (L.warm x.2).pp (L.warm y.2).pp
  shift_zero := Quotient.ind fun x => congrArg L.mkq
    (show L.liftShift 0 x = x from Subtype.ext (by simp [liftShift]))
  shift_shift s t := Quotient.ind fun x => congrArg L.mkq
    (show L.liftShift s (L.liftShift t x) = L.liftShift (s+t) x from
      Subtype.ext (shift_add x.1 s t))
  vol_shift t a := by
    obtain ⟨x, rfl⟩ := L.surj a
    change L.vq (L.mkq (L.liftShift t x)) = _
    rw [mul_one, ← e.cash_inj, map_add, cash_v, cash_v]
    simpa [liftShift] using v_shift (L.warm x.2).pp t
  shift_mono {s t a b} h k := by
    obtain ⟨x, y, l, rfl, rfl⟩ := L.le_lift k
    refine L.monotone (show L.liftShift s x ≤ L.liftShift t y from ?_)
    exact ((L.warm x.2).pp.mono_shift h).trans (push_mono (e.lift A t).mat l)

local instance : Based L.X where
  vol_zero := by
    change L.vq (L.mkq ⟨_, L.zero⟩) = 0
    rw [← e.cash_inj, cash_v, map_zero]
    exact v_zero (e.fits_own A)

private theorem gap_fee (x y) :
    e.cash (gap (L.mkq x) (L.mkq y)) = fee A.own x.1 y.1 := by
  change e.cash (L.vq (L.mkq (x ⊔ y)) - L.vq (L.mkq y)) = _
  rw [map_sub, cash_v, cash_v]; rfl

open MeasureTheory

local instance : FiniteArea L.X where
  integrable_gap b a := by
    obtain ⟨x, rfl⟩ := L.surj a
    obtain ⟨y, rfl⟩ := L.surj b
    obtain ⟨g, ig, h⟩ := (L.warm x.2).affordable (L.warm y.2)
    refine Integrable.mono_nonneg ig (continuous_gap ..).aestronglyMeasurable
      (.of_forall fun _ => gap_nonneg ..) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change gap _ (L.mkq (L.liftShift t y)) ≤ _
    rw [← e.cash_le, gap_fee]
    exact h t (le_of_lt ht)

attribute [local instance] Finish.lattice Finish.zero Finish.shifted Finish.metric
  Finish.based Finish.loose Finish.tight Finish.complete

private theorem mk_vessel : Nonempty (Vessel L.P) := by
  classical
  let : MetricSpace L.X := areaMetric L.strict
  have : Loose L.X := areaLoose L.strict
  have : Tight L.X := areaTight L.strict
  obtain ⟨f⟩ := finish L.X
  have : CAT0 f.Y := cat0
  let g (x) := if h : L.P x then f.incl (L.mkq ⟨_, h⟩) else 0
  have G {x} (h : L.P x) : g x = f.incl (L.mkq ⟨_, h⟩) := _root_.dite_eq_left h
  refine ⟨{
    X := f.Y
    mass_one := f.mass_eq
    take := g
    take_zero := (G L.zero).trans f.izero
    take_sup := fun h k => by rw [G (L.sup h k), G h, G k, ← f.isup]; rfl
    take_inf := fun h k => by rw [G (L.inf h k), G h, G k, ← f.iinf]; rfl
    take_shift := fun t _ h => by rw [G (L.sh h t), G h, ← f.ishift]; rfl
    vol_take := fun h => by rw [G h, f.ivol]; exact L.cash_v _
    dense := f.dense.mono ?_
  }⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨x, rfl⟩ := L.surj x
  exact ⟨_, x.2, G x.2⟩

end Legal

open Program
public theorem buildVessels :
    Nonempty (Vessel (e:=e) (A:=A) Warm) ∧ Nonempty (Vessel (e:=e) (A:=A) Admitted) :=
  ⟨Legal.mk_vessel ⟨_, .zero, id, Warm.sup, Warm.inf, Warm.shift⟩,
   Legal.mk_vessel ⟨_, .zero, Admitted.toWarm, Admitted.sup, Admitted.inf, Admitted.shift⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
