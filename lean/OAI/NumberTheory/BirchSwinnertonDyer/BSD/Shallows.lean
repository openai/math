module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Job
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Desk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Phase

/-!
# Shallows: abstract setting for edge transport

On a space representing the paying-end completion of an edge quotient,
we need the two unary actions, the edge kit, and a shifting rule for
payments. The concrete test spaces for the scalar sheaf have these.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Surf
open P3 Patch Space P2 Disk Common.Hodge SharedCat _root_.MeasureTheory MeasureTheory Function
open scoped SharedCat.Cut

variable {C T : Type} [Preorder C] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]


structure Shallows (p : Nat.Primes) (n : ℕ) (Y : Space C T)
    (edge : Cut Seam → Cut T) (phys : NNReal →+o Cut T) (E : Cut Seam) where
  cx : Cut T
  cy : Cut T
  x : Desk Y cx (phasePeriod p n)
  y : Desk Y cy (phasePeriod p n)
  ops : EdgeOps edge x.act y.act
  compact : E.val.Compact
  killed : Y.shift (edge E) = 0
  payment {s : Set (PhasePair p)} : MeasurableSet s →
    ∀ {r : ℚ≥0} {b : NNReal} {P}, phys b ≤ P →
      (∀ z ∈ s, r * (Phase.period p * Real.exp (-z.1.time)) ≤ (b:ℝ)) →
      ∃ a : Map Y Y, a.Degree P ∧
        x.act (PhInt.const n (AInf.zPow p r)) * a = Y.shift P * ops.proj s


variable {p : Nat.Primes} {n : ℕ} {Y Z : Space C T}
variable {edge : Cut Seam → Cut T} {phys : NNReal →+o Cut T} {E E' : Cut Seam}


namespace Shallows

variable (S : Shallows p n Y edge phys E)

/-- Respects operations upon restriction to a smaller seam (or under a
change of test). -/
structure Respects (S' : Shallows p n Z edge phys E') (f : Map Y Z) : Prop
    extends S.ops.Respects S'.ops f where
  le : E' ≤ E

/-- Valid job, fee high enough. -/
structure Ready {ι : Type} [Fintype ι] [DecidableEq ι]
    (_S : Shallows p n Y edge phys E) (j : Job p ι) (P : Cut T) : Prop where
  valid : j.Valid E
  budget : ∃ b : NNReal, j.Paid E b ∧ phys b ≤ P

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S} {j : Job p ι} {P P' : Cut T}

lemma Ready.restrict (h : S.Ready j P) (S' : Shallows p n Z edge phys E')
    (le : E' ≤ E) : S'.Ready j P :=
  let ⟨b,p,c⟩ := h.budget
  ⟨h.valid.restrict le,b,p.restrict le,c⟩

lemma Ready.mono (h : S.Ready j P) (le : P ≤ P') : S.Ready j P' :=
  let ⟨b,p,c⟩ := h.budget
  ⟨h.valid,b,p,c.trans le⟩

end

variable (r : ℚ≥0)

/-- Rational power of z at the paying end. -/
def xPow : Map Y Y :=
  S.x.act (PhInt.const n (AInf.zPow p r))

lemma xPow_natCast (k : ℕ) :
    S.xPow k = S.x.act ((phasePeriod p n).z ^ k) := by
  rw [xPow,← one_mul (k:ℚ≥0), AInf.zPow_mul_natCast, map_pow (PhInt.const n)]
  rfl

lemma xPow_add (t) :
    S.xPow (r+t) = S.xPow r * S.xPow t := by
  rw [xPow,xPow,xPow,AInf.zPow_add,map_mul,map_mul]

lemma xPow_injective_natCast (k : ℕ) : Injective (S.xPow k) := by
  obtain ⟨_,b,_,eq⟩ := S.x.dur_pow k
  rw [xPow_natCast,eq]
  exact (injective_shift_nsmul S.x.reg k).comp b.1

lemma xPow_injective : Injective (S.xPow r) := by
  obtain ⟨k,h⟩ := exists_nat_gt r
  have i := S.xPow_injective_natCast k
  rw [← tsub_add_cancel_of_le h.le, xPow_add] at i
  intro u v e
  apply i
  rw [Map.mul_apply,Map.mul_apply,e]

lemma xPow_cancel {a b} (h : S.xPow r * a = S.xPow r * b) : a = b :=
  Map.ext fun x => S.xPow_injective r (Map.congr_fun h x)

/-- Eligible roof action. -/
lemma eligible {s : Set (PhasePair p)} (m : MeasurableSet s) :
    Eligible edge Y (E.val.roof S.compact s) s :=
  ⟨m,E,S.compact,S.killed,E.val.covers_roof S.compact s⟩

/-- Action of the roof-profile ring for an event. -/
abbrev act {s : Set (PhasePair p)} (m : MeasurableSet s) :=
  S.ops.act (S.eligible m)

variable {s t : Set (PhasePair p)}

lemma act_res (ms : MeasurableSet s) (mt : MeasurableSet t) (le : t ⊆ s)
    (a) :
    S.act mt (((E.val.roof S.compact s).res _ (E.val.roof_mono_event _ le)) a) =
      S.ops.proj t * S.act ms a :=
  S.ops.act_res _ _ _ (Filter.Eventually.of_forall le) _

lemma proj_commute_xPow (s : Set (PhasePair p)) :
    Commute (S.ops.proj s) (S.xPow r) :=
  S.ops.commute_proj_x _ _

lemma act_xPow (m : MeasurableSet s) :
    S.act m ((E.val.roof S.compact s).x (AInf.zPow p r)) =
      S.xPow r * S.ops.proj s :=
  (S.ops.act_x (S.eligible m) _).trans (S.proj_commute_xPow r s)

@[simp] lemma proj_mul_act (m : MeasurableSet s) (a) :
    S.ops.proj s * S.act m a = S.act m a :=
  S.ops.proj_mul_act _ _

@[simp] lemma act_mul_proj (m : MeasurableSet s) (a) :
    S.act m a * S.ops.proj s = S.act m a :=
  S.ops.act_mul_proj _ _

lemma act_xPow_mul (m : MeasurableSet s) (a) :
    S.act m ((E.val.roof S.compact s).x (AInf.zPow p r) * a) =
      S.xPow r * S.act m a := by
  rw [map_mul, S.act_xPow, mul_assoc, S.proj_mul_act]

lemma univ_xPow :
    S.act .univ ((E.val.roof S.compact Set.univ).x (AInf.zPow p r)) = S.xPow r := by
  rw [act_xPow, Events.univ, mul_one]

lemma commute_xPow (r' : ℚ≥0) : Commute (S.xPow r) (S.xPow r') := by
  rw [Commute, SemiconjBy, ← xPow_add, ← xPow_add, add_comm]

lemma xPow_commute_x (a : PhInt p n) : Commute (S.xPow r) (S.x.act a) :=
  (Commute.all _ _).map _

lemma xPow_commute_y (a : PhInt p n) : Commute (S.xPow r) (S.y.act a) := by
  rw [← univ_xPow]
  exact S.ops.commute_act_y _ _ _

lemma xPow_commute_act (m : MeasurableSet s) (a) : Commute (S.xPow r) (S.act m a) :=
  (S.ops.commute_act_x _ _ _).symm

namespace Respects

variable {S} {S' : Shallows p n Z edge phys E'} {f : Map Y Z}
variable (h : S.Respects S' f)

include h

lemma ready {ι : Type} [Fintype ι] [DecidableEq ι] {j : Job p ι} {P}
    (rdy : S.Ready j P) : S'.Ready j P :=
  rdy.restrict S' h.le

lemma roof_le (s : Set (PhasePair p)) :
    E'.val.roof S'.compact s ≤ E.val.roof S.compact s :=
  E'.val.roof_mono _ _ h.le Set.Subset.rfl

lemma roof (m : MeasurableSet s) (a) (v) :
    f (S.act m a v) =
      S'.act m ((E.val.roof S.compact s).res _ (h.roof_le s) a) (f v) := by
  rw [Shallows.act, Shallows.act, h.act _ ((S'.eligible m).mono (h.roof_le s)),
    S'.ops.act_res ((S'.eligible m).mono (h.roof_le s)) _ _ (Filter.EventuallyLE.refl _ _),
    S'.ops.proj_mul_act]

lemma xPow (r : ℚ≥0) (v) :
    f (S.xPow r v) = S'.xPow r (f v) := by
  rw [← univ_xPow,h.roof,EdgeProfile.res_x,S'.univ_xPow]

end Respects

end Shallows
end BSD.P4.Surf

namespace BSD.P3.Patch.EdgeOps

open Space P2 SharedCat _root_.MeasureTheory MeasureTheory

variable {p : Nat.Primes} {n : ℕ}
variable {C T : Type} [Preorder C] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {Y : Space C T} {edge : Cut Seam → Cut T} {x y : PhInt p n →+* Map Y Y}

private lemma proj_congr_aux (D : EdgeOps edge x y)
    {s : Set (PhasePair p)} {g : PhasePair p → Phase p} (mg : Measurable g)
    {w : PhInt p n →+* Map Y Y}
    (align : ∀ {t}, MeasurableSet t → D.proj (g ⁻¹' t) = w ((1 : PhInt p n).restrict t))
    {a b : PhInt p n}
    (h : ∀ z ∈ s, a (g z) = b (g z)) :
    D.proj s * w a = D.proj s * w b := by
  let t := {θ | a θ = b θ}
  have m : MeasurableSet t := (a.pair b).measurableSet_preimage {x | x.1 = x.2}
  have le : s ⊆ g ⁻¹' t := fun _ hz => h _ hz
  have eq : (1 : PhInt p n).restrict t * a = (1 : PhInt p n).restrict t * b := by
    ext θ
    by_cases ht : θ ∈ t
    · simp only [SimpleFunc.coe_mul,Pi.mul_apply,show a θ = b θ from ht]
    · simp [SimpleFunc.restrict_apply _ m,ht]
  rw [← D.proj.mul_of_subset le (mg m), mul_assoc, mul_assoc,
    align m, ← map_mul, ← map_mul, eq]

lemma proj_x_congr (D : EdgeOps edge x y) {s : Set (PhasePair p)} {a b : PhInt p n}
    (h : ∀ z ∈ s, a z.1 = b z.1) :
    D.proj s * x a = D.proj s * x b :=
  proj_congr_aux D measurable_fst D.proj_x h

lemma proj_y_congr (D : EdgeOps edge x y) {s : Set (PhasePair p)} {a b : PhInt p n}
    (h : ∀ z ∈ s, a z.2 = b z.2) :
    D.proj s * y a = D.proj s * y b :=
  proj_congr_aux D measurable_snd D.proj_y h

end BSD.P3.Patch.EdgeOps

namespace BSD.P4.Surf
open P3 Patch Space P2 Disk Common.Hodge SharedCat _root_.MeasureTheory MeasureTheory Function
open scoped SharedCat.Cut

variable {C T : Type} [Preorder C] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

variable {p : Nat.Primes} {n : ℕ} {Y Z : Space C T}
variable {edge : Cut Seam → Cut T} {phys : NNReal →+o Cut T} {E E' : Cut Seam}


namespace Shallows
variable (S : Shallows p n Y edge phys E) {s : Set (PhasePair p)} (m : MeasurableSet s)

/-- Degree-zero action of p-adic scalars. -/
def scal : ℤ_[p] →+* Map Y Y :=
  S.x.act.comp (algebraMap _ (PhInt p n))

lemma x_scal (a : ℤ_[p]) :
    S.x.act (algebraMap _ (PhInt p n) a) = S.scal a := rfl

include S in
lemma char_pow : (p : Map Y Y)^n = 0 := by
  suffices h : (p : PhInt p n)^n = 0 by simpa using congrArg S.x.act h
  ext; simp [WInt.p_pow_zero]

lemma act_x_eq {a : PhInt p n} {b : AInf p}
    (h : ∀ z ∈ s, a z.1 = WInt.map p n b) :
    S.act m ((E.val.roof S.compact s).x b) = S.ops.proj s * S.x.act a :=
  (S.ops.act_x _ _).trans (S.ops.proj_x_congr h).symm

lemma act_y_eq {a : PhInt p n} {b : AInf p}
    (h : ∀ z ∈ s, a z.2 = WInt.map p n b) :
    S.act m ((E.val.roof S.compact s).y b) = S.ops.proj s * S.y.act a :=
  (S.ops.act_y _ _).trans (S.ops.proj_y_congr h).symm

lemma act_congr {a b : (E.val.roof S.compact s).R}
    (h : (p : (E.val.roof S.compact s).R)^n ∣ a-b) :
    S.act m a = S.act m b := by
  obtain ⟨c,hc⟩ := h
  rw [← sub_eq_zero, ← map_sub,hc, ← Nat.cast_pow, ← nsmul_eq_mul,
    map_nsmul, nsmul_eq_mul, Nat.cast_pow,S.char_pow, zero_mul]

private lemma mod_nat (a : ℤ_[p]) :
    (p : ℤ_[p])^n ∣ a - (a.toZModPow n).val := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]
  simp

include S in
lemma scal_spec (f : ℤ_[p] →+* Map Y Y) (a) :
    f a = ((PadicInt.toZModPow n a).val : Map Y Y) := by
  have d := map_dvd f (mod_nat (n := n) a)
  simpa only [map_pow,map_natCast,S.char_pow,map_sub, zero_dvd_iff,sub_eq_zero] using d

lemma scal_eq (a) :
    S.scal a = ((PadicInt.toZModPow n a).val : Map Y Y) :=
  S.scal_spec S.scal a

lemma scal_central (a b) : Commute (S.scal a) b :=
  (S.scal_eq a).symm ▸ Nat.cast_commute _ _

lemma y_scal (a : ℤ_[p]) :
    S.y.act (algebraMap _ (PhInt p n) a) = S.scal a :=
  (S.scal_spec (S.y.act.comp (algebraMap ..)) a).trans (S.scal_eq a).symm

lemma act_scal (a : ℤ_[p]) :
    S.act m (algebraMap _ _ a) = S.ops.proj s * S.scal a := by
  rw [← (E.val.roof S.compact s).x.commutes, ← x_scal]
  exact S.act_x_eq m (fun _ _ => IsScalarTower.algebraMap_apply _ (AInf p) _ _)

end Shallows
end BSD.P4.Surf

end OAI.NumberTheory.BirchSwinnertonDyer
