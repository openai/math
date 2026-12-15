module
public import OAI.NumberTheory.Beal.ProbeCalculus.ProbeShift

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

namespace Raw

/-- Data at one index. -/
structure Entry (K : PriceModel) (X : Type) where
  Y : Type
  [fin : Finite Y]
  [grp : AddCommGroup Y]
  B : Env Y
  b : Body K (X × Y)

attribute [instance] Entry.fin Entry.grp

def entry (P : Raw L X) (i : ι) : Entry (L.lab i) (X i) :=
  ⟨_, P.B i, P.b i⟩

def Entry.defect {K : PriceModel} {X : Type} [Finite X] [AddCommGroup X]
    (I : Sector) (P Q : Entry K X) : ℝ :=
  let A := (Env.atom I X).prod Q.B
  (Q.b.comap Prod.fst + P.b.comap (fun z : (X × Q.Y) × P.Y => (z.1.1,z.2))).cost (A.prod P.B) -
    Q.b.cost A - (P.b.comap (fun y => (0,y))).cost P.B

/-- Pointwise representative of defect. -/
def defectAt (I : Sector) (P Q : Raw L X) (i : ι) : ℝ :=
  (P.entry i).defect I (Q.entry i)

end Raw
variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

theorem defect_eq_mk (I : Sector) (P Q : Raw L X) :
    (mk I P).defect (mk I Q) = Asymptotic.mk u (Raw.defectAt I P Q) := by
  rw [defect_mk, Ctx.inc, Ctx.price, Ctx.price, Ctx.price,
    ← Asymptotic.mk_sub, ← Asymptotic.mk_sub]
  rfl

theorem defect_shift_double (P : Probe L I X) (v : ι → Plane) :
    (P.shiftSeq v).defect P + (P.shiftSeq v).defect P ≤
      (P.shiftSeq (v+v)).defect P := by
  nth_rw 1 [← zero_add ((P.shiftSeq (v+v)).defect P), ← defect_self P]
  obtain ⟨P,rfl⟩ := mk_surjective P
  simp only [← mk_shift, defect_mk, Ctx.inc, Raw.seed_shift, sub_add_sub_comm]
  refine sub_le_sub (sub_le_sub ?_ le_rfl) (Ctx.price_shift_double _ _).ge
  refine Ctx.price_mid _ _ _ rfl rfl (.of_forall fun i => ?_)
  exact (Body.Slide.refl _).add ((slide_mid_shift _ _).comap _)

theorem displacement_le (P Q : Probe L I X) (s : ι → Plane) :
    (P.shiftSeq s).defect P ≤ (Q.shiftSeq s).defect Q := by
  let v (t : ι → ℝ) := fun i => t i • s i
  let F t := (P.shiftSeq (v t)).defect P - (Q.shiftSeq (v t)).defect Q
  have h₀ : F 0 = 0 := by simp [F, v, ← Pi.zero_def]
  suffices F 1 ≤ F 0 by simpa [h₀, F, v, ← Pi.zero_def, sub_nonpos] using this
  refine ray_bound ?_ ?_ ?_ zero_le_one
  · unfold F
    obtain ⟨P,rfl⟩ := mk_surjective P
    obtain ⟨Q,rfl⟩ := mk_surjective Q
    refine ⟨fun i r => Raw.defectAt I (P.shift (v (fun _ => r))) P i -
                       Raw.defectAt I (Q.shift (v (fun _ => r))) Q i, fun t => ?_⟩
    rw [← mk_shift, ← mk_shift, defect_eq_mk, defect_eq_mk, ← Asymptotic.mk_sub]
    apply congrArg (Asymptotic.mk u)
    funext i
    dsimp only [Raw.defectAt, Raw.entry, Raw.shift]
  · intro t _
    rw [h₀, zero_add]
    have hv : v (t+t) = v t + v t := funext fun _ => add_smul ..
    unfold F
    rw [sub_add_sub_comm,hv]
    refine sub_le_sub (defect_shift_double ..)
      ((defect_triangle _ (Q.shiftSeq (v t)) _).trans ?_)
    rw [← shiftSeq_shiftSeq, defect_shiftSeq]
  · refine ⟨P.defect Q + Q.defect P, .of_forall fun t => ?_⟩
    unfold F
    rw [sub_le_iff_le_add, add_right_comm, add_assoc]
    refine (defect_triangle _ (Q.shiftSeq (v t)) _).trans
      (add_le_add (defect_shiftSeq ..).le (defect_triangle ..))

theorem defect_shiftSeq_eq (P : Probe L I X) (a b : ι → Plane) :
    (P.shiftSeq a).defect (P.shiftSeq b) =
      (tapSeq a : Probe L I X).defect (tapSeq b) := by
  let Q := P.shiftSeq b
  have h : (Q.shiftSeq (a-b)).defect Q =
      ((tapSeq b).shiftSeq (a-b) : Probe L I X).defect (tapSeq b) :=
    le_antisymm (displacement_le ..) (displacement_le ..)
  unfold Q at h
  rwa [shiftSeq_shiftSeq, shiftSeq_tapSeq, add_sub_cancel] at h

section
variable {a b : ι → Plane}

theorem defect_shiftSeq_le (P : Probe L I X) (a b : ι → Plane) :
    (P.shiftSeq a).defect (P.shiftSeq b) ≤
      (tapSeq a : Probe L I X).defect (tapSeq b) :=
  (defect_shiftSeq_eq ..).le

theorem shiftSeq_mono (P : Probe L I X) (h : ∀ᶠ i in u, ∀ r ∈ I, temp r (a i) ≤ temp r (b i)) :
    P.shiftSeq a ≤ P.shiftSeq b := by
  rw [← defect_eq_zero, defect_shiftSeq_eq, defect_eq_zero]
  exact tapSeq_mono h

end

theorem defect_shift_le (P : Probe L I X) (a b : Plane) :
    (P.shift a).defect (P.shift b) ≤
      (tap a : Probe L I X).defect (tap b) :=
  defect_shiftSeq_le ..

theorem shift_mono (P : Probe L I X) (h : ∀ r ∈ I, temp r a ≤ temp r b) :
    P.shift a ≤ P.shift b :=
  P.shiftSeq_mono (.of_forall fun _ => h)

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
