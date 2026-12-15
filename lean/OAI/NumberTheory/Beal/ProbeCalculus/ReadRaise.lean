module
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadTap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

abbrev ProbeRequest.shift [Costs] (p : ProbeRequest L X) (s : ι → Plane) : ProbeRequest L X :=
  ⟨_, p.P.shift s, p.f⟩

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}
variable [Costs]

/-- Raise the ticket and at the same time raise the letter. -/
def Read.raise (R : Read L A) (t : ℝ) : Read L A :=
  tap (up t) (fun _ => id) ⊔ mk A (R.rep.shift (fun _ => up t))

namespace World
open Read

variable {x : W.Val X}

theorem sees_tap_sup_shift {t : ℝ} (ht : 0 ≤ t) (p : ProbeRequest L X) :
    W.Sees (tap (up t) (fun _ => id) ⊔ Read.mk A (p.shift (fun _ => up t))) x ↔
      (W.shift (-up t)).Sees (Read.mk A p) x := by
  let s : ι → Plane := fun _ => up t
  have e : (W.shift (-up t)).Assigns A x ↔ W.Assigns A x ∧ W.At (up t) x := by
    change (W.shiftSeq (-s)).Assigns A x ↔ _
    rw [assigns_shift, neg_neg, assigns_iff, and_assoc]
    exact and_congr_right (fun _ => ⟨fun h => ⟨At.cool h (fun _ => by simpa), h⟩, And.right⟩)
  rw [sees_sup, sees_tap, sees_mk, sees_mk, e, and_and_and_comm, and_self, ← and_assoc]
  refine and_congr Iff.rfl ?_
  change _ ↔ (W.shiftSeq (-s)).Supplies _ _
  rw [← supplies_shift (W := W.shiftSeq _) (s := s),
    shiftSeq_shiftSeq, neg_add_cancel, shiftSeq_zero]

theorem sees_raise {t : ℝ} (ht : 0 ≤ t) :
    W.Sees (R.raise t) x ↔ (W.shift (-up t)).Sees R x := by
  rw [raise, sees_tap_sup_shift ht, mk_rep]

end World

namespace Read
open Ctx World

theorem raise_mk {t : ℝ} (ht : 0 ≤ t) (p : ProbeRequest L X) :
    (mk A p).raise t = tap (up t) (fun _ => id) ⊔ mk A (p.shift (fun _ => up t)) :=
  ext fun _ _ _ => (sees_raise ht).trans (sees_tap_sup_shift ht p).symm

theorem cost_raise (R : Read L A) {t : ℝ} (ht : 0 ≤ t) :
    (R.raise t).cost = R.cost + (tap (up t) (fun _ => id) : Read L A).cost := by
  let Γ := base L A
  let s : ι → Plane := fun _ => up t
  have hx := assigns_base L A
  let b i := Body.tap (L.lab i) (up t) (id : X i → X i)
  have he : Γ.more b = (Γ.shift s).more Γ.b :=
    Ctx.ext (by funext; simp) (by funext; simp [b,Γ,s,add_comm])
  have hf : (Γ.shift s).Free Γ.b := by
    change (Γ.shift s).At 0 (fun _ => id)
    rw [at_shift]
    exact hx.2.cool (.of_forall fun _ _ => by simpa [s])
  have hy : (Γ.more b).Assigns A (fun _ => id) := hx.ext (Γ.more_ext b)
  rw [raise, cost, (realizes_tap ..).eval_sup hx, add_comm]
  simp only [Body.comap_id]
  refine congrArg₂ _ ?_ rfl
  rw [eval_mk hy, he, hf.charge]
  exact Γ.inc_shift R.rep.P R.rep.f s

theorem cost_raise_sub (R S : Read L A) {t : ℝ} (ht : 0 ≤ t) :
    (R.raise t).cost - (S.raise t).cost = R.cost - S.cost := by
  rw [cost_raise R ht, cost_raise S ht, add_sub_add_right_eq_sub]

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
