module

public import OAI.NumberTheory.ShaFiniteness.Layout
public import OAI.NumberTheory.ShaFiniteness.Flags.Rename

/-!
# Controlled translations of registers

For a register with alphabet an additive abelian group, and a local
function into that alphabet of any other addresses, the gate
`Reg.subGate` translating the register by minus the function. Thus
gating a reading *adds* the function in the argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
namespace Reg

variable {α β γ δ : Type*}

/-- A control variable for a register: local and not using its bits. -/
structure Control (r : Reg α) (f : TapeBits → β) : Prop where
  isLocal : Local f
  dep : DependsOn f (r.bits : Set ℕ)ᶜ

variable {r : Reg α}

lemma control {f : TapeBits → β} {s : Finset ℕ}
    (d : Disjoint r.bits s) (h : DependsOn f s) : r.Control f :=
  ⟨⟨s, h⟩, fun _ _ e => h fun _ hi => e _ (Finset.disjoint_left.mp d.symm hi)⟩

lemma control_reg {q : Reg β} (d : Disjoint r.bits q.bits) : r.Control q :=
  control d q.dep

lemma control_const (r : Reg α) (b : β) : r.Control (fun _ => b) :=
  ⟨⟨∅, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩

namespace Control

lemma map {f : TapeBits → β} (h : r.Control f) (g : β → γ) :
    r.Control (fun w => g (f w)) := by
  obtain ⟨s, d⟩ := h.isLocal
  exact ⟨⟨s, fun _ _ e => congrArg g (d e)⟩, fun _ _ e => congrArg g (h.dep e)⟩

lemma map₂ {f : TapeBits → β} {g : TapeBits → γ}
    (h : r.Control f) (k : r.Control g) (m : β → γ → δ) :
    r.Control (fun w => m (f w) (g w)) := by
  obtain ⟨s, d⟩ := h.isLocal
  obtain ⟨t, d'⟩ := k.isLocal
  refine ⟨⟨s ∪ t, fun _ _ e => congrArg₂ m ?_ ?_⟩, fun _ _ e => congrArg₂ m (h.dep e) (k.dep e)⟩
  · exact d fun _ hi => e _ (Finset.mem_union_left _ hi)
  · exact d' fun _ hi => e _ (Finset.mem_union_right _ hi)

lemma add [Add β] {f g : TapeBits → β} (h : r.Control f) (k : r.Control g) :
    r.Control (f + g) := h.map₂ k (· + ·)

lemma neg [Neg β] {f : TapeBits → β} (h : r.Control f) :
    r.Control (-f) := h.map (- ·)

lemma sub [Sub β] {f g : TapeBits → β} (h : r.Control f) (k : r.Control g) :
    r.Control (f - g) := h.map₂ k (· - ·)

lemma put {f : TapeBits → β} (h : r.Control f) (w : TapeBits) (a : α) :
    f (r.put w a) = f w :=
  h.dep fun _ hi => r.put_out _ _ hi

lemma comp_gate {f : TapeBits → β} (h : r.Control f)
    {g : Gate} (hg : g.On (r.bits : Set ℕ)ᶜ) : r.Control (f ∘ g) := by
  obtain ⟨s, d⟩ := h.isLocal
  obtain ⟨t, d'⟩ := g.finite
  refine ⟨⟨s ∪ t, fun _ _ e => d ?_⟩, fun _ _ e => h.dep (hg.agree e)⟩
  have : Based g (↑(s ∪ t) : Set ℕ) :=
    d'.mono (fun _ hi => Finset.mem_union_right _ hi)
  exact fun _ hi => this.agree e _ (Finset.mem_union_left _ hi)

lemma rename {f : TapeBits → β} (h : r.Control f) (e : ℕ ↪ ℕ) :
    (r.rename e).Control (fun w => f (w ∘ e)) := by
  obtain ⟨s, d⟩ := h.isLocal
  refine ⟨⟨s.map e, fun _ _ a => d ?_⟩, fun _ _ a => h.dep ?_⟩
  · exact fun _ hi => a _ (Finset.mem_map.mpr ⟨_, hi, rfl⟩)
  · intro i hi
    apply a
    rw [rename_bits]
    intro he
    obtain ⟨j, hj, eq⟩ := Finset.mem_map.mp he
    exact hi (e.injective eq ▸ hj)

end Control

variable [AddCommGroup α]

lemma based_subGate {f : TapeBits → α} {s : Set ℕ} (sub : ↑r.bits ⊆ s)
    (h : DependsOn f s) : Based (fun w => r.put w (r w - f w)) s where
  out _ _ hi := r.put_out _ _ fun h => hi (sub h)
  agree x y e i hi := by
    by_cases hb : i ∈ r.bits
    · apply r.eq_iff.mp _ i hb
      rw [put_apply, put_apply, h e, r.dep (fun _ hj => e _ (sub hj))]
    · rw [put_out _ _ _ hb, put_out _ _ _ hb, e i hi]

/-- Translate register by minus the control. Identity for invalid control. -/
def subGate (r : Reg α) (f : TapeBits → α) : Gate := by
  classical
  exact if h : r.Control f then {
    perm := {
      toFun w := r.put w (r w - f w)
      invFun w := r.put w (r w + f w)
      left_inv _ := by dsimp only; rw [put_apply, h.put, sub_add_cancel, put_put, put_self]
      right_inv _ := by dsimp only; rw [put_apply, h.put, add_sub_cancel_right, put_put, put_self]
    }
    finite := by
      obtain ⟨s, d⟩ := h.isLocal
      refine ⟨r.bits ∪ s, based_subGate (fun _ hi => Finset.mem_union_left _ hi) ?_⟩
      exact fun _ _ e => d (fun _ hi => e _ (Finset.mem_union_right _ hi))
  } else 1

variable {f g : TapeBits → α}

lemma subGate_invalid (h : ¬ r.Control f) : r.subGate f = 1 := by rw [subGate, dite_eq_right h]

lemma Control.subGate_eq (h : r.Control f) (w) :
    r.subGate f w = r.put w (r w - f w) := by rw [subGate, dite_eq_left h]; rfl

lemma Control.apply_subGate (h : r.Control f) (w) :
    r (r.subGate f w) = r w - f w := by rw [h.subGate_eq, put_apply]

lemma Control.apply_subGate_inv (h : r.Control f) (w) :
    r ((r.subGate f)⁻¹ w) = r w + f w := by rw [subGate, dite_eq_left h]; exact r.put_apply ..

lemma subGate_on {s : Set ℕ} (sub : ↑r.bits ⊆ s)
    (d : DependsOn f s) : (r.subGate f).On s := by
  by_cases h : r.Control f
  · rw [subGate, dite_eq_left h]; exact based_subGate sub d
  · rw [subGate_invalid h]; exact Gate.on_one _

lemma subGate_out (r : Reg α) (f : TapeBits → α) (w) {i} (hi : i ∉ r.bits) :
    r.subGate f w i = w i := by
  by_cases h : r.Control f
  · rw [h.subGate_eq, put_out _ _ _ hi]
  · rw [subGate_invalid h, Gate.one_apply]

lemma subGate_inv_out (r : Reg α) (f : TapeBits → α) (w) {i} (hi : i ∉ r.bits) :
    (r.subGate f)⁻¹ w i = w i := by
  rw [← subGate_out r f ((r.subGate f)⁻¹ w) hi, Gate.apply_inv_apply]

lemma Control.eq_subGate {c : TapeBits → β} (h : r.Control c) (f : TapeBits → α) (w) :
    c (r.subGate f w) = c w :=
  h.dep fun _ hi => subGate_out r f w hi

@[simp]
lemma subGate_zero (r : Reg α) : r.subGate 0 = 1 := by
  have h : r.Control (0 : TapeBits → α) := control_const ..
  exact Gate.ext fun w => by rw [h.subGate_eq, Pi.zero_apply, sub_zero, put_self, Gate.one_apply]

lemma Control.subGate_add (h : r.Control f) (k : r.Control g) :
    r.subGate (f + g) = r.subGate f * r.subGate g :=
  Gate.ext fun w => by
    rw [(h.add k).subGate_eq, Gate.mul_apply, h.subGate_eq, k.apply_subGate, h.eq_subGate,
      k.subGate_eq, put_put, sub_sub, add_comm (g w), Pi.add_apply]

lemma Control.subGate_neg (h : r.Control f) :
    r.subGate (-f) = (r.subGate f)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← h.neg.subGate_add h, neg_add_cancel, subGate_zero])

lemma Control.subGate_mul (h : r.Control f)
    {g : Gate} (hg : g.On (r.bits : Set ℕ)ᶜ) :
    r.subGate f * g = g * r.subGate (f ∘ g) := by
  have e (w) : r (g w) = r w := r.dep fun _ hi => hg.out _ (fun ni => ni hi)
  apply Gate.ext; intro w
  rw [Gate.mul_apply, Gate.mul_apply]
  apply r.eq_of_eq_and_out
  · rw [h.apply_subGate, e, e, (h.comp_gate hg).apply_subGate]
    rfl
  · intro i hi
    rw [subGate_out _ _ _ hi]
    exact (hg.agree (fun _ hj => subGate_out _ _ _ hj) i hi).symm

lemma Control.rename_subGate (h : r.Control f) (e : ℕ ↪ ℕ) :
    Gate.rename e (r.subGate f) = (r.rename e).subGate (fun w => f (w ∘ e)) := by
  apply Gate.ext; intro w
  apply (r.rename e).eq_of_eq_and_out
  · have m : (Gate.rename e (r.subGate f) w) ∘ e = r.subGate f (w ∘ e) :=
      funext (Gate.rename_eval e _ w)
    rw [(h.rename e).apply_subGate, rename_apply, m, h.apply_subGate, rename_apply]
  · intro i hi
    rw [subGate_out _ _ _ hi]
    by_cases ie : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := ie
      rw [rename_bits] at hi
      rw [Gate.rename_eval, subGate_out _ _ _ (fun hj => hi (Finset.mem_map.mpr ⟨_, hj, rfl⟩))]
      rfl
    · exact Gate.rename_out _ _ _ ie

end Reg

lemma Layout.shift_eq_subGate {u : Param} {M : Type} (l : Layout u M) (f : M → u.Γ) :
    l.shift f = l.y.subGate (fun w => f (l.mark w)) := by
  have h := (Reg.control_reg l.disj).map f
  exact Gate.ext fun w => by rw [Layout.shift_eq, h.subGate_eq]

end OAI.NumberTheory.ShaFiniteness
