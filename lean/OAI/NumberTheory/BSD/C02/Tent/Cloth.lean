module
public import OAI.NumberTheory.BSD.C02.LA.Note
public import OAI.NumberTheory.BSD.C02.Chime.Core
import OAI.NumberTheory.RankCircuits.Bose.Stock

/-! # Silk to bell

For finite scored devices placed in the pricing plane,
`Silk.bell` passes temperature-indexed sequences of these to bells.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Bose Filter
namespace OAI.NumberTheory.BSD.C02
namespace Silk
variable {A B I α β : Type}

abbrev dev (x : Silk Arena2 A) : Bell.Dev A :=
  ⟨(x.send C02.loc).device, Layout.finite_supp (x.send C02.loc).loc⟩

theorem dev_pure (a : A) : dev (pure a) = .pure a := by
  simp only [dev, send_pure]
  rfl

theorem dev_atom {I : Slot} (s : Arena2) (w : I → ℝ) (f : I → A) :
    dev (atom s w f) = .atom (C02.loc s) w f := by
  simp only [dev, send_atom]

theorem dev_prod [Mul A] (x y : Silk Arena2 A) :
    (x.prod y).dev = x.dev.times y.dev := by
  simp only [dev, send_prod]
  rfl

variable (p : Nat.Primes)
def bell [AddCommGroup A] [Module (Cp p) A] (x : ℕ+ → Silk Arena2 A) : Bell p A :=
  Bell.mk p fun t => (x t).dev

theorem bell_map [AddCommGroup A] [Module (Cp p) A] [AddCommGroup B] [Module (Cp p) B]
    (x : ℕ+ → Silk Arena2 A) (f : ℕ+ → A →ₗ[Cp p] B) :
    bell p (fun t => (x t).map (f t)) = Bell.map f (bell p x) := rfl

variable [CommRing A] [Algebra (Cp p) A] [CommRing B] [Algebra (Cp p) B]
  (x y : ℕ+ → Silk Arena2 A)

theorem bell_send (f : A →ₐ[Cp p] B) :
    bell p (fun t => (x t).map f) = Bell.send f (bell p x) := rfl

theorem bell_sends (f : ℕ+ → A →ₐ[Cp p] B) :
    bell p (fun t => (x t).map (f t)) = Bell.sends f (bell p x) := rfl

theorem bell_one : bell p (fun _ => pure (1:A)) = 1 := by
  simp only [bell, dev_pure]
  rfl

theorem bell_prod :
    bell p (fun t => (x t).prod (y t)) = bell p x * bell p y := by
  simp only [bell, dev_prod]; rfl

theorem bell_bonuses (c : ℕ+ → ℝ) :
    bell p (fun t => (x t).bonus (c t)) = bell p x * Bell.cashes c :=
  (Bell.mk_mul_cashes (fun t => (x t).dev) c).symm

theorem bell_bonus (c : ℝ) :
    bell p (fun t => (x t).bonus c) = bell p x * Bell.cash c :=
  bell_bonuses ..

section

variable [Fintype I] [DecidableEq I]

omit [Algebra (Cp p) A] in
private theorem device_pi (x : I → Silk Arena2 A) :
    (pi x).dev.toDevice = Device.pi fun i => (x i).dev.toDevice := by
  simp only [send_pi]

theorem bell_pi {I : Type} [Fintype I] [DecidableEq I] (x : ℕ+ → I → Silk Arena2 A) :
    bell p (fun t => pi (x t)) = ∏ i, bell p (fun t => x t i) := by
  cases isEmpty_or_nonempty I with
  | inl h =>
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    refine Bell.eq_of_device (.of_forall fun _ _ => ?_)
    rw [device_pi]; exact Device.pi_empty _
  | inr h =>
    obtain ⟨i⟩ := h
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i,
      ← bell_pi (x := fun t (j : {j // j ≠ i}) => x t j)]
    unfold bell
    rw [Bell.mul_mk]
    refine Bell.eq_of_device (.of_forall fun t P => ?_)
    change Device.Same _ _ (Device.prod _ _)
    rw [device_pi, device_pi]
    exact Device.same_equiv (.piSplitAt i _)
      (fun _ _ _ h => ⟨h i, fun j => h j⟩)
      (fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ i)
      (fun _ => Fintype.sum_eq_add_sum_subtype_ne _ i)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (fun e => e rfl)

end

theorem bell_move (g : Arena2 → Arena2) (G : Site ≃ Site) (hG)
    (h : ∀ s, C02.loc (g s) = G (C02.loc s)) :
    bell p (fun t => (x t).send g) = Bell.move G hG (bell p x) := by
  refine congrArg (Bell.mk p) (funext fun t => Bell.dev_ext ?_)
  change (((x t).loc.map g).map C02.loc) = (((x t).loc.map C02.loc).map G)
  rw [← Layout.map_comp, ← Layout.map_comp,
      show C02.loc ∘ g = (G ∘ C02.loc) from funext h]

theorem bell_slide (d : Arena2) :
    bell p (fun t => (x t).send (· + d)) = Bell.slide d (bell p x) :=
  bell_move _ _ _ _ _ (fun _ => rfl)

theorem bell_offset (H : ℝ) :
    bell p (fun t => (x t).offset H) = Bell.slide (wall H) (bell p x) :=
  bell_slide ..

theorem send_record {S T K : Type} [Zero K] [One K] (R : Slot) (s : S) (f : S → T) :
    (record K R s).send f = record K R (f s) := send_atom ..

theorem bell_record (R : Slot) (s : Arena2) :
    bell p (fun _ => record (Cp p) R s) = Bell.record p id (C02.loc s) := by
  simp only [bell, record, dev_atom, Bell.record, Bell.Dev.recorder, id_eq]
  refine congrArg (Bell.mk p) (funext fun _ => congrArg (Bell.Dev.atom _ _) ?_)
  funext i a; by_cases h : i = a
  · subst a; simp
  · simp [h, Ne.symm h]

theorem bell_staff (R : Slot) (t : ℝ) :
    bell p (fun _ => staff (Cp p) R t) =
      Bell.record p id 0 * Bell.record p id (C02.loc (vert t)) *
      Bell.cash (-(Real.log (Nat.card R) * t) / 2) := by
  simp [staff, bell_bonus, bell_prod, bell_record]

/-- Row precomposition; shorthand. -/
abbrev pull {S K : Type} (x : Silk S (α → K)) (f : β → α) : Silk S (β → K) :=
  x.map fun a b => a (f b)

theorem bell_pull (x : ℕ+ → Silk Arena2 (α → Cp p)) (f : β → α) :
    bell p (fun t => (x t).pull f) = Bell.pull p f (bell p x) := rfl

theorem bell_reindex (x : ℕ+ → Silk Arena2 (α → Cp p)) (e : α ≃ β) :
    bell p (fun t => (x t).reindex e) = Bell.pull p e.symm (bell p x) := rfl

theorem bell_kron (x : ℕ+ → Silk Arena2 (α → Cp p)) (y : ℕ+ → Silk Arena2 (β → Cp p)) :
    bell p (fun t => (x t).kron (y t)) =
      Bell.pull p Prod.fst (bell p x) * Bell.pull p Prod.snd (bell p y) :=
  (bell_prod p (fun t => (x t).pull Prod.fst) (fun t => (y t).pull Prod.snd)).trans
    (congrArg₂ (· * ·) (bell_pull ..) (bell_pull ..))

theorem bell_kronPi [Fintype I] [DecidableEq I] {A : I → Type}
    (x : ℕ+ → (i : I) → Silk Arena2 (A i → Cp p)) :
    bell p (fun t => kronPi (x t)) = ∏ i, Bell.pull p (fun a : ∀ j, A j => a i) (bell p (fun t => x t i)) := by
  change bell p (fun t => pi (fun i => (x t i).pull (fun a : ∀ j, A j => a i))) = _
  rw [bell_pi]
  exact Finset.prod_congr rfl fun i _ => bell_pull p (fun t => x t i) (fun a : ∀ j, A j => a i)

abbrev labelSum (α : Type) [Fintype α] : (α → Cp p) →ₗ[Cp p] Cp p where
  toFun a := ∑ i, a i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.mul_sum]

theorem bell_cross [Fintype α] (H : ℝ) (x y : ℕ+ → Silk Arena2 (α → Cp p)) :
    bell p (fun t => cross H (x t) (y t)) =
      Bell.map (fun _ => labelSum p α)
        (Bell.slide (wall H) (bell p x) * bell p y) := by
  rw [← bell_offset, ← bell_prod, ← bell_map]
  rfl

end Silk

/-- Bell-level invariance under a row operation (at the original placement). -/
def Note.Tilt {p : Nat.Primes} {A : Row ℕ+} (x : Note p A) (e : Row.Iso A A) : Prop :=
  ∀ᶠ n in divF, ∀ d, Silk.bell p (x.reindex e n d) = Silk.bell p (x n d)

end OAI.NumberTheory.BSD.C02
