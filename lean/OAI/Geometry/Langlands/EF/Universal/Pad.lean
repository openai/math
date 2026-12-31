module

public import OAI.Geometry.Langlands.EF.DSLCore
import OAI.Geometry.Langlands.EF.DSLOps
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Uniform hidden and factor positions
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Universal

variable {A B : Type} [Bits A] [Bits B]

theorem rewire_equiv (h : width A = width B) :
    ∃ e : A ≃ B, Rewire e ∧ Rewire e.symm := by
  obtain ⟨p⟩ := Finite.card_eq.mp h
  let e := bits.trans ((Equiv.arrowCongr p (.refl Bool)).trans bits.symm)
  refine ⟨e, fun i => Or.inl ⟨p.symm i, ?_⟩, fun i => Or.inl ⟨p i, ?_⟩⟩
    <;> ext <;> simp [e]

theorem rewire_embed (h : width A ≤ width B) :
    ∃ (f : A → B) (g : B → A), Rewire f ∧ Rewire g ∧ Function.LeftInverse g f := by
  let I := Fin (width B - width A)
  have he : width (A × (I → Bool)) = width B := by
    simp only [width_prod, width_fun, width_bool, I, Nat.card_fin]
    omega
  obtain ⟨e, ef, eg⟩ := rewire_equiv he
  exact ⟨_, _, ef.comp (Rewire.id.pair (.const (fun _ => false))), Rewire.fst.comp eg,
    fun x => congrArg Prod.fst (e.symm_apply_apply _)⟩

private def zeroTest : Factor Bool where
  arg x := (x, false, false)
  rewire := Rewire.id.pair (.const _)
  tab t := iv (t.1 = false)
  small _ := iv_small _

private def dummy : Factor A where
  arg _ := (false,false,false)
  rewire := .const _
  tab _ := 1
  small _ := le_rfl

theorem tv_pad {T : A → ℤ} (ht : TV (width B) T)
    {V : Type} [Finite V] (hv : 2 * width B ≤ Nat.card V) :
    ∃ F : V → Factor (A × B), ∀ x, T x = ∑ᶠ h, ∏ᶠ v, (F v).eval (x,h) := by
  classical
  obtain ⟨H, iH, W, iW, F, h, e⟩ := tv_iff.mp ht
  let I := Fin (width B - width H)
  let J := Fin (Nat.card V - Nat.card W - Nat.card I)
  have he : width B = width (H × (I → Bool)) := by
    simp only [width_prod, width_fun, width_bool, I, Nat.card_fin]
    omega
  have hc : Nat.card V = Nat.card (W ⊕ I ⊕ J) := by
    simp only [Nat.card_sum, I, J, Nat.card_fin]
    omega
  obtain ⟨p, hp, -⟩ := rewire_equiv he
  obtain ⟨q⟩ := Finite.card_eq.mp hc
  let G : W ⊕ I ⊕ J → Factor (A × B) :=
    Sum.elim (fun w => (F w).pre
      (Rewire.fst.pair (Rewire.fst.comp (hp.comp Rewire.snd))))
      (Sum.elim (fun i => zeroTest.pre ((Rewire.eval i).comp (Rewire.snd.comp
        (hp.comp Rewire.snd)))) (fun _ => dummy))
  refine ⟨G ∘ q, fun x => ?_⟩
  rw [e, ← finsum_comp_equiv p.symm]
  simp only [Function.comp_apply]
  simp_rw [← finprod_comp_equiv q.symm, Equiv.apply_symm_apply]
  let := Fintype.ofFinite H
  let := Fintype.ofFinite W
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, Fintype.sum_prod_type,
    Fintype.prod_sum_type]
  refine Finset.sum_congr rfl fun H0 _ => ?_
  simp [G, Factor.eval, Factor.pre, zeroTest, dummy]
  have hprod (z : I → Bool) : ∏ i, iv (z i = false) = iv (z = fun _ => false) := by
    rw [funext_iff, iv_forall, finprod_eq_prod_of_fintype]
  simp_rw [hprod]
  rw [Finset.sum_eq_single (fun _ => false)] <;> simp +contextual [iv]

/-- A trivalent table, each entry controlled by two bits. -/
abbrev Table := Triple → Bool × Bool

def value (b : Bool × Bool) : ℤ := if b.1 then 1 else if b.2 then -1 else 0

def lookup (y : Triple × Table) : ℤ := value (y.2 y.1)

theorem table (F : Factor A) : ∃ d : Table, ∀ x, F.eval x = lookup (F.arg x, d) := by
  use fun t => (decide (0 < F.tab t), decide (F.tab t < 0))
  intro x
  have := F.small (F.arg x)
  simp [lookup, value, Factor.eval]
  split_ifs <;> omega

theorem lookup_tv : TV 5376 lookup := by
  let T (t : Triple) (y : Triple × Bool × Bool) : ℤ := if t = y.1 then value y.2 else 1
  have h (t) : TV 672 (fun y : Triple × Table => T t (y.1, y.2 t)) := by
    refine ((TV.table (T t) ?_).rewire
      (Rewire.fst.pair ((Rewire.eval t).comp Rewire.snd))).mono ?_
    · intro
      unfold T value
      split_ifs <;> decide
    · simp [Triple]
  refine ((TV.finprod h).mono ?_).congr ?_
  · simp [finsum_eq_sum_of_fintype, Triple]
  · intro y
    simp [lookup, T, finprod_eq_prod_of_fintype]

variable {L V : Type} [Finite L] [Finite V]

/-- Lane-local product of tables. -/
def panel (y : (V → Triple) × (V → Table)) : ℤ :=
  ∏ᶠ v, lookup (y.1 v, y.2 v)

theorem panel_tv : TV (Nat.card V * 5376) (panel (V := V)) := by
  let := Fintype.ofFinite V
  refine (TV.finprod fun v => lookup_tv.rewire (((Rewire.eval v).comp Rewire.fst).pair
    ((Rewire.eval v).comp Rewire.snd))).mono ?_
  simp [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]

theorem normal {T : (L → A) → ℤ} (ht : TV (width B * Nat.card L) T)
    (hv : 2 * width B ≤ Nat.card V) :
    ∃ (f : (L → A × B) → L → V → Triple) (d : L → V → Table), Rewire f ∧
      ∀ x, T x = ∑ᶠ h : L → B, ∏ᶠ l, panel (f (fun i => (x i, h i)) l, d l) := by
  have ht' : TV (width (L → B)) T := by simpa [mul_comm] using ht
  have hv' : 2 * width (L → B) ≤ Nat.card (L × V) := by
    rw [width_fun, mul_left_comm, Nat.card_prod]
    exact Nat.mul_le_mul_left _ hv
  obtain ⟨F, hF⟩ := tv_pad ht' hv'
  choose D hD using fun i => table (F i)
  refine ⟨fun x l v => (F (l,v)).arg (fun i => (x i).1, fun i => (x i).2),
    fun l v => D (l,v), ?_, ?_⟩
  · exact Rewire.pi fun l => Rewire.pi fun v => (F _).rewire.comp
      (.pair (.pi fun _ => .comp .fst (.eval _)) (.pi fun _ => .comp .snd (.eval _)))
  · intro x
    let := Fintype.ofFinite L
    let := Fintype.ofFinite V
    simp [hF, hD, panel, finprod_eq_prod_of_fintype, Fintype.prod_prod_type]

end OAI.Geometry.Langlands.EF.Universal
