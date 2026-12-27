module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.BoxLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Obs.BitLemmas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Distance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithBasic

/-!
# Metric of a deck

Variances, opposite, full-translation lemma, positive
independence additivity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory MeasureTheory ProbabilityTheory

namespace BSD.P2.H.BitDeck
open Obs SharedCat Score

variable {A : Arith} (D : BitDeck A)
variable {α β : Type} [FinAlphabet α] [FinAlphabet β] (o p : Obs α)

theorem read_l2 : (D.read o).L2 := by
  rw [L2, read_law]
  exact memLp_id_gaussianReal' _ (by norm_num)

@[simp] theorem trace_read : (D.read o).trace = 0 := by
  simp [Score.trace, read_law]

@[simp] theorem inner_read_self : (D.read o).inner (D.read o) = o.entropy := by
  rw [inner_self, read_law]
  have h := variance_id_gaussianReal (μ := 0) (v := o.entropy.toNNReal)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa [Real.coe_toNNReal _ o.entropy_nonneg] using h

theorem d₁_le : (D.read o).d₁ (D.read p) ≤ (D.read o).d₂ (D.read p) := by
  apply le_of_sq_le_sq _ (d₂_nonneg ..)
  simpa using d₁_sq_le (D.read_l2 o) (D.read_l2 p)

theorem read_comap (e : β ≃ α) (o : Obs α) :
    D.read (o.comap e) = D.move e.symm ▶ₛ D.read o :=
  (D.move_read e.symm o).symm

theorem read_prod (o : Obs α) (p : Obs β) :
    D.read (o.prod p) = D.pair α β ▶ₛ (D.read o ⊠ₛ D.read p) :=
  (D.pair_read o p).symm

@[simp] theorem read_blank : D.read (blank (α := α)) = 0 :=
  eq_of_inner (D.read_l2 _) L2.zero (by simp)

theorem read_fst (o : Obs α) :
    D.read (o.fst (β := β)) = D.pair α β ▶ₛ (D.read o).leftCy (D.obj β) := by
  rw [← prod_blank, read_prod, read_blank, boxtimes_zero]

theorem read_full_prod (α β : Type) [FinAlphabet α] [FinAlphabet β] :
    D.read (full (α := α × β)) = D.pair α β ▶ₛ (D.read full ⊠ₛ D.read full) := by
  rw [pair_read]; congr 1; ext; simp [Prod.ext_iff]

theorem move_full (e : α ≃ β) :
    D.move e ▶ₛ D.read full = D.read full := by
  rw [move_read]; congr 1; ext; simp

theorem minus_l2 (α : Type) [FinAlphabet α] : (D.minus α).L2 := by
  rw [L2, minus_law]
  exact memLp_id_gaussianReal' _ (by norm_num)

/-- A reading has a clear antipode (choices need not be canonical). -/
theorem exists_opposite :
    ∃ g, D.read o + g = 0 ∧ g.Hyaline ∧ g.law = (D.read o).law := by
  obtain ⟨U, V, _, _, e, rfl⟩ := o.exists_split
  refine ⟨D.move e.symm ▶ₛ D.pair U V ▶ₛ (D.minus U).leftCy (D.obj V),
    ?_, (((D.minus_hyaline _).leftCy _).slideIso _).slideIso _, ?_⟩
  · rw [read_comap, read_fst, ← slideIso_add, ← slideIso_add, ← leftCy_add, full_add_minus]
    simp
  · rw [read_comap, read_fst]
    simp [law_leftCy, minus_law, read_law, entropy_full]

private theorem full_cancel (α : Type) [FinAlphabet α] :
    let f := D.read (full (α := α))
    f + f + D.minus α = f := by
  intro f
  rw [add_eq_iff']
  intro a b
  have h : a/2 + a/2 = a := by ring
  have hff : (f + f).level a = f.level (a/2) :=
    le_antisymm ((level_add_le_sup h.le).trans (sup_le le_rfl le_rfl))
      ((le_inf le_rfl le_rfl).trans (inf_le_level_add h.ge))
  rw [hff]
  have k := add_eq_iff'.mp (show f + D.minus α = 0 from D.full_add_minus _) (a/2) b
  rw [level_zero] at k
  split at k
  · exact ⟨inf_le_left.trans (f.antitone (by linarith)), le_top.trans k.2⟩
  · exact ⟨k.1.trans bot_le, (f.antitone (by linarith)).trans le_sup_left⟩

/-- Translation by the total score is reversible on readings. -/
theorem add_full_cancel :
    D.read o + D.read full + D.minus α = D.read o := by
  obtain ⟨U, V, _, _, e, rfl⟩ := o.exists_split
  rw [read_comap, ← move_full D e.symm, ← move_minus D e.symm,
    ← slideIso_add, ← slideIso_add, read_fst, ← boxtimes_zero, read_full_prod,
    ← pair_minus, ← slideIso_add, ← slideIso_add,
    ← boxtimes_add_add, ← boxtimes_add_add,
    D.full_cancel, zero_add, full_add_minus]

theorem d₂_add_full :
    (D.read o + D.read full).d₂ (D.read p + D.read full) = (D.read o).d₂ (D.read p) := by
  refine le_antisymm (d₂_add (D.read_l2 _) (D.read_l2 _) (D.read_l2 _)) ?_
  have h := d₂_add ((D.read_l2 o).add (D.read_l2 full)) ((D.read_l2 p).add (D.read_l2 full))
    (D.minus_l2 α)
  simpa only [add_full_cancel] using h

end BSD.P2.H.BitDeck

namespace BSD.Obs
open scoped Classical

variable {α β γ δ : Type}

/-- Observe f if balanced. -/
def watch (f : α → β) : Obs α :=
  if h : ∃ o : Obs α, ∀ x y, o x y ↔ f x = f y then h.choose else blank

theorem watch_eq {f : α → β} (o : Obs α) (h : ∀ x y, o x y ↔ f x = f y) :
    watch f = o := by
  unfold watch; split
  · rename_i he; ext x y; rw [he.choose_spec, h]
  · rename_i he; exact (he ⟨o, h⟩).elim

theorem watch_equiv (e : β ≃ α) (f : α → γ) :
    watch (fun x => f (e x)) = (watch f).comap e := by
  unfold watch
  split
  · rename_i h
    have k : ∃ o : Obs α, ∀ x y, o x y ↔ f x = f y :=
      ⟨h.choose.comap e.symm, fun x y => by simp [h.choose_spec]⟩
    rw [_root_.dite_eq_left k]
    ext x y; rw [comap_rel, h.choose_spec, k.choose_spec]
  · rename_i h
    split
    · rename_i k; exact (h ⟨k.choose.comap e, fun x y => k.choose_spec ..⟩).elim
    · ext; simp

/-- Coordinate slice of a finite alphabet. -/
def Slice (f : α → β) : Prop :=
  ∃ (γ : Type) (_ : FinAlphabet γ) (e : α ≃ β × γ), ∀ x, f x = (e x).1

theorem Slice.equiv (e : α ≃ β) : Slice e :=
  ⟨Unit, inferInstance, e.trans (Equiv.prodPUnit _).symm, fun _ => rfl⟩

theorem Slice.fst (α β : Type) [FinAlphabet β] : Slice (fun x : α × β => x.1) :=
  ⟨β, inferInstance, Equiv.refl _, fun _ => rfl⟩

theorem Slice.snd (α β : Type) [FinAlphabet α] : Slice (fun x : α × β => x.2) :=
  ⟨α, inferInstance, Equiv.prodComm _ _, fun _ => rfl⟩

theorem Slice.comp {f : α → β} {g : β → γ} (hg : Slice g) (hf : Slice f) :
    Slice (fun x => g (f x)) := by
  obtain ⟨U, _, e, h⟩ := hf
  obtain ⟨V, _, d, k⟩ := hg
  exact ⟨V×U, inferInstance, (e.trans (d.prodCongr (.refl U))).trans (Equiv.prodAssoc _ _ _),
    fun _ => by rw [funext h, funext k]; rfl⟩

theorem watch_projection (e : α ≃ β × γ) :
    watch (fun x => (e x).1) = full.fst.comap e :=
  watch_eq _ (fun _ _ => Iff.rfl)

theorem Slice.watch_rel {f : α → β} (hf : Slice f) (x y) :
    watch f x y ↔ f x = f y := by
  obtain ⟨_, _, e, h⟩ := hf
  rw [funext h, watch_projection]
  rfl

theorem Slice.prod {f : α → β} {g : γ → δ} (hf : Slice f) (hg : Slice g) :
    Slice (fun x : α × γ => (f x.1, g x.2)) := by
  obtain ⟨U, _, e, h⟩ := hf
  obtain ⟨V, _, d, k⟩ := hg
  rw [funext h, funext k]
  exact ⟨U×V, inferInstance, (e.prodCongr d).trans (Equiv.prodProdProdComm _ _ _ _), fun _ => rfl⟩

theorem Slice.watch_prod {f : α → β} {g : γ → δ} (hf : Slice f) (hg : Slice g) :
    watch (fun x : α × γ => (f x.1, g x.2)) = (watch f).prod (watch g) :=
  watch_eq _ (by simp [hf.watch_rel, hg.watch_rel])

theorem Slice.entropy_watch [FinAlphabet α] [FinAlphabet β] {f : α → β} (hf : Slice f) :
    (watch f).entropy = Real.log (Nat.card β) := by
  obtain ⟨_, _, e, h⟩ := hf
  rw [funext h, watch_projection]
  simp [entropy_full]

end BSD.Obs

namespace BSD.P2.H.BitDeck
open Obs SharedCat Score

variable {A : Arith} (D : BitDeck A)
variable {α β γ δ : Type} [FinAlphabet α]

def peek (f : α → β) : Score (Cut (D.obj α)) := D.read (watch f)

theorem peek_l2 (f : α → β) : (D.peek f).L2 := D.read_l2 _

theorem peek_equiv [FinAlphabet γ] (e : γ ≃ α) (f : α → β) :
    D.peek (fun x => f (e x)) = D.move e.symm ▶ₛ D.peek f := by
  rw [peek, watch_equiv, read_comap]
  rfl

theorem peek_same {f : α → β} (hf : Slice f) (g : α → γ)
    (h : ∀ x y, g x = g y ↔ f x = f y) : D.peek g = D.peek f := by
  rw [peek, watch_eq (watch f) (by simp [hf.watch_rel, h])]
  rfl

theorem peek_of_injective (f : α → β) (hf : Function.Injective f) :
    D.peek f = D.read full := by
  rw [peek, watch_eq full (by simp [hf.eq_iff])]

theorem peek_prod [FinAlphabet γ] {f : α → β} {g : γ → δ} (hf : Slice f) (hg : Slice g) :
    D.peek (fun x : α × γ => (f x.1, g x.2)) =
      D.pair α γ ▶ₛ (D.peek f ⊠ₛ D.peek g) := by
  rw [peek, hf.watch_prod hg, read_prod]
  rfl

theorem peek_fst (γ : Type) [FinAlphabet γ] {f : α → β} (hf : Slice f) :
    D.peek (fun x : α × γ => f x.1) =
      D.pair α γ ▶ₛ (D.peek f).leftCy (D.obj γ) := by
  rw [peek, watch_eq (watch f).fst (by simp [hf.watch_rel]), read_fst]
  rfl

theorem peek_snd (γ : Type) [FinAlphabet γ] {f : α → β} (hf : Slice f) :
    D.peek (fun x : γ × α => f x.2) =
      D.pair γ α ▶ₛ (D.peek f).rightCy (D.obj γ) := by
  rw [peek, watch_eq (blank.prod (watch f)) (by simp [hf.watch_rel]), read_prod, read_blank,
    zero_boxtimes]
  rfl

@[simp] theorem trace_peek (f : α → β) : (D.peek f).trace = 0 := D.trace_read _

theorem peek_self [FinAlphabet β] {f : α → β} (hf : Slice f) :
    (D.peek f).inner (D.peek f) = Real.log (Nat.card β) :=
  (D.inner_read_self _).trans hf.entropy_watch

theorem d₂_peek_fst (δ : Type) [FinAlphabet δ] {f : α → β} {g : α → γ}
    (hf : Slice f) (hg : Slice g) :
    (D.peek (fun x : α × δ => f x.1)).d₂ (D.peek (fun x => g x.1)) =
      (D.peek f).d₂ (D.peek g) := by
  rw [D.peek_fst _ hf, D.peek_fst _ hg, d₂_slideIso, d₂_leftCy]
  simp

theorem d₂_peek_slice [FinAlphabet β] {r : α → β} {f : β → γ} {g : β → δ}
    (hr : Slice r) (hf : Slice f) (hg : Slice g) :
    (D.peek (fun x => f (r x))).d₂ (D.peek (fun x => g (r x))) =
      (D.peek f).d₂ (D.peek g) := by
  obtain ⟨U, _, e, h⟩ := hr
  rw [funext h]
  exact (congrArg₂ d₂ (D.peek_equiv e (fun y => f y.1)) (D.peek_equiv e (fun y => g y.1))).trans
    ((d₂_slideIso ..).trans (D.d₂_peek_fst _ hf hg))

private theorem peek_e (e : α ≃ β × γ) [FinAlphabet β] [FinAlphabet γ]
    {f : β → δ} (hf : Slice f) :
    D.peek (fun x => f (e x).1) =
      D.move e.symm ▶ₛ D.pair β γ ▶ₛ (D.peek f).leftCy (D.obj γ) := by
  exact (D.peek_equiv e (fun y => f y.1)).trans (congrArg _ (D.peek_fst _ hf))

private theorem peek_pair [FinAlphabet β] [FinAlphabet γ]
    {r : α → β × γ} (hr : Slice r) :
    D.peek (fun x => (r x).1) + D.peek (fun x => (r x).2) = D.peek r := by
  obtain ⟨U, _, e, h⟩ := hr
  have e0 := D.peek_e e (Slice.equiv (Equiv.refl _))
  change D.peek (fun x => (e x).1) =
    D.move e.symm ▶ₛ D.pair (β × γ) U ▶ₛ (D.peek id).leftCy (D.obj U) at e0
  have e1 : D.peek (@Prod.fst β γ) =
      D.pair β γ ▶ₛ (D.peek id).leftCy (D.obj γ) :=
    D.peek_fst _ (Slice.equiv (Equiv.refl _))
  have e2 : D.peek (@Prod.snd β γ) =
      D.pair β γ ▶ₛ (D.peek id).rightCy (D.obj β) :=
    D.peek_snd _ (Slice.equiv (Equiv.refl _))
  rw [funext h]
  simp only
  rw [D.peek_e e (Slice.fst β γ), D.peek_e e (Slice.snd β γ), e1, e2, e0,
    ← slideIso_add, ← slideIso_add, ← leftCy_add, ← slideIso_add,
    peek_of_injective _ _ Function.injective_id,
    peek_of_injective _ _ Function.injective_id,
    peek_of_injective _ _ Function.injective_id,
    read_full_prod, boxtimes]

theorem peek_add [FinAlphabet β] [FinAlphabet γ] {f : α → β} {g : α → γ}
    (h : Slice fun x => (f x, g x)) :
    D.peek f + D.peek g = D.peek (fun x => (f x, g x)) :=
  D.peek_pair (r := fun x => (f x, g x)) h

theorem peek_perp [FinAlphabet β] [FinAlphabet γ] {f : α → β} {g : α → γ}
    (h : Slice fun x => (f x, g x)) :
    (D.peek f).inner (D.peek g) = 0 := by
  have hf : Slice f := (Slice.fst β γ).comp h
  have hg : Slice g := (Slice.snd β γ).comp h
  have e := inner_add_self (D.peek_l2 f) (D.peek_l2 g)
  rw [D.peek_add h, D.peek_self h, D.peek_self hf, D.peek_self hg, Nat.card_prod, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast (FinAlphabet.card_pos β).ne')
      (by exact_mod_cast (FinAlphabet.card_pos γ).ne')] at e
  linarith

end BSD.P2.H.BitDeck

end OAI.NumberTheory.BirchSwinnertonDyer
