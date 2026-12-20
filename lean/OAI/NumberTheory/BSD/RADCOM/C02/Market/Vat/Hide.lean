module
public import OAI.NumberTheory.RankCircuits.Aero.Stamp

/-!
# Summing out the fresh label

Hiding (summing over some hidden label). This isn't additive on ledgers
(an addition over a shared hidden label isn't in general addition over
independent ones), but commutes with adding an unhidden context. Key
lower bound: notes separating the hidden label have nonnegative ledger
*even after hiding*.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.RankCircuits Bose Aero
open scoped Classical

variable {S L α β ξ : Type} [Field L] {P : Market S L}
variable [Finite ξ]

def blind : (α × ξ → L) →ₗ[L] (α → L) where
  toFun f a := readAll ξ (fun b => f (a,b))
  map_add' f g := funext fun a => map_add (readAll ξ) (fun b => f (a,b)) (fun b => g (a,b))
  map_smul' c f := funext fun a => map_smul (readAll ξ) c (fun b => f (a,b))

lemma blind_eq_sum [Fintype ξ] (f : α × ξ → L) (a : α) :
    blind f a = ∑ b, f (a,b) :=
  readAll_sum (fun b => f (a,b))

def hide (x : Ledger P (α × ξ)) : Ledger P α :=
  mint P (x.dev.map blind)

lemma run_hide (x : Ledger P (α × ξ)) (R) :
    run R (hide x) = run (R.map (fun l => l.comp blind)) x := by
  unfold hide
  rw [run_mint]
  conv => rhs; rw [← mint_dev x, run_mint]
  rfl

lemma hide_mint (d : Device S (α × ξ → L)) :
    hide (mint P d) = mint P (d.map blind) := by
  apply asset_ext
  intro R
  rw [run_hide, run_mint, run_mint]
  rfl

lemma hide_post {X : Type} (l : Layout S X) (f : X → α × ξ → L) :
    hide (post P l f) = post P l (fun i => blind (f i)) := hide_mint _

lemma hide_mono {x y : Ledger P (α × ξ)} (h : x ≤ y) : hide x ≤ hide y :=
  asset_le fun _ => by rw [run_hide, run_hide]; exact run_le_run _ h

lemma hide_context (x : Ledger P α) (y : Ledger P (α × ξ)) :
    hide (pre Prod.fst x + y) = x + hide y := by
  let := Fintype.ofFinite ξ
  obtain ⟨d,rfl⟩ := mint_surj P x
  obtain ⟨e,rfl⟩ := mint_surj P y
  rw [pre_mint, ← mint_prod, hide_mint, hide_mint, ← mint_prod]
  refine mint_eq (.refl _) (fun _ _ _ h => h) ?_ (fun _ => rfl)
  rintro ⟨i,j⟩
  ext a
  simp [blind_eq_sum, Finset.mul_sum]

lemma hide_coin (x : Ledger P (α × ξ)) (c) :
    hide (x + coin c) = hide x + coin c := by
  simpa [add_comm] using hide_context (coin c) x

lemma pre_hide (x : Ledger P (α × ξ)) (f : β → α) :
    pre f (hide x) = hide (pre (Prod.map f id) x) := by
  obtain ⟨d,rfl⟩ := mint_surj P x
  rw [hide_mint, pre_mint, pre_mint, hide_mint]
  rfl

variable [Finite α]

lemma cost_hide (x : Ledger P (α × ξ)) : cost (hide x) = cost x := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite ξ
  obtain ⟨d,rfl⟩ := mint_surj P x
  rw [hide_mint, cost_mint', cost_mint']
  exact P.iso (.refl _) (fun _ _ _ h => h)
    (by simp [blind_eq_sum, Fintype.sum_prod_type]) (fun _ => rfl)

variable [Nonempty α] [Nonempty ξ]

/-- Hiding a full stamp. -/
lemma hide_stamp (p : S) :
    hide (stamp P p (@id (α × ξ))) ≤
    stamp P p id + coin (P.q.width {p} * Real.log (Nat.card ξ)) := by
  have h : stamp P p (@id (α × ξ)) ≤
      pre Prod.fst (stamp P p id) + pre Prod.snd (stamp P p id) := by
    rw [stamp_eq, stamp_eq, stamp_eq, pre_labels, pre_labels, labels_add]
    exact labels_le fun _ _ _ hg e => Prod.ext (hg.1 e) (hg.2 e)
  apply cost_ext
  intro r
  rw [← hide_context, cost_hide]
  refine (cost_mono (add_le_add le_rfl h)).trans ?_
  rw [← add_assoc, ← map_add, cost_prod, cost_stamp, ← add_assoc, cost_coin]

/-- Separating notes stay nonnegative through hiding. Restrict legs to
the outputs possible at a particular fresh symbol; every other fresh
symbol is excluded at at least one leg. -/
lemma hide_nonneg {J : Type} [Fintype J] {Y : J → Type}
    (p : J → S) (f : ∀ j, α × ξ → Y j)
    (sep : ∀ b c : ξ, b ≠ c → ∃ j, ∀ a d : α, f j (a,b) ≠ f j (d,c)) :
    0 ≤ hide (∑ j, stamp P (p j) (f j)) := by
  let := Fintype.ofFinite ξ
  obtain ⟨c⟩ := ‹Nonempty ξ›
  let g j a := f j (a,c)
  let cut (y : ∀ j, Set.range (g j)) : ∀ j, Set.range (f j) :=
    fun j => ⟨y j, by obtain ⟨a,ha⟩ := (y j).property; exact ⟨_,ha⟩⟩
  have cuts (y z) (j) : cut y j = cut z j ↔ y j = z j := by simp [cut, Subtype.ext_iff]
  have pos : 0 ≤ ∑ j, stamp P (p j) (g j) :=
    Finset.sum_nonneg fun j _ => (stock_stamp ..).pos
  apply pos.trans
  unfold stamp
  rw [labels_sum, labels_sum]
  unfold labels
  rw [hide_post]
  refine post_pull cut (fun _ _ _ h j e => (cuts _ _ j).2 (h j e))
    (fun y z h => funext fun j => (cuts _ _ j).1 (congrFun h j)) ?_
  intro y
  ext a
  rw [blind_eq_sum, Finset.sum_eq_single c]
  · simp [funext_iff, Subtype.ext_iff, cut, g]
  · intro b _ h
    obtain ⟨j,hj⟩ := sep b c h
    refine ite_eq_right fun e => ?_
    have hval : f j (a,b) = (y j).val := congrArg Subtype.val (congrFun e j)
    obtain ⟨d,hd⟩ := (y j).property
    exact hj a d (hval.trans hd.symm)
  · simp

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery
