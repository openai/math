module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Band.Subdivision
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Filter.Basic

/-!
# Partitions

Tree-shaped partitions by intervals. Filter of fine partitions.
-/

@[expose] public section
noncomputable section
open Filter
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Band

/-- Binary partition tree. -/
inductive Tree : Band → Type
  | tip (I) : Tree I
  | fork {I L H} (s : Split I L H) (l : Tree L) (h : Tree H) : Tree I

variable {I : Band}

namespace Tree

/-- A predicate holds on all leaves. -/
def Every (P : Band → Prop) : {I : Band} → Tree I → Prop
  | _, tip I => P I
  | _, fork _ l h => Every P l ∧ Every P h

theorem Every.mono {P Q : Band → Prop} {t : Tree I} (h : t.Every P)
    (h' : ∀ J ≤ I, P J → Q J) : t.Every Q := by
  induction t with
  | tip => exact h' _ le_rfl h
  | fork s _ _ ih jh =>
    exact ⟨ih h.1 (fun _ a => h' _ (a.trans s.left)),
           jh h.2 (fun _ a => h' _ (a.trans s.right))⟩

theorem Every.and {P Q : Band → Prop} {t : Tree I} (h : t.Every P) (k : t.Every Q) :
    t.Every (fun J => P J ∧ Q J) := by
  induction t with
  | tip => exact ⟨h,k⟩
  | fork _ _ _ ih jh => exact ⟨ih h.1 k.1,jh h.2 k.2⟩

theorem every (t : Tree I) {P : Band → Prop} (h : ∀ J ≤ I, P J) : t.Every P := by
  induction t with
  | tip => exact h _ le_rfl
  | fork s _ _ ih jh =>
    exact ⟨ih (fun _ a => h _ (a.trans s.left)),
           jh (fun _ a => h _ (a.trans s.right))⟩

def total (f : Band → ℝ) : {I : Band} → Tree I → ℝ
  | _, tip I => f I
  | _, fork _ l h => total f l + total f h

theorem total_le {f g : Band → ℝ} {t : Tree I}
    (h : t.Every (fun J => f J ≤ g J)) :
    t.total f ≤ t.total g := by
  induction t with
  | tip => exact h
  | fork _ _ _ ih jh => exact add_le_add (ih h.1) (jh h.2)

theorem total_mono (t : Tree I) {f g : Band → ℝ}
    (h : ∀ J ≤ I, f J ≤ g J) : t.total f ≤ t.total g :=
  total_le (t.every h)

theorem total_congr (t : Tree I) {f g : Band → ℝ}
    (h : ∀ J ≤ I, f J = g J) : t.total f = t.total g :=
  le_antisymm (t.total_mono (fun J a => (h J a).le)) (t.total_mono (fun J a => (h J a).ge))

theorem total_mul (t : Tree I) (c : ℝ) (f : Band → ℝ) :
    t.total (fun J => c * f J) = c * t.total f := by
  induction t with
  | tip => rfl
  | fork _ _ _ ih jh => rw [total, ih, jh, ← mul_add, total]

theorem total_add (t : Tree I) (f g : Band → ℝ) :
    t.total (fun J => f J + g J) = t.total f + t.total g := by
  induction t with
  | tip => rfl
  | fork _ _ _ ih jh => rw [total, ih, jh, add_add_add_comm, total, total]

end Tree

/-- Filter of fine partitions. -/
def fine (I : Band) : Filter (Tree I) where
  sets := {S | ∃ ε : ℝ, 0 < ε ∧ ∀ t : Tree I, t.Every (fun J => J.span ≤ ε) → t ∈ S}
  univ_sets := ⟨1, one_pos, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨ε,hε,h⟩ hst
    exact ⟨ε,hε, fun t a => hst (h t a)⟩
  inter_sets := by
    rintro _ _ ⟨a,ha,h⟩ ⟨b,hb,k⟩
    exact ⟨min a b, lt_min ha hb, fun t ht =>
      ⟨h t (ht.mono fun _ _ hz => hz.trans (min_le_left ..)),
       k t (ht.mono fun _ _ hz => hz.trans (min_le_right ..))⟩⟩

theorem eventually_fine {P : Band → Prop} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ J ≤ I, J.span ≤ ε → P J) : ∀ᶠ t in fine I, t.Every P :=
  ⟨ε, hε, fun _ a => a.mono h⟩

instance (I : Band) : (fine I).NeBot := by
  suffices ∅ ∉ fine I by
    exact ⟨fun h => this (by rw [h]; exact Filter.mem_bot)⟩
  rintro ⟨ε,hε,h⟩
  have hex := I.induction_small (fun J => ∃ t : Tree J, t.Every (fun K => K.span ≤ ε))
    hε (fun J _ h => ⟨Tree.tip J,h⟩) (by
      rintro _ _ _ _ s ⟨l,a⟩ ⟨r,b⟩
      exact ⟨Tree.fork s l r, a, b⟩)
  obtain ⟨t,a⟩ := hex
  exact h t a

end OAI.NumberTheory.Langlands.BlochKato.TP.Band
