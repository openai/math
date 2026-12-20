module
public import OAI.NumberTheory.BSD.C09.Mask.Portion
public import OAI.NumberTheory.BSD.Prob.Penalty.Basic
public import OAI.NumberTheory.BSD.Cat.Grid.RectDefs

/-!
# Tagged constraints

Given a tag list (portions with cut targets), form the corresponding
penalty and the intersection of rectangular constraints.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
open scoped NNReal

namespace OAI.NumberTheory.BSD.Tags

variable {α β : Type*}

def penalty (P : Tags α) : Penalty α := ⟨P.pen⟩

@[simp] lemma penalty_nil : penalty ([] : Tags α) = 0 := rfl

@[simp] lemma penalty_cons (p : Portion × α) (P : Tags α) :
    penalty (p::P) = Penalty.one p.1.len p.2 + penalty P := by
  ext
  simp [penalty]

lemma penalty_append (P Q : Tags α) : penalty (P++Q) = penalty P + penalty Q :=
  Penalty.ext <| pen_append ..

lemma penalty_on (P : Tags α) (f : α → β) :
    (P.on f).penalty = P.penalty.push f :=
  Penalty.ext <| pen_on ..

lemma mem_penalty (P : Tags α) (x : α) :
    x ∈ P.penalty ↔ ∃ p, (p,x) ∈ P := by
  change x ∈ P.pen.map Prod.snd ↔ _
  simp [pen]

@[simp] lemma penalty_chain (a : ℝ≥0) (p : Penalty α) :
    (chain a p.entries).penalty = p :=
  Penalty.ext <| pen_chain ..

section
variable {L : Type*} [CompleteLattice L]

def inf (P : Tags α) (f : Portion → α → L) : L :=
  ⨅ p ∈ P, f p.1 p.2

lemma le_inf_iff {P : Tags α} {f : Portion → α → L} {x : L} :
    x ≤ P.inf f ↔ ∀ p ∈ P, x ≤ f p.1 p.2 := by
  simp only [inf, le_iInf_iff]

lemma inf_le {P : Tags α} (f : Portion → α → L) {p : Portion × α} (hp : p ∈ P) :
    P.inf f ≤ f p.1 p.2 :=
  le_inf_iff.mp le_rfl p hp

@[simp] lemma inf_nil (f : Portion → α → L) : inf [] f = ⊤ := by
  simp [inf]

@[simp] lemma inf_cons (p : Portion × α) (P : Tags α) (f : Portion → α → L) :
    inf (p::P) f = f p.1 p.2 ⊓ inf P f := by
  apply eq_of_forall_le_iff
  intro x
  rw [_root_.le_inf_iff, le_inf_iff, le_inf_iff]
  exact List.forall_mem_cons

lemma inf_append (P Q : Tags α) (f : Portion → α → L) :
    inf (P++Q) f = inf P f ⊓ inf Q f := by
  induction P with
  | nil => simp
  | cons p ps ih => simp [ih, inf_assoc]

lemma inf_on (P : Tags α) (g : α → β) (f : Portion → β → L) :
    (P.on g).inf f = P.inf fun p x => f p (g x) := by
  induction P with
  | nil => simp
  | cons p ps ih => simp [ih]

lemma map_inf {M : Type*} [CompleteLattice M] (g : L → M)
    (ht : g ⊤ = ⊤) (hi : ∀ x y, g (x ⊓ y) = g x ⊓ g y)
    (P : Tags α) (f : Portion → α → L) :
    g (P.inf f) = P.inf fun p x => g (f p x) := by
  induction P with
  | nil => simp [ht]
  | cons p ps ih => simp [ih, hi]

lemma inf_mono (P : Tags α) {f g : Portion → α → L}
    (h : ∀ p ∈ P, f p.1 p.2 ≤ g p.1 p.2) :
    P.inf f ≤ P.inf g :=
  le_inf_iff.mpr fun p hp => (inf_le _ hp).trans (h p hp)

lemma inf_congr (P : Tags α) {f g : Portion → α → L}
    (h : ∀ p ∈ P, f p.1 p.2 = g p.1 p.2) :
    P.inf f = P.inf g :=
  le_antisymm (P.inf_mono fun p hp => (h p hp).le) (P.inf_mono fun p hp => (h p hp).ge)

end

variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]

/-- The mask conditions with targets. -/
def cond (P : Tags L) (T : Rect L M N) (mask : Portion → M) : N :=
  P.inf fun p C => T.cross C (mask p)

variable (T : Rect L M N) (mask : Portion → M)

@[simp] lemma cond_nil : cond [] T mask = ⊤ := inf_nil _

@[simp] lemma cond_cons (p : Portion × L) (P : Tags L) :
    cond (p::P) T mask = T.cross p.2 (mask p.1) ⊓ cond P T mask :=
  inf_cons ..

lemma cond_append (P Q : Tags L) :
    cond (P++Q) T mask = cond P T mask ⊓ cond Q T mask :=
  inf_append ..

lemma cond_le {P : Tags L} {p : Portion × L} (hp : p ∈ P) :
    P.cond T mask ≤ T.cross p.2 (mask p.1) :=
  inf_le _ hp

lemma le_cond_iff {P : Tags L} {x : N} :
    x ≤ P.cond T mask ↔ ∀ p ∈ P, x ≤ T.cross p.2 (mask p.1) :=
  le_inf_iff

lemma cond_on (P : Tags α) (f : α → L) :
    (P.on f).cond T mask = P.inf fun p C => T.cross (f C) (mask p) :=
  inf_on ..

end OAI.NumberTheory.BSD.Tags
