module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Radiance

/-!
# Wedge space and two-row trace
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open scoped Ac
open bipro

variable {C : Ac} [Abel C] {X Y Z : C} {I : Type} [Finite I]

def wedgeMap (g : I → Mor Y Z) : Mor (copies I Y) (copies (I × I) Z) :=
  lift fun (i,j) => (proj _ j ≫ₐ g i) - (proj _ i ≫ₐ g j)

def wedge (g : I → Mor Y Z) := (wedgeMap g).ker

@[simp] lemma tuple_mem_wedge (g : I → Mor Y Z) (x : I → El Y) :
    tuple x ∈ wedge g ↔ Wedge g x := by
  simp [wedge, wedgeMap, sub_eq_zero, Wedge]

structure Coupled (f : I → Mor X Y) (g : I → Mor Y Z) : Prop where
  monic : (lift f).Monic
  wedge_eq : wedge g = (lift f).range

lemma coupled_of {f : I → Mor X Y} {g : I → Mor Y Z} (hz : Detects f ⊥ ⊥)
    (hw : ∀ x, Wedge g (fun i => f i x))
    (hl : ∀ y, Wedge g y → ∃ x, ∀ i, f i x = y i) :
    Coupled f g := by
  constructor
  · intro _ _ e
    rw [lift_apply, lift_apply, tuple_inj] at e
    exact hz.eq (congrFun e)
  apply le_antisymm
  · intro y hy
    rw [← tuple_eta y] at hy ⊢
    obtain ⟨x,hx⟩ := hl _ ((tuple_mem_wedge ..).mp hy)
    exact ⟨x, by rw [lift_apply, tuple_inj]; exact funext hx⟩
  · rintro _ ⟨x,rfl⟩
    rw [lift_apply, tuple_mem_wedge]
    exact hw _

lemma detects_iff {f : I → Mor X Y} {A : Sb X} {B : Sb Y} :
    Detects f A B ↔ (lift f).pull (rep I B) ≤ A := by
  exact ⟨fun h x hx => h x (by simpa using hx),
    fun h x hx => h (by simpa using hx)⟩

lemma sends_iff {f : I → Mor X Y} {A : Sb X} {B : Sb Y} :
    (∀ i, (f i).Sends A B) ↔ A ≤ (lift f).pull (rep I B) := by
  constructor
  · intro h x hx
    simpa using fun i => h i hx
  · intro h i x hx
    have hy := h hx
    simp at hy
    exact hy i

lemma Coupled.inf {f : I → Mor X Y} {g : I → Mor Y Z} (h : Coupled f g) {A B}
    (hd : Detects f A B) (hs : ∀ i, (f i).Sends A B) :
    wedge g ⊓ rep I B = (lift f).push A := by
  rw [h.wedge_eq, inf_comm, ← Mor.push_pull,
    (detects_iff.mp hd).antisymm (sends_iff.mp hs)]

def trace₂ (g : Bool → Mor Y Z) (B : Sb Y) :=
  (g false).push B ⊔ (g true).push B

lemma trace₂_le {g : Bool → Mor Y Z} {B D} (hg : ∀ i, (g i).Sends B D) :
    trace₂ g B ≤ D :=
  sup_le (Mor.push_le_iff.mpr (hg _)) (Mor.push_le_iff.mpr (hg _))

def det₂ (g : Bool → Mor Y Z) : Mor (copies Bool Y) Z :=
  (proj _ true ≫ₐ g false) - (proj _ false ≫ₐ g true)

lemma wedge_bool (g : Bool → Mor Y Z) : wedge g = (det₂ g).ker := by
  apply Sb.ext
  intro x
  rw [← tuple_eta x]
  rw [tuple_mem_wedge]
  simp [Wedge, det₂, sub_eq_zero, and_iff_left_iff_imp]
  exact Eq.symm

lemma trace₂_eq (g : Bool → Mor Y Z) (B : Sb Y) :
    trace₂ g B = (det₂ g).push (rep Bool B) := by
  apply le_antisymm
  · apply trace₂_le
    rintro (_|_) x hx
    · refine ⟨tuple fun i => if i then x else 0, ?_, ?_⟩ <;> simp [hx, det₂]
    · refine ⟨tuple fun i => if i then 0 else -x, ?_, ?_⟩ <;>
        simp [B.neg_mem hx, det₂]
  · rw [Mor.push_le_iff]
    intro x hx
    change det₂ g x ∈ trace₂ g B
    rw [det₂, Mor.sub_apply, Mor.seq_apply, Mor.seq_apply]
    exact Sb.sub_mem _ ((show (g false).push B ≤ _ from le_sup_left)
      ⟨_, mem_rep.mp hx _, rfl⟩)
      ((show (g true).push B ≤ _ from le_sup_right) ⟨_, mem_rep.mp hx _, rfl⟩)

lemma sends_sup {f : Mor X Y} {A B A' B'} (h : f.Sends A B) (h' : f.Sends A' B') :
    f.Sends (A ⊔ A') (B ⊔ B') := by
  change A ⊔ A' ≤ f.pull (B ⊔ B')
  rw [← Mor.push_le_iff, Mor.push_sup]
  exact sup_le_sup (Mor.push_le_iff.mpr h) (Mor.push_le_iff.mpr h')

variable [Measured C]

lemma Coupled.rk_trace₂ {f : Bool → Mor X Y} {g : Bool → Mor Y Z}
    (h : Coupled f g) (B : Sb Y) :
    rk (trace₂ g B) = 2 * rk B - rk ((lift f).pull (rep Bool B)) := by
  have e := (det₂ g).gap_gc (rep Bool B) ⊥
  rw [gap, inf_bot_eq, Sb.rk_bot, sub_zero, ← trace₂_eq, gap, Mor.pull_bot, ← wedge_bool,
    h.wedge_eq, ← Mor.push_pull, rk_rep] at e
  rw [e, Sb.rk_eq ((lift f).push _), (len C).sb_push_monic h.monic, ← Sb.rk_eq]
  simp

lemma Coupled.detect_iff {f : Bool → Mor X Y} {g : Bool → Mor Y Z} (h : Coupled f g)
    {A B D} (hs : ∀ i, (f i).Sends A B) (ht : ∀ i, (g i).Sends B D)
    (he : 2 * rk B = rk A + rk D) :
    Detects f A B ↔ trace₂ g B = D := by
  rw [detects_iff]
  have l := sends_iff.mp hs
  have r := trace₂_le ht
  have e := h.rk_trace₂ B
  constructor
  · intro h
    rw [h.antisymm l] at e
    by_contra ne
    linarith [rk_strictMono (r.lt_of_ne ne)]
  · intro h
    rw [h] at e
    by_contra n
    linarith [rk_strictMono (lt_of_le_not_ge l n)]

structure Reflects (f : Bool → Mor X Y) (g : Bool → Mor Y Z)
    (A : Sb X) (B : Sb Y) (D : Sb Z) : Prop where
  left (i) : (f i).Sends A B
  right (i) : (g i).Sends B D
  euler : 2 * rk B = rk A + rk D
  detect : Detects f A B

lemma Reflects.trace {f : Bool → Mor X Y} {g : Bool → Mor Y Z}
    {A B D} (ha : Reflects f g A B D) (h : Coupled f g) :
    trace₂ g B = D :=
  (h.detect_iff ha.left ha.right ha.euler).mp ha.detect

lemma Coupled.detect_sup {f : Bool → Mor X Y} {g : Bool → Mor Y Z} (h : Coupled f g)
    {A B D A' B' D'} (ha : Reflects f g A B D) (ha' : Reflects f g A' B' D')
    (he : 2 * rk (B ⊔ B') = rk (A ⊔ A') + rk (D ⊔ D')) :
    Detects f (A ⊔ A') (B ⊔ B') := by
  apply (h.detect_iff _ _ he).mpr
  · rw [← ha.trace h, ← ha'.trace h]
    unfold trace₂
    rw [Mor.push_sup, Mor.push_sup, sup_sup_sup_comm]
  · exact fun i => sends_sup (ha.left i) (ha'.left i)
  · exact fun i => sends_sup (ha.right i) (ha'.right i)

omit [Measured C]

open ED
variable {d S : Type} [Fintype d] [Division] [TorsionData] [TorsionLaws]
  {w : S → Width d} {V : S → C} {a : Ray w V}

lemma Pillar.coupled {u : Width d} {f : I → Fun d} (hf : Pillar u f)
    (ha : a.Radiant) {s t r : S} (ht : w t - w s = u) (hr : w r - w t = u) :
    Coupled (a.tube s t f) (a.tube t r f) :=
  coupled_of (hf.detect ha ha.zero ht) (hf.wedge a ht hr)
    (fun _ => hf.lift ha ht hr)

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
