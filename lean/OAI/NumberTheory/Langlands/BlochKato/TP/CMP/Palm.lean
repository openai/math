module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sys

/-!
# Local axioms for a palm system
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
open DC Function

abbrev ShortFan (h : ℝ) := { D : Fan // D.Short h }

/-- A presheaf on short fans only. -/
abbrev Germ (R : Type) [Ring R] (h : ℝ) := Sys R (ShortFan h)

variable {R : Type} [Ring R] {h : ℝ}

abbrev Sys.fans (X : Sys R Area) : Sys R Fan := X.reindex Fan.area Fan.area_mono

abbrev Sys.germ (X : Sys R Area) (h : ℝ) : Germ R h :=
  X.reindex (fun x : ShortFan h ↦ x.1.area) (fun _ _ a ↦ Fan.area_mono a)

abbrev Sys.Hom.germ {X Y : Sys R Area} (f : X.Hom Y) (h : ℝ) :
    (X.germ h).Hom (Y.germ h) :=
  f.reindex (fun x : ShortFan h ↦ x.1.area) (fun _ _ a ↦ Fan.area_mono a)

namespace Fan

/-- Delete the indicated leaves; leaves retained use the original windows. -/
def prune (D : Fan) (s : Finset ℕ) : Fan where
  face := D.face \ (D.leaves ∩ s)
  root := D.root
  rooted := by simp [D.rooted, leaves]
  win := D.win

lemma eq_of {D E : Fan} (hf : D.face = E.face) (hr : D.root = E.root)
    (hw : D.win = E.win) : D = E := by
  cases D; cases E; cases hf; cases hr; cases hw; rfl

lemma face_prune {D : Fan} {s : Finset ℕ} (hs : s ⊆ D.leaves) :
    (D.prune s).face = D.face \ s := by simp [prune, Finset.inter_eq_right.mpr hs]

@[simp] lemma root_prune (D : Fan) (s) : (D.prune s).root = D.root := rfl

@[simp] lemma win_prune (D : Fan) (s) : (D.prune s).win = D.win := rfl

@[simp] lemma leaves_prune (D : Fan) (s) : (D.prune s).leaves = D.leaves \ s := by
  ext
  simp only [leaves, prune, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_inter]
  tauto

@[simp] lemma prune_empty (D : Fan) : D.prune ∅ = D :=
  eq_of (by simp [prune]) rfl rfl

lemma prune_mono (D : Fan) : Monotone D.prune := by
  intro s t h
  exact mk_le (sdiff_le_sdiff le_rfl (inf_le_inf le_rfl h)) (fun _ _ ↦ le_rfl)

lemma le_prune (D : Fan) (s) : D ≤ D.prune s :=
  D.prune_empty.ge.trans (D.prune_mono bot_le)

lemma short_prune {D : Fan} (hD : D.Short h) (s) : (D.prune s).Short h := by
  intro i hi
  rw [leaves_prune, Finset.mem_sdiff] at hi
  exact hD i hi.1

abbrev ins (D : Fan) (I : Finset ℕ) : Strip Fan ℕ where
  live s := s ⊆ I
  mid _ e _ p := p.trans e
  area s _ := D.prune (I \ s)
  anti _ _ e := D.prune_mono (sdiff_le_sdiff le_rfl e)

/-- Independently shrinking windows. -/
def trim (D : Fan) (v : ℕ → Win) (s : Finset ℕ) : Fan :=
  { D with win i := if i ∈ s then v i else D.win i }

@[simp] lemma face_trim (D : Fan) (v s) : (D.trim v s).face = D.face := rfl

@[simp] lemma root_trim (D : Fan) (v s) : (D.trim v s).root = D.root := rfl

@[simp] lemma leaves_trim (D : Fan) (v s) : (D.trim v s).leaves = D.leaves := rfl

lemma win_trim (D : Fan) (v s i) :
    (D.trim v s).win i = if i ∈ s then v i else D.win i := rfl

@[simp] lemma trim_empty (D : Fan) (v) : D.trim v ∅ = D := by simp [trim]

lemma trim_singleton (D : Fan) (v i) : D.trim v {i} = D.atLeaf i (v i) := by
  refine eq_of rfl rfl (funext fun j ↦ ?_)
  obtain rfl|hne := eq_or_ne j i
  · simp [win_trim, atLeaf]
  simp [win_trim, atLeaf, hne]

lemma trim_anti (D : Fan) {v} (hv : v ≤ D.win) {s t} (hst : s ⊆ t) :
    Shrink (D.trim v t) (D.trim v s) := by
  refine ⟨rfl,rfl,fun i _ ↦ ?_⟩
  by_cases h : i ∈ s
  · simp [win_trim, h, hst h]
  by_cases k : i ∈ t
  · simpa [win_trim,h,k] using hv i
  simp [win_trim,h,k]

lemma trim_shrink (D : Fan) {v} (hv : v ≤ D.win) (s) : Shrink (D.trim v s) D := by
  simpa using D.trim_anti hv (Finset.empty_subset s)

abbrev trimScene (D : Fan) (v) (hv : v ≤ D.win) (I : Finset ℕ) : Strip Fan ℕ where
  live s := s ⊆ I
  mid _ e _ p := p.trans e
  area s _ := D.trim v s
  anti _ _ h := (D.trim_anti hv h).le

end Fan

abbrev Strip.short (S : Strip Fan ℕ) (h)
    (hs : ∀ s t, (S.area s t).Short h) : Strip (ShortFan h) ℕ where
  live := S.live
  area s t := ⟨S.area s t, hs s t⟩
  mid := S.mid
  anti := S.anti

abbrev Fan.insShort (D : Fan) (I) (hd : D.Short h) :=
  (D.ins I).short h (fun _ _ ↦ Fan.short_prune hd _)

abbrev Fan.trimShort (D : Fan) (v) (hv : v ≤ D.win) (I) (hd : D.Short h) :=
  (D.trimScene v hv I).short h (fun s _ ↦ (D.trim_shrink hv s).short hd)

namespace Sys

/-- Top-degree concentration axiom for appending leaves to a short fan,
when each added window has mass greater than the bandwidth at that leaf. -/
def Inserts (X : Germ R h) (b : ℕ → ℝ) : Prop :=
  ∀ (D : Fan) (hd : D.Short h) (I), I ⊆ D.leaves →
    (∀ i ∈ I, b i < (D.win i).mass) →
    ∀ i : ℤ, i < I.card →
    Subsingleton ((X.cell (D.insShort I hd)).total.H i)

/-- Acyclicity in degree one for shrinking all leaves. -/
def Trims (X : Germ R h) : Prop :=
  ∀ (D : Fan) (hd : D.Short h) (v) (hv : v ≤ D.win),
    Subsingleton ((X.cell (D.trimShort v hv D.leaves hd)).total.H 1)

/-- Shrinking windows induces a surjective map. -/
def Shrinks (X : Sys R Area) : Prop :=
  ∀ {D E : Fan} (s : D.Shrink E), Surjective (X.res (Fan.area_mono s.le))

/-- Axioms used for join comparison. -/
structure Palm (X : Sys R Area) (b : ℕ → ℝ) (h : ℝ) : Prop where
  width (i) : 0 < b i
  horizon : 0 < h
  sheaf : X.Sheaf
  shrinks : X.Shrinks
  inserts : (X.germ h).Inserts b

/-- Effective gluing of sections on a square. -/
def Pulls {U : Type} [Preorder U] (X : Sys R U)
    {A B C D : U} (b : B ≤ A) (c : C ≤ A) (p : D ≤ B) (q : D ≤ C) : Prop :=
  ∀ x y, X.res p x = X.res q y →
    ∃! z, X.res b z = x ∧ X.res c z = y

/-- Short-fan sheaf axiom in terms of elementary subdivision. -/
structure Local (X : Germ R h) : Prop where
  horizon : 0 < h
  cut (A : Fan) (ha : A.Short h) (c : A.Cut) :
    X.Pulls
      (show (⟨c.l,c.short_l ha⟩ : ShortFan h) ≤ ⟨A,ha⟩ from c.l_le)
      (show (⟨c.r,c.short_r ha⟩ : ShortFan h) ≤ ⟨A,ha⟩ from c.r_le)
      (show (⟨c.m,c.short_m ha⟩ : ShortFan h) ≤ _ from c.le_l)
      (show (⟨c.m,c.short_m ha⟩ : ShortFan h) ≤ _ from c.le_r)

lemma Hom.inserts {X Y : Germ R h} (f : X.Hom Y) (bij : ∀ D, Bijective (f.app D))
    {b} (hyp : Y.Inserts b) : X.Inserts b := by
  intro D hd I hi hm i hi'
  have inj := (f.cell_total_quasi (S := D.insShort I hd) (fun _ _ ↦ bij _) i).1
  exact ⟨fun _ _ ↦ inj ((hyp D hd I hi hm i hi').allEq _ _)⟩

lemma Hom.trims {X Y : Germ R h} (f : X.Hom Y) (bij : ∀ D, Bijective (f.app D))
    (hyp : Y.Trims) : X.Trims := by
  intro D hd v hv
  have inj := (f.cell_total_quasi (S := D.trimShort v hv D.leaves hd)
    (fun _ _ ↦ bij _) 1).1
  exact ⟨fun _ _ ↦ inj ((hyp D hd v hv).allEq _ _)⟩

lemma Palm.lower {X : Sys R Area} {b h'} (p : X.Palm b h) (hp : 0 < h') (le : h' ≤ h) :
    X.Palm b h' :=
  ⟨p.width, hp, p.sheaf, p.shrinks, fun D hd ↦ p.inserts D (hd.mono le)⟩

lemma germ_res (X : Sys R Area) {D E : ShortFan h} (p : D ≤ E) :
    (X.germ h).res p = X.res (Fan.area_mono p) := rfl

lemma Hom.germ_app {X Y : Sys R Area} (f : X.Hom Y) (D : ShortFan h) :
    (f.germ h).app D = f.app D.val.area := rfl

end Sys

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
