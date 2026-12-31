module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Program
public import OAI.NumberTheory.Langlands.BlochKato.SW.TapeRate
public import OAI.NumberTheory.Langlands.BlochKato.Engine.PrefixAPI
public import OAI.NumberTheory.Langlands.BlochKato.Ink
import OAI.NumberTheory.Langlands.BlochKato.PlanRead
import OAI.NumberTheory.Langlands.BlochKato.Peak
import OAI.NumberTheory.Langlands.Reel.AxisInk

/-!
# Writing both axes

Extending a relative script. Tape viewed with additive payload and deck.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Cal Probability.Langlands.Cov _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open EN Lab Assay
open scoped RealInnerProductSpace
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} [Fintype T]
  {r : Roll K} {k : ℕ}

/-- Additive registers. -/
abbrev WordsLab (B : Movie K n 1) := Engine.hiddenLab B.D n 1
abbrev PinsLab (B : Movie K n 1) (T : Type) [Fintype T] (k : ℕ) :=
  ALab.ofFinite (ReelIx n T → B.D.W k)
abbrev BothLab (B : Movie K n 1) (T : Type) [Fintype T] (k : ℕ) :=
  (WordsLab B k).prod (PinsLab B T k)

lemma Hall.Sound.veil (h : H.Sound) (a) (z : Patch.X B.C k a) :
    Tone.Veil (WordsLab B k) (PinsLab B T k) (H.sound a z) := by
  let b := H.head fun _ => a.label z
  refine ⟨⟨h.sound a z,h.add a z⟩,fun x => ?_⟩
  obtain ⟨m,e⟩ := (b.bij x).2 (b.get (0,0))
  exact ⟨m, le_antisymm ((b.le _ _ _ le_rfl).mpr fun _ ne => absurd (congrFun e _) ne) (h.sound ..)⟩

abbrev Notes (B : Movie K n 1) (T : Type) [Fintype T] (r : Roll K) (k : ℕ) :=
  Script (B.C.surface r k).D (Tape B T k)

variable {s : Notes B T r k} (h : H.Sound)
include h

lemma Hall.Notated.positive (e : H.Notated s) : s.Positive (BothLab B T k) := by
  constructor
  · intro x y
    apply sup_eq_right.mp
    refine Surface.eq_read (fun z => ?_) (fun j p z => ?_) <;>
      simp only [Pi.zero_apply] <;>
      rw [map_sup,map_zero,sup_eq_right]
    · change 0 ≤ s.rel z x y
      rw [e.rel]; exact h.sound ..
    · change 0 ≤ s.axis j p z x y
      rw [e.axis]; exact h.sound ..
  · intro x y v
    apply Surface.eq_read
    · intro z
      change s.rel z _ _ = s.rel z _ _
      rw [e.rel]; exact h.add ..
    · intro j p z
      change s.axis j p z _ _ = s.axis j p z _ _
      rw [e.axis]; exact h.add ..

lemma Hall.Sound.rest {p} (hp : p ∉ H.primes) (j) :
    H.sound (k:=k) (.axis j p) = 0 :=
  funext fun _ => h.sound_off _ _ fun hz => hp (H.axis_mem.mp hz.1)

private lemma one {p} (hp : p ∈ H.primes) (j) :
    ∃ t : Notes B T r k, t.Valid ∧ t.rel = 0 ∧
      t.axis j p = H.sound (.axis j p) ∧
      ∀ i q, (i,q) ≠ (j,p) → t.axis i q = 0 := by
  let d s := (H.seat s).axisDepth j p
  let u (g : B.C.A k) := (H.head fun _ => g).tone d
  refine ⟨B.C.axisInk r k j p u,
    B.C.axisInk_valid r k j p u (h.good hp) (fun _ => Head.good ..), B.C.axisInk_rel .., ?_, ?_⟩
  · funext z
    rw [B.C.axisInk_axis r k j p u (h.good hp),Hall.sound,
      show H.temps (.axis j p) z = d from funext fun s => (h.seat s).axis_depth ..]
    rfl
  · intro i q e
    apply Reel.axisInk_axis_of_ne
    by_cases a : i = j
    · exact .inr fun b => e (Prod.ext a b)
    · exact .inl a

lemma Hall.Sound.inscribe (hv : s.Valid) (hr : s.rel = H.sound .rel) (hz : s.axis = 0) :
    ∃ t : Notes B T r k, t.Valid ∧ H.Notated t ∧ t.relOnly = s := by
  let D := (Finset.univ : Finset Bool) ×ˢ H.primes
  have go (F : Finset (Bool × Nat.Primes)) (hf : F ⊆ D) :
      ∃ t : Notes B T r k, t.Valid ∧ t.rel = H.sound .rel ∧
        ∀ j p, t.axis j p = if (j,p) ∈ F then H.sound (.axis j p) else 0 := by
    induction F using Finset.induction_on with
    | empty => exact ⟨s,hv,hr,by simp [hz]⟩
    | @insert jp F ne ih =>
      obtain ⟨j,p⟩ := jp
      rw [Finset.insert_subset_iff] at hf
      obtain ⟨t,ht,tr,ta⟩ := ih hf.2
      obtain ⟨u,hu,ur,ua,uz⟩ := one (r:=r) (k:=k) h (Finset.mem_product.mp hf.1).2 j
      have z : t.axis j p = 0 := by rw [ta,ite_eq_right ne]
      refine ⟨t+u, ht.add hu (Script.apart_of_read (by simp [ur]) ?_),
        by rw [Script.rel_add_read,tr,ur,add_zero],?_⟩
      · intro i q w
        by_cases e : (i,q) = (j,p)
        · cases e; left; rw [z]; rfl
        · right; rw [uz _ _ e]; rfl
      · intro i q
        rw [Script.axis_add_read,Pi.add_apply,Pi.add_apply]
        by_cases e : (i,q) = (j,p)
        · cases e; simp [z,ua]
        · rw [uz _ _ e,add_zero,ta]
          simp only [Finset.mem_insert,or_iff_right e]
  obtain ⟨t,ht,tr,ta⟩ := go D le_rfl
  refine ⟨t,ht,⟨tr,fun i q => ?_⟩,
    Script.eq_read (by rw [Script.rel_relOnly_read,tr,hr]; simp)
      (by rw [Script.axis_relOnly_read,hz]; simp)⟩
  rw [ta]
  split
  · rfl
  · rename_i e
    simp [D] at e
    rw [h.rest e]

end OAI.NumberTheory.Langlands.BlochKato.SW
