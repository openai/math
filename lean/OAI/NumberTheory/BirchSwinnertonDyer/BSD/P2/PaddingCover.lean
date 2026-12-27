module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingPanel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-!
# Separation by padding

Recall `Separated p q` asks for null majorants that are apart. We cover p by
adding a nonnegative panel for -p, and similarly q. Suitable panel choices work
if the seams are apart and each has support bounded on at least one side; for
controlled families these bounds should grow at most linearly.

In particular this includes time separation (an intermediate threshold)
and the compact apart case. No positivity assumption is needed: the majorants
need only be effective when the original seams are.
-/

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

namespace Seam

/-- Add effective padding to make a seam null. -/
def cover (p : Seam) (T : ℝ) (i : Fin 3) (v : Bool) :=
  p + (-p).panel T i v

variable (p : Seam) (T : ℝ) (i : Fin 3) (v : Bool)

lemma le_cover : p ≤ p.cover T i v := le_add_of_nonneg_right (panel_nonneg _ _ _ _)

lemma cover_nulls : p.cover T i v ∈ nulls Seam := by
  rw [cover, add_comm, ← sub_neg_eq_add]
  exact panel_nulls ..

@[simp] lemma zero_cover : cover 0 T i v = 0 := by simp [cover]

lemma cover_atLevel {p : Seam} {F : Level} (hp : p.AtLevel F) (T i v) :
    (p.cover T i v).AtLevel F :=
  hp.add (panel_atLevel (p := -p) hp.neg T i v)

variable {p T i v}

lemma cover_support {z} (h : p.cover T i v z ≠ 0) :
    p z ≠ 0 ∨ z.t ∈ P1.Room.bank T i v := by
  by_cases hp : p z = 0
  · right
    have : (-p).panel T i v z ≠ 0 := fun hn => h (by simp [cover, hp, hn])
    exact panel_support this
  · exact .inl hp

/-- If true, support bounded below by -L; else support bounded above by L. -/
def OneSided (p : Seam) (b : Bool) (L : ℝ) : Prop :=
  ∀ z, p z ≠ 0 → if b then -L ≤ z.t else z.t ≤ L

variable {b c : Bool} {L M : ℝ}

lemma OneSided.mono (hp : p.OneSided b L) (h : L ≤ M) : p.OneSided b M := by
  intro z hz
  split
  · exact (neg_le_neg h).trans (by simpa [*] using hp z hz)
  · exact le_trans (by simpa [*] using hp z hz) h

private def side (b : Bool) (L : ℝ) := if b then -L else L

private lemma cross {z} (hp : p.OneSided b L) (hz : p z ≠ 0)
    (hb : z.t ∈ P1.Room.bank (side b L) i b) : False := by
  have h := hp z hz
  have h' := (P1.Room.bank_near hb).1
  cases b <;> simp [side] at h h' <;> linarith

variable {q : Seam}

private lemma apart_cover (hp : p.OneSided b L) (hq : q.OneSided c L)
    (hL : 0 ≤ L) (h : apart p q) :
    apart (p.cover (side c L) 0 c) (q.cover (side b L) 1 b) := by
  intro z
  by_contra! hz
  rcases cover_support hz.1 with hp' | hp' <;> rcases cover_support hz.2 with hq' | hq'
  · exact hq' ((h z).resolve_left hp')
  · exact cross hp hp' hq'
  · exact cross hq hq' hp'
  · by_cases he : b = c
    · subst c
      have := P1.Room.bank_sep (by decide) hp' hq'
      norm_num at this
    · have a := (P1.Room.bank_near hp').1
      have d := (P1.Room.bank_near hq').1
      cases b <;> cases c <;> simp [side] at a d he <;> linarith

lemma separated (hp : p.OneSided b L) (hq : q.OneSided c M)
    (h : apart p q) : Separated p q :=
  ⟨_, cover_nulls .., _, cover_nulls ..,
    p.le_cover _ _ _, q.le_cover _ _ _,
    apart_cover (hp.mono (le_trans (le_max_left ..) (le_max_right ..)))
      (hq.mono (le_trans (le_max_right ..) (le_max_right ..))) (le_max_left ..) h⟩

lemma separated_of_compact (hp : p.Compact) (hq : q.Compact)
    (h : apart p q) : Separated p q := by
  obtain ⟨L,hp⟩ := hp
  obtain ⟨M,hq⟩ := hq
  exact separated (b := false) (c := false)
    (fun z hz => (abs_le.mp (hp z hz)).2)
    (fun z hz => (abs_le.mp (hq z hz)).2) h

lemma apart_of_time (hp : ∀ z, p z ≠ 0 → z.t ≤ T)
    (hq : ∀ z, q z ≠ 0 → T ≤ z.t) : apart p q := by
  intro z
  by_cases hz : q z = 0
  · exact .inr hz
  · left
    have he : Set.EqOn (fun t => p ⟨t,z.g⟩) (fun _ => 0) (Set.Ioi T) :=
      fun t ht => by_contra fun hn => (hp _ hn).not_gt ht
    have := he.closure (p.smooth.contDiff z.g).continuous continuous_const
    rw [closure_Ioi] at this
    exact this (hq _ hz)

lemma separated_of_time (hp : ∀ z, p z ≠ 0 → z.t ≤ T)
    (hq : ∀ z, q z ≠ 0 → T ≤ z.t) : Separated p q :=
  separated (b := false) (c := true) (M := -T) hp
    (by simpa [OneSided]) (apart_of_time hp hq)

end Seam

variable {I : Type} {u : I → ℝ}

lemma Controlled.cover {p : I → Seam} {T : I → ℝ}
    (hp : Controlled u p) (hT : Lin u T) (j : I → Fin 3) (v : I → Bool) :
    Controlled u (fun i => (p i).cover (T i) (j i) (v i)) :=
  hp.add (hp.weakCtrl.neg.panel hT j v)

namespace Seam

variable {p q : Ctrl u Seam} {b c : I → Bool} {L M : I → ℝ}

lemma separated_ctrl (hL : Lin u L) (hM : Lin u M)
    (hp : ∀ i, (p i).OneSided (b i) (L i)) (hq : ∀ i, (q i).OneSided (c i) (M i))
    (h : apart p q) : Separated p q := by
  let R i := max 0 (max (L i) (M i))
  have hR : Lin u R := (Lin.const u 0).max (hL.max hM)
  have hs (d : I → Bool) : Lin u (fun i => side (d i) (R i)) :=
    Lin.ite (fun i => d i) hR.neg hR
  refine ⟨⟨_, p.controlled.cover (hs c) (fun _ => 0) c⟩, fun i => cover_nulls ..,
    ⟨_, q.controlled.cover (hs b) (fun _ => 1) b⟩, fun i => cover_nulls ..,
    fun i => (p i).le_cover _ _ _, fun i => (q i).le_cover _ _ _, fun i => ?_⟩
  exact apart_cover ((hp i).mono ((le_max_left ..).trans (le_max_right ..)))
    ((hq i).mono ((le_max_right ..).trans (le_max_right ..))) (le_max_left ..) (h i)

lemma separated_of_short (hp : Short u p) (hq : Short u q)
    (h : apart p q) : Separated p q := by
  obtain ⟨_,hL,hp⟩ := hp
  obtain ⟨_,hM,hq⟩ := hq
  exact separated_ctrl (b := fun _ => false) (c := fun _ => false) hL hM
    (fun i z hz => (abs_le.mp (hp i z hz)).2)
    (fun i z hz => (abs_le.mp (hq i z hz)).2) h

lemma separated_ctrl_of_time (hL : Lin u L)
    (hp : ∀ i z, p i z ≠ 0 → z.t ≤ L i)
    (hq : ∀ i z, q i z ≠ 0 → L i ≤ z.t) : Separated p q :=
  separated_ctrl (b := fun _ => false) (c := fun _ => true) hL hL.neg hp
    (by simpa [OneSided]) (fun i => apart_of_time (hp i) (hq i))

end Seam
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
