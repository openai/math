module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Microlocal
public import OAI.NumberTheory.Langlands.BlochKato.Script

/-!
# Germs and thermal scripts

Criterion to realize a script presentation-independently.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Lab Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

namespace Surface

open Analysis.Langlands

variable (B : Surface G)

/-- Relative probe. -/
def relLens (z : TimeGroup G) : LHom B.D ℝ where
  toFun d := B.age d z
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  map_sup' _ _ := by simp
  map_inf' _ _ := by simp

/-- Axis probe. -/
def sideLens (i : Bool) (p : Nat.Primes) (z : Phase G p) : LHom B.D ℝ where
  toFun d := B.depth p (B.side i d) z
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  map_sup' _ _ := by simp
  map_inf' _ _ := by simp

inductive Lens : LHom B.D ℝ → Prop
| rel z : Lens (B.relLens z)
| side i p z : Lens (B.sideLens i p z)

lemma reflect_germs {M : Type} [Lattice M] [Twists M B.D] {x y : M}
    (h : ∀ p : Probe B.D, (∀ᶠ a in p.toFilter, B.Lens a) → Same p x y) :
    x = y := by
  refine eq_of_same (B:={a | B.Lens a}) ⟨_,.rel 1⟩ ?_ h
  intro d hd
  apply B.extDiv
  · rw [map_zero]; exact Age.ext fun z => hd _ (.rel z)
  intro i
  exact B.axis_ext fun p => by simp; exact Mask.ext fun z => hd _ (.side i p z)

end Surface

namespace Script

variable {D : DivSys} {A : Lab finiteKit} {ι : Type} [Fintype ι] {B : Surface G}

def peek (s : Script D A) (p : LHom D ℝ) : Tone A :=
  fun a b => p (s a b)

lemma peek_chart (d : ι → D) (t : ι → Tone A) (p : LHom D ℝ) :
    (chart d t).peek p = ∑ i, p (d i) • t i := by
  ext a b
  simp [peek,chart,single,Finset.sum_apply,mul_comm]

variable {d : ι → B.D} {t : ι → Tone A} {p : Probe B.D}

lemma peek_lit (h : Good d t) {i} (hi : Lit p (d i)) :
    ∀ᶠ a in p.toFilter, (chart d t).peek a = a (d i) • t i := by
  have hh : ∀ᶠ a in p.toFilter, ∀ j, j ≠ i → a (d j) = 0 :=
    eventually_all.mpr fun _ => eventually_all.mpr fun e => Separate.dark (h.sep e.symm) hi
  filter_upwards [hh] with a ha using (peek_chart ..).trans
    (Fintype.sum_eq_single i fun j e => by simp [ha j e])

lemma peek_dark (h : ∀ i, Dark p (d i)) :
    ∀ᶠ a in p.toFilter, (chart d t).peek a = 0 := by
  filter_upwards [eventually_all.mpr h] with a ha
  simp [peek_chart,ha]
variable {M : Type} [Lattice M] [Twists M B.D]

/-- Trying to interpret a single slot. -/
structure Spray (o : M) (paint : B.D → Tone A → M) : Prop where
  near {d : B.D} {t : Tone A} : B.Slot d → t.Good → Near d o (paint d t)
  zero {d : B.D} {t : Tone A} : B.Slot d → t.Good → t = 0 → paint d t = o
  consistent {p : Probe B.D} {d e : B.D} {t u : Tone A} : B.Slot d → B.Slot e → t.Good → u.Good →
    ∀ c : ℝ, 0 < c → c • t = u → (∀ᶠ a in p.toFilter, a d = a (c • e)) →
      Same p (paint d t) (paint e u)

variable {o : M} {paint : B.D → Tone A → M}

namespace Spray

variable (H : Spray o paint)
include H

private lemma tag_zero {d : B.D} {t : Tone A} (h : B.Slot d) (ht : t.Good)
    (e : ∀ᶠ a in p.toFilter, a d • t = 0) :
    Same p (paint d t) o := by
  by_cases he : t = 0
  · rw [H.zero h ht he]
  · exact (H.near h ht).symm.same (e.mono fun _ ha => (smul_eq_zero.mp ha).resolve_right he)

lemma tag_eq {d t e u} (h : B.Slot d) (ht : t.Good) (k : B.Slot e) (hu : u.Good)
    (hab : ∀ᶠ a in p.toFilter, a d • t = a e • u) :
    Same p (paint d t) (paint e u) := by
  by_cases hz : ∀ᶠ a in p.toFilter, a d • t = 0
  · exact (H.tag_zero h ht hz).trans (H.tag_zero k hu
      ((hab.and hz).mono fun _ r => r.1.symm.trans r.2)).symm
  obtain ⟨a,hz,ha⟩ := ((not_eventually.mp hz).and_eventually hab).exists
  have hd : 0 < a d := lt_of_le_of_ne (a.nonneg h.nonneg) (fun e => hz (by rw [←e,zero_smul]))
  have he : 0 < a e := lt_of_le_of_ne (a.nonneg k.nonneg) (fun e => hz (by rw [ha,←e,zero_smul]))
  let c := (a e)⁻¹ * a d
  have hc : c • t = u := by rw [mul_smul,ha, inv_smul_smul₀ he.ne']
  apply H.consistent h k ht hu c (by unfold c; positivity) hc
  filter_upwards [hab] with b hb
  rw [← hc,smul_smul,mul_comm] at hb
  rw [map_smul,smul_eq_mul]
  exact smul_left_injective ℝ (right_ne_zero_of_smul hz) hb

lemma witness (h : Good d t) {x : M} (hx : Paste o Finset.univ d (fun i => paint (d i) (t i)) x)
    (p : Probe B.D) (ht₀ : (0 : Tone A).Good) :
    ∃ d' t', B.Slot d' ∧ (t' : Tone A).Good ∧
      (∀ᶠ a in p.toFilter, (chart d t).peek a = a d' • t') ∧ Same p x (paint d' t') := by
  rcases slot_cases (s:=Finset.univ) p (fun i _ => (h.slot i).nonneg) with h|⟨i,hi,hl⟩
  · refine ⟨0,0,.zero,ht₀, ?_, ?_⟩
    · simpa using peek_dark (t:=t) (fun i => h i (Finset.mem_univ i))
    · rw [H.zero .zero ht₀ rfl]
      exact hx.dark h
  · exact ⟨_,_,h.slot i,h.tone i,peek_lit h hl,hx.lit hi hl⟩

lemma spec (h : Good d t) :
    Paste o Finset.univ d (fun i => paint (d i) (t i))
      (paste o Finset.univ d (fun i => paint (d i) (t i))) :=
  paste_spec ⟨fun i _ => (h.slot i).nonneg,fun _ _ _ _ e => h.sep e⟩
    fun i _ => H.near (h.slot i) (h.tone i)

theorem equal {κ : Type} [Fintype κ] {e : κ → B.D} {u : κ → Tone A}
    (h : Good d t) (k : Good e u) (eqn : chart d t = chart e u)
    (ht₀ : (0 : Tone A).Good) :
    paste o Finset.univ d (fun i => paint (d i) (t i)) =
      paste o Finset.univ e (fun i => paint (e i) (u i)) := by
  refine B.reflect_germs fun p _ => ?_
  obtain ⟨_,_,hd,ht,hx,g⟩ := H.witness h (H.spec h) p ht₀
  obtain ⟨_,_,he,hu,hy,r⟩ := H.witness k (H.spec k) p ht₀
  rw [eqn] at hx
  exact g.trans ((H.tag_eq hd ht he hu ((hx.and hy).mono fun _ e => e.1.symm.trans e.2)).trans r.symm)

end Spray

end Script
end OAI.NumberTheory.Langlands.BlochKato
