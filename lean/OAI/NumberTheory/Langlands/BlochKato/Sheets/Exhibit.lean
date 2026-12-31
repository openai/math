module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Mild
public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Original
public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Stage
import OAI.NumberTheory.Langlands.BlochKato.Sheets.Tale.Compile

/-!
# Centered representatives for tilted poles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory _root_.Topology Filter
open Transverse
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {p : Nat.Primes}
  {m : Mesh} {E : Type} [CompleteLattice E] [Ranked E]
  {P Q : Part E}
  {F : Fam B.D} {R : Radar F} {M : F.Model}

namespace Glass
variable (g : Glass F E) {u : Nib B} {z : PhasePair G p} {s c : ℝ}

def mount (M : F.Model) (z : PhasePair G p) (s) (u : Nib B) (a : Mappe P ℝ)
    (c : ℝ) (t : ℝ) :=
  g.pull M z s u a t ⊓ F.triangle p s (t-c) M.val

/-- Window inequalities for a tilt (a) and original (b). -/
def Covered (u : Nib B) (z : PhasePair G p) (s : ℝ) (a : Mappe P ℝ) (b : Mappe Q ℝ)
    (c : ℝ) :=
  0 ≤ c ∧ (∀ i, u.foot z s - a.val i ≤ c) ∧
    ∃ k, (∀ i, k ≤ u.foot z s - a.val i) ∧ (∀ i, u.foot z s - b.val i ≤ k+c)

variable {a : Mappe P ℝ} {b : Mappe Q ℝ}

lemma Covered.house (v : Covered u z s a b c) (l : M.val ≤ base F u) :
    Housed M p s c (g.mount M z s u a c) :=
  fun t => ⟨le_inf
    (le_inf (F.triangle_le ..) ((F.triangle_mono p s (t+c) l).trans
      (g.cone_le (fun i => add_le_add le_rfl (v.2.1 i)))))
    (F.triangle_anti _ _ (by linarith only [v.1]) _), inf_le_right⟩

variable {g}

lemma Covered.haze {j : Gap F} (hs : 0 < s) (v : Covered u z s a b c)
    (h : Haze s j (fun t => F.triangle p s t M.val) (g.pull M z s u b)) :
    Haze s j (g.mount M z s u a c) (g.pull M z s u a) := by
  obtain ⟨k,lo,hi⟩ := v.2.2
  refine ⟨Thin.le (fun _ => inf_le_left), Thin.bound hs (h.2.shift (-c)) ?_⟩
  intro t
  rw [mount,j.inf]
  exact j.mono_left (inf_le_inf le_rfl
    ((g.le_cone (T := t+k) (fun i => add_le_add le_rfl (lo i))).trans
      (g.cone_le fun i => by linarith only [hi i])))

lemma floats (f : Clear g (R.j p z) p) (hs : 0 < s) (m : Antitone a.val)
    (t : Entrance (R.j p z) p s u M.val (u.foot z s - a.mean))
    (h : Haze s (R.j p z) (g.mount M z s u a c) (g.pull M z s u a)) :
    (shadow R M p z).Floats s (g.mount M z s u a c) 0 where
  rolls := ((Fam.Rolls.const M.val).inf g.rolls).inf ((F.rolls_triangle ..).roll c)
  total :=
    have k : Trail s (fun t => R.j p z M.val (g.pull M z s u a t)) 1 (-0) :=
      ((t.amount g.window (f.flag hs m)).transfer (.of_forall fun _ => (R.j p z).inf ..)).cast
        rfl (by rw [sub_self,neg_zero])
    Haze.trail hs ⟨h.2,h.1⟩ k

end Glass

lemma Stage.Valid.range {a : Stage B p m P} {H} [SecondCountableTopology G]
    (v : a.Valid H) (s : m.Index) (u : Nib B) (i : a.S.I) :
    Light (fun z => u.foot z s.val - (a.color z s).val i) :=
  (u.light s.pos.le).sub (((a.d.val i).light s.pos.le).sub ((v.cash i s).sub (v.light i s)))

lemma Stage.Valid.covered {a : Stage B p m P} {H} [SecondCountableTopology G]
    (v : a.Valid H) (s : m.Index) (u : Nib B) (d : Mappe Q (Nib B)) :
    ∀ᶠ c in atTop, ∀ z, Glass.Covered u z s.val (a.color z s) (d.original z s) c := by
  have lo : ∀ᶠ k in atBot, ∀ i : a.S.I, ∀ z,
      k ≤ u.foot z s.val - (a.color z s).val i :=
    eventually_all.mpr fun i =>
      let ⟨c,h⟩ := (v.range s u i).lower
      (eventually_le_atBot c).mono (fun _ l z => l.trans (h z))
  obtain ⟨k,l⟩ := lo.exists
  have hi : ∀ᶠ c in atTop, ∀ i : d.s.I, ∀ z : PhasePair G p,
      u.foot z s.val - (d.original z s).val i ≤ k+c :=
    eventually_all.mpr fun i =>
      (tendsto_atTop_add_const_left _ _ tendsto_id).eventually
        (((u.light s.pos.le).sub ((d.val i).light s.pos.le)).above)
  filter_upwards [eventually_ge_atTop 0,
    eventually_all.mpr (fun i => (v.range s u i).above), hi] with c n r h z
  exact ⟨n,fun i => r i z,k,fun i => l i z,fun i => h i z⟩

lemma Stage.Valid.soft {a : Stage B p m P} {H} [SecondCountableTopology G]
    (v : a.Valid H) (s : m.Index) (u : Nib B) (g : Glass F E) (w : Atlas R M p)
    (c t : ℝ) :
    Soft R (fun z => g.mount M z s.val u (a.color z s) c t) :=
  ((Soft.const M.val).inf (Soft.bracket g (S := a.S) (fun i =>
    Soft.triangle (fun z => (w.clear g z).base u) s.pos
      ((Light.const t).add (v.range s u i))))).inf (Soft.const _)

lemma Script.Prints.sp {L : Script B p m P} {H T} (v : L.Prints H T) :
    T.start.s.Split := by rw [← v.start]; exact v.split

namespace Tilt.Active

variable [SecondCountableTopology G] {A} (e : Active M p m A)

lemma data :
    e.tale.start.s.Split ∧ (∀ z ∈ e.H, ∀ s, Antitone (e.tale.color z s).val) ∧
    ∃ d u, d ≤ u ∧ 0 ≤ u ∧ base F d ≤ M.val ∧ M.val ≤ base F u := by
  obtain ⟨_,v⟩ := e.built.runs
  obtain ⟨_,o⟩ := e.off
  refine ⟨v.sp,fun z hz s => ?_,o.bounds⟩
  rw [← v.color z hz s]
  exact (v.valid _).anti z hz s

lemma exhibit (w : Atlas R M p) : Exhibit R (some e) := by
  obtain ⟨L,v⟩ := e.built.runs
  obtain ⟨b,o⟩ := e.off
  obtain ⟨u,l,en⟩ := (o.top.and (o.entrance v.sp w)).exists
  filter_upwards [eventually_all.mpr (fun s =>
    (v.valid (Set.Ici s)).covered s u e.tale.start)] with c cov
  refine ⟨fun z s => e.g.mount M z s.val u ((L.post s).color z s) c, {
    soft s t := (v.valid _).soft s u e.g w c t
    ok := ?_
    holds := ?_
  }⟩
  · filter_upwards [e.ae,en] with z a t hz s
    obtain ⟨k,h⟩ := t (a hz) s
    have m := (v.valid (Set.Ici s)).anti z (a hz) s
    rw [← v.mean z (a hz) s,← v.color z (a hz) s] at k
    exact ⟨(cov s z).house e.g l, Glass.floats (w.clear e.g z) s.pos m k
      ((cov s z).haze s.pos h)⟩
  · apply Placed.single w l
    filter_upwards [e.ae,en] with z a t hz s
    rw [← v.color z (a hz) s]
    exact ⟨(v.valid _).anti z (a hz) s,(cov s z).haze s.pos (t (a hz) s).2⟩

end Tilt.Active

end OAI.NumberTheory.Langlands.BlochKato.Sheets
