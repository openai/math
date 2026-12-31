module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Cuts

/-!
# Moving deep-length origins; order faithfulness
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

variable {s : ℝ} {j : Gap F} {d u : Nib B} {x : F} {A B' : ℝ → F} {c e : ℝ}

def coneAt (F : Fam B.D) (p : Nat.Primes) (s : ℝ) (u : Nib B) (t : ℝ) :=
  F.triangle p s t (base F u)

def Window (p : Nat.Primes) (s : ℝ) (u : Nib B) (A : ℝ → F) :=
  ∃ a b, ∀ t, coneAt F p s u (t+a) ≤ A t ∧ A t ≤ coneAt F p s u (t+b)

lemma Window.cone : Window p s u (coneAt F p s u) :=
  ⟨0,0,fun _ => by rw [add_zero]; exact ⟨le_rfl,le_rfl⟩⟩

lemma Window.le (h : Window p s u A) (t) : A t ≤ base F u :=
  let ⟨_,_,k⟩ := h
  (k t).2.trans (F.triangle_le ..)

lemma Window.coords (h : Window p s u A) (k : Window p s u B') :
    ∃ c, ∀ t, A (t+c) ≤ B' t := by
  obtain ⟨_,b,l⟩ := h
  obtain ⟨a,_,w⟩ := k
  refine ⟨a-b, fun t => (l _).2.trans ?_⟩
  rw [add_assoc, sub_add_cancel]
  exact (w t).1

lemma Window.inf (h : Window p s u A) (k : Window p s u B') :
    Window p s u (A ⊓ B') :=
  let ⟨a,b,l⟩ := h
  let ⟨c,_,w⟩ := k
  ⟨max a c,b,fun t => ⟨le_inf
    (le_trans (F.triangle_anti _ _ (by gcongr; exact le_max_left ..) _) (l t).1)
    (le_trans (F.triangle_anti _ _ (by gcongr; exact le_max_right ..) _) (w t).1),
    inf_le_left.trans (l t).2⟩⟩

structure Entrance (j : Gap F) (p : Nat.Primes) (s : ℝ) (u : Nib B) (x : F) (c : ℝ) :
    Prop where
  le : x ≤ base F u
  loss {A : ℝ → F} (h : Window p s u A) :
    Trail s (fun t => j (base F u) (x ⊔ A t)) 0 c

namespace Entrance

lemma make (hs : 0 < s) (l : x ≤ base F u) (h : Window p s u A)
    (k : Trail s (fun t => j (base F u) (x ⊔ A t)) 0 c) :
    Entrance j p s u x c where
  le := l
  loss v := by
    obtain ⟨a,ha⟩ := v.coords h
    obtain ⟨b,hb⟩ := h.coords v
    exact Trail.squeeze hs
      ((k.shift (-a)).cast rfl (by ring)) ((k.shift b).cast rfl (by ring))
      (.of_forall fun t => j.anti_right (sup_le_sup le_rfl
        (by simpa only [neg_add_cancel_right] using ha (t + -a))))
      (.of_forall fun t => j.anti_right (sup_le_sup le_rfl (hb t)))

lemma compare (hs : 0 < s) (l : x ≤ base F u) (h : Window p s u A)
    (ut : Trail s (fun t => j (base F u) (A t)) 1 c)
    (xt : Trail s (fun t => j x (A t)) 1 0) :
    Entrance j p s u x c :=
  make hs l h ((ut.drop xt (.of_forall fun _ => j.split' l _)).cast
    (sub_self _) (sub_zero _))

lemma amount (w : Entrance j p s u x c) (h : Window p s u A)
    (k : Trail s (fun t => j (base F u) (A t)) 1 e) :
    Trail s (fun t => j x (A t)) 1 (e-c) :=
  (k.drop (w.loss h) (.of_forall fun _ => (j.split' w.le _).trans (add_comm ..))).cast
    (sub_zero _) rfl

lemma reflect (w : Entrance j p s u x c)
    (h : Window p s u A) (k : Window p s u B')
    (clip : Thin s j (fun t => x ⊓ A t) (fun t => x ⊓ B' t)) : Thin s j A B' := by
  have tr : Trail s (fun t => j (x ⊔ A t) (x ⊔ (A t ⊓ B' t))) 0 0 := by
    refine ((w.loss (h.inf k)).drop (w.loss h) (.of_forall fun t => ?_)).cast
      (sub_self _) (sub_self _)
    exact ((j.add (sup_le w.le (h.le t)) (sup_le_sup le_rfl inf_le_left)).symm).trans
      (add_comm ..)
  refine (((tr.add clip).transfer (.of_forall fun t => ?_)).cast (zero_add _) (zero_add _))
  rw [← j.inf (A t) (B' t), ← j.diag_eq inf_le_left x]
  have e : (A t ⊓ B' t) ⊓ x = (A t ⊓ x) ⊓ (B' t ⊓ x) := by
    simp [inf_left_comm, inf_comm]
  rw [e,j.inf]
  simp only [inf_comm x, sup_comm x]

end Entrance

lemma Reach.enter {z : PhasePair G p} (r : Reach j z d u) (hs : 0 < s) :
    Entrance j p s u (base F d) (u.foot z s - d.foot z s) :=
  Entrance.make hs (base_mono F r.le) Window.cone (r.trail hs)

lemma Reach.deep {z : PhasePair G p} {g : Glass F E}
    (r : Reach j z d u) (hs : 0 < s) (f : Clear g j p) :
    Haze s j (coneAt F p s d)
      (fun t => base F d ⊓ coneAt F p s u (t+(u.foot z s - d.foot z s))) := by
  refine Haze.of_contact ((f.base d).intrinsic hs) ?_ (fun _ => inf_le_left)
    (fun t => j.inf_zero.mpr ⟨j.zero (F.triangle_le ..),r.contact hs t⟩)
  have w := (r.enter hs).amount Window.cone ((f.base u).intrinsic hs)
  exact (((w.shift (u.foot z s - d.foot z s)).transfer (.of_forall fun _ => j.inf ..)).cast
    rfl (by ring))

end OAI.NumberTheory.Langlands.BlochKato.Sheets
