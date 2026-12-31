module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Flag.Area

/-!
# Splitting a flag

Pieces supported somewhere in flags on opposite sides split as a
direct sum, including for intersection. Caps split.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Flag

variable {α : Type*} [Lattice α] [OrderBot α] [Ranked α] [Flow α]

def Home (E : Flag α) (x : α) : Prop := ∃ a, E.At a x

structure Split (E F G : Flag α) : Prop where
  rate : E.rate = F.rate + G.rate
  rect {a d} : 0 ≤ a → 0 ≤ d → E.rect a d = F.rect a d ⊔ G.rect a d

variable {E F G : Flag α} {x y : α} {a d D : ℝ}

lemma At.home (h : E.At a x) : E.Home x := ⟨_, h⟩

lemma Home.of_le (h : E.Home y) (le : x ≤ y) : E.Home x := by
  obtain ⟨_,h⟩ := h
  exact (h.of_le le).home

lemma Home.sup (h : E.Home x) (k : E.Home y) : E.Home (x ⊔ y) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,k⟩ := k
  exact ((h.mono (le_max_left a b)).sup (k.mono (le_max_right ..))).home

lemma home_rect (E : Flag α) (a0 : 0 ≤ a) (d0 : 0 ≤ d) : E.Home (E.rect a d) :=
  (E.at_rect a0 d0).home

lemma home_cap (E : Flag α) (pos : 0 < D) (a v) : E.Home (E.cap D a v) :=
  ((E.at_cap pos (le_max_right a 0) v).of_le
    (E.cap_mono pos le_rfl (le_max_left ..) le_rfl)).home

lemma home_tri (E : Flag α) (pos : 0 < D) (v) : E.Home (E.tri D v) :=
  E.home_cap pos v v

namespace Split

variable (s : E.Split F G)
include s

lemma symm : E.Split G F where
  rate := s.rate.trans (add_comm ..)
  rect a0 d0 := (s.rect a0 d0).trans (sup_comm ..)

lemma part (a0 : 0 ≤ a) (d0 : 0 ≤ d) : F.rect a d ≤ E.rect a d := by
  rw [s.rect a0 d0]
  exact le_sup_left

lemma disj_rect (a0 : 0 ≤ a) (d0 : 0 ≤ d) : F.rect a d ⊓ G.rect a d = ⊥ := by
  have h := rk_sup_add_rk_inf (F.rect a d) (G.rect a d)
  rw [← s.rect a0 d0,E.rank a0 d0,F.rank a0 d0,G.rank a0 d0,s.rate] at h
  exact eq_bot (by linarith)

lemma disj (h : F.Home x) (k : G.Home y) : x ⊓ y = ⊥ := by
  obtain ⟨a,a0,d,d0,l⟩ := h
  obtain ⟨b,b0,e,e0,m⟩ := k
  apply bot_unique
  rw [← s.disj_rect (a0.trans (le_max_left a b)) (d0.trans (le_max_left d e))]
  exact inf_le_inf (l.trans (F.mono a0 d0 (le_max_left ..) (le_max_left ..)))
    (m.trans (G.mono b0 e0 (le_max_right ..) (le_max_right ..)))

lemma rank (h : F.Home x) (k : G.Home y) : rk (x ⊔ y) = rk x + rk y := by
  rw [← rk_sup_add_rk_inf, s.disj h k,rk_bot,add_zero]

lemma project {z} (h : F.Home z) (u : F.Home x) (v : G.Home y) (le : z ≤ x ⊔ y) :
    z ≤ x := by
  rw [← gap_nonpos] at le ⊢
  rw [gap_eq, ← sup_assoc, s.rank (h.sup u) v, s.rank u v, add_sub_add_right_eq_sub,
      ← gap_eq] at le
  exact le

lemma meet {z w} (u : F.Home x) (v : G.Home y) (h : F.Home z) (k : G.Home w) :
    (x ⊔ y) ⊓ (z ⊔ w) = (x ⊓ z) ⊔ (y ⊓ w) := by
  symm
  apply eq_of_le_of_rk_ge
  · exact sup_le (inf_le_inf le_sup_left le_sup_left)
      (inf_le_inf le_sup_right le_sup_right)
  rw [s.rank (u.of_le inf_le_left) (v.of_le inf_le_left)]
  have a := rk_sup_add_rk_inf (x ⊔ y) (z ⊔ w)
  rw [s.rank u v,s.rank h k,
      show x ⊔ y ⊔ (z ⊔ w) = x ⊔ z ⊔ (y ⊔ w) by ac_rfl,
      s.rank (u.sup h) (v.sup k)] at a
  linarith [rk_sup_add_rk_inf x z, rk_sup_add_rk_inf y w]

lemma cap_part (pos : 0 < D) (a v) : F.cap D a v ≤ E.cap D a v :=
  F.cap_le pos (fun _ _ b0 d0 ba _ bd =>
    (s.part b0 d0).trans (E.into pos b0 d0 ba bd))

lemma cap (pos : 0 < D) (a v) : E.cap D a v = F.cap D a v ⊔ G.cap D a v := by
  refine le_antisymm ?_ (sup_le (s.cap_part pos ..) (s.symm.cap_part pos ..))
  refine E.cap_le pos fun _ _ b0 d0 ba _ bd => ?_
  rw [s.rect b0 d0]
  exact sup_le_sup (F.into pos b0 d0 ba bd) (G.into pos b0 d0 ba bd)

lemma tri (pos : 0 < D) (v) : E.tri D v = F.tri D v ⊔ G.tri D v :=
  s.cap pos v v

end Split

section
variable {β : Type*} [Lattice β] [OrderBot β] [Ranked β] [Flow β]
  {f : α → β} {E' : Flag β}

/-- At every age and duration, f maps into the target. -/
def Into (E : Flag α) (f : α → β) (E' : Flag β) : Prop :=
  ∀ {a d}, 0 ≤ a → 0 ≤ d → f (E.rect a d) ≤ E'.rect a d

lemma Into.home (hf : Sends f) (h : E.Into f E') (k : E.Home x) : E'.Home (f x) := by
  obtain ⟨a,a0,d,d0,le⟩ := k
  exact ⟨_,a0,_,d0,(hf.mono le).trans (h a0 d0)⟩

lemma Into.lower_cap (hf : Sends f) (h : E.Into f E') (pos : 0 < D)
    {v u} (lower : f (E.tri D v) ≤ E'.tri D u) (a0 : 0 ≤ a) :
    f (E.cap D a v) ≤ E'.cap D a u := by
  refine E'.le_cap pos ((hf.mono (E.cap_tri pos ..)).trans lower) ?_
  obtain ⟨-,d,d0,le⟩ := E.at_cap pos a0 v
  exact ⟨a0,d,d0,(hf.mono le).trans (h a0 d0)⟩

lemma Split.lower {F' G' : Flag β} (s : E.Split F G) (s' : E'.Split F' G')
    (hf : Sends f) (h : F.Into f F') (pos : 0 < D)
    {v u} (lower : f (E.tri D v) ≤ E'.tri D u) : f (F.tri D v) ≤ F'.tri D u := by
  rw [s.tri pos,s'.tri pos] at lower
  exact s'.project (h.home hf (F.home_tri pos _)) (F'.home_tri pos _) (G'.home_tri pos _)
    ((hf.mono le_sup_left).trans lower)
end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Flag
