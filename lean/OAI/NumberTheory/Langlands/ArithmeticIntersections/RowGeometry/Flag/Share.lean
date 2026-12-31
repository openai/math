module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Lower

/-!
# Common triangles
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Flag
variable {α : Type*} [Lattice α] [OrderBot α] [Ranked α] [Flow α]
variable {β : Type*} [Lattice β] [OrderBot β] [Ranked β] [Flow β]

structure Share (E F : Flag α) (D : ℝ) : Prop where
  pos : 0 < D
  rate : E.rate = F.rate
  tri (v) : E.tri D v = F.tri D v

namespace Share
variable {E F G : Flag α} {D M : ℝ}

lemma symm (h : E.Share F D) : F.Share E D :=
  ⟨h.pos,h.rate.symm,fun v => (h.tri v).symm⟩

lemma trans (h : E.Share F D) (k : F.Share G D) : E.Share G D :=
  ⟨h.pos,h.rate.trans k.rate,fun v => (h.tri v).trans (k.tri v)⟩

lemma of_age (pos : 0 < D) (rate : E.rate = F.rate)
    (age : ∀ v, 0 ≤ v → F.At v (E.tri D v)) : E.Share F D :=
  ⟨pos,rate,E.common F pos rate age⟩

lemma shrink (h : E.Share F M) (pos : 0 < D) (le : D ≤ M) : E.Share F D := by
  refine of_age pos h.rate fun v v0 => (F.at_tri h.pos v0).of_le ?_
  rw [← h.tri]
  exact E.tri_mono pos le le_rfl

lemma of_rect (pos : 0 < D) (rate : E.rate = F.rate)
    (h : ∀ a d b, 0 ≤ a → 0 ≤ d → a ≤ b → d ≤ D * (b-a) →
      E.rect a d ≤ F.rect b d) : E.Share F D := by
  refine of_age pos rate fun v v0 => ⟨v0,D*v,mul_nonneg pos.le v0,?_⟩
  refine E.cap_le pos fun a d a0 d0 _ av len => (h a d v a0 d0 av len).trans ?_
  exact F.mono v0 d0 le_rfl (len.trans
    (mul_le_mul_of_nonneg_left (sub_le_self v a0) pos.le))

lemma interleave (h : E.Share F D) {a b d} (a0 : 0 ≤ a) (d0 : 0 ≤ d)
    (len : d ≤ D * (b-a)) : E.rect a d ≤ F.rect b d := by
  have ab : a ≤ b := sub_nonneg.mp (nonneg_of_mul_nonneg_right (d0.trans len) h.pos)
  refine ((F.at_tri h.pos (a0.trans ab)).of_le ?_).bound d0 (E.skip_self a0 d0)
  rw [← h.tri]
  exact E.into_tri h.pos a0 d0 len
end Share

/-- A driver flag K lowering ages by s exactly. -/
structure Shifts (K : Flag α) (f : α → β) (s : ℝ) (K' : Flag β) : Prop where
  map : Commutes f
  step : 0 ≤ s
  rate : K.rate = K'.rate
  shift {a d} (a0 : 0 ≤ a) (d0 : 0 ≤ d) :
    f (K.rect (a+s) d) = K'.rect a d

variable {E F G K : Flag α} {E' F' G' K' : Flag β} {D s a b d : ℝ} {f : α → β}

lemma Shifts.tri (k : K.Shifts f s K') (pos : 0 < D) (v) :
    f (K.tri D v) ≤ K'.tri D (v-s) := by
  refine K.map_cap_le pos k.map.toSends fun a d a0 d0 _ _ len => ?_
  rcases le_total s a with le|le
  · obtain ⟨b,b0,rfl⟩ := exists_nonneg_add_of_le le
    rw [add_comm,k.shift b0 d0]
    exact K'.into_tri pos b0 d0 (by linarith)
  · refine (k.map.toSends.mono
      (K.mono a0 d0 (le.trans_eq (zero_add _).symm) le_rfl)).trans ?_
    rw [k.shift le_rfl d0,K'.age_zero d0]
    exact bot_le

lemma Shifts.lowers (k : K.Shifts f s K')
    (h : F.Share K D) (h' : F'.Share K' D) (into : F.Into f F') :
    F.Lowers f D s F' := by
  refine ⟨k.map,h.pos,k.step,h.rate.trans (k.rate.trans h'.rate.symm),into,fun v => ?_⟩
  rw [h.tri,h'.tri]
  exact k.tri h.pos v

/-- An upper image bound. -/
lemma Lowers.image (l : E.Lowers f D s E') (a0 : 0 ≤ a) (b0 : 0 ≤ b) (d0 : 0 ≤ d)
    (len : d ≤ D * (b+s-a)) :
    f (E.rect a d) ≤ E'.rect b d := by
  have h := (l.map.toSends.mono (E.into_tri l.pos a0 d0 len)).trans (l.tri _)
  rw [add_sub_cancel_right] at h
  apply ((E'.at_tri l.pos b0).of_le h).bound d0
  rw [l.map.skip_map d0,E.skip_self a0 d0,l.map.bot]

/-- For a sub-flag, intersection bound and easy reverse. -/
lemma Split.overlap (p : F.Split E G) (h : F.Share K D)
    (a0 : 0 ≤ a) (s0 : 0 ≤ s) (d0 : 0 ≤ d) (len : d ≤ D * (b-s)) :
    E.rect a d ⊓ K.rect s d ≤ E.rect b d := by
  have inc := h.symm.interleave s0 d0 len
  have b0 := s0.trans (sub_nonneg.mp
    (nonneg_of_mul_nonneg_right (d0.trans len) h.pos))
  rw [p.rect b0 d0] at inc
  exact p.project ((E.home_rect a0 d0).of_le inf_le_left)
    (E.home_rect b0 d0) (G.home_rect b0 d0) (inf_le_right.trans inc)

lemma Split.interleave (p : F.Split E G) (h : F.Share K D)
    (a0 : 0 ≤ a) (d0 : 0 ≤ d) (len : d ≤ D * (s-a)) :
    E.rect a d ≤ K.rect s d :=
  (p.part a0 d0).trans (h.interleave a0 d0 len)

/-- Lower image bound on the sub-flag. -/
lemma Shifts.le_image (k : K.Shifts f s K')
    (h : F.Share K D) (h' : F'.Share K' D)
    (p : F.Split E G) (p' : F'.Split E' G') (e : E.Into f E') (g : G.Into f G')
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (d0 : 0 ≤ d) (len : 2 * d ≤ D * (a-s-b)) :
    E'.rect b d ≤ f (E.rect a d) := by
  let c := (a-s+b)/2
  have c0 : 0 ≤ c := by
    have : 0 ≤ a-s-b := nonneg_of_mul_nonneg_right
      ((mul_nonneg (by norm_num : (0:ℝ) ≤ 2) d0).trans len) h.pos
    unfold c; linarith
  have u := h.symm.interleave (add_nonneg c0 k.step) d0
    (by dsimp [c]; linarith : d ≤ D * (a - (c+s)))
  have v := k.map.toSends.mono u
  rw [k.shift c0 d0,p.rect a0 d0,k.map.sup] at v
  refine p'.project (E'.home_rect b0 d0) (Into.home k.map.toSends e (E.home_rect a0 d0))
    (Into.home k.map.toSends g (G.home_rect a0 d0)) (le_trans ?_ v)
  exact p'.interleave h' b0 d0 (by dsimp [c]; linarith)


/-- Modulo age x, overlap controlled by a shorter prefix. -/
lemma grade (E : Flag α) (pos : 0 < D) {x y v e} (x0 : 0 ≤ x) (xy : x ≤ y)
    (e0 : 0 ≤ e) (ed : e ≤ d) (long : D * (v-x) ≤ e) :
    E.rect y d ⊓ E.tri D v ≤ E.rect x d ⊔ E.rect y e := by
  have y0 := x0.trans xy
  have d0 := e0.trans ed
  let r := max d (D*v)
  have dr : d ≤ r := le_max_left ..
  have cap : E.rect y d ⊓ E.tri D v ≤ E.cap D y v :=
    E.le_cap pos inf_le_right ((E.at_rect y0 d0).of_le inf_le_left)
  have split : E.cap D y v ≤ E.rect x r ⊔ E.rect y e := by
    refine E.cap_le pos fun a b a0 b0 ay _ len => ?_
    rcases le_total a x with ax|xa
    · exact (E.mono a0 b0 ax ((len.trans (mul_le_mul_of_nonneg_left
        (sub_le_self v a0) pos.le)).trans (le_max_right ..))).trans le_sup_left
    · exact (E.mono a0 b0 ay ((len.trans (mul_le_mul_of_nonneg_left
        (sub_le_sub_left xa _) pos.le)).trans long)).trans le_sup_right
  refine le_trans (le_inf (cap.trans split) inf_le_left) ?_
  rw [sup_comm,sup_inf_assoc_of_le _ (E.mono y0 e0 le_rfl ed),sup_comm]
  refine sup_le_sup ?_ le_rfl
  rw [← E.front_short x0 d0 dr]
  exact le_front d0 inf_le_left (killed_of_le d0 inf_le_right (E.skip_self y0 d0))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry.Flag
