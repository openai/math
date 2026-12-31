module

public import OAI.NumberTheory.Langlands.BlochKato.Radar

/-!
# Monomial cuts: elementary laws
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

namespace Surface

variable (B : Surface G) (i : Bool) (p : Nat.Primes)

theorem pole_nonneg {a} (ha : 0 ≤ a) : 0 ≤ B.pole i p a :=
  (B.ax_nonneg i).mpr ((B.prime p).nonneg (Mask.const.nonneg ha))

theorem pole_mono : Monotone (B.pole i p) :=
  fun _ _ h => by
    simpa only [map_sub, sub_nonneg] using B.pole_nonneg i p (sub_nonneg.mpr h)

theorem coe_pole (a) :
    (B.pole i p a : B.D) = B.axis i (B.prime p (Mask.const a)) := rfl

end Surface

namespace Section.Fam

variable {B : Surface G} (F : Fam B.D) (p : Nat.Primes)
variable (s : ℝ)
variable {a b c d t u : ℝ} {x y : F}

@[simp] theorem monoCut_zero (x : F) : F.monoCut p 0 0 x = x := by simp [monoCut]

theorem monoCut_anti (ha : a ≤ c) (hb : b ≤ d) (x) :
    F.monoCut p c d x ≤ F.monoCut p a b x :=
  F.cut_anti (add_le_add (B.pole_mono _ _ ha) (B.pole_mono _ _ hb)) _

theorem monoCut_le (ha : 0 ≤ a) (hb : 0 ≤ b) (x) : F.monoCut p a b x ≤ x :=
  (F.monoCut_anti p ha hb x).trans_eq (F.monoCut_zero ..)

theorem monoCut_add (a b c d x) :
    F.monoCut p (a+c) (b+d) x = F.monoCut p a b (F.monoCut p c d x) := by
  rw [monoCut, map_add, map_add, add_add_add_comm, F.cut_add]
  rfl

theorem cut_monoCut (q a b x) :
    F.cut q (F.monoCut p a b x) = F.monoCut p a b (F.cut q x) :=
  F.cut_comm ..

theorem rect_mono (a b) : Monotone (F.rect p a b) :=
  fun _ _ h => sup_le_sup ((F.monoCut ..).monotone h) ((F.monoCut ..).monotone h)

theorem rect_anti (ha : a ≤ c) (hb : b ≤ d) (x) :
    F.rect p c d x ≤ F.rect p a b x :=
  sup_le_sup (F.monoCut_anti p ha le_rfl x) (F.monoCut_anti p le_rfl hb x)

theorem rect_le (ha : 0 ≤ a) (hb : 0 ≤ b) (x) : F.rect p a b x ≤ x :=
  sup_le (F.monoCut_le p ha le_rfl x) (F.monoCut_le p le_rfl hb x)

theorem cut_rect (q a b x) :
    F.cut q (F.rect p a b x) = F.rect p a b (F.cut q x) := by
  simp only [rect, OrderIso.map_sup, cut_monoCut]

theorem triangle_le_iff : F.triangle p s t x ≤ y ↔
    ∀ {a}, 0 ≤ a → ∀ {b}, 0 ≤ b → t ≤ a + s * b → F.monoCut p a b x ≤ y := by
  simp only [triangle, iSup_le_iff]

theorem monoCut_le_triangle (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : t ≤ a + s * b) (x) :
    F.monoCut p a b x ≤ F.triangle p s t x :=
  (F.triangle_le_iff p s).mp le_rfl ha hb ht

theorem triangle_mono (t) : Monotone (F.triangle p s t) := by
  intro x y h
  rw [triangle_le_iff]
  exact fun {_} ha {_} hb ht =>
    ((F.monoCut ..).monotone h).trans (F.monoCut_le_triangle p s ha hb ht y)

theorem triangle_anti (h : t ≤ u) (x) :
    F.triangle p s u x ≤ F.triangle p s t x := by
  rw [triangle_le_iff]
  exact fun {_} ha {_} hb hu => F.monoCut_le_triangle p s ha hb (h.trans hu) x

theorem triangle_le (t x) : F.triangle p s t x ≤ x := by
  rw [triangle_le_iff]; exact fun {_} ha {_} hb _ => F.monoCut_le p ha hb x

theorem triangle_nonpos (ht : t ≤ 0) (x) : F.triangle p s t x = x :=
  (F.triangle_le ..).antisymm <| (F.monoCut_zero p x).symm.trans_le
    (F.monoCut_le_triangle p s le_rfl le_rfl (by simpa) x)

@[simp] theorem triangle_zero (x) : F.triangle p s 0 x = x :=
  F.triangle_nonpos p s le_rfl _

theorem cut_triangle (q t x) :
    F.cut q (F.triangle p s t x) = F.triangle p s t (F.cut q x) := by
  simp only [triangle, OrderIso.map_iSup, cut_monoCut]

theorem rect_le_triangle (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : t ≤ a) (ht' : t ≤ s * b) (x) :
    F.rect p a b x ≤ F.triangle p s t x :=
  sup_le (F.monoCut_le_triangle p s ha le_rfl (by simpa) _)
    (F.monoCut_le_triangle p s le_rfl hb (by simpa) _)

theorem triangle_le_rect (hs : 0 ≤ s) (ht : a + s * b ≤ t) (x) :
    F.triangle p s t x ≤ F.rect p a b x := by
  rw [triangle_le_iff]
  intro c hc d hd h
  rcases le_or_gt a c with h'|h'
  · exact (F.monoCut_anti p h' hd x).trans le_sup_left
  · have hbd : b ≤ d := by
      by_contra! hdb
      exact (add_lt_add_of_lt_of_le h' (mul_le_mul_of_nonneg_left hdb.le hs)).not_ge (ht.trans h)
    exact (F.monoCut_anti p hc hbd x).trans le_sup_right

theorem rolls_triangle (x) : F.Rolls p s (fun t => F.triangle p s t x) where
  anti := fun _ _ h => F.triangle_anti _ _ h x
  step t a b ha hb := by
    rw [triangle]
    simp only [OrderIso.map_iSup, iSup_le_iff, ← monoCut_add]
    intro c hc d hd ht
    apply F.monoCut_le_triangle p s (add_nonneg ha hc) (add_nonneg hb hd)
    rw [mul_add, add_add_add_comm a c, add_comm t]
    exact add_le_add le_rfl ht

variable {F p s} {X Y : ℝ → F}

theorem Rolls.const (x : F) : F.Rolls p s (fun _ => x) where
  anti := fun _ _ _ => le_rfl
  step _ _ _ ha hb := F.monoCut_le p ha hb x

theorem Rolls.inf (h : F.Rolls p s X) (g : F.Rolls p s Y) : F.Rolls p s (X ⊓ Y) where
  anti := fun _ _ le => inf_le_inf (h.anti le) (g.anti le)
  step t a b ha hb := by
    rw [Pi.inf_apply, OrderIso.map_inf]
    exact inf_le_inf (h.step t ha hb) (g.step t ha hb)

theorem Rolls.sup (h : F.Rolls p s X) (g : F.Rolls p s Y) : F.Rolls p s (X ⊔ Y) where
  anti := fun _ _ le => sup_le_sup (h.anti le) (g.anti le)
  step t a b ha hb := by
    rw [Pi.sup_apply, OrderIso.map_sup]
    exact sup_le_sup (h.step t ha hb) (g.step t ha hb)

theorem Rolls.roll (h : F.Rolls p s X) (c) : F.Rolls p s (roll X c) where
  anti := fun _ _ le => h.anti (sub_le_sub_right le _)
  step t a b ha hb := by
    simp only [_root_.OAI.NumberTheory.Langlands.BlochKato.roll, add_sub_right_comm t]
    exact h.step (t-c) ha hb

variable (F p s)

theorem rail_mono : Monotone (F.rail p s) :=
  fun _ _ h t => F.triangle_anti p s (sub_le_sub_left h t) _

theorem track_rail (a) : F.Track p s (F.rail p s a) where
  toRolls := (F.rolls_triangle p s _).roll a
  bounds := ⟨a, a, le_rfl, le_rfl⟩

theorem roll_rail (a b) : roll (F.rail p s a) b = F.rail p s (a + b) := by
  funext t; rw [roll, rail, rail, sub_sub, add_comm]

variable {F p s}

theorem Track.inf (h : F.Track p s X) (g : F.Track p s Y) : F.Track p s (X ⊓ Y) where
  toRolls := h.toRolls.inf g.toRolls
  bounds := by
    obtain ⟨a,b,ha,hb⟩ := h.bounds
    obtain ⟨c,d,hc,-⟩ := g.bounds
    exact ⟨min a c,b,
      le_inf ((F.rail_mono p s (min_le_left ..)).trans ha)
        ((F.rail_mono p s (min_le_right ..)).trans hc),
      inf_le_left.trans hb⟩

theorem Track.sup (h : F.Track p s X) (g : F.Track p s Y) : F.Track p s (X ⊔ Y) where
  toRolls := h.toRolls.sup g.toRolls
  bounds := by
    obtain ⟨a,b,ha,hb⟩ := h.bounds
    obtain ⟨c,d,-,hd⟩ := g.bounds
    exact ⟨a,max b d,ha.trans le_sup_left,
      sup_le (hb.trans (F.rail_mono p s (le_max_left ..)))
        (hd.trans (F.rail_mono p s (le_max_right ..)))⟩

theorem Track.roll (h : F.Track p s X) (c) : F.Track p s (roll X c) where
  toRolls := h.toRolls.roll c
  bounds := by
    obtain ⟨a,b,ha,hb⟩ := h.bounds
    refine ⟨a+c,b+c,?_⟩
    rw [← roll_rail, ← roll_rail]
    exact ⟨fun t => ha (t-c), fun t => hb (t-c)⟩

theorem Track.rider (h : F.Track p s X) (g : F.Track p s Y) (x) :
    F.Track p s (F.rider X Y x) where
  toRolls := h.toRolls.sup (g.toRolls.inf (.const _))
  bounds := by
    obtain ⟨a,b,ha,-⟩ := h.bounds
    obtain ⟨c,d,-,hd⟩ := (h.sup g).bounds
    exact ⟨a,d,fun t => (ha t).trans le_sup_left,
      fun t => (sup_le_sup le_rfl inf_le_left).trans (hd t)⟩

end Section.Fam

@[simp] theorem roll_zero {α : Type*} (x : ℝ → α) : roll x 0 = x := by
  funext t; simp [roll]

theorem roll_add {α : Type*} (x : ℝ → α) (a b) : roll x (a+b) = roll (roll x a) b := by
  funext t; simp [roll, sub_sub, add_comm]

end OAI.NumberTheory.Langlands.BlochKato
