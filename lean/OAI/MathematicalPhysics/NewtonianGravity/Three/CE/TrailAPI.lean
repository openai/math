module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Trail
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg

/-!
# Operations on nominal trails

Domain restriction and pullback by analytic charts; concatenation when the endpoint
agrees; right translation (change of initial frame). In the last operation, the
readout's two scalar components add and the slot defects pull back unchanged.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE

open Two Final Metric

variable {d : ℕ} {T : Type} {g g₁ g₂ : Prim d} {S : Track d T}
  {p q : Trail d T} {a b b' : Arr d}

/-! ## Readout under composition -/

/-- For regular lifts, yaw adds like K. -/
theorem readout_mul {x : Loc d}
    (hb : b.Reg g₁ g₂ (a.eval x)) (ha : a.Reg g g₁ x) :
    readout g₂ (b * a) x = (0, (readout g₁ a x).2) + readout g₂ b (a.eval x) := by
  unfold readout
  rw [hb.yaw_mul ha]
  exact Prod.ext (zero_add _).symm rfl

/-- Defects pull back without a bias term. -/
theorem readout_mul_sub {x : Loc d}
    (hb : b.Reg g₁ g₂ (a.eval x)) (hb' : b'.Reg g₁ g₂ (a.eval x)) (ha : a.Reg g g₁ x) :
    readout g₂ (b * a) x - readout g₂ (b' * a) x =
      readout g₂ b (a.eval x) - readout g₂ b' (a.eval x) := by
  rw [readout_mul hb ha, readout_mul hb' ha, add_sub_add_left_eq_sub]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {c : E → Loc d} {x : E} {z : F} {f : F → E}
  {r r' B B' ε ε' u : ℝ}

section

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem ab_pair {p : E → F} {q : E → G}
    (hp : ABound r p x B) (hq : ABound r q x B) :
    ABound r (fun y => (p y, q y)) x B :=
  (hp.prodMk hq).mono (max_le le_rfl le_rfl)

/-- Same bound as a companion estimate (also handles empty balls). -/
private theorem zero_like {p : E → F} (hp : ABound r p x B) :
    ABound r (fun _ => (0 : G)) x B := by
  rcases lt_or_ge 0 r with hr | hr
  · exact ABound.zero.mono (hp.nonneg hr)
  · unfold ABound
    have hempty : ball (Cplx.ofReal x) r = ∅ := ball_eq_empty.mpr hr
    constructor <;> rw [hempty] <;> exact fun _ h => h.elim

end

private theorem into_ball
    (hf : ABound r' (fun y => f y - x) z u) (hu : u < r)
    {y : F} (hy : y ∈ ball z r') :
    f y ∈ ball x r :=
  mem_ball_iff_norm.mpr ((hf.bound y hy).trans_lt hu)

/-- Two readout estimates imply one for the composition. -/
theorem ab_readout_mul
    (rb : ∀ y ∈ ball x r, b.Reg g₁ g₂ (a.eval (c y)))
    (ra : ∀ y ∈ ball x r, a.Reg g g₁ (c y))
    (hb : ABound r (readout g₂ b ∘ (a.eval ∘ c)) x B)
    (ha : ABound r (readout g₁ a ∘ c) x B') :
    ABound r (readout g₂ (b * a) ∘ c) x (B + B') := by
  rw [add_comm B B']
  refine ((ab_pair (zero_like ha) ha.snd).add hb).congr ?_
  exact fun y hy => readout_mul (rb y hy) (ra y hy)

namespace Controlled

theorem f_bound (h : Controlled g a c x r B) :
    ABound r (fun y => a.f (c y)) x B := h.bound.fst

theorem K_bound (h : Controlled g a c x r B) :
    ABound r (fun y => a.K (c y)) x B := h.bound.snd.fst

theorem yaw_bound (h : Controlled g a c x r B) :
    ABound r (fun y => a.yaw g (c y)) x B := h.bound.snd.snd

theorem shrink (h : Controlled g a c x r B) (hr : r' ≤ r) :
    Controlled g a c x r' B where
  regular y hy := h.regular y (ball_subset_ball hr hy)
  bound := h.bound.shrink hr

theorem mono (h : Controlled g a c x r B) (hB : B ≤ B') :
    Controlled g a c x r B' :=
  ⟨h.regular, h.bound.mono hB⟩

theorem comp (h : Controlled g a c x r B)
    (hf : ABound r' (fun y => f y - x) z u) (hu : u < r) :
    Controlled g a (c ∘ f) z r' B where
  regular _ hy := h.regular _ (into_ball hf hu hy)
  bound := h.bound.comp_lt (f := f) hf hu

theorem mul (hb : Controlled g b (a.eval ∘ c) x r B)
    (ha : Controlled g a c x r B') :
    Controlled g (b * a) c x r (B + B') where
  regular y hy := (hb.regular y hy).mul (ha.regular y hy)
  bound := ab_readout_mul hb.regular ha.regular hb.bound ha.bound

end Controlled

namespace Track.Step

variable {t : T}

theorem shrink (h : S.Step c x r ε t a b) (hr : r' ≤ r) :
    S.Step c x r' ε t a b where
  reaches y hy := h.reaches y (ball_subset_ball hr hy)
  regular y hy := h.regular y (ball_subset_ball hr hy)
  error := h.error.shrink hr

theorem mono (h : S.Step c x r ε t a b) (he : ε ≤ ε') :
    S.Step c x r ε' t a b :=
  ⟨h.reaches, h.regular, h.error.mono he⟩

theorem comp (h : S.Step c x r ε t a b)
    (hf : ABound r' (fun y => f y - x) z u) (hu : u < r) :
    S.Step (c ∘ f) z r' ε t a b where
  reaches _ hy := h.reaches _ (into_ball hf hu hy)
  regular _ hy := h.regular _ (into_ball hf hu hy)
  error := h.error.comp_lt (f := f) hf hu

/-- Change the initial frame of a step, keeping the same defect bound. -/
theorem right (h : S.Step (a.eval ∘ c) x r ε t b b')
    (hb : ∀ y ∈ ball x r, b.Reg S.gauge S.gauge (a.eval (c y)))
    (hb' : ∀ y ∈ ball x r, b'.Reg S.gauge S.gauge (a.eval (c y)))
    (ha : ∀ y ∈ ball x r, a.Reg S.gauge S.gauge (c y)) :
    S.Step c x r ε t (b * a) (b' * a) where
  reaches := h.reaches
  regular := h.regular
  error := by
    refine h.error.congr fun y hy => ?_
    rw [← mul_assoc]
    exact readout_mul_sub (hb' y hy) ((h.regular y hy).mul (hb y hy)) (ha y hy)

end Track.Step

namespace Trail

/-! ## Restriction and pullback -/

theorem On.start (h : p.On S c x r B ε) :
    Controlled S.gauge p.start c x r B := h.control 0 (Nat.zero_le _)

theorem On.stop (h : p.On S c x r B ε) :
    Controlled S.gauge p.stop c x r B := h.control p.len le_rfl

theorem On.shrink (h : p.On S c x r B ε) (hr : r' ≤ r) :
    p.On S c x r' B ε where
  control i hi := (h.control i hi).shrink hr
  step i hi := (h.step i hi).shrink hr

theorem On.mono (h : p.On S c x r B ε) (hB : B ≤ B') (he : ε ≤ ε') :
    p.On S c x r B' ε' where
  control i hi := (h.control i hi).mono hB
  step i hi := (h.step i hi).mono he

theorem On.comp (h : p.On S c x r B ε)
    (hf : ABound r' (fun y => f y - x) z u) (hu : u < r) :
    p.On S (c ∘ f) z r' B ε where
  control i hi := (h.control i hi).comp hf hu
  step i hi := (h.step i hi).comp hf hu

/-! ## Concatenation -/

section
variable (p q) {i : ℕ}

theorem append_len : (p.append q).len = p.len + q.len := rfl

theorem append_tag_left (hi : i < p.len) : (p.append q).tag i = p.tag i :=
  ite_eq_left hi

theorem append_tag_right (hi : p.len ≤ i) :
    (p.append q).tag i = q.tag (i - p.len) :=
  ite_eq_right (not_lt.mpr hi)

theorem append_tag_add (i) : (p.append q).tag (p.len + i) = q.tag i := by
  rw [append_tag_right _ _ (Nat.le_add_right ..), Nat.add_sub_cancel_left]

theorem append_loc_left (hi : i < p.len) : (p.append q).loc i = p.loc i :=
  ite_eq_left hi

theorem append_loc_right (hi : p.len ≤ i) :
    (p.append q).loc i = q.loc (i - p.len) :=
  ite_eq_right (not_lt.mpr hi)

theorem append_loc_add (i) : (p.append q).loc (p.len + i) = q.loc i := by
  rw [append_loc_right _ _ (Nat.le_add_right ..), Nat.add_sub_cancel_left]

theorem append_loc_left' (e : p.stop = q.start) (hi : i ≤ p.len) :
    (p.append q).loc i = p.loc i := by
  rcases hi.eq_or_lt with rfl | h
  · exact (append_loc_add p q 0).trans e.symm
  · exact append_loc_left _ _ h

theorem append_start (e : p.stop = q.start) : (p.append q).start = p.start :=
  append_loc_left' _ _ e (Nat.zero_le _)

theorem append_stop : (p.append q).stop = q.stop :=
  append_loc_add p q q.len

end

/-- Concatenate two trails at an exact seam. -/
theorem On.append (hp : p.On S c x r B ε) (hq : q.On S c x r B ε)
    (e : p.stop = q.start) :
    (p.append q).On S c x r B ε where
  control i hi := by
    rw [append_len] at hi
    rcases lt_or_ge i p.len with h | h
    · rw [append_loc_left _ _ h]
      exact hp.control i h.le
    · rw [append_loc_right _ _ h]
      exact hq.control _ (by omega)
  step i hi := by
    rw [append_len] at hi
    rcases lt_or_ge i p.len with h | h
    · rw [append_tag_left _ _ h, append_loc_left _ _ h, append_loc_left' _ _ e h]
      exact hp.step i h
    · rw [append_tag_right _ _ h, append_loc_right _ _ h,
        append_loc_right _ _ (Nat.le_succ_of_le h), Nat.succ_sub h]
      exact hq.step _ (by omega)

/-! ## Changing the initial frame -/

section
variable (p a)

theorem right_len : (p.right a).len = p.len := rfl

theorem right_tag (i) : (p.right a).tag i = p.tag i := rfl

theorem right_loc (i) : (p.right a).loc i = p.loc i * a := rfl

theorem right_start : (p.right a).start = p.start * a := rfl

theorem right_stop : (p.right a).stop = p.stop * a := rfl

end

theorem On.right (hp : p.On S (a.eval ∘ c) x r B ε)
    (ha : Controlled S.gauge a c x r B') :
    (p.right a).On S c x r (B + B') ε where
  control i hi := (hp.control i hi).mul ha
  step i hi := (hp.step i hi).right (hp.control i hi.le).regular
    (hp.control (i + 1) hi).regular ha.regular

end Trail
end OAI.MathematicalPhysics.NewtonianGravity.Three.CE
