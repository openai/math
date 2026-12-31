module

public import OAI.MathematicalPhysics.NewtonianGravity.Test
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridges
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Int
public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisBasic
import OAI.MathematicalPhysics.NewtonianGravity.NC.Power
import OAI.MathematicalPhysics.NewtonianGravity.NC.List
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary

/-!
# Computing the score

For prediction in Paper I (§§ZC, M). Discrete part: edge/end indexing
and accessing song entries. For the latter we assume
`Song.Known` to sufficient depth, i.e., the short schedule prefix
through the given depth is already available. This suffices also for
computing the scales `L`, `V` at encounters up to this depth (with
arbitrary polynomial bit precision). See `Heard` for recovering
prefixes from mass and invariant measurements.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity

open NC OAI.MathematicalPhysics.NewtonianGravity.One Filter

/-! ## Discrete indexing -/

namespace NC.Runs

variable {α : Type*} {C : Ctx α} {m : NC.Mode}
  {s : α → Side} {e : α → Edge} {i : α → ℕ} {k : α → ℤ}

@[nc] theorem side_flip (hs : Runs m C s) : Runs m C (fun a => (s a).flip) :=
  hs.finite _

@[nc] theorem mkEdge (hs : Runs m C s) (hi : Runs m C i) :
    Runs m C (fun a => Edge.mk (s a) (i a)) :=
  hs.pair hi

@[nc] theorem edge_side (he : Runs m C e) : Runs m C (fun a => (e a).side) :=
  fst (z := fun a => ((e a).side, (e a).i)) he

@[nc] theorem edge_i (he : Runs m C e) : Runs m C (fun a => (e a).i) :=
  snd (z := fun a => ((e a).side, (e a).i)) he

@[nc] theorem side_enc (hs : Runs m C s) (hi : Runs m C i) :
    Runs m C (fun a => (s a).enc (i a)) := by
  apply hs.finite_bind (g := fun a b => b.enc (i a))
  rintro (_ | _) <;> simp only [Side.enc_past, Side.enc_future] <;> nc

@[nc] theorem near (he : Runs m C e) : Runs m C (fun a => (e a).near) := by
  unfold Edge.near; nc

@[nc] theorem far (he : Runs m C e) : Runs m C (fun a => (e a).far) := by
  unfold Edge.far; nc

@[nc] theorem src (he : Runs m C e) : Runs m C (fun a => (e a).src) := by
  have : Runs m C (fun a => if (e a).side = .future then (e a).near else (e a).far) := by nc
  refine this.congr (Eventually.of_forall fun a => ?_)
  cases e a with
  | mk s => cases s <;> rfl

@[nc] theorem dst (he : Runs m C e) : Runs m C (fun a => (e a).dst) := by
  simp only [Edge.dst_eq]
  nc

@[nc] theorem edge_enc (he : Runs m C e) (hs : Runs m C s) :
    Runs m C (fun a => (e a).enc (s a)) := by
  apply hs.finite_bind (g := fun a b => (e a).enc b)
  rintro (_ | _) <;> simp only [Edge.enc_future, Edge.enc_past] <;> nc

@[nc] theorem edge (hk : Runs m C k) : Runs m C (fun a => edge (k a)) := by
  have : Runs m C (fun a => if 0 ≤ k a then Edge.mk .future (k a).natAbs else
      Edge.mk .past ((k a).natAbs - 1)) := by nc
  refine this.congr (Eventually.of_forall fun a => ?_)
  cases k a
  · rw [ite_eq_left (by exact Int.natCast_nonneg _)]
    rfl
  · rw [ite_eq_right (by omega)]
    rfl

@[nc] theorem edgeAt (hk : Runs m C k) (hs : Runs m C s) :
    Runs m C (fun a => edgeAt (k a) (s a)) := by
  apply hs.finite_bind (g := fun a b => One.edgeAt (k a) b)
  rintro (_ | _) <;> simp only [edgeAt_future, edgeAt_past] <;> nc

end NC.Runs

namespace One.Song.Known

variable {α β : Type} {C : Ctx α} {D : Ctx β} {m : NC.Mode}
  {r : ℕ} {t : Theme r} {song : α → Song r} {dep : α → ℕ}
  {s : α → Side} {e : α → Edge} {i : α → ℕ} {k : α → ℤ}

theorem lift (h : Known m C song dep) {p : β → α} (e : Ext C D p) :
    Known m D (fun a => song (p a)) (fun a => dep (p a)) :=
  ⟨h.runs_c.lift e, e.poly h.poly_c, h.runs_depth.lift e, e.poly h.poly_depth, h.runs_take.lift e⟩

theorem up (h : Known .nc C song dep) : Known m C song dep :=
  ⟨h.runs_c.up, h.poly_c, h.runs_depth.up, h.poly_depth, h.runs_take.up⟩

/-- Computing a prefix entry by entry. -/
theorem runsTake
    (hd : Runs m C dep) (hp : C.Poly dep)
    (ht : ∀ {β : Type} {D : Ctx β} {p : β → α}, Ext C D p →
      ∀ {i : β → ℕ}, Runs .nc D i → (∀ᶠ a in D.l, i a ≤ dep (p a)) →
      Runs m D (fun a => (song (p a)).note (i a))) :
    Runs m C (fun a => (song a).take (dep a)) := by
  unfold Song.take
  refine Runs.list (by nc) (by nc) ?_
  intro β D p e i hi hib
  exact ht e hi (hib.mono fun _ => Nat.le_of_lt_succ)

theorem note (h : Known m C song dep) (hi : Runs m C i)
    (hle : ∀ᶠ a in C.l, i a ≤ dep a) :
    Runs m C (fun a => (song a).note (i a)) := by
  refine (Runs.getElem!_list h.runs_take hi).congr (hle.mono fun a hi => ?_)
  unfold Song.take
  rw [getElem!_pos _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

theorem msg (h : Known m C song dep) (hi : Runs m C i)
    (hle : ∀ᶠ a in C.l, i a ≤ dep a) :
    Runs m C (fun a => (song a).msg (i a)) :=
  (h.note hi hle).snd

theorem tape (h : Known m C song dep) (hs : Runs m C s) (hi : Runs m C i)
    (hle : ∀ᶠ a in C.l, i a ≤ dep a) :
    Runs m C (fun a => (song a).tape (s a) (i a)) := by
  have := (h.note hi hle).fst
  apply hs.finite_bind (g := fun a b => (song a).tape b (i a))
  rintro (_ | _)
  · exact this.fst
  · exact this.snd

theorem mono (h : Known m C song dep) (hi : Runs m C i)
    (hle : ∀ᶠ a in C.l, i a ≤ dep a) : Known m C song i := by
  have hp := h.poly_depth.mono hle
  refine ⟨h.runs_c, h.poly_c, hi, hp, runsTake hi hp ?_⟩
  intro β D p e j hj hj'
  refine (h.lift e).note hj.up ?_
  exact (hj'.and (e.tendsto.eventually hle)).mono fun _ h => h.1.trans h.2

private theorem runsTheme {γ : Type} [Encode γ]
    (ht : ∀ᶠ a in C.l, (song a).toTheme = t) (f : Theme r → γ) :
    Runs m C (fun a => f (song a).toTheme) :=
  (Runs.const (f t)).congr (ht.mono fun _ h => (congrArg f h).symm)

theorem entry (h : Known m C song dep)
    (ht : ∀ᶠ a in C.l, (song a).toTheme = t)
    (he : Runs m C e) (hle : ∀ᶠ a in C.l, (e a).i / (song a).K ≤ dep a) :
    Runs m C (fun a => (song a).entry (e a)) :=
  h.tape he.edge_side (by nc [runsTheme (m := m) ht Theme.K]) hle

theorem key (h : Known m C song dep)
    (ht : ∀ᶠ a in C.l, (song a).toTheme = t)
    (hi : Runs m C i) (he : Runs m C e)
    (hle : ∀ᶠ a in C.l, (e a).i / (song a).K ≤ dep a) :
    Runs m C (fun a => (song a).key (i a) (e a)) := by
  unfold Song.key
  nc [runsTheme (m := m) ht Theme.K, h.entry ht he hle]

theorem h (h : Known m C song dep) (hk : Runs m C k) :
    Runs m C (fun a => (song a).h (k a)) := by
  unfold Song.h; nc [h.runs_c]

theorem n (h : Known m C song dep)
    (ht : ∀ᶠ a in C.l, (song a).toTheme = t)
    (hk : Runs m C k) :
    Runs m C (fun a => (song a).n (k a)) := by
  unfold Song.n; nc [runsTheme (m := m) ht Theme.l, h.h hk]

end One.Song.Known

/-! ## Scales -/

namespace One

variable {α : Type} {C : Ctx α} {m : NC.Mode}

/-- A computable scalar with the guard needed for safe divisions and powers. -/
structure SafeScale (m : NC.Mode) (C : Ctx α) (x : α → ℝ) : Prop where
  runs : RunsR m C x
  guard : Guarded C x

namespace SafeScale

variable {x y : α → ℝ}

theorem congr (h : SafeScale m C x) (he : x =ᶠ[C.l] y) : SafeScale m C y :=
  ⟨h.runs.congr he, h.guard.congr he⟩

theorem mul (h : SafeScale m C x) (g : SafeScale m C y) :
    SafeScale m C (fun a => x a * y a) :=
  ⟨h.runs.mul g.runs, h.guard.mul g.guard⟩

theorem inv (h : SafeScale m C x) : SafeScale m C (fun a => (x a)⁻¹) :=
  ⟨h.runs.real_inv (h.guard.mono (Eventually.of_forall fun _ => le_abs_self _)),
    h.runs.upper.guarded_inv h.guard.pos⟩

theorem div (h : SafeScale m C x) (g : SafeScale m C y) :
    SafeScale m C (fun a => x a / y a) := by
  simp only [div_eq_mul_inv]
  exact h.mul g.inv

theorem pow (h : SafeScale m C x) (n : ℕ) : SafeScale m C (fun a => x a ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact ⟨.one, .const zero_lt_one⟩
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem rpow (h : SafeScale m C x) {p : ℝ} (hp : RunsR m C (fun _ => p)) :
    SafeScale m C (fun a => x a ^ p) :=
  ⟨h.runs.rpow_const h.guard hp, h.guard.rpow_const h.runs.upper p⟩

end SafeScale

variable {r : ℕ}

namespace Theme

variable (t : Theme r)

theorem runs_R : RunsR m C (fun _ => t.R) := by
  unfold Theme.R; nc

theorem runs_g (k : Fin (r + 1)) : RunsR m C (fun _ => t.g k) :=
  (SafeScale.rpow ⟨t.runs_R, .const (pow_pos zero_lt_two _)⟩ (.ratCast _)).runs

theorem runs_gain (k : Fin (r + 1)) : RunsR m C (fun _ => t.gain k) :=
  (t.runs_R.div_const ((t.runs_g k).pow 2)).pair (t.runs_g k)

end Theme

namespace Song.Known

variable {song : α → Song r} {t : Theme r} {dep : α → ℕ} {k : α → ℤ}
  {e : α → Edge}

theorem gain {i : α → Fin (r + 1)} (ht : ∀ᶠ a in C.l, (song a).toTheme = t)
    (hi : Runs m C i) :
    RunsR m C (fun a => (song a).gain (i a)) := by
  refine (RunsR.switch (x := fun _ => t.gain) t.runs_gain hi).congr ?_
  exact ht.mono fun _ h => by rw [← h]

theorem out (h : Known m C song dep)
    (ht : ∀ᶠ a in C.l, (song a).toTheme = t)
    (he : Runs m C e) (hle : ∀ᶠ a in C.l, (e a).i / (song a).K ≤ dep a) :
    RunsR m C (fun a => (song a).out (e a)) :=
  gain ht (h.entry ht he hle)

theorem step (h : Known m C song dep)
    (ht : ∀ᶠ a in C.l, (song a).toTheme = t)
    (he : Runs m C e) (hle : ∀ᶠ a in C.l, (e a).i / (song a).K ≤ dep a) :
    RunsR m C (fun a => (song a).step (e a)) := by
  let f : Side × Fin (r + 1) → ℝ × ℝ
    | (.future, i) => t.gain i
    | (.past, i) => (t.gain i)⁻¹
  refine (RunsR.switch (x := fun _ => f) ?_
    (he.edge_side.pair (h.entry ht he hle))).congr (ht.mono fun a ha => ?_)
  · rintro ⟨(_ | _), i⟩
    · exact t.runs_gain i
    · exact (t.runs_gain i).fst.inv_const.pair (t.runs_gain i).snd.inv_const
  · dsimp only [Song.step, Song.out]
    rw [ha]
    cases (e a).side <;> rfl

theorem powTwo {n : α → ℕ} (hn : Runs m C n) (hp : C.Poly n) :
    RunsR m C (fun a => (2 : ℝ) ^ n a) := by nc

theorem L (h : Known m C song dep)
    (ht : ∀ᶠ a in C.l, (song a).toTheme = t)
    (hk : Runs m C k) (hp : C.Poly (fun a => (k a).natAbs)) :
    RunsR m C (fun a => (song a).L (k a)) := by
  apply powTwo (h.n ht hk)
  have hl : C.Poly (fun a => (song a).l) :=
    (IsPoly.const t.l).mono (ht.mono fun _ e => (congrArg Theme.l e).le)
  exact hl.mul (h.poly_c.add hp)

theorem V (h : Known m C song dep)
    (ht : ∀ᶠ a in C.l, (song a).toTheme = t)
    (hk : Runs m C k) (hp : C.Poly (fun a => (k a).natAbs))
    (hle : ∀ᶠ a in C.l, (k a).natAbs / (song a).K ≤ dep a) :
    RunsR m C (fun a => (song a).V (k a)) := by
  have h0 : RunsR m C (fun a => (song a).g (song a).pal.central) :=
    (t.runs_g t.pal.central).congr (ht.mono fun _ h => by rw [← h])
  unfold Song.V
  apply (h0.pow_nat h.runs_c h.poly_c).mul
  refine RunsR.prod_range (by nc) hp ?_
  intro _ _ _ e i hi hb
  refine ((h.lift e).out (e.tendsto.eventually ht) (by nc) ?_).snd
  exact (hb.and (e.tendsto.eventually hle)).mono fun _ h =>
    (Nat.div_le_div_right h.1.le).trans h.2

end Song.Known

end One
end OAI.MathematicalPhysics.NewtonianGravity
