module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Font

/-!
# Differential and minimality

Extend values on letters to a derivation (`Ink`); if those values are cycles
and have the right grades we get a DGA. Our `Sheet` additionally requires
that only words containing letters, all of strictly lower rank, appear in
the differential of a letter. This last condition is the minimality used
throughout; in particular it excludes linear terms without u, and allows
us to close up under the differential using finitely many letters.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown

open Paint

structure Ink (F : Font) where
  flaw : F.X → F.Page
  pure (x) : F.g.Pure (flaw x) (F.rk x) (F.deg x - 1)

open Font
variable {F G : Font}

namespace Ink

variable (I : Ink F)

def derive (n : ℕ) : List F.X → F.Page
  | [] => 0
  | x :: L => F.mul (derive n L) (F.letter x) + F.mul (F.g.sign (dot (n, L))) (I.flaw x)

def d : F.Page →ₗ[ℚ] F.Page := Free.lift fun w => I.derive w.1 w.2

@[simp] theorem d_u (n) : I.d (F.u n) = 0 := by simp [d, u, derive]

theorem more (a x) : I.d (F.mul a (F.letter x)) =
    F.mul (I.d a) (F.letter x) + F.mul (F.g.sign a) (I.flaw x) := by
  induction a using Free.ind with
  | atom => simp [letter, mul_dot, cat, d, derive]
  | zero => simp
  | add _ _ ha hb => simp [ha, hb]; abel
  | smul _ _ ha => simp [ha, smul_add]

@[simp] theorem d_letter (x) : I.d (F.letter x) = I.flaw x := by
  simpa using I.more (F.u 0) x

theorem shift (n a) : I.d (F.mul (F.u n) a) = F.mul (F.u n) (I.d a) := by
  induction a using F.ind with
  | unit => simp [u_mul_u]
  | more b x ih =>
    rw [← assoc, more, ih, more]
    simp [sign_mul, assoc]
  | _ => simp_all

theorem d_mul (a b) : I.d (F.mul a b) =
    F.mul (I.d a) b + F.mul (F.g.sign a) (I.d b) := by
  induction b using F.ind with
  | unit => simp [mul_u, shift]
  | more b x ih =>
    rw [← assoc, more, ih, more]
    simp [sign_mul, assoc, add_assoc]
  | zero => simp
  | add _ _ ha hb => simp [ha, hb]; abel
  | smul _ _ ha => simp [ha, smul_add]

theorem d_pure {a r e} (ha : F.g.Pure a r e) : F.g.Pure (I.d a) r (e-1) := by
  have aux (w) : F.g.Pure (I.d (dot w)) (F.g.rk w) (F.g.deg w - 1) := by
    rcases w with ⟨n, L⟩
    induction L with
    | nil =>
      rw [← u, d_u]
      exact .zero
    | cons x L ih =>
      rw [rk_cons, deg_cons, dot_cons, more]
      exact ((F.mul_pure ih (F.letter_pure x)).change rfl (by omega)).add
        ((F.mul_pure (F.g.pure_dot _).sign (I.pure x)).change rfl (by omega))
  apply ha.map
  rintro w ⟨rfl, rfl⟩
  exact aux w

theorem d_sign (a) : I.d (F.g.sign a) = -F.g.sign (I.d a) := by
  induction a using Free.ind with
  | atom w =>
    rw [Grade.sign_dot, map_smul, (I.d_pure (F.g.pure_dot w)).sign_eq]
    simp
  | zero => simp
  | add _ _ ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]; abel
  | smul _ _ ha => simp [ha]

theorem square (h : ∀ x, I.d (I.flaw x) = 0) (a) : I.d (I.d a) = 0 := by
  induction a using F.ind with
  | unit => simp
  | more b x ih =>
    rw [more, map_add, more, d_mul, d_sign]
    simp [h, ih]
  | zero => simp
  | add _ _ ha hb => simp [ha, hb]
  | smul _ _ ha => simp [ha]

theorem rename (J : Ink G) (e : F.Rename G)
    (h : ∀ x, J.flaw (e.ι x) = e.render (I.flaw x)) (a) :
    J.d (e.render a) = e.render (I.d a) := by
  induction a using F.ind with
  | unit => simp
  | more b x ih => rw [e.mul, e.letter, more, ih, h, more, map_add, e.mul, e.mul, e.letter, e.sign]
  | _ => simp_all

end Ink

structure Sheet (F : Font) extends Ink F where
  square (x) : toInk.d (flaw x) = 0
  minimal (x) : Over (fun w => w.2 ≠ [] ∧ ∀ y ∈ w.2, F.rk y < F.rk x) (flaw x)

namespace Sheet

variable (S : Sheet F)

@[simp] theorem dd (a) : S.d (S.d a) = 0 := S.toInk.square S.square a

def P : Alg F.Mn where
  toGrade := F.g
  δ := S.d
  δδ := S.dd
  δ_pure := S.d_pure
  mul := F.mul
  u := F.u
  assoc := F.assoc
  δ_mul := S.d_mul
  mul_pure := F.mul_pure
  u_pure := F.u_pure
  u_mul_u := F.u_mul_u
  mul_u_zero := F.mul_u_zero
  mul_u_comm := F.mul_u
  δ_u := S.d_u

@[simp] theorem P_grade : S.P.toGrade = F.g := rfl
@[simp] theorem P_d : S.P.δ = S.d := rfl
@[simp] theorem P_mul : S.P.mul = F.mul := rfl
@[simp] theorem P_u : S.P.u = F.u := rfl

theorem maps {α : Type} (A : Alg α) (f : F.X → Free α)
    (pure : ∀ x, A.Pure (f x) (F.rk x) (F.deg x))
    (cycle : ∀ x, A.δ (f x) = F.ev A f (S.flaw x)) :
    S.P.Maps A (F.ev A f) where
  map_pure ha := (F.ev_pure A f pure ha).change (add_zero _).symm rfl
  map_u := F.ev_u A f
  map_mul := F.ev_mul A f
  map_δ a := by
    rw [P_d]
    induction a using F.ind with
    | unit => simp
    | more b x ih =>
      have h := F.g.sign_map A.toGrade (F.ev A f)
        (fun w => (F.ev_pure A f pure (F.g.pure_dot w)).mono fun _ => And.right) b
      rw [S.more, map_add, ev_more, ih, ev_mul, ev_more, A.δ_mul, cycle, ← h]
    | _ => simp_all

end Sheet

namespace Font

variable (F)

abbrev InI (a : F.Page) := Over (fun w => w.2 ≠ []) a

theorem letter_in (x) : F.InI (F.letter x) := .atom (by simp)

theorem mul_in (a) {b} (hb : F.InI b) : F.InI (F.mul a b) := by
  apply (over_support a).map₂ hb
  intro v _ w hw
  rw [mul_dot]
  exact .atom (by simp [cat, hw])

end Font

namespace Sheet

variable (S : Sheet F)

theorem flaw_in (x) : F.InI (S.flaw x) := (S.minimal x).mono fun _ => And.left

theorem d_in (a) : F.InI (S.d a) := by
  induction a using F.ind with
  | unit => rw [Ink.d_u]; exact .zero
  | more b x _ =>
    rw [S.more]
    exact (F.mul_in _ (F.letter_in _)).add (F.mul_in _ (S.flaw_in x))
  | zero => rw [map_zero]; exact .zero
  | add _ _ ha hb => rw [map_add]; exact ha.add hb
  | smul _ _ ha => rw [map_smul]; exact ha.smul _

theorem tip : S.P.Tip where
  rk_nonneg := F.rk_nn
  deg_nonneg := F.deg_nn
  deg_eq_zero h := by rw [F.rk_zero h]; exact F.deg_nil _
  span {n} {a} ha := by
    refine ⟨a (n, []), ?_⟩
    simpa using F.scalar_coeff ha
  nonboundary {n} {a} _ h := by
    have := S.d_in a
    rw [P_d, P_u] at h
    simp [h, InI, u] at this

/-! ## Closing finitely many letters -/

end Sheet

namespace Font

variable (F)

/-- Words over the indicated subalphabet. -/
abbrev On (T : Set F.X) (a : F.Page) : Prop :=
  Over (fun w => ∀ x ∈ w.2, x ∈ T) a

theorem alphabet {a r d} (ha : F.g.Pure a r d) :
    ∃ T, T.Finite ∧ F.On T a ∧ ∀ x ∈ T, F.deg x ≤ d := by
  let T := ⋃ w ∈ (a.support : Set F.Mn), {x | x ∈ w.2}
  refine ⟨T, ?_, ?_, ?_⟩
  · exact a.support.finite_toSet.biUnion fun w _ => w.2.finite_toSet
  · intro w hw x hx
    exact Set.mem_biUnion (show w ∈ a.support from Finsupp.mem_support_iff.mpr hw) hx
  · intro x hx
    obtain ⟨w, hw, hx⟩ := Set.mem_iUnion₂.mp hx
    exact (F.deg_mem (w := w) hx).trans (ha w (Finsupp.mem_support_iff.mp hw)).2.le

end Font

namespace Sheet

variable (S : Sheet F)

def Closed (T : Set F.X) : Prop := ∀ x ∈ T, F.On T (S.flaw x)

theorem closeLetters (d : ℤ) (T : Set F.X) (ht : T.Finite) (hd : ∀ x ∈ T, F.deg x ≤ d) :
    ∃ U, U.Finite ∧ T ⊆ U ∧ S.Closed U ∧ ∀ x ∈ U, F.deg x ≤ d := by
  induction d using (measure Int.toNat).wf.induction generalizing T with
  | h d ih =>
    by_cases h : d ≤ 0
    · refine ⟨T, ht, subset_rfl, ?_, hd⟩
      intro x hx
      exact ((F.dp x).not_ge ((hd x hx).trans h)).elim
    choose A haf has had using fun x => F.alphabet (S.pure x)
    obtain ⟨U, huf, hus, huc, hud⟩ := ih (d-1) (show (d-1).toNat < d.toNat by omega)
      (⋃ x ∈ T, A x) (ht.biUnion fun x _ => haf x) (by
        intro y hy
        obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp hy
        exact (had x y hy).trans (by have := hd x hx; omega))
    refine ⟨T ∪ U, ht.union huf, Set.subset_union_left, ?_, ?_⟩
    · intro x hx w hw y hy
      right
      rcases hx with hx|hx
      · exact hus (Set.mem_biUnion hx (has x w hw y hy))
      · exact huc x hx w hw y hy
    · rintro x (hx|hx)
      · exact hd x hx
      · exact (hud x hx).trans (by omega)

theorem close {a r d} (ha : F.g.Pure a r d) :
    ∃ T, T.Finite ∧ F.On T a ∧ S.Closed T ∧ ∀ x ∈ T, F.deg x ≤ d := by
  obtain ⟨T, hf, ha', hd⟩ := F.alphabet ha
  obtain ⟨U, huf, hus, huc, hud⟩ := S.closeLetters d T hf hd
  exact ⟨U, huf, fun w hw x hx => hus (ha' w hw x hx), huc, hud⟩

end Sheet

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown
