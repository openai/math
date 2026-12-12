module

public import OAI.NumberTheory.EffectiveVojta.HerbrandSearch.BooleanTests

/-!
# Soundness of the validity test

Interpreting the witness terms in a countermodel gives a feasible table at
every stage.
-/

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand

open Function

/-! ## Extending an interpretation to ground terms -/

@[simp] theorem pack_nil : pack [] = 0 := rfl

@[simp] theorem pack_cons (x : ℕ) (l : List ℕ) :
    pack (x :: l) = Nat.pair x (pack l) + 1 := rfl

theorem pack_inj : Injective pack := by
  intro l
  induction l with
  | nil => intro m; cases m <;> simp
  | cons x l ih =>
    intro m; cases m with
    | nil => simp
    | cons y m =>
      intro h
      obtain ⟨rfl, p⟩ := Nat.pair_eq_pair.mp (Nat.succ.inj h)
      rw [ih p]

theorem term_inj : Injective (uncurry term) := by
  rintro ⟨k, l⟩ ⟨s, m⟩ h
  obtain ⟨hk, hl⟩ := Nat.pair_eq_pair.mp (Nat.succ.inj h)
  exact Prod.ext (pack_inj hk) (pack_inj hl)

theorem mem_lt_pack {x : ℕ} {l : List ℕ} (h : x ∈ l) :
    x < pack l := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.lt_succ_of_le (Nat.left_le_pair ..)
    · exact Nat.lt_succ_of_le ((ih h).le.trans (Nat.right_le_pair ..))

theorem realizable {D : Type} (f : List ℕ → List D → D) :
    ∃ g : ℕ → D, ∀ key args, g (term key args) = f key (args.map g) := by
  let decode := invFun (uncurry term)
  let step (n : ℕ) (prev : ∀ m, m < n → D) : D :=
    f (decode n).1 ((decode n).2.map (fun m => if h : m < n then prev m h else f [] []))
  have wf : WellFounded (fun x y : ℕ => x < y) := Nat.lt_wfRel.wf
  let g : ℕ → D := wf.fix step
  refine ⟨g, fun k l => ?_⟩
  have hu : decode (term k l) = (k, l) := leftInverse_invFun term_inj (k, l)
  calc
    g (term k l) = step (term k l) (fun m _ => g m) := wf.fix_eq step _
    _ = _ := by
      unfold step
      rw [hu]
      refine congrArg (f k) (List.map_congr_left fun m hm => ?_)
      have hm' : m < term k l :=
        Nat.lt_succ_of_le ((mem_lt_pack hm).le.trans (Nat.right_le_pair ..))
      rw [dite_eq_left hm']

/-! ## Witness interpretations -/

def child : ℕ → Fm → Fm
  | _, .neg φ => φ
  | _, .all φ => φ
  | i, .conj φ ψ => if i = 0 then φ else ψ
  | _, φ => φ

/-- Formula at an address in the parse tree, for looking up each witness. -/
def slot (root : Fm) : List ℕ → Fm
  | [] => root
  | i :: path => child i (slot root path)

open Classical in
noncomputable def refuter (w : World) (φ : Fm) (e : List w.D) : w.D :=
  if h : ∃ x : w.D, ¬ φ.eval w (x :: e) then h.choose else w.con 0

theorem refuter_spec {w : World} {φ : Fm} {e : List w.D}
    (h : ¬ (Fm.all φ).eval w e) :
    ¬ φ.eval w (refuter w φ e :: e) := by
  rw [Fm.eval, not_forall] at h
  rw [refuter, dite_eq_left h]
  exact h.choose_spec

noncomputable def interp (w : World) (root : Fm) : List ℕ → List w.D → w.D
  | [0, k], _ => w.con k
  | [1, k], [x] => w.un k x
  | [2, k], [x, y] => w.bin k x y
  | 3 :: path, e => refuter w (child 0 (slot root path)) e
  | _, _ => w.con 0

open Classical in
noncomputable def tableOf (w : World) (g : ℕ → w.D) : Table
  | (x, some y) => decide (g x = g y)
  | (x, none) => decide (w.truth (g x))

def Witnesses (root : Fm) (w : World) (g : ℕ → w.D) : Prop :=
  ∀ {path e φ}, slot root path = .all φ →
    g (witness path e) = refuter w φ (e.map g)

theorem exists_link (root : Fm) (w : World) :
    ∃ v g, Link v w g ∧ Witnesses root w g := by
  obtain ⟨g, hg⟩ := realizable (interp w root)
  refine ⟨tableOf w g, g, ?_, ?_⟩
  · exact {
      con := fun k => hg [0, k] []
      un := fun k x => hg [1, k] [x]
      bin := fun k x y => hg [2, k] [x, y]
      eq := by simp [EqR, tableOf]
      truth := by simp [TruthR, tableOf]
    }
  · intro path e φ h
    rw [witness, hg, interp, h]
    rfl

/-! ## Winning the game in a linking table -/

variable {v : Table} {w : World} {g : ℕ → w.D} (L : Link v w g)

include L in
theorem congrTest_win (n : ℕ) :
    (congrTest n).eval v = true := by
  rw [eval_congrTest]
  intro k _ x _ y _ z _ u _
  rw [eval_laws]
  simp only [L.eq, L.truth, L.un, L.bin]
  exact ⟨trivial, Eq.symm, Eq.trans, congrArg _, congrArg₂ _, fun h hx => h ▸ hx⟩

include L in
theorem game_win {root : Fm} (W : Witnesses root w g)
    (n : ℕ) (φ : Fm) (b : Bool) (path e : List ℕ)
    (slotEq : slot root path = φ)
    (h : Sign b (φ.eval w (e.map g))) :
    (game n φ b path e).eval v = true := by
  induction φ generalizing b path e with
  | eq =>
    rwa [game, Test.eval_lit, L.lit_eq]
  | truth =>
    rwa [game, Test.eval_lit, L.lit_truth]
  | neg ψ ih =>
    rw [Fm.eval, sign_neg] at h
    rw [game]
    exact ih _ _ _ (by rw [slot, slotEq]; rfl) h
  | conj ψ χ ih jh =>
    specialize ih b (0 :: path) e (by rw [slot, slotEq]; rfl)
    specialize jh b (1 :: path) e (by rw [slot, slotEq]; rfl)
    rw [Fm.eval] at h
    cases b
    · rw [Sign, not_and_or] at h
      rw [game, ite_eq_right Bool.false_ne_true, Test.eval_or]
      exact h.imp ih jh
    · rw [game, ite_eq_left rfl, Test.eval_and]
      exact ⟨ih h.1, jh h.2⟩
  | all ψ ih =>
    have s : slot root (0 :: path) = ψ := by rw [slot, slotEq]; rfl
    cases b
    · rw [game, ite_eq_right Bool.false_ne_true]
      apply ih _ _ _ s
      rw [List.map_cons, W slotEq]
      exact refuter_spec h
    · rw [game, ite_eq_left rfl, Test.eval_meet]
      rw [Sign, Fm.eval] at h
      intro i _
      exact ih _ _ _ s (h (g i))

public theorem sound {c : Clock} {φ ψ : Fm} {p : ℕ × ℕ} {n : ℕ}
    (h : check c φ ψ p n = true) :
    Valid c φ ψ p := by
  intro w' hφ
  by_contra hψ
  have win : (goal c φ ψ p n).feasible = true := by
    obtain ⟨v, g, L, W⟩ := exists_link (.conj φ ψ) w'
    rw [Test.feasible_iff]
    refine ⟨v, (eval_goal ..).mpr ⟨congrTest_win L n, ?_, ?_⟩⟩
    · exact game_win L W _ _ _ _ _ rfl hφ
    · refine game_win L W n ψ false [1] _ rfl ?_
      simp only [List.map_cons, List.map_nil, L.map_num]
      exact hψ
  simp [check, win] at h

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand
