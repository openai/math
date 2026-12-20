module
public import OAI.NumberTheory.EllipticRank.Oscillator.BaseBrief
public import OAI.NumberTheory.RankCircuits.Leaf.Pairing

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

private theorem dice {p : IPred (fixed ℕ)} (h : HFinite (ISub p)) (b : Budget) :
    ∃ n, Brief (b.insert n) p := by
  let f : fixed ℕ ⟶ᵢ IPred (fixed ℕ) :=
    ★(fun n x => x ∈ (Encodable.decode (α := List ℕ) n).getD [])
  obtain ⟨n,rfl⟩ : ∃ n, p = f n := by
    standardize with h
    have fd := Fintype.ofFinite (Subtype p)
    let l := (Finset.univ (α := Subtype p)).toList.map Subtype.val
    refine ⟨Encodable.encode l, ?_⟩
    funext x
    simp [l]
  exact ⟨n, by brief [b.brief_insert n]⟩

/-- To catalogue all briefly named objects from a fixed type:
an upper budget which can itself name a small such catalogue.
Obtained by capturing names at the single type ℕˢ. -/
structure Tower (b : Budget) (i j : ℕ) where
  high : Budget
  le : b ≤ high
  scale : high.q = QS j
  capture {X : Obj.{0}} (h : Brief b X) [HFinite X] :
    ∃ p : IPred X, info (ISub p) ≤ Q i ∧ (∀ x, Brief b x → x ∈ p) ∧ Brief high p

theorem tower (b : Budget) (i j : ℕ) (size : (idx : ℝˢ) ≤ Q i/2) (l : ¬ b.q.Mod (Q i)) (m : b.q ≤ QS j) :
    Nonempty (Tower b i j) := by
  obtain ⟨p,fin,s,w⟩ := b.capture_map (X:=fixed ℕ) (Q i)
    size l (by brief) (f:=iid _) (by brief) (by intro x y; simp)
  let b' := { b with q := QS j }
  obtain ⟨n,t⟩ := dice fin b'
  have le : b ≤ b'.insert n := (b.rescale m).trans (b'.le_insert _)

  refine ⟨⟨_,le,rfl,?_⟩⟩
  intro X h f
  let y := Brief.address X
  let q : IPred X := ★(fun x => p (y x))
  refine ⟨q, le_trans ?_ s, fun x a => ?_, by brief⟩
  · change info _ ≤ info _
    have e := Brief.address_injective X
    change ∀ {a c}, y a = y c → a = c at e
    standardize with f fin e
    let y := Brief.address' X
    let q := fun x => p (y x)
    change Real.log (Nat.card (Subtype q)) ≤ _
    have h : Nat.card (Subtype q) ≤ Nat.card (Subtype p) :=
      Nat.card_le_card_of_injective (fun z => ⟨y z.val, z.property⟩)
        fun _ _ hz => Subtype.ext (e (congrArg Subtype.val hz))
    rcases (Nat.card (Subtype q)).eq_zero_or_pos with h' | h'
    · rw [h',Nat.cast_zero,Real.log_zero]
      cases Nat.card (Subtype p) with
      | zero => simp
      | succ _ => exact Real.log_nonneg (by simp)
    exact Real.log_le_log (by positivity) (by exact_mod_cast h)
  · have : x ∈ q ↔ y x ∈ p := by standardize; rfl
    exact this.mpr (w _ (by brief))

def tiers : Tower terseBudget 40000 100000 :=
  Classical.choice (tower _ _ _ (by trop) (by change ¬(QS 30000).Mod _; trop)
    (by change QS 30000 ≤ _; trop))

/-- For cataloguing terse permutations. -/
abbrev song := tiers.high

@[brief] theorem terse_song : terseBudget ≤ song := tiers.le

/-- Cost budget for channel keys, menus and queries. -/
def normalBudget : Budget := { song with q := QS 20000000 }
@[brief] theorem song_normal : song ≤ normalBudget :=
  song.rescale (by rw [tiers.scale]; trop)

def lists : Tower normalBudget 30000000 50000000 :=
  Classical.choice (tower _ _ _ (by trop) (by change ¬(QS 20000000).Mod _; trop)
    (by change QS 20000000 ≤ _; trop))

/-- For cataloguing at the normal call/reading budget. -/
def wideBudget := lists.high

theorem wide_scale : wideBudget.q = QS 50000000 := lists.scale
@[brief] theorem normal_wide : normalBudget ≤ wideBudget := lists.le

abbrev Briefly {I : Obj} (x : I) := Brief normalBudget x
abbrev Broad {I : Obj} (x : I) := Brief wideBudget x

theorem briefly_info {I : Obj} (h : Briefly I) [HFinite I]
    (s : (QS 20000000).Mod (info I)) (x : I) : Briefly x :=
  Brief.small h s x

theorem broad_info {I : Obj} (h : Broad I) [HFinite I]
    (s : (QS 50000000).Mod (info I)) (x : I) : Broad x :=
  Brief.small h (by rw [wide_scale]; exact s) x

abbrev WideArrow {I J : Obj} (f : I ⟶ᵢ J) := BriefArrow wideBudget f
abbrev Named {I J : Obj} (f : I ⟶ᵢ J) := BriefArrow normalBudget f
