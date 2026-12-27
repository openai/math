module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Press.Game

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Press

open Gauss
open scoped Classical

universe u v
variable {d L : Type} [Fintype d] [Fintype L]
variable {R : Type v} [Ring R] [Algebra ℚ R] {pos : L → Point d}

open Real (exp log)
open Fintype (card)

/-!
# Local expansion

Compare pressures by a local weighted leg expansion whose terms all
respect a fixed score bound. The choice of expansion terms can be
included in the selector at that leg. Using selectors avoids needing to
organize by aggregate totals in these steps.
-/
namespace Grid

variable {A : Grid L} {k : L} (D : A k → Slot)

/-- Expand one leg by dependent sum. -/
abbrev refineAt : Grid L := fun l => slot (Σ x : A l, (e : l = k) → D (e ▸ x))

def refPoint (x : A.ix) (j : D (x k)) : (refineAt D).ix :=
  fun l => ⟨x l, by rintro rfl; exact j⟩

def refEquiv : (Σ x : A.ix, D (x k)) ≃ (refineAt D).ix where
  toFun z := refPoint D z.1 z.2
  invFun y := ⟨fun l => (y l).1, (y k).2 rfl⟩
  left_inv _ := rfl
  right_inv y := by
    funext l
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext e
    subst l
    rfl

end Grid
open Grid

variable {I : Type} {pp : SVal d} {K : ℝ} (w : Power R pos pp K I)
variable {A : Grid L} {k : L}

omit [Fintype d] in section

theorem Power.refine_le (D : A k → Slot) (X : (refineAt D).ix → w.G) :
    w.val A (fun x => ∑ j, X (refPoint D x j)) ≤ w.val _ X := by
  apply le_trans _ (w.push (refineAt D) A (fun _ z => z.1) X)
  apply le_of_eq
  congr 1
  funext x
  rw [← Equiv.sum_comp (refEquiv D), Fintype.sum_sigma]
  change _ = ∑ y : A.ix, ∑ j, if y = x then X (refPoint D y j) else 0
  rw [Fintype.sum_eq_single x]
  · simp
  · intro y hy; simp [hy]

inductive Side | left | right

namespace Side

def point : Side → Point d
| left => 0
| right => e

def act {G : Type v} [Mul G] : Side → G → G → G
| left => fun r x => r * x
| right => fun r x => x * r

def Ok (s : Side) (x : Point d) (r : R) : Prop :=
  x = s.point ∨ r ∈ Set.range (algebraMap ℚ R)

theorem pi_act (s : Side) (r x) :
    w.π (fun i => s.act (r i) (x i)) = s.act (w.π r) (w.π x) := by
  cases s <;> exact w.π_mul ..

theorem act_le [Fintype I] (s : Side) (r : A k → I → R)
    (hr : ∀ y i, s.Ok (pos k) (r y i)) (X : A.ix → w.G) :
    w.val A (fun x => s.act (w.π (r (x k))) (X x)) ≤ w.val A X := by
  by_cases h : pos k = s.point
  · cases s
    · exact w.left A k h (fun y => w.π (r y)) X
    · exact w.right A k h (fun y => w.π (r y)) X
  choose q hq using fun y i => (hr y i).resolve_left h
  apply le_trans _ (w.smul A k (fun y => ∏ i, q y i) X)
  apply le_of_eq
  congr 1
  funext x
  have : r (x k) = fun i => q (x k) i • (1 : R) := by
    funext i
    rw [Algebra.smul_def, mul_one, hq]
  rw [this, w.π.map_smul_univ _ (fun _ => 1), w.π_one]
  cases s <;> simp [act]

end Side

end

namespace Game

variable {g h : Game L R} {E : Engine R pos} {p : ℝ}

/-- Compare by expanding a fixed leg of `g`. `f` describes the other
legs; at `k`, option `x` expands over `J` using options `t` in `h`,
weights `r`. -/
theorem cap_expand (hh : h.Cap E p) (k : L) (side : Side) (loss : ℝ)
    (f : ∀ l, l ≠ k → g.D l → h.D l)
    (hex : ∀ x : g.D k, ∃ (J : Slot) (t : J → h.D k) (r : J → R),
      (∀ j, side.Ok (pos k) (r j)) ∧
      ∀ (a : g.Profile) (b : J → h.Profile), a k = x →
        (∀ j, b j k = t j) → (∀ j l (hl : l ≠ k), b j l = f l hl (a l)) →
        g.entry a = (∑ j, side.act (r j) (h.entry (b j))) ∧
        (∀ j, g.score a ≤ h.score (b j) + loss)) :
    g.Cap E (p + loss) := by
  intro I _ _ w hw A s b he
  choose J t r hr hstep using hex
  let D (x : A k) := slot (∀ i, J (s k x i))
  let B := refineAt D
  let v (x : B k) (i : I) : h.D k := t _ (x.2 rfl i)
  let s' : h.Sel I B := fun l =>
    if e : l = k then e.symm ▸ v
    else fun y i => f l e (s l y.1 i)

  let alt (x : A.ix) (i : I) (j : J (s k (x k) i)) : h.Profile :=
    fun l => if e : l = k then e.symm ▸ t _ j else f l e (s l (x l) i)
  have ha x i := hstep _ (g.profile s x i) (alt x i) rfl
    (by simp [alt]) (fun j l e => by simp [alt, e, profile])
  have heq (x : A.ix) (i : I) (j : D (x k)) :
      alt x i (j i) = h.profile s' (refPoint D x j) i := by
    funext l
    by_cases e : l = k
    · subst l; simp only [profile, alt, s', _root_.dite_eq_left]; rfl
    · simp only [profile, alt, s', _root_.dite_eq_right e]; rfl
  have hb : h.Earn s' (b - card I * loss) := by
    rintro y
    obtain ⟨⟨x,j⟩,rfl⟩ := (refEquiv D).surjective y
    have hk := (he x).trans (Finset.sum_le_sum (fun i _ =>
      show _ ≤ h.score (h.profile s' (refPoint D x j) i) + loss from
      (heq x i j) ▸ (ha x i).2 (j i)))
    apply sub_le_iff_le_add.mpr
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using! hk
  let R' (x : B k) i := r _ (x.2 rfl i)
  rw [show (card I : ℝ) * (p + loss) - b = card I * p - (b - card I * loss) by ring]
  apply le_trans _ (hh hw _ hb)
  apply le_trans _ (side.act_le w R' (fun x i => hr _ _) _)
  apply le_trans _ (w.refine_le D _)
  apply le_of_eq
  unfold val
  congr 1
  funext x
  unfold table
  rw [funext (fun i => (ha x i).1), w.π.map_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [← side.pi_act]
  exact congrArg w.π (funext fun i => by rw [heq x i j]; rfl)


section
variable {K : Type} [Fintype K] {pos : Option K → Point d}
variable {g h : Game (Option K) R} {E : Engine R pos}

abbrev Choices (g : Game (Option K) R) := ∀ k, g.D (some k)

def plug (g : Game (Option K) R) (i : g.D none) (v : g.Choices) : g.Profile
| none => i
| some k => v k

theorem cap_rows (hh : h.Cap E p) (ho : pos none = 0)
    (f : ∀ k, g.D (some k) → h.D (some k))
    (hex : ∀ i : g.D none, ∃ (J : Slot) (t : J → h.D none) (r : J → R),
      ∀ v, let w := fun k => f k (v k)
        g.entry (g.plug i v) = (∑ j, r j * h.entry (h.plug (t j) w)) ∧
        (∀ j, g.score (g.plug i v) ≤ h.score (h.plug (t j) w))) :
    g.Cap E p := by
  rw [←add_zero p]
  let f' : ∀ l, l ≠ none → g.D l → h.D l
  | none, z => (z rfl).elim
  | some k, _ => f k
  apply cap_expand hh none .left 0 f'
  intro i
  obtain ⟨J,t,r,hx⟩ := hex i
  refine ⟨J,t,r,fun _ => .inl ho,fun a b ha hb h' => ?_⟩
  let v k := a (some k)
  rw [show a = g.plug i v from funext (by rintro (_|k); exact ha; rfl)]
  rw [show b = fun j => h.plug (t j) (fun k => f k (v k)) from funext fun j =>
    funext (by rintro (_|k); exact hb j; exact h' j _ (by simp))]
  simp only [add_zero]
  exact hx v

theorem cap_row (hh : h.Cap E p) (ho : pos none = 0)
    (f : ∀ k, g.D (some k) → h.D (some k))
    (hex : ∀ i : g.D none, (∀ v, g.entry (g.plug i v) = 0) ∨
      ∃ j, ∀ v, let y := h.plug j (fun k => f k (v k))
        g.entry (g.plug i v) = h.entry y ∧ g.score (g.plug i v) ≤ h.score y) :
    g.Cap E p := by
  refine cap_rows hh ho f fun i => ?_
  rcases hex i with e | ⟨j,e⟩
  · exact ⟨slot Empty,Empty.elim,Empty.elim,
      fun v => ⟨(e v).trans (Finset.sum_eq_zero (fun j => Empty.elim j)).symm, fun j => Empty.elim j⟩⟩
  · exact ⟨slot Unit,fun _ => j,fun _ => 1,
      fun v => ⟨(e v).1.trans (by simp [slot]), fun _ => (e v).2⟩⟩

end

end Game
end Press
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
