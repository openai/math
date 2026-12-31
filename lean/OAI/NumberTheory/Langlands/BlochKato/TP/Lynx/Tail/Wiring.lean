module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Tail.Squeeze
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Active
import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Ones
import OAI.NumberTheory.Langlands.Tensor.Price.ScoreProof.Sector

/-!
# Wiring and masks

* Tensoring a wire with the identity, and powering a wire.
* Masking by taking diagonal with a mask tensor.
* Pulling output box masks back on wires.
* Mask for face restriction of powered arrays: polynomially cheap
  (by scalar pricing).

Reuses `../../Peak/Raw`, `../../Peak/High`, `../../Peak/Face`,
particularly `spectator`, `powerWire`, `stencil` and its price bound.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Tail
open Tensor Peak Price.ScoreProof

variable {X I J R A : Type} [Ring A] [Algebra ℚ A] {D : Club}
  {x y : X} {F : Table X I} {G : Table X J} {f : I → A} {g : J → A} {δ : ℝ}

def spectator (w : Wire x y F f G g δ R) {L : Type}
    (H : Table X L) (t : L → ℚ) :
    Wire x y (F.prod H) (times f t) (G.prod H) (times g t) δ R where
  site := w.site
  menu j := w.menu j.1
  pick j r := (w.pick j.1 r, j.2)
  coeff := w.coeff
  left := w.left
  right := w.right
  local_menu _ _ h := w.local_menu _ _ h.1
  local_pick _ _ _ _ a b z h c := ⟨w.local_pick _ _ _ _ a b z h.1 c, h.2⟩
  left_one := w.left_one
  right_one := w.right_one
  fee j r h := (add_le_add (w.fee j.1 r h) le_rfl).trans_eq (add_right_comm ..)
  signal j := by
    simp only [times, w.signal, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    rw [mul_smul_comm, smul_mul_assoc, smul_comm]

section
variable {n : ℕ}

abbrev repOp (a : Amplifier D A (Fin n)) (f : I → A) : (Fin n → I) → a.dst :=
  fun i => a.run (f ∘ i)

def powerWire (a : Amplifier D A (Fin n)) (w : Wire x y F f G g δ R) :
    Wire x y (repTable F n) (repOp a f) (repTable G n) (repOp a g) (n * δ) (Fin n → R) where
  site := w.site
  menu j := Fintype.piFinset (fun i => w.menu (j i))
  pick j r i := w.pick (j i) (r i)
  coeff r := ∏ i, w.coeff (r i)
  left := repOp a w.left
  right := repOp a w.right
  local_menu _ _ h := congrArg _ (funext fun i => w.local_menu _ _ (h i))
  local_pick _ _ _ _ hr hs z h same i :=
    w.local_pick _ _ _ _ (Fintype.mem_piFinset.mp hr i) (Fintype.mem_piFinset.mp hs i)
      z (h i) (fun hz => congrFun (same hz) i)
  left_one hx r := by simp [repOp, Function.comp_def, w.left_one hx, a.one]
  right_one hy r := by simp [repOp, Function.comp_def, w.right_one hy, a.one]
  fee j r hr := by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => w.fee _ _ (Fintype.mem_piFinset.mp hr i))
    simpa [Finset.sum_add_distrib] using h
  signal j := by
    simp only [repOp, Function.comp_def, w.signal, a.run.map_sum_finset,
      a.run.map_smul_univ, a.mul]

end

abbrev blank (F : Table X I) : Table X I :=
  { F with s := fun _ => 0, valid := .const _ }

/-- Diagonal: entrywise multiplication by mask. -/
def maskWire {t : I → ℚ} {v : I → A} (h : ∀ i, v i = t i • f i) :
    Wire x y (F.prod (blank F)) (times f t) F v 0 Unit :=
  .deterministic x y (fun i => (i, i)) (fun _ _ _ h => ⟨h, h⟩)
    (fun _ => (add_zero _).ge) h

private lemma touches_box (w : Wire x y F f G g δ R) {P}
    (h : G.fmt.IsBox P) :
    F.fmt.IsBox {i | ∃ j ∈ P, ∃ r ∈ w.menu j, i = w.pick j r} := by
  intro i hi
  have ex (z) : ∃ j r, j ∈ P ∧ r ∈ w.menu j ∧ F.fmt.eqAt z i (w.pick j r) := by
    obtain ⟨_, ⟨j, hj, r, hr, rfl⟩, e⟩ := hi z
    exact ⟨j, r, hj, hr, e⟩
  choose j r hj hr he using ex
  -- Assemble the output index with the desired letters.
  have : Nonempty J := ⟨j w.site⟩
  obtain ⟨k, e⟩ := G.full.surjective_code id Function.injective_id
    (fun z => G.fmt.key z (j z))
  have hk z : G.fmt.eqAt z k (j z) :=
    (G.fmt.key_eq ..).mp (congrFun e z)
  have hw : r w.site ∈ w.menu k := by
    rw [w.local_menu _ _ (hk _)]
    exact hr _
  refine ⟨k, h k (fun z => ⟨_, hj z, hk z⟩), _, hw, F.fmt.sep fun z => ?_⟩
  exact Format.eqAt_trans (he z) (Format.eqAt_symm <|
    w.local_pick _ _ _ _ hw (hr z) z (hk z) (by rintro rfl; rfl))

/-- Given output window `W`, find input window `V` of adjusted threshold.
The output on `W` doesn't change if we mask the input to `V`. -/
theorem pull (w : Wire x y F f G g δ R) (W : Window G.fmt G.s) :
    ∃ (V : Window F.fmt F.s) (v : J → A),
      V.value = W.value - δ ∧
        W.set.indicator g = W.set.indicator v ∧
        Nonempty (Wire x y F (V.set.indicator f) G v δ R) := by
  let V : Window F.fmt F.s :=
    ⟨_, W.value - δ, touches_box w W.box, by
      rintro _ ⟨j, hj, r, hr, rfl⟩
      exact sub_le_iff_le_add.mpr ((W.le j hj).trans (w.fee j r hr))⟩
  let v (j) := ∑ r ∈ w.menu j,
    w.coeff r • (w.left r * V.set.indicator f (w.pick j r) * w.right r)
  refine ⟨V, v, rfl, Set.indicator_congr fun j hj => ?_, ⟨{w with signal := fun _ => rfl}⟩⟩
  rw [w.signal]
  refine Finset.sum_congr rfl fun r hr => ?_
  have m : w.pick j r ∈ V.set := ⟨j, hj, r, hr, rfl⟩
  rw [Set.indicator_of_mem m]

/-! ### Face restriction -/

variable (F) (f) {m : I → ℝ}

def stencil (m : I → ℝ) (n : ℕ) (j : Fin n → I) : ℚ :=
  if ∑ i, m (j i) = 0 then 1 else 0

theorem amp_face (hm : ∀ i, f i ≠ 0 → 0 ≤ m i)
    {n : ℕ} (a : Amplifier D A (Fin n)) (j : Fin n → I) :
    repOp a ({i | m i = 0}.indicator f) j =
      stencil m n j • repOp a f j := by
  simp only [repOp, Function.comp_def]
  by_cases hz : ∀ i, m (j i) = 0
  · simp [stencil, hz]
  obtain ⟨i, hi⟩ := not_forall.mp hz
  rw [a.run.map_coord_zero i (by simp [hi])]
  by_cases hj : ∃ i, f (j i) = 0
  · obtain ⟨k, hk⟩ := hj
    rw [a.run.map_coord_zero k hk, smul_zero]
  push Not at hj
  have ne : ∑ k, m (j k) ≠ 0 := fun e => hi
    ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hm _ (hj k))).mp e i (Finset.mem_univ i))
  simp [stencil, ne]

variable [Finite I] [ScoreAPI] {p : Price X ℚ} (hp : p.Law .trivial)
include hp

theorem cheap (hm : F.fmt.LocalSum m) :
    ∃ c : ℝ, ∀ n : ℕ, 0 < n →
      (blank (repTable F n)).quote p (stencil m n) ≤ ↑(c * Real.log (2*n)) := by
  classical
  obtain ⟨w, hw, soft⟩ := soft_uniform hp F.fmt
  refine ⟨w * Nat.card I, fun n hn => ?_⟩
  let G := blank (repTable F n)
  have q (t) : G.quote p t = p.eval G.fmt t := by simpa using hp.score.const G.fmt t 0
  let part (k : Hist F.fmt (Fin n)) :=
    (F.fmt.sector (rep k)).indicator (stencil m n)
  have sum : (fun j => ∑ᶠ k, part k j) = stencil m n := by
    funext j
    let k : Hist F.fmt (Fin n) := ⟨F.fmt.sector j, j, rfl⟩
    have e (l : Hist F.fmt (Fin n)) : F.fmt.sector (rep l) = l.1 :=
      Set.apply_rangeSplitting _ _
    rw [finsum_eq_single _ k]
    · exact Set.indicator_of_mem (by rw [e]; exact F.fmt.mem_sector_self j) _
    · intro l hl
      exact Set.indicator_of_notMem
        (fun h => hl (Subtype.ext ((e l).symm.trans (Format.sector_eq h).symm))) _
  have low k : p.eval (fmt F.fmt _) (part k) ≤ 0 := by
    change p.eval G.fmt (part k) ≤ 0
    let t (_ : Fin n → I) := stencil m n (rep k)
    have e : part k = (F.fmt.sector (rep k)).indicator t :=
      Set.indicator_congr fun j hj => by
        have h := hm.sum_eq hj
        simp only [finsum_eq_sum_of_fintype] at h
        simp [t, stencil, h]
    rw [e]
    refine (hp.mask (F.fmt.sector_isBox _) _).trans ?_
    unfold t stencil
    split
    · exact price_ones_le hp.toWeakLaw G.full
    · exact le_of_eq_of_le (hp.bot_iff.mpr rfl) bot_le
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [q, ← sum]
  refine (soft part).trans ?_
  simpa using hist_soft_le hw low

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Tail
