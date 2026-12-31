module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Fan
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
Cyclic four-vertex geometry for FIN; window board parameters.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open CMP Filter Topology

structure Edge (J : Finset ℕ) where
  x : ↥J
  y : ↥J
  ne : x ≠ y
deriving DecidableEq

variable {J : Finset ℕ}

def edgeFan (x y : ℕ) (w : Win) : Fan :=
  ⟨{x,y},x,Finset.mem_insert_self ..,fun _ => w⟩

def dial (x : ↥J) : ℕ := (J.orderIsoOfFin rfl).symm x

lemma dial_inj : Function.Injective (dial (J := J)) :=
  fun _ _ h => (J.orderIsoOfFin rfl).symm.injective (Fin.ext h)

lemma dial_lt (x : ↥J) : dial x < J.card := ((J.orderIsoOfFin rfl).symm x).isLt

lemma dial_mono : StrictMono (dial (J := J)) := (J.orderIsoOfFin rfl).symm.strictMono

namespace Edge

def fan (e : Edge J) := edgeFan e.x e.y

@[ext] lemma ext {e f : Edge J} (hx : e.x=f.x) (hy : e.y=f.y) : e=f := by cases e; cases f; congr

instance : Finite (Edge J) :=
  Finite.of_injective (fun e => (e.x,e.y)) fun _ _ h =>
    ext (congr_arg Prod.fst h) (congr_arg Prod.snd h)

instance : Fintype (Edge J) := Fintype.ofFinite _

lemma val_ne (e : Edge J) : e.x.val ≠ e.y.val := fun h => e.ne (Subtype.ext h)
lemma dial_ne (e : Edge J) : dial e.x ≠ dial e.y := fun h => e.ne (dial_inj h)


lemma fan_x (e : Edge J) (w) : e.fan w ≤ Fan.vertex e.x :=
  (Fan.le_vertex ..).mpr (Finset.mem_insert_self ..)

lemma fan_y (e : Edge J) (w) : e.fan w ≤ Fan.vertex e.y :=
  (Fan.le_vertex ..).mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

@[simp] lemma fan_face (e : Edge J) (w) :
    (e.fan w).face = {e.x.val,e.y.val} := rfl
@[simp] lemma fan_root (e : Edge J) (w) : (e.fan w).root = e.x := rfl
@[simp] lemma fan_win (e : Edge J) (w i) : (e.fan w).win i = w := rfl

@[simp] lemma fan_leaves (e : Edge J) (w) : (e.fan w).leaves = {e.y.val} := by
  simp [Fan.leaves, e.val_ne]

lemma fan_mono (e : Edge J) : Monotone e.fan :=
  fun _ _ h => Fan.mk_le (by rfl) fun _ _ => h

lemma fan_short (e : Edge J) {h w} (hw : Win.Short w h) : (e.fan w).Short h := fun _ _ => hw

/-- Cyclic distance, 1 through 3 when `J.card = 4`. -/
def step (e : Edge J) : ℕ := (dial e.y+4-dial e.x)%4

lemma step_mem (e : Edge J) (h : J.card=4) : 1 ≤ e.step ∧ e.step ≤ 3 := by
  have := e.dial_ne
  have := dial_lt e.x
  have := dial_lt e.y
  unfold step
  omega

lemma dial_y (e : Edge J) (h : J.card=4) : dial e.y = (dial e.x + e.step)%4 := by
  have := dial_lt e.x
  have := dial_lt e.y
  unfold step
  omega

lemma unique (h : J.card=4) {e f : Edge J} (hx : e.x=f.x) (k : e.step=f.step) : e=f :=
  ext hx (dial_inj (by rw [e.dial_y h, f.dial_y h,hx,k]))

lemma exists_step (h : J.card=4) (x : ↥J) (k) (k₁ : 1 ≤ k) (k₂ : k ≤ 3) :
    ∃ e : Edge J, e.x=x ∧ e.step=k := by
  have := dial_lt x
  let j : Fin J.card := ⟨(dial x + k)%4,by omega⟩
  let y := (J.orderIsoOfFin rfl) j
  have hy : dial y = (dial x+k)%4 :=
    congr_arg Fin.val ((J.orderIsoOfFin rfl).symm_apply_apply j)
  refine ⟨⟨x,y,fun hxy => ?_⟩,rfl,?_⟩
  · have := congr_arg dial hxy; omega
  · change (dial y+4-dial x)%4 = k
    omega

end Edge

private theorem peak_exists (c : ℝ) {i o h : ℝ} (hi : 0 < i) (ho : i < o) (hh : 0≤h) :
    ∃ w : Win, (∀ t, w t ≤ h) ∧ (∀ t, |t-c| ≤ i → w t=h) ∧
      (∀ t, 0 < w t → |t-c| ≤ o) := by
  let f : ContDiffBump c := ⟨i,o,hi,ho⟩
  refine ⟨⟨fun t => f t * h, fun _ => mul_nonneg f.nonneg hh, f.contDiff.mul contDiff_const,
      f.hasCompactSupport.mul_right⟩, ?_, ?_, ?_⟩
  · exact fun _ => mul_le_of_le_one_left hh f.le_one
  · intro t ht
    change f t * h = _
    rw [f.one_of_mem_closedBall, one_mul]
    rwa [Metric.mem_closedBall, Real.dist_eq]
  · intro t ht
    change 0 < f t * h at ht
    have : t ∈ Function.support (f : ℝ → ℝ) := by
      intro hz; rw [hz,zero_mul] at ht; exact lt_irrefl _ ht
    rw [f.support_eq, Metric.mem_ball,Real.dist_eq] at this
    exact this.le

open scoped Classical in
@[no_expose] def peak (c i o h : ℝ) : Win :=
  let witness := ∃ w : Win, (∀ t, w t ≤ h) ∧ (∀ t, |t-c| ≤ i → w t=h) ∧
    (∀ t, 0 < w t → |t-c| ≤ o)
  if H : witness then Exists.choose H else 0

lemma peak_spec (c : ℝ) {i o h : ℝ} (hi : 0 < i) (ho : i < o) (hh : 0≤h) :
    (∀ t, peak c i o h t ≤ h) ∧ (∀ t, |t-c| ≤ i → peak c i o h t=h) ∧
    (∀ t, 0 < peak c i o h t → |t-c| ≤ o) := by
  simp only [peak,dite_eq_left (peak_exists c hi ho hh)]
  exact (peak_exists c hi ho hh).choose_spec


structure Board where
  τ : ℝ
  m : ℕ
  a : ℝ
  H : ℝ
  C : ℝ
  B : ℝ

namespace Board

def L (b : Board) : ℝ := b.m * b.τ
def center (b : Board) (e : Edge J) := e.step * b.L
/-- Window height in leaf units. -/
def height (b : Board) (e : Edge J) : ℝ := (4-e.step) * b.H

/-- Full edge for FIN, indexed by ordered pair of distinct axes. -/
def win (b : Board) (e : Edge J) : Win :=
  peak (b.center e) (7*b.τ) (8*b.τ) (b.height e)

/-- Root-height upper bound. Large enough for fees. -/
def maxRoot (b : Board) : ℝ := Real.exp (3*b.L+1)*(3*b.H)

/-- Lowest lag. -/
def lag (b : Board) : ℝ := b.L-1

end Board

/-- Suitable choices: τ small positive, m large, a large, H large, C large, B large. -/
@[no_expose] def boards : Filter Board :=
  (𝓝[>] (0:ℝ)).bind fun τ => atTop.bind fun m =>
    atTop.bind fun a => atTop.bind fun H => atTop.bind fun C =>
      atTop.map (Board.mk τ m a H C)

lemma boards_eventually {P : Board → Prop} :
    (∀ᶠ b in boards, P b) ↔ ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ᶠ m in atTop, ∀ᶠ a in atTop,
      ∀ᶠ H in atTop, ∀ᶠ C in atTop, ∀ᶠ B in atTop, P ⟨τ,m,a,H,C,B⟩ := by
  simp only [boards,eventually_bind,eventually_map]


instance boards_neBot : boards.NeBot := by
  refine ⟨fun h => ?_⟩
  have k : ∀ᶠ _ in boards, False := by simp [h]
  rw [boards_eventually] at k
  simp only [eventually_const] at k

lemma boards_τ : Tendsto Board.τ boards (𝓝[>] (0:ℝ)) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  simp only [boards_eventually, eventually_const]
  exact hs

lemma boards_m (f : ℝ → ℕ) :
    ∀ᶠ b in boards, f b.τ < b.m := by
  rw [boards_eventually]
  iterate 1 refine Eventually.of_forall (fun _ => ?_)
  simp only [eventually_const]
  exact eventually_gt_atTop _

lemma boards_a (f : ℝ → ℕ → ℝ) :
    ∀ᶠ b in boards, f b.τ b.m < b.a := by
  rw [boards_eventually]
  iterate 2 refine Eventually.of_forall (fun _ => ?_)
  simp only [eventually_const]
  exact eventually_gt_atTop _

lemma boards_H (f : ℝ → ℕ → ℝ → ℝ) :
    ∀ᶠ b in boards, f b.τ b.m b.a < b.H := by
  rw [boards_eventually]
  iterate 3 refine Eventually.of_forall (fun _ => ?_)
  simp only [eventually_const]
  exact eventually_gt_atTop _

lemma boards_C (f : ℝ → ℕ → ℝ → ℝ → ℝ) :
    ∀ᶠ b in boards, f b.τ b.m b.a b.H < b.C := by
  rw [boards_eventually]
  iterate 4 refine Eventually.of_forall (fun _ => ?_)
  simp only [eventually_const]
  exact eventually_gt_atTop _

lemma boards_B (f : ℝ → ℕ → ℝ → ℝ → ℝ → ℝ) :
    ∀ᶠ b in boards, f b.τ b.m b.a b.H b.C < b.B := by
  rw [boards_eventually]
  iterate 5 refine Eventually.of_forall (fun _ => ?_)
  dsimp only
  exact eventually_gt_atTop _

lemma boards_L (r : ℝ) : ∀ᶠ b in boards, r < b.L := by
  rw [boards_eventually]
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  filter_upwards [eventually_gt_atTop ⌊r/t⌋₊] with m hm
  simp only [Board.L,eventually_const]
  exact (div_lt_iff₀ ht).mp (Nat.lt_of_floor_lt hm)


attribute [irreducible] boards
end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
