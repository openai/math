module

public import OAI.Geometry.PlaneColoring.Sea.CrossingCochains

/-!
A mod-two product cocycle on graphs recording the sea links of five labels.
-/
@[expose] public section

noncomputable section
namespace OAI.Geometry.PlaneColoring.Sea
open CharTwo

variable {V : Type*}

structure Five (V : Type*) where
  pos : V → ℂ
  label : V → Fin 5
  link : V → V → Prop
  refl : ∀ v, link v v
  symm : ∀ {u v}, link u v → link v u
  short : ∀ {u v}, link u v → dist (pos u) (pos v) ≤ 100
  β : V → V → F₂
  diag : ∀ u, β u u = 1
  flip : ∀ u v, β u v = β v u
  local_bit : ∀ {u v}, β u v ≠ 0 → label u = label v ∧ dist (pos u) (pos v) ≤ 100
  rule : ∀ {u v x y}, link u v → link x y →
    label u = label x → label v = label y → β u x = β v y

namespace Five
variable (G : Five V) {u v x y : V}

def T (u : V) := (G.label u).val < 3

lemma zero (h : G.label u ≠ G.label v) : G.β u v = 0 :=
  not_ne_iff.mp fun hb => h (G.local_bit hb).1

lemma same (e : G.link u v) (h : G.label u = G.label v) (x : V) :
    G.β u x = G.β v x := by
  by_cases l : G.label v = G.label x
  · exact G.rule e (G.refl x) (h.trans l) l
  · rw [G.zero (h ▸ l), G.zero l]

private def anchors (u : V) : Set V :=
  {x | ∃ y, G.link x y ∧ ¬ G.T x ∧ ¬ G.T y ∧ G.label x ≠ G.label y ∧
    G.β u x + G.β u y ≠ 0}

private theorem anchors_eq (e : G.link u v) (hu : ¬ G.T u) (hv : ¬ G.T v) :
    G.anchors u = G.anchors v := by
  have aux (x y : V) (l : G.link x y) (hx : ¬ G.T x) (hy : ¬ G.T y)
      (h : G.label x ≠ G.label y) :
      G.β u x + G.β u y = G.β v x + G.β v y := by
    by_cases uv : G.label u = G.label v
    · rw [G.same e uv, G.same e uv]
    unfold T at *
    by_cases ux : G.label u = G.label x
    · rw [G.rule e l ux (by omega), G.zero (u := u) (v := y) (by omega),
          G.zero (u := v) (v := x) (by omega), add_comm]
    · rw [G.zero ux, G.zero (u := v) (v := y) (by omega),
          G.rule e (G.symm l) (by omega) (by omega), add_comm]
  ext x
  constructor
  · rintro ⟨y,l,hx,hy,h,b⟩
    rw [aux _ _ l hx hy h] at b
    exact ⟨y,l,hx,hy,h,b⟩
  · rintro ⟨y,l,hx,hy,h,b⟩
    rw [← aux _ _ l hx hy h] at b
    exact ⟨y,l,hx,hy,h,b⟩

/-- Collapse the complementary two labels: first seek an anchor at a
mixed link of these labels, else use plain row neighbors. -/
theorem collapse : ∃ p : V → ℂ,
    (∀ u, dist (G.pos u) (p u) ≤ 200) ∧
    ∀ u v, G.link u v → ¬ G.T u → ¬ G.T v → p u = p v := by
  classical
  let S (u : V) := if (G.anchors u).Nonempty then G.anchors u else {x | G.β u x ≠ 0}
  have sne (u) : (S u).Nonempty := by
    unfold S
    split
    · assumption
    · exact ⟨u, by change G.β u u ≠ 0; rw [G.diag]; exact one_ne_zero⟩
  let pick (s : Set V) (hne : s.Nonempty) := G.pos hne.choose
  refine ⟨fun u => pick (S u) (sne u), fun u => ?_, fun u v e hu hv => ?_⟩
  · suffices ∀ x ∈ S u, dist (G.pos u) (G.pos x) ≤ 200 from
      this _ (sne u).choose_spec
    unfold S
    split
    · rintro x ⟨y,l,_,_,_,b⟩
      by_cases e : G.β u x = 0
      · rw [e, zero_add] at b
        apply le_trans (dist_triangle _ (G.pos y) _)
        exact (add_le_add (G.local_bit b).2 (G.short (G.symm l))).trans (by norm_num)
      · exact (G.local_bit e).2.trans (by norm_num)
    · exact fun x b => (G.local_bit b).2.trans (by norm_num)
  · change pick _ _ = pick _ _
    congr 1
    unfold S
    rw [← G.anchors_eq e hu hv]
    split
    · rfl
    · rename_i h
      have l : G.label u = G.label v := by
        by_contra h'
        refine h ⟨u, v, e, hu, hv, h', ?_⟩
        rw [G.diag, G.zero h', add_zero]
        exact one_ne_zero
      ext x
      simp only [Set.mem_ofPred_eq, G.same e l]

/-! ### Product cocycle

`step 0` for the first coordinate and `step 1` for the second.
They sum to the coboundary of β in the moving coordinate; thus on
moving away from a near comparison we must see a discrepancy.
-/

def cw (i j : Fin 5) : F₂ :=
  if j.val = (i.val + 1) % 3 then 1 else 0

private lemma cw_diff : ∀ i j k : Fin 5, i.val < 3 → j.val < 3 → k.val < 3 →
    i ≠ j → i ≠ k → j ≠ k → 1 + cw i j + cw i k = 0 := by decide

def step (r : F₂) (u v x : V) : F₂ :=
  G.β u x * (r + cw (G.label u) (G.label v)) +
  G.β v x * (r + cw (G.label v) (G.label u))

lemma step_zero (r : F₂) (h : G.β u x = 0) (k : G.β v x = 0) :
    G.step r u v x = 0 := by
  simp [step, h, k]

lemma step_flip (u v x : V) :
    G.step 0 u v x + G.step 1 u v x = G.β u x + G.β v x := by
  unfold step
  grind only

private lemma step_same (r : F₂) (e : G.link u v) (h : G.label u = G.label v) (x) :
    G.step r u v x = 0 := by
  rw [step, h, G.same e h, CharTwo.add_self_eq_zero]

private lemma step_against_same (r : F₂) (e : G.link u v) (h : G.label u = G.label v) (x y) :
    G.step r x y u = G.step r x y v := by
  have h' (x : V) : G.β x u = G.β x v := by
    rw [G.flip, G.same e h, G.flip]
  rw [step, step, h', h']

private lemma corner (tu : G.T u) (tv : G.T v) (ty : G.T y)
    (d : G.label u ≠ G.label v) (k : G.label x ≠ G.label y) :
    G.β u x * (1 + cw (G.label u) (G.label v) + cw (G.label x) (G.label y)) =
      if G.label u = G.label x ∧ G.label v = G.label y then G.β u x else 0 := by
  by_cases h : G.label u = G.label x
  · by_cases j : G.label v = G.label y
    · rw [ite_eq_left ⟨h,j⟩, h, j, CharTwo.add_cancel_right, mul_one]
    · rw [ite_eq_right (fun a => j a.2), ← h, cw_diff _ _ _ tu tv ty d (h ▸ k) j, mul_zero]
  · rw [ite_eq_right (fun a => h a.1), G.zero h, zero_mul]

private lemma corners
    (e : G.link u v) (k : G.link x y)
    (tu : G.T u) (tv : G.T v) (tx : G.T x) (ty : G.T y)
    (d : G.label u ≠ G.label v) (l : G.label x ≠ G.label y) :
    G.β u x * (1 + cw (G.label u) (G.label v) + cw (G.label x) (G.label y)) =
    G.β v y * (1 + cw (G.label v) (G.label u) + cw (G.label y) (G.label x)) := by
  rw [G.corner tu tv ty d l, G.corner tv tu tx d.symm l.symm]
  split
  · rename_i h; rw [ite_eq_left h.symm]; exact G.rule e k h.1 h.2
  · rename_i h; rw [ite_eq_right (fun a => h a.symm)]

lemma square (e : G.link u v) (k : G.link x y)
    (tu : G.T u) (tv : G.T v) (tx : G.T x) (ty : G.T y) :
    G.step 0 u v x + G.step 0 u v y = G.step 1 x y u + G.step 1 x y v := by
  by_cases d : G.label u = G.label v
  · rw [G.step_same _ e d, G.step_same _ e d, G.step_against_same _ e d,
      CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]
  by_cases l : G.label x = G.label y
  · rw [G.step_same _ k l, G.step_same _ k l, G.step_against_same _ k l,
      CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]
  have h := G.corners e k tu tv tx ty d l
  have h' := G.corners e (G.symm k) tu tv ty tx d (Ne.symm l)
  unfold step
  rw [G.flip x u, G.flip y u, G.flip x v, G.flip y v]
  grind only
