module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Moment
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Feed

/-!
# Pressure from star bounds

Identify stack kernel cubes on hot monochromatic faces with slot
cubes (`Feed`). Their lengths can then be bounded by `Moment`
via pure-vertex computation. Stack surjectivity is due to H¹
vanishing. Uses uniform hot threshold for fixed window.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

open DC Function Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]


open scoped Cell

variable {E : Point} {F : Coef → Fabric E.R (Paint K)} {W : Nominal E.R}
  {B : Album W} {A : Affix F B} {L : B.Library}
  {M : Coef} {a : Dye M} {b : ℕ → ℝ} {ν : ℝ}
  {S : Finset VPlace} {h : ℝ}

/-- Uniform hot threshold for monochromatic cubes. -/
lemma mono_hot {F : Fabric E.R (Paint K)} (star : StarPower F b ν)
    (w : Win) (k : ℕ) :
    ∃ T, ∀ d, charge d ≤ -T →
      ∀ D : Fan, D.leaves.card ≤ k → (∀ i ∈ D.leaves, D.win i = w) →
        (∀ i ∈ D.face, b i ≤ 1) → ((hub K D d).slot F).Pure 0 := by
  obtain ⟨T,hT⟩ := star.fin {0,w.run K} (max k 1) (by simp)
  refine ⟨T, ?_⟩
  intro d hd D num win hb
  rw [← bite_zero]
  have h : (jaw K D 0).Small b {0,w.run K} (max k 1) := by
    refine ⟨le_max_of_le_left (Nat.cast_le.mpr num), ?_, ?_, by simp [jaw]⟩
    · rw [jaw_axes]
      exact fun i hi => le_max_of_le_right (hb i hi)
    · intro i hi
      simp [jaw, win i hi]
  have := hT.hot _ (inside_zero D).closed h d hd
  rw [jaw_out] at this
  exact this

open Canopy

private lemma by_iso {X Y Z : Ob E.R}
    (e : Nonempty (X ≃ₗ[E.R] Y)) (f : Nonempty (Y ≃ₗ[E.R] Z)) :
    E.length X = E.length Z :=
  E.length_equiv (e.some.trans f.some)

private lemma by_web (N : Net E.R h (↥S)) {p q : Strip N.Key ℕ} {X Y : DC E.R}
    (e : p = q) (f : X = Y) {n : ℤ}
    (hp : E.length ((N.collect.ker.cell p).total.H n) = E.length (X.H n)) :
    E.length ((N.collect.ker.cell q).total.H n) = E.length (Y.H n) := by
  subst q Y; exact hp

lemma hot_length (good : A.Credible) (L : B.Library) (c : Scene S h) (g : a.Good S)
    (reg : Regular (F M)) (pos : (F M).Pos)
    {d : Holes} (here : Here S d)
    (D : Fan) (hd : D.Short h) (n : ℤ)
    (hot : ∀ s, ((hub K (D.prune s) d).slot (F M)).Pure 0) :
    E.length (((L.net c g).collect.ker.cell ((L.net c g).ins D D.leaves hd (fun v => d v))).total.H n) =
      E.length (((migrate K D D.leaves).sx (F M) d).H n) := by
  let C := ins D hd D.leaves
  have u : Sew (F M) (C.posts K d .off) (base (migrate K D D.leaves) d) :=
    sew_ins reg (Finset.Subset.refl _) d .off
  have cl : Clear u.sheet.cell 0 := fun s _ => hot (D.leaves \ s)
  have hh := by_iso (C.feed_iso good L c g pos here u.sheet n)
    (u.computes cl n n (zero_add n))
  exact by_web _
    (p := C.web (L.net c g) d) (X := (base (migrate K D D.leaves) d).slot (F M))
    (by rfl) (by rfl) hh

theorem pressure (good : A.Credible) (L : B.Library) (c : Scene S h) (g : a.Good S)
    (star : StarPower (F M) b ν) (reg : Regular (F M)) (pos : (F M).Pos)
    {m : ℕ → ℝ} {p : Win → ℝ → Prop}
    (moment : Moment (F M) b m p) :
    (L.net c g).Pressure b m p where
  surj w k := by
    obtain ⟨T,hT⟩ := mono_hot star w k
    refine ⟨T,?_⟩
    intro D hd num win hb t ht
    obtain ⟨d,here,e,rfl⟩ := Here.liftDepth t
    exact stack_surj good L c g D hd here (hT d (e.le.trans ht) D num.le win hb 1 (by decide))

  bound w k hk mass y hy le hp := by
    obtain ⟨T,hT⟩ := mono_hot star w k
    refine ⟨T,?_⟩
    intro t ht
    obtain ⟨d,here,e,rfl⟩ := Here.liftDepth t
    obtain ⟨C,hC⟩ := moment d k (by omega) w mass y hy le hp
    refine ⟨y,C,hy,?_⟩
    intro γ g0 gy D hd num win root width
    rw [hot_length good L c g reg pos here]
    · exact hC γ g0 gy D num win root width
    intro s
    have sub : (D.prune s).leaves ⊆ D.leaves := by rw [Fan.leaves_prune]; exact Finset.sdiff_subset
    apply hT d (e.le.trans ht) _ ((Finset.card_le_card sub).trans num.le) (fun i hi => win i (sub hi))
    intro i hi
    by_cases he : i = D.root
    · exact he ▸ root
    rw [width i (sub (Finset.mem_erase.mpr ⟨he,hi⟩))]
    exact sub_le_self _ g0.le

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
