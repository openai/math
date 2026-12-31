module

public import OAI.NumberTheory.Langlands.BlochKato.TP.DCBasic

/-!
# Recognizing sequential inverse limits

`Nest` presents a complex `S` as the inverse limit of a sequence of complexes.
SES and vanishing criteria by elementary lifting along the tower.
Used e.g. for simultaneous completion along two axes, as a limit of one-axis
completions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace DC

open Function

variable {R : Type} [Ring R]

/-- Presentation of `S` as an inverse limit along surjective transitions. -/
structure Nest (S : DC R) where
  X : ℕ → DC R
  down (n : ℕ) : X (n+1) ⟶d X n
  ev (n : ℕ) : S ⟶d X n
  down_ev (n : ℕ) (x : S) : (down n).f ((ev (n+1)).f x) = (ev n).f x
  sep {x y : S} : (∀ n, (ev n).f x = (ev n).f y) → x = y
  full (y : ∀ n, X n) : (∀ n, (down n).f (y (n+1)) = y n) → ∃ x, ∀ n, (ev n).f x = y n
  epi (n : ℕ) : Surjective (down n).f

namespace Nest

variable {S T U : DC R}

/-- Escape through a sequence of nonempty fibres with surjective transition maps. -/
lemma pick (N : Nest S) (P : ∀ n, N.X n → Prop)
    (init : ∃ x, P 0 x)
    (step : ∀ n x, P n x → ∃ x', P (n+1) x' ∧ (N.down n).f x' = x) :
    ∃ x, ∀ n, P n ((N.ev n).f x) := by
  let A (n) := {x // P n x}
  have hs (n : ℕ) (x : A n) : ∃ x' : A (n+1), (N.down n).f x'.1 = x.1 := by
    obtain ⟨x', h, e⟩ := step n x.1 x.2
    exact ⟨⟨x', h⟩, e⟩
  choose f hf using hs
  let a : ∀ n, A n := Nat.rec ⟨init.choose, init.choose_spec⟩ f
  obtain ⟨x, hx⟩ := N.full (fun n ↦ (a n).1) (fun n ↦ hf n (a n))
  exact ⟨x, fun n ↦ (hx n).symm ▸ (a n).2⟩

/-- Drop the first level. -/
def tail (N : Nest S) : Nest S where
  X n := N.X (n+1)
  down n := N.down (n+1)
  ev n := N.ev (n+1)
  down_ev n := N.down_ev (n+1)
  sep eqn := N.sep (by
    rintro (_ | n)
    · rw [← N.down_ev, ← N.down_ev 0, eqn]
    · exact eqn n)
  full y hy := by
    let z : ∀ n, N.X n := fun
      | 0 => (N.down 0).f (y 0)
      | n+1 => y n
    obtain ⟨x, hx⟩ := N.full z (fun | 0 => rfl | n+1 => hy n)
    exact ⟨x, fun n ↦ hx (n+1)⟩
  epi n := N.epi (n+1)

lemma pickAt (N : Nest S) (P : ∀ n, N.X n → Prop)
    (down : ∀ n x', P (n+1) x' → P n ((N.down n).f x'))
    (step : ∀ n x, P n x → ∃ x', P (n+1) x' ∧ (N.down n).f x' = x)
    (k) (x) (px : P k x) :
    ∃ y, (∀ n, P n ((N.ev n).f y)) ∧ (N.ev k).f y = x := by
  induction k generalizing N with
  | zero =>
    let Q (n) (y) := P n y ∧ ∀ h : 0 = n, y = h ▸ x
    have h₀ : Q 0 x := ⟨px, fun _ ↦ rfl⟩
    obtain ⟨y, hy⟩ := N.pick Q ⟨x, h₀⟩ (by
      rintro n z ⟨hz, -⟩
      obtain ⟨z', hz', e⟩ := step n z hz
      exact ⟨z', ⟨hz', by simp⟩, e⟩)
    exact ⟨y, fun n ↦ (hy n).1, (hy 0).2 rfl⟩
  | succ k ih =>
    obtain ⟨y, hy, e⟩ := ih N.tail (fun n ↦ P (n+1))
      (fun n ↦ down (n+1)) (fun n ↦ step (n+1)) x px
    refine ⟨y, ?_, e⟩
    rintro (_ | n)
    · rw [← N.down_ev]; exact down 0 _ (hy 0)
    · exact hy n

lemma ev_surjective (N : Nest S) (n : ℕ) : Surjective (N.ev n).f := by
  intro x
  obtain ⟨y, -, e⟩ := N.pickAt (fun _ _ ↦ True) (by simp) (by
    intro n z _
    exact ⟨_, trivial, (N.epi n z).choose_spec⟩) n x trivial
  exact ⟨y, e⟩

lemma ev_cycles_surjective (N : Nest S) (i : ℤ)
    (hc : ∀ n, Surjective ((N.down n).cycles i)) (k : ℕ) :
    Surjective ((N.ev k).cycles i) := by
  rintro ⟨x, hx⟩
  obtain ⟨y, hy, e⟩ := N.pickAt (fun n z ↦ z ∈ (N.X n).cycles i)
    (fun n _ h ↦ ((N.down n).cycles i ⟨_, h⟩).2) (by
      intro n z hz
      obtain ⟨z', he⟩ := hc n ⟨z, hz⟩
      exact ⟨z'.1, z'.2, congrArg Subtype.val he⟩) k x hx
  have h : y ∈ S.cycles i :=
    ⟨N.sep (fun n ↦ by rw [← Hom.p_f]; exact (hy n).1),
     N.sep (fun n ↦ by rw [← Hom.d_f, map_zero]; exact (hy n).2)⟩
  exact ⟨⟨y, h⟩, Subtype.ext e⟩

lemma van (N : Nest S) (i : ℤ) (hv : ∀ n, (N.X n).Van i)
    (hc : ∀ n, Surjective ((N.down n).cycles (i-1))) : S.Van i := by
  rw [van_iff]; intro x px dx
  let P (n : ℕ) (y : N.X n) :=
    (N.X n).p (i-1) y = y ∧ (N.X n).d y = (N.ev n).f x
  have h (n) : ∃ y, P n y :=
    (N.X n).exists_primitive _ (sub_add_cancel i 1) ((N.ev n).homog px)
      ((N.ev n).cycle dx) ((hv n).elim _ _)
  obtain ⟨y, hy⟩ := N.pick P (h 0) (by
    rintro n y ⟨py, dy⟩
    obtain ⟨z, pz, dz⟩ := h (n+1)
    let r := y - (N.down n).f z
    have hr : r ∈ (N.X n).cycles (i-1) := by
      rw [mem_cycles]; unfold r
      constructor
      · rw [map_sub, Hom.p_f, pz, py]
      · rw [map_sub, Hom.d_f, dz, N.down_ev, dy, sub_self]
    obtain ⟨⟨t, ht⟩, e⟩ := hc n ⟨r, hr⟩
    obtain ⟨pt, dt⟩ := mem_cycles.mp ht
    have et : (N.down n).f t = y - (N.down n).f z := congrArg Subtype.val e
    exact ⟨t + z, ⟨by rw [map_add, pt, pz], by rw [map_add, dt, zero_add, dz]⟩,
      by rw [map_add, et, sub_add_cancel]⟩)
  exact ⟨y, N.sep (fun n ↦ by rw [← Hom.d_f]; exact (hy n).2)⟩

/-- In particular if each level is concentrated in degree zero and transitions also
surject on sections, then the limit is concentrated in degree zero. -/
lemma concentrated (N : Nest S)
    (hv : ∀ n i, i ≠ 0 → (N.X n).Van i)
    (hc : ∀ n, Surjective ((N.down n).cycles 0)) (i) (hi : i ≠ 0) :
    S.Van i := by
  refine N.van i (fun n ↦ hv n i hi) fun n ↦ ?_
  by_cases e : i-1 = 0
  · rw [e]; exact hc n
  rintro ⟨x, hx⟩
  obtain ⟨px, dx⟩ := mem_cycles.mp hx
  obtain ⟨y, rfl⟩ := (van_iff _ _).mp (hv n _ e) x px dx
  obtain ⟨z, rfl⟩ := N.epi n y
  refine ⟨⟨_, mem_cycles.mpr ⟨pp_self _ _ _, p_cycle _ _ (dd _ z)⟩⟩, Subtype.ext ?_⟩
  simp only [Hom.cycles_val, ← Hom.p_f, ← Hom.d_f]
  exact px

/-- Compatible map between nests: transition compatibility follows from
evaluation compatibility. -/
def Aligns (N : Nest S) (M : Nest T) (f : S ⟶d T) (F : ∀ n, N.X n ⟶d M.X n) : Prop :=
  ∀ n x, (M.ev n).f (f.f x) = (F n).f ((N.ev n).f x)

variable {N : Nest S} {M : Nest T} {L : Nest U}
variable {f : S ⟶d T} {g : T ⟶d U}
variable {F : ∀ n, N.X n ⟶d M.X n} {G : ∀ n, M.X n ⟶d L.X n}

lemma Aligns.down (hf : N.Aligns M f F) (n) (x) :
    (M.down n).f ((F (n+1)).f x) = (F n).f ((N.down n).f x) := by
  obtain ⟨x, rfl⟩ := N.ev_surjective _ x
  rw [← hf, M.down_ev, N.down_ev, hf]

lemma Aligns.inj (hf : N.Aligns M f F)
    (hi : ∀ n, Injective (F n).f) : Injective f.f := fun _ _ e ↦
  N.sep fun n ↦ hi n (by rw [← hf, ← hf, e])

lemma Aligns.mem (hf : N.Aligns M f F)
    (hi : ∀ n, Injective (F n).f) (y)
    (h : ∀ n, (M.ev n).f y ∈ Set.range (F n).f) :
    y ∈ Set.range f.f := by
  choose z hz using h
  obtain ⟨x, hx⟩ := N.full z (fun n ↦ hi n (by rw [← hf.down, hz, hz, M.down_ev]))
  exact ⟨x, M.sep (fun n ↦ by rw [hf, hx, hz])⟩

lemma ses (hf : N.Aligns M f F) (hg : M.Aligns L g G)
    (hs : ∀ n, SES (F n).f (G n).f) :
    SES f.f g.f := by
  have hi (n) := (hs n).inj
  refine ⟨hf.inj hi, fun y ↦ ⟨?_, ?_⟩, fun z ↦ ?_⟩
  · intro h
    exact hf.mem hi y (fun n ↦ ((hs n).ex _).mp (by rw [← hg, h, map_zero]))
  · rintro ⟨x, rfl⟩
    exact L.sep (fun n ↦ by rw [hg, hf, (hs n).zero, map_zero])
  · obtain ⟨y, hy⟩ := M.pick (fun n y ↦ (G n).f y = (L.ev n).f z)
      ((hs _).surj _) (by
        intro n y e
        obtain ⟨w, ew⟩ := (hs (n+1)).surj ((L.ev _).f z)
        obtain ⟨x, ex⟩ := ((hs n).ex (y - (M.down n).f w)).mp
          (by rw [map_sub, e, ← hg.down, ew, L.down_ev, sub_self])
        obtain ⟨x, rfl⟩ := N.epi n x
        exact ⟨(F (n+1)).f x + w, by rw [map_add, (hs _).zero, zero_add, ew],
          by rw [map_add, hf.down, ex, sub_add_cancel]⟩)
    exact ⟨y, L.sep (fun n ↦ by rw [hg, hy])⟩

end Nest
end DC
end OAI.NumberTheory.Langlands.BlochKato.TP
