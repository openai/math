module
public import OAI.NumberTheory.HeckeWeil.T.Score.Map
public import OAI.NumberTheory.HeckeWeil.T.Basic.Gen

/-!
# Context tests
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open scoped Classical

variable {K R D X Y : Type} [Field K] [Finite R] [Finite D] [Finite X] [Finite Y]

namespace Gen

variable {C : Tariff K} {r : ℝ} {s t : Finset Plane} {g h : Gen K R} {c d : ℝ}
variable {V : View Site X} {u : X → ℝ}

namespace Ctx

section
omit [Finite R] [Finite X] [Finite Y]

section
omit [Field K]

/-- Temperatures available in this zone. -/
def live (s : Finset Plane) := insert 0 (s : Set Plane)

lemma zero_live (s : Finset Plane) : 0 ∈ live s := .inl rfl

lemma live_mono (h : s ⊆ t) : live s ⊆ live t := Set.insert_subset_insert h

lemma opt_rel {W : View Plane Y} {a} {x y} :
    (opt s W).rel a x y ↔ a ∈ live s → opRel (W.rel a) x y := by
  unfold opt live; simp

lemma some_rel (hg : g.In s) {a} {x y} :
    (opt s g.view).rel a (some x) (some y) ↔ g.view.rel a x y :=
  ⟨fun h => by_contra fun k => k (opt_rel.mp h (hg ⟨x, y, k⟩)), fun h _ => h⟩

lemma opt_sep (hg : g.In s) : (opt s g.view).Separates := by
  rintro (_ | x) (_ | y) h
  · rfl
  · exact False.elim (opt_rel.mp (h _) (zero_live _))
  · exact False.elim (opt_rel.mp (h _) (zero_live _))
  · exact congrArg _ (g.sep fun a => (some_rel hg).mp (h a))

lemma opt_site (hg : g.In s) {a} {w : g.X → ℝ} (h : g.view.Has a w) :
    (opt s g.view).Score (fun i => i.elim 0 w) := by
  obtain ⟨b, hb, hw⟩ : ∃ b ∈ live s, g.view.Has b w := by
    by_cases ha : a ∈ live s
    · exact ⟨a, ha, h⟩
    · exact ⟨0, zero_live _, fun x y _ => h (by_contra fun k => ha (hg ⟨x, y, k⟩))⟩
  apply View.Score.site b
  rintro (_ | x) (_ | y) e
  · rfl
  · exact False.elim (opt_rel.mp e hb)
  · exact False.elim (opt_rel.mp e hb)
  · exact hw (opt_rel.mp e hb)

lemma opt_score (hg : g.In s) {w : g.X → ℝ} (hw : g.view.Score w) :
    (opt s g.view).Score (fun i => i.elim 0 w) := by
  induction hw with
  | const => exact opt_site hg (a := 0) (fun _ _ _ => rfl)
  | site _ h => exact opt_site hg h
  | add _ _ i j => convert View.Score.add i j using 1; ext z; cases z <;> simp

/-- Context view: arbitrary legs plus the optional block. -/
def vw (r : ℝ) (s : Finset Plane) (V : View Site X) (g : Gen K R) :=
  V.prod ((opt s g.view).map (cloud r))

/-- Context score: offset on the active block. -/
def wgt (u : X → ℝ) (g : Gen K R) (c : ℝ) (i : X × Option g.X) :=
  u i.1 + i.2.elim 0 (fun x => g.s x + c)

lemma hwgt (hu : V.Score u) (hg : g.In s) (r c : ℝ) :
    (vw r s V g).Score (wgt u g c) :=
  hu.prod ((opt_score hg (.add g.hs (.const _))).map _)

lemma sep (hv : V.Separates) (hg : g.In s) (r : ℝ) :
    (vw r s V g).Separates := hv.prod (sep_map (opt_sep hg) _)

end

/-- Context tensor: left multiply on the active block; bypass on the inactive. -/
def arr (A : Matrix X R K) (B : X → K) (g : Gen K R) (i : X × Option g.X) :=
  i.2.elim (B i.1) (fun x => ∑ᶠ j, A i.1 j * g.T j x)

lemma arr_some [Fintype R] (A : Matrix X R K) B (g : Gen K R) i x :
    arr A B g (i, some x) = (A * g.T) i x := finsum_eq_sum_of_fintype _

lemma arr_some_ne {A : Matrix X R K} {B i x} (h : arr A B g (i, some x) ≠ 0) :
    ∃ j, g.T j x ≠ 0 := by
  by_contra! hz; simp [arr, hz] at h

end

lemma test_eq (P : Price Site C) (r : ℝ) s (V : View Site X) u A B (g : Gen K R) c :
    test P r s V u A B g c = P.score (vw r s V g) (wgt u g c) (arr A B g) := rfl

lemma test_shift (P : Price Site C) (r : ℝ) s (V : View Site X) u A B (g : Gen K R) c d :
    test P r s V u A B (g.shift c) d = test P r s V u A B g (c + d) := by
  simp only [test, shift, add_assoc]

lemma test_mono (P : Price Site C) (hu : V.Score u) (hg : g.In s) (h : c ≤ d) (A B) :
    test P r s V u A B g c ≤ test P r s V u A B g d := by
  rw [test_eq, test_eq]
  apply P.sc_order (hwgt hu hg ..) (hwgt hu hg ..)
  rintro ⟨_, _ | _⟩ _ <;> simp [wgt, h]

lemma test_left [Fintype R] [Fintype D] (P : Price Site C) (r : ℝ) s (V : View Site X) u A B
    (g : Gen K R) (N : Matrix D R K) c :
    test P r s V u A B (g.left N) c = test P r s V u (A * N) B g c := by
  rw [test_eq, test_eq]
  have eq : arr A B (g.left N) = arr (A * N) B g := by
    ext ⟨_, _ | _⟩
    · rfl
    erw [arr_some, arr_some, Matrix.mul_assoc]; rfl
  rw [eq]
  rfl

end Ctx

open Ctx

namespace Gets

lemma k_refl (hg : g.In s) : Gets C r s 0 g g :=
  ⟨hg, hg, by intros; rw [sub_zero]⟩

lemma k_mono (p : Gets C r s c g h) (le : c ≤ d) : Gets C r s d g h :=
  ⟨p.outIn, p.inIn, fun P _ _ _ _ hv hu _ _ _ ht _ =>
    (test_mono P hu (p.outIn.mono ht) (sub_le_sub_left le _) _ _).trans
      (p.bound P hv hu _ _ ht _)⟩

lemma k_weaken (p : Gets C r s c g h) (hst : s ⊆ t) : Gets C r t c g h :=
  ⟨p.outIn.mono hst, p.inIn.mono hst, fun P _ _ _ _ hv hu _ _ _ ht =>
    p.bound P hv hu _ _ (hst.trans ht)⟩

lemma k_trans {i} (p : Gets C r s c g h) (q : Gets C r s d h i) :
    Gets C r s (c + d) g i :=
  ⟨p.outIn, q.inIn, fun P _ _ _ _ hv hu _ _ _ ht a => by
    rw [add_comm c d, ← sub_sub]
    exact (p.bound P hv hu _ _ ht _).trans (q.bound P hv hu _ _ ht _)⟩

lemma k_through {i} (p : Gets C r s c g h) (q : Gets C r s 0 h i) :
    Gets C r s c g i := by simpa using p.k_trans q

lemma k_then {i} (p : Gets C r s 0 g h) (q : Gets C r s d h i) :
    Gets C r s d g i := by simpa using p.k_trans q

lemma k_shift (p : Gets C r s c g h) (a b : ℝ) :
    Gets C r s (c + a - b) (g.shift a) (h.shift b) :=
  ⟨p.outIn.shift a, p.inIn.shift b, fun P _ _ _ _ hv hu _ _ _ ht x => by
    rw [test_shift, test_shift, show a + (x - (c + a - b)) = b + x - c by ring]
    exact p.bound P hv hu _ _ ht _⟩

lemma k_left [Fintype R] (p : Gets C r s c g h) (N : Matrix D R K) :
    Gets C r s c (g.left N) (h.left N) :=
  ⟨p.outIn.left N, p.inIn.left N, fun P _ _ _ _ hv hu _ _ _ ht _ => by
    let := Fintype.ofFinite D
    rw [test_left, test_left]
    exact p.bound P hv hu _ _ ht _⟩

lemma k_rows (p : Gets C r s c g h) (f : D → R) :
    Gets C r s c (g.rows f) (h.rows f) := by
  let := Fintype.ofFinite R
  let N : Matrix D R K := Matrix.of fun i j => if f i = j then 1 else 0
  have eq (g : Gen K R) : g.rows f = g.left N := by
    unfold rows left
    congr 1
    ext; simp [N, Matrix.mul_apply]
  rw [eq, eq]; exact p.k_left N

end Gets

namespace Ctx

section
omit [Field K] [Finite R]

lemma sc_place (g : Gen K R) (r : ℝ) (a : Site) :
    (g.place r a).Score (g.s ∘ Prod.snd) :=
  (g.hs.map (cloud r)).comap _ fun _ _ _ e => e.2

lemma sep_place (g : Gen K R) (r : ℝ) (a : Site) :
    (g.place r a).Separates :=
  (View.separates_atom ..).prod (sep_map g.sep _)

end

-- More general context with no inactive branch.
lemma test_solo [DecidableEq R] (P : Price Site C) (hg : g.In s)
    (r : ℝ) {V : View Site R} {u} (hu : V.Score u) (c : ℝ) :
    test P r s V u 1 0 g c =
      P.score (V.prod (g.view.map (cloud r))) (fun i => u i.1 + g.s i.2) g.tensor + ↑c := by
  let := Fintype.ofFinite R
  rw [test_eq]
  symm
  rw [← P.sc_shift (.add (hu.prod (g.hs.map (cloud r))) (.const c))
    (hu.prod (g.hs.map (cloud r))) _ (fun _ _ => rfl)]
  refine P.sc_embed (fun i => (i.1, some i.2))
    (fun _ _ e => Prod.ext (Prod.mk.inj e).1 (Option.some.inj (Prod.mk.inj e).2))
    (by simp [vw, some_rel hg]) (by simp [wgt, add_assoc]) ?_ ?_
  · rintro ⟨_, _⟩; rw [arr_some, Matrix.one_mul]; rfl
  · rintro ⟨_, _ | _⟩ h
    · exact (h rfl).elim
    · exact ⟨(_, _), rfl⟩

end Ctx

namespace Gets

lemma k_solo (p : Gets C r s c g h) (P : Price Site C)
    {V : View Site R} {u} (hv : V.Separates) (hu : V.Score u) :
    P.score (V.prod (g.view.map (cloud r))) (fun i => u i.1 + g.s i.2) g.tensor ≤
    P.score (V.prod (h.view.map (cloud r))) (fun i => u i.1 + h.s i.2) h.tensor + ↑c := by
  have z := p.bound P hv hu 1 0 le_rfl c
  rwa [test_solo P p.outIn r hu, test_solo P p.inIn r hu,
    sub_self, WithBot.coe_zero, add_zero] at z

lemma k_hub (p : Gets C r s c g h) (P : Price Site C) (J : ℝ) :
    P.hubPrice r g J ≤ P.hubPrice r h J + ↑c := by
  simpa using! p.k_solo P (View.separates_atom (hub J) _) .zero

lemma k_vanish (p : Gets C r s c g h) (hne : Nonempty (Price Site C))
    (ht : h.tensor = 0) : g.tensor = 0 := by
  obtain ⟨P⟩ := hne
  have z := p.k_hub P 0
  rwa [Price.hubPrice, Price.hubPrice,
    (P.sc_eq_bot (sep_place h r _)).mpr ht, WithBot.bot_add, le_bot_iff,
    P.sc_eq_bot (sep_place g r _)] at z

open scoped Matrix in
lemma k_full (p : Gets C r s c g h) (hg : g.Full)
    (hne : Nonempty (Price Site C)) : h.Full := by
  let := Fintype.ofFinite R
  rw [full_iff_injective] at hg ⊢
  intro x y he
  have e : (x - y) ᵥ* h.T = 0 := by rw [Matrix.sub_vecMul]; exact sub_eq_zero.mpr he
  have z := (p.k_left (Matrix.of fun _ : Unit => x - y)).k_vanish hne
    (funext fun i => congrFun e i.2)
  apply hg
  rw [← sub_eq_zero, ← Matrix.sub_vecMul]
  exact funext fun i => congrFun z ((), i)

end Gets

end Gen

end OAI.NumberTheory.HeckeWeil.T
