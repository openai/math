module

public import OAI.Analysis.AsymptoticField.Taylor
import OAI.Analysis.AsymptoticField.Regular
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Higher chain rule with a submonoid remainder

We often need a bound on a derivative of `g ∘ f`, or conversely a
bound on a derivative of `f` from one on that of `g ∘ f`. This file
isolates the linear term involving the highest derivative of `f` in
the higher chain rule and proves a bound on the remainder without
using the full Faà di Bruno formula. "Bound" can be membership in
any additive submonoid. We also collect some API about slicing and varying
directions; in particular the jointly regular `cdir`.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField

open Set Filter
open scoped Topology

variable [Scale]
variable {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type}
variable [Model X X₀] [Model Y Y₀] [Model Z Z₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

section Slices

variable {f : X × Y → Z} {x : X} {y : Y}

section
variable {S : Set (X × Y)}

theorem RegularOn.cds_left (hf : RegularOn f S) (u : UniqueDiffOn 𝓡 S)
    (h : ∀ᶠ z in 𝓝 x, (z, y) ∈ S) (vs : List X) :
    AsymptoticField.cds univ vs (fun z => f (z, y)) x =
      AsymptoticField.cds S (vs.map fun v => (v, 0)) f (x, y) :=
  (hf.cdr u h.self_of_nhds).sliceLeft uniqueDiffOn_univ trivial
    (h.filter_mono nhdsWithin_le_nhds) vs

theorem RegularOn.cds_right (hf : RegularOn f S) (u : UniqueDiffOn 𝓡 S)
    (h : ∀ᶠ z in 𝓝 y, (x, z) ∈ S) (ws : List Y) :
    AsymptoticField.cds univ ws (fun z => f (x, z)) y =
      AsymptoticField.cds S (ws.map fun w => (0, w)) f (x, y) :=
  (hf.cdr u h.self_of_nhds).sliceRight uniqueDiffOn_univ trivial
    (h.filter_mono nhdsWithin_le_nhds) ws

end

namespace RegularAt

theorem cds_left (hf : RegularAt f (x, y)) (vs : List X) :
    AsymptoticField.cds univ vs (fun z => f (z, y)) x =
      AsymptoticField.cds univ (vs.map fun v => (v, 0)) f (x, y) :=
  hf.cdr.sliceLeft uniqueDiffOn_univ trivial (Eventually.of_forall fun _ => trivial) vs

theorem cds_right (hf : RegularAt f (x, y)) (ws : List Y) :
    AsymptoticField.cds univ ws (fun z => f (x, z)) y =
      AsymptoticField.cds univ (ws.map fun w => (0, w)) f (x, y) :=
  hf.cdr.sliceRight uniqueDiffOn_univ trivial (Eventually.of_forall fun _ => trivial) ws

theorem reg_cds_left {p} (hf : RegularAt f p) (vs : List X) :
    RegularAt (fun q => AsymptoticField.cds univ vs (fun z => f (z, q.2)) q.1) p :=
  hf.localize fun _ ho h => h.sliceCds_left_open ho vs

theorem reg_cds_right {p} (hf : RegularAt f p) (ws : List Y) :
    RegularAt (fun q => AsymptoticField.cds univ ws (fun z => f (q.1, z)) q.2) p :=
  hf.localize fun _ ho h => h.sliceCds_right_open ho ws

theorem cds_swap [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀]
    [ModelVectorSpace Z Z₀] (hf : RegularAt f (x, y)) (vs : List X) (ws : List Y) :
    AsymptoticField.cds univ vs (fun a => AsymptoticField.cds univ ws (fun b => f (a, b)) y) x =
      AsymptoticField.cds univ ws (fun b => AsymptoticField.cds univ vs (fun a => f (a, b)) x) y := by
  refine ((hf.reg_cds_right ws).cds_left vs).trans (Eq.trans ?_
    ((hf.reg_cds_left vs).cds_right ws).symm)
  rw [cds_congr_nhds (hf.eventually.mono fun _ h => h.cds_right ws),
    cds_congr_nhds (hf.eventually.mono fun _ h => h.cds_left vs)]
  exact hf.cds_comm _ _

theorem dirDerivWithin_left (hf : RegularAt f (x, y)) (v) :
    AsymptoticField.dirDerivWithin univ v (fun z => f (z, y)) x =
      AsymptoticField.dirDerivWithin univ (v, 0) f (x, y) :=
  hf.cds_left [v]

theorem dirDerivWithin_right (hf : RegularAt f (x, y)) (w) :
    AsymptoticField.dirDerivWithin univ w (fun z => f (x, z)) y =
      AsymptoticField.dirDerivWithin univ (0, w) f (x, y) :=
  hf.cds_right [w]

theorem dirDerivWithin_swap [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀]
    [ModelVectorSpace Z Z₀] (hf : RegularAt f (x, y)) (v) (w) :
    AsymptoticField.dirDerivWithin univ v
      (fun a => AsymptoticField.dirDerivWithin univ w (fun b => f (a, b)) y) x =
      AsymptoticField.dirDerivWithin univ w
        (fun b => AsymptoticField.dirDerivWithin univ v (fun a => f (a, b)) x) y :=
  hf.cds_swap [v] [w]

end RegularAt

end Slices

/-! ### Splitting a direction -/

theorem dirDerivWithin_prod_dir (S : Set (X × Y)) (f : X × Y → Z) {x} (v w) :
    dirDerivWithin S (v, w) f x = dirDerivWithin S (v, 0) f x + dirDerivWithin S (0, w) f x := by
  rw [← dirDerivWithin_add_dir, Prod.mk_add_mk, add_zero, zero_add]

theorem dirDerivWithin_plane (S : Set (𝓡 × 𝓡)) (f : 𝓡 × 𝓡 → Z) {x} (v w) :
    dirDerivWithin S (v, w) f x = v • dirDerivWithin S
      (1, 0) f x + w • dirDerivWithin S (0, 1) f x := by
  rw [← dirDerivWithin_smul_dir, ← dirDerivWithin_smul_dir, ← dirDerivWithin_add_dir]
  simp

theorem RegularAt.dirDerivWithin_pair {x y} {f : X × Y → Z} (hf : RegularAt f (x, y)) (v w) :
    AsymptoticField.dirDerivWithin univ (v, w) f (x, y) =
      AsymptoticField.dirDerivWithin univ v (fun z => f (z, y)) x +
        AsymptoticField.dirDerivWithin univ w (fun z => f (x, z)) y := by
  rw [dirDerivWithin_prod_dir, hf.dirDerivWithin_left, hf.dirDerivWithin_right]

/-! ### The directional derivative as function of point and direction -/

section

/-- Bundle the directional derivative as a function. -/
def cdir (f : X → Y) : X × X → Y := fun p => dirDerivWithin univ p.2 f p.1

theorem cdir_apply (f : X → Y) (p : X × X) : cdir f p = fderiv 𝓡 f p.1 p.2 :=
  dirDerivWithin_univ _ _

variable {x : X} {f : X → Y} {w : X → X} {U : Set X}

theorem RegularOn.cdir (hf : RegularOn f U) (hu : IsOpen U) : RegularOn (cdir f) (U ×ˢ univ) :=
  (hf.tangent hu.uniqueDiffOn).congr fun _
    hp => (dirDerivWithin_of_mem_nhds (hu.mem_nhds hp.1) _).symm

theorem RegularAt.cdir (hf : RegularAt f x) (d : X) : RegularAt (cdir f) (x, d) := by
  obtain ⟨_, h, hx, hf⟩ := hf
  exact ⟨_, h.prod isOpen_univ, ⟨hx, trivial⟩, hf.cdir h⟩

theorem RegularAt.dir (hf : RegularAt f x) (hw : RegularAt w x) :
    RegularAt (fun y => AsymptoticField.dirDerivWithin univ (w y) f y) x :=
  (hf.cdir _).comp (f := fun y => (y, w y)) (RegularAt.id.prod hw)

theorem RegularOn.dir {S : Set X} (hf : RegularOn f S) (hw : RegularOn w S) (hs : IsOpen S) :
    RegularOn (fun y => AsymptoticField.dirDerivWithin univ (w y) f y) S :=
  (hf.cdir hs).comp (RegularOn.id.prod hw) (fun _ hx => ⟨hx, trivial⟩)

variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀]

theorem dirDerivWithin_cdir (hf : RegularAt f x) (d : X) (v : X × X) :
    dirDerivWithin univ v (cdir f) (x, d) =
      cdir (dirDerivWithin univ v.1 f) (x, d) + dirDerivWithin univ v.2 f x := by
  refine ((hf.cdir d).dirDerivWithin_pair v.1 v.2).trans ?_
  refine congrArg₂ _ (hf.dirDerivWithin_comm _ _) ?_
  change dirDerivWithin univ v.2 (fderivWithin 𝓡 f univ x) d = _
  rw [dirDerivWithin_univ, ContinuousLinearMap.fderiv]
  rfl

theorem RegularAt.dirDerivWithin_field (hf : RegularAt f x) (hw : RegularAt w x) (v : X) :
    AsymptoticField.dirDerivWithin univ v (fun y => AsymptoticField.dirDerivWithin univ (w y) f y) x =
      AsymptoticField.dirDerivWithin univ v (AsymptoticField.dirDerivWithin univ (w x) f) x +
        AsymptoticField.dirDerivWithin univ (AsymptoticField.dirDerivWithin univ v w x) f x := by
  refine ((hf.cdir _).cdr.dirDerivWithin_after (f := fun y => (y, w y))
    (RegularAt.id.prod hw).cdr v).trans ?_
  rw [RegularAt.id.cdr.dirDerivWithin_prod hw.cdr, dirDerivWithin_id_univ,
    dirDerivWithin_cdir hf, hf.dirDerivWithin_comm v]
  rfl

/-- Bounds on positive-order derivatives at orders `n` and `n+1` control the order
`n` derivatives of `cdir`. -/
theorem cds_cdir_mem (hf : RegularAt f x) {P : Set X} {R : Set Y}
    (ha : ∀ a ∈ R, ∀ b ∈ R, a + b ∈ R) {d : X} (hd : d ∈ P)
    (vs : List (X × X)) (hv : ∀ v ∈ vs, v ∈ P ×ˢ P)
    (h : ∀ ws, (∀ w ∈ ws, w ∈ P) → ws ≠ [] →
      vs.length ≤ ws.length → ws.length ≤ vs.length + 1 → cds univ ws f x ∈ R) :
    cds univ vs (cdir f) (x, d) ∈ R := by
  induction vs using List.reverseRecOn generalizing f with
  | nil => exact h [d] (by simpa) (by simp) (Nat.zero_le _) le_rfl
  | append_singleton vs v ih =>
    have hp := hv v (by simp)
    have hv' : ∀ v ∈ vs, v ∈ P ×ˢ P := fun _ hv₁ => hv _ (List.mem_append_left _ hv₁)
    simp only [List.length_append, List.length_singleton] at h
    have he : dirDerivWithin univ v (cdir f) =ᶠ[𝓝 (x, d)]
        fun p => cdir (dirDerivWithin univ v.1 f) p + dirDerivWithin univ v.2 f p.1 :=
      ((continuous_fst.tendsto (x, d)).eventually hf.eventually).mono
        fun _ h => dirDerivWithin_cdir h _ _
    rw [cds_append, cds_singleton, cds_congr_nhds he,
      ((hf.cd _).cdir d).cdr.cds_add (hf.cd _).liftLeft.cdr]
    have shift {u} (hu : u ∈ P) (ws) (hw : ∀ w ∈ ws, w ∈ P) (lo : vs.length ≤ ws.length)
        (hi : ws.length ≤ vs.length + 1) : cds univ ws (dirDerivWithin univ u f) x ∈ R := by
      rw [← cds_singleton, ← cds_append]
      exact h _ (by simpa [or_imp, forall_and, hu]) (by simp) (by simpa) (by simpa)
    refine ha _ (ih (hf.cd _) hv' fun ws hw _ => shift hp.1 ws hw) _ ?_
    have fst : cds univ vs (fun p => dirDerivWithin univ v.2 f p.1) (x, d) =
        cds univ (vs.map Prod.fst) (dirDerivWithin univ v.2 f) x :=
      CDR.cds_comp_clm (.fst 𝓡 X X) (x := (x, d)) (hf.cd _).cdr vs
    rw [fst]
    refine shift hp.2 _ ?_ (by simp) (by simp)
    intro w hw
    obtain ⟨_, hu, rfl⟩ := List.mem_map.mp hw
    exact (hv' _ hu).1

end

/-! ### Chain rule -/

/-- The top-order term in the chain rule.

Idea: write the innermost derivative of the composition as a
composition through the tangent bundle (`G ∘ F` below) and induct on
the word length. `F` pairs `f` with a directional derivative in an
allowed input direction; by hypothesis its positive-order derivatives
below the new top order land in `Q × Q`. `G` is simply `cdir g`; its orders ≥ 2
up through the new top order are handled by `cds_cdir_mem`. -/
theorem cds_comp_sub_mem [ModelVectorSpace Y Y₀]
    [ModelVectorSpace Z Z₀] {x : X} {f : X → Y} {g : Y → Z}
    (hf : RegularAt f x) (hg : RegularAt g (f x)) {P : Set X} {Q : Set Y} {R : Set Z}
    (h0 : 0 ∈ R) (ha : ∀ a ∈ R, ∀ b ∈ R, a + b ∈ R)
    (vs : List X) (hv : ∀ v ∈ vs, v ∈ P) (hn : vs ≠ [])
    (hf' : ∀ us, (∀ u ∈ us, u ∈ P) → us ≠ [] → us.length < vs.length →
      cds univ us f x ∈ Q)
    (hg' : ∀ ws, (∀ w ∈ ws, w ∈ Q) → 2 ≤ ws.length → ws.length ≤ vs.length →
      cds univ ws g (f x) ∈ R) :
    cds univ vs (fun y => g (f y)) x - dirDerivWithin univ (cds univ vs f x) g (f x) ∈ R := by
  induction vs using List.reverseRecOn generalizing Y Y₀ with
  | nil => exact (hn rfl).elim
  | append_singleton vs v ih =>
    have hv' : ∀ a ∈ vs, a ∈ P := fun _ h => hv _ (List.mem_append_left _ h)
    have hvp := hv v (by simp)
    simp only [List.length_append, List.length_singleton] at hf' hg'
    rw [cds_append, cds_append, cds_singleton, cds_singleton]
    by_cases he : vs = []
    · rw [he, cds_nil, cds_nil, hg.cdr.dirDerivWithin_after hf.cdr, sub_self]
      exact h0
    have hlen := List.length_pos_iff.mpr he
    let F (z : X) := (f z, dirDerivWithin univ v f z)
    let G := cdir g
    let w := dirDerivWithin univ v f x
    let u := cds univ vs f x
    have hw : w ∈ Q := hf' [v] (by simpa) (by simp) (by simpa)
    have hu : u ∈ Q := hf' vs hv' he (Nat.lt_succ_self _)
    have hF : RegularAt F x := hf.prod (hf.cd _)
    have hG : RegularAt G (F x) := hg.cdir w
    have hF' us : cds univ us F x = (cds univ us f x, cds univ us (dirDerivWithin univ v f) x) :=
      hf.cdr.cds_prod (hf.cd _).cdr us
    have ih' : cds univ vs (fun z => G (F z)) x -
      dirDerivWithin univ (cds univ vs F x) G (F x) ∈ R := by
      apply ih (Y := Y × Y) (Q := Q ×ˢ Q) hF hG hv' he
      · intro us hus hne hlt
        rw [hF', ← cds_singleton, ← cds_append]
        exact ⟨hf' us hus hne (hlt.trans (Nat.lt_succ_self _)), hf' _
          (by simpa [or_imp, forall_and, hvp]) (by simp) (by simpa)⟩
      · intro ws hws h2 hle
        exact cds_cdir_mem hg ha hw ws hws fun _ hm _ lo hi =>
          hg' _ hm (h2.trans lo) (hi.trans (Nat.succ_le_succ hle))
    have hc : dirDerivWithin univ v (fun z => g (f z)) =ᶠ[𝓝 x] fun z => G (F z) := by
      filter_upwards [hf.eventually, hf.diff.continuousAt.eventually hg.eventually]
        with z hfz hgz
      exact hgz.cdr.dirDerivWithin_after hfz.cdr _
    rw [cds_congr_nhds hc]
    -- Extract the new top-order term from the old one; the extra
    -- Hessian term only sees positive-order, lower derivatives.
    let high := cds univ vs (dirDerivWithin univ v f) x
    have hz : dirDerivWithin univ (cds univ vs F x) G (F x) =
        cds univ [w, u] g (f x) + dirDerivWithin univ high g (f x) := by
      rw [hF']
      exact dirDerivWithin_cdir hg w (u, high)
    rw [hz, add_comm (cds _ _ _ _), ← sub_sub] at ih'
    have hR := hg' [w, u] (by simp [hw, hu]) le_rfl (by simpa)
    simpa only [sub_add_cancel] using ha _ ih' _ hR

/-- Chain rule bound when even the top-order term is controlled. -/
theorem cds_comp_mem [ModelVectorSpace Y Y₀] [ModelVectorSpace Z Z₀] {x : X} {f : X → Y} {g : Y → Z}
    (hf : RegularAt f x) (hg : RegularAt g (f x)) {P : Set X} {Q : Set Y} {R : Set Z}
    (hf' : ∀ us, (∀ u ∈ us, u ∈ P) → us ≠ [] → cds univ us f x ∈ Q)
    (hg' : ∀ ws, (∀ w ∈ ws, w ∈ Q) → ws ≠ [] → cds univ ws g (f x) ∈ R)
    (ha : ∀ a ∈ R, ∀ b ∈ R, a + b ∈ R) :
    ∀ vs, (∀ v ∈ vs, v ∈ P) → vs ≠ [] → cds univ vs (fun y => g (f y)) x ∈ R := by
  intro vs hv hn
  let d := dirDerivWithin univ (cds univ vs f x) g (f x)
  have hd : d ∈ R := hg' [cds univ vs f x] (by simpa using hf' vs hv hn) (by simp)
  -- `R` need not contain zero; apply the remainder estimate with
  -- the monoid of translations into `R` from `R` instead.
  have h : ∀ r ∈ R, cds univ vs (fun y => g (f y)) x - d + r ∈ R :=
    cds_comp_sub_mem (R := {z | ∀ r ∈ R, z + r ∈ R}) hf hg
      (fun r hr => by simpa using hr)
      (fun a ha b hb r hr => by rw [add_assoc]; exact ha _ (hb r hr)) vs hv hn
      (fun _ hu hne _ => hf' _ hu hne) fun ws hw h2 _ =>
        ha _ (hg' ws hw (by rintro rfl; cases h2))
  simpa only [sub_add_cancel] using h d hd

end AsymptoticField

end

end OAI.Analysis
