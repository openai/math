module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.Swell
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom.Blend

/-!
# Row swells

How matrix coefficient changes act under Zoom transfer. At a batch,
each coordinate of the decant is a *sum of doses*.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Palace

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Filter Scale
open scoped NNReal

attribute [local instance] ACloud.real

variable {E : Point} (T : Zoom E) (I : Batch)
  {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]
  (A : ∀ n, ACloud E (X n))
  {J L : Type} [Fintype J] [Fintype L]

/-- Rowwise matrix change. -/
def Swells (M : Matrix J L ℝ)
    (x : T.Obj (fun n ↦ I n → L → X n))
    (y : T.Obj (fun n ↦ I n → J → X n)) : Prop :=
  ∀ᶠ ω in T.env, ∀ i, Swell (A _) M (T.rep x ω i) (T.rep y ω i)

variable {T I A} {M : Matrix J L ℝ}
  {x : T.Obj (fun n ↦ I n → L → X n)}
  {y : T.Obj (fun n ↦ I n → J → X n)}

private theorem reps {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module E.R (V n)]
    (f : L → T.Obj V) :
    ∀ᶠ ω in T.env, T.rep (∑ l, f l) ω = ∑ l, T.rep (f l) ω := by
  classical
  induction (Finset.univ : Finset L) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact T.rep_zero
  | @insert l s h ih =>
    simp only [Finset.sum_insert h]
    filter_upwards [ih, T.rep_add (f l) (∑ i ∈ s, f i)] with ω e g
    rw [g, e]

theorem Swells.decant (h : Swells T I A M x y) (j : J) :
    T.decant I J X y j =
      ∑ l, T.dose (tray I A) (uf.std (M j l)) (T.decant I L X x l) := by
  apply T.ext
  have xt : x ∈ T.tame (tray I (tray (fun _ ↦ L) A)) := by
    rw [T.mem_tame]
    filter_upwards [h] with ω g
    exact ((ACloud.piFinite _).symm (fun i ↦ ⟨_, (g i).tame.1⟩)).property
  have xt' := (T.decant_tame I L A x).mpr xt
  filter_upwards [h, T.rep_decant I J X y, T.rep_decant I L X x,
    reps (T := T) (fun l ↦ T.dose (tray I A) (uf.std (M j l)) (T.decant I L X x l)),
    eventually_all.mpr fun l ↦ T.rep_dose (tray I A) (uf.std (M j l)) (xt' l),
    eventually_all.mpr fun l ↦ T.eventually
      (uf_read (show uf.cls (fun _ ↦ M j l) = uf.std (M j l) from rfl))]
    with ω g hy hx hs hd hc
  rw [hy, hs]
  funext i
  rw [Finset.sum_apply]
  obtain ⟨v, xv, yv⟩ := g i
  rw [yv]
  simp only [mix]
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  obtain ⟨m, e⟩ := hd l
  rw [e, hc]
  let proj : (tray I A (T.idx ω)).tame →ₗ[E.R] (A (T.idx ω)).tame := ACloud.eval _ i
  have cmp : v l = proj ⟨_, m⟩ := Subtype.ext ((congrFun (hx l) i).trans (congrFun xv l)).symm
  rw [cmp]
  exact congrArg Subtype.val
    ((tray I A _).map_act _ proj (M j l) ⟨_, m⟩).symm

theorem dose_std_ice (c : ℝ) {r : HR} {v : T.Obj X} (hx : v ∈ T.ice A r) :
    T.dose A (uf.std c) v ∈ T.ice A r :=
  T.ice_mul_le _ (abs_nonneg _) (by simpa only [QP, abs_abs] using qp_std c) _
    (T.dose_ice _ _ hx)

theorem Swells.ice (h : Swells T I A M x y) {r : HR}
    (hx : x ∈ T.ice (tray I (tray (fun _ ↦ L) A)) r) :
    y ∈ T.ice (tray I (tray (fun _ ↦ J) A)) r := by
  refine (T.decant_ice I J A _ _).mp fun j ↦ ?_
  rw [h.decant]
  exact Submodule.sum_mem _ fun l _ ↦ dose_std_ice _ ((T.decant_ice I L A _ _).mpr hx l)

end OAI.NumberTheory.Langlands.BlochKato.TP.Palace
