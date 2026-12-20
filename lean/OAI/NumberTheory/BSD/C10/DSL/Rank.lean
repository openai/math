module
public import OAI.NumberTheory.BSD.C10.DSL.Formula
public import OAI.NumberTheory.BSD.C10.DSL.PConfig
import OAI.NumberTheory.BSD.Cat.TensorBasic

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Transport
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10.PConfig

variable (p : PConfig) (X : QHerm p.A)

/-- Choose a view, realizing X if possible. -/
def chosen : Σ q, p.View q :=
  have : Nonempty (Σ q, p.View q) := ⟨⟨p, .id _⟩⟩
  Classical.epsilon fun v => v.2.cov = X

theorem chosen_cov (h : Nonempty (p.Model X)) : (p.chosen X).2.cov = X := by
  obtain ⟨m⟩ := h
  exact Classical.epsilon_spec (p := fun v : Σ q, p.View q => v.2.cov = X)
    ⟨⟨_, m.view⟩, m.cov⟩

variable {e : Engine} {E F : e.P.External}

/-- Rank at covariance X, normalized by section rank. -/
def rank (t : Formula e p.cfg E) : ℝ :=
  len (t.eval (p.chosen X).2.hom).lim / (e.sec (p.chosen X).1.cfg).lim.vol

theorem rank_nonneg (t : Formula e p.cfg E) : 0 ≤ p.rank X t :=
  div_nonneg (Obj.Cut.len_nonneg _) (Obj.vol_nonneg _)

theorem rank_mono : Monotone (p.rank X (e := e) (E := E)) :=
  fun _ _ h =>
  div_le_div_of_nonneg_right
    (len_mono (External.Cut.lim_mono (h _))) (Obj.vol_nonneg _)

@[simp] theorem rank_bot : p.rank X (⊥ : Formula e p.cfg E) = 0 := by
  simp [rank]

theorem rank_val (t s : Formula e p.cfg E) :
    p.rank X (t ⊓ s) + p.rank X (t ⊔ s) = p.rank X t + p.rank X s := by
  unfold rank
  simp only [Formula.eval_inf, Formula.eval_sup, extproj, ← add_div]
  rw [len_val]

theorem rank_le (t : Formula e p.cfg E) : p.rank X t ≤ E.lim.vol := by
  unfold rank
  rcases (e.sec (p.chosen X).1.cfg).lim.vol_nonneg.eq_or_lt with h|h
  · rw [← h, div_zero]
    exact E.lim.vol_nonneg
  · rw [div_le_iff₀ h, mul_comm]
    exact (Obj.Cut.len_le_vol _).trans_eq (TensorVol.vol_tens ..)

theorem rank_top_of_pos
    (h : ∀ q : PConfig, 0 < (e.sec q.cfg).lim.vol) :
    p.rank X (⊤ : Formula e p.cfg E) = E.lim.vol := by
  unfold rank
  rw [div_eq_iff (h _).ne', mul_comm]
  exact (Obj.len_top _).trans (TensorVol.vol_tens ..)

private theorem len_tens {C : Stage} [C.Tensor] [C.TensorFlat] [C.TensorVol]
    {x y : C.Obj} (u : x.Cut) (v : y.Cut) :
    len (u ⊗ₛ v) = len u * len v := by
  have h := Obj.Hom.len_map_of_injective
    (Obj.Hom.tens_injective u.incl_injective v.incl_injective) ⊤
  rw [Obj.Hom.map_top, Obj.len_top, TensorVol.vol_tens, Obj.Cut.vol_sub, Obj.Cut.vol_sub] at h
  exact h

theorem rank_const_of_pos
    (h : ∀ q : PConfig, 0 < (e.sec q.cfg).lim.vol) (u : E.Cut) :
    p.rank X (.const e _ u) = len u.lim := by
  unfold rank
  rw [div_eq_iff (h _).ne', mul_comm]
  simp only [Formula.eval_const, extproj, len_tens, Obj.len_top]

theorem rank_cyl (t : Formula e p.cfg E) (F : e.P.External) :
    p.rank X (t.cyl F) = p.rank X t * F.lim.vol := by
  unfold rank
  simp only [Formula.eval_cyl, extproj, Obj.Cut.incR]
  rw [Obj.Hom.len_map_of_injective (Obj.Iso.injective _), len_tens, Obj.len_top, div_mul_eq_mul_div]

theorem rank_map_of_injective (t : Formula e p.cfg E)
    {f : E ⟶ₓ F} (h : Function.Injective f.lim) :
    p.rank X (t.map f) = p.rank X t := by
  unfold rank
  simp only [Formula.eval_map, extproj]
  rw [Obj.Hom.len_map_of_injective]
  exact Obj.Hom.tens_injective Function.injective_id h

theorem rank_iso (t : Formula e p.cfg E) (f : E ≅ₓ F) :
    p.rank X (t.map f.hom) = p.rank X t :=
  p.rank_map_of_injective X t f.lim.injective

theorem rank_mapLim_of_injective (t : Formula e p.cfg E)
    {f : E.lim ⟶ₒ F.lim} (h : Function.Injective f) :
    p.rank X (t.mapLim f) = p.rank X t := by
  unfold rank
  rw [Formula.lim_eval_mapLim, Obj.Hom.len_map_of_injective]
  exact Obj.Hom.tens_injective Function.injective_id h

theorem rank_map (t : Formula e p.cfg E) (f : E ⟶ₓ F) :
    p.rank X (t.map f) =
      p.rank X t - p.rank X (t ⊓ Formula.comap f ⊥) := by
  unfold rank
  simp only [Formula.eval_map, Formula.eval_inf, Formula.eval_comap, Formula.eval_bot, extproj]
  rw [Obj.Hom.len_map, ← sub_div]
  rfl

theorem rank_mapLim (t : Formula e p.cfg E) (f : E.lim ⟶ₒ F.lim) :
    p.rank X (t.mapLim f) =
      p.rank X t - p.rank X (t ⊓ Formula.comapLim f ⊥) := by
  unfold rank
  simp only [Formula.lim_eval_mapLim, Formula.eval_inf, extproj, Formula.lim_eval_comapLim,
    Formula.eval_bot]
  rw [Obj.Hom.len_map, ← sub_div]
  rfl

end OAI.NumberTheory.BSD.C10.PConfig
