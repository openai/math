module
public import OAI.NumberTheory.HeckeWeil.G.TraBlocks
public import OAI.NumberTheory.HeckeWeil.G.Trim
public import OAI.NumberTheory.HeckeWeil.AR.TraSun

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR Tra Filter
open scoped Topology

variable {P : Type} {ν : P → ℝ} {S : Stage ν}

/-- Choice of directions at which to take transverse spaces. -/
structure Focus (S : Stage ν) where
  d : ∀ A, S.X A
  act {A B} (g : A ⟶ᵍ B) : g ▷ᵍ d A = d B
  ten (A B) : d A ⊗ᵍ d B = d (A ▣ B)
  copy (I : Slots) : d (S.F.copy I) = 0
  center (A) : Center (d A)
  cost (A) : S.h (d A) = 0

namespace Bare
variable (B : Bare ν) (v : P) {A C : B.F}

abbrev dir (x : B.X A) : Tits (B.Y v A) := (B.solar v).dir x

lemma dir_apply (x : B.X A) (t : ℝ) : B.dir v x t = B.R v (dil t x) :=
  (B.solar v).dir_apply ..

lemma dir_act (g : A ⟶ᵍ C) (x : B.X A) (t : ℝ) :
    g ▷ᵍ B.dir v x t = B.dir v (g ▷ᵍ x) t := by
  simp [dir_apply, ← R_act, act_dil]

lemma dir_ten (x : B.X A) (y : B.X C) (t : ℝ) :
    B.dir v x t ⊗ᵍ B.dir v y t = B.dir v (x ⊗ᵍ y) t := by
  simp [dir_apply, ← R_ten, ten_dil]

lemma dir_stack (I : Slots) (x : I → B.X A) (t : ℝ) :
    stack I (fun i => B.dir v (x i) t) = B.dir v (stack I x) t := by
  simp [dir_apply, ← R_stack, stack_dil]

lemma dir_mix (I : Slots) (g : I.GLQ) (x : B.X (B.F.copy I ▣ A)) (t : ℝ) :
    mix I g (B.dir v x t) = B.dir v (mix I g x) t := by
  simp [dir_apply, ← R_mix, mix_dil]

end Bare

namespace Focus

variable (f : Focus S) (v : P) {A B : S.F}

@[implicit_reducible] def gx : Horizon S.X where
  D A := rad (f.d A)
  D_act g t := by
    change g ▷ᵍ dil t _ = dil t _
    rw [act_dil, f.act]
  D_ten A B t := by
    change dil t _ ⊗ᵍ dil t _ = dil t _
    rw [ten_dil, f.ten]
  D_center A t := (f.center A).dil t

@[implicit_reducible] def ly : Horizon (S.Y v) where
  D A := S.dir v (f.d A)
  D_act g t := by rw [S.dir_act, f.act]
  D_ten _ _ _ := by rw [S.dir_ten, f.ten]
  D_center A t := by rw [S.dir_apply, S.center_R]; exact (f.center A).dil t

instance : f.gx.CopyZero where
  zero I t := by change dil t (f.d _) = _; rw [f.copy, dil_zero]

instance : (f.ly v).CopyZero where
  zero I t := by change S.dir v (f.d _) t = _; rw [S.dir_apply, f.copy, dil_zero, S.R_zero]

abbrev X : Web S.F := f.gx.web
abbrev Y : Web S.F := (f.ly v).web

lemma clean (A : S.F) (t : ℝ) : S.h (f.gx.D A t) = 0 :=
  S.arith.dil_clean (f.cost A) t

lemma R_D (A : S.F) (t : ℝ) : S.R v (f.gx.D A t) = (f.ly v).D A t :=
  (S.dir_apply ..).symm

lemma lit {x : S.X A} (hx : S.h x ≠ ⊤) : Lit (S.R v) (f.d A) x := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, S.h x = a := by
    generalize S.h x = p at *
    lift p to ℝ using hx
    exact ⟨p, rfl⟩
  refine ⟨a / ν v, fun t ht => ?_⟩
  have g := S.arith.fee {v} x (dil t (f.d A)) (f.clean A t)
  rwa [ha, WithTop.coe_le_coe, Finset.sum_singleton, pair_dil_right ht,
    ← le_div_iff₀' (S.pos v)] at g

abbrev R : f.X A → f.Y v A := sun (S.solar v).toIsSolar (f.d A)

variable (hd : S.Trimmed)
include hd

lemma lit_dense : Dense {x | Lit (S.R v) (f.d A) x} :=
  (hd A).mono fun _ => f.lit v

variable [TransverseAPI.{1}]

lemma solar : AxialSolar (f.R v (A := A)) :=
  axialSolar_sun (S.solar v) (f.lit_dense v hd)

lemma R_glide (a : f.X A) (s : ℝ) :
    f.R v (f.gx.glide a s) = (f.ly v).glide (f.R v a) s :=
  sun_slide (S.solar v).toIsSolar (f.lit_dense v hd) a s

lemma R_lim (x : S.X A) {s : ℝ} (hs : 0 ≤ s) :
    Lim (fun t => flow (S.dir v x) ((f.ly v).D A t) s)
      (f.R v (dil s (f.gx.project x))) :=
  lim_sun_dense (S.solar v).toIsSolar (f.lit_dense v hd) x hs

lemma R_one (x : S.X A) :
    Lim (fun t => flow (S.dir v x) ((f.ly v).D A t) 1)
      (f.R v (f.gx.project x)) := by simpa using f.R_lim v hd x zero_le_one

lemma tendsto_R {ι : Type*} {l : Filter ι} {x : ι → f.X A} {a}
    (h : Tendsto x l (𝓝 a)) : Tendsto (fun i => f.R v (x i)) l (𝓝 (f.R v a)) :=
  ((f.solar v hd).continuous.tendsto a).comp h

lemma R_act (g : A ⟶ᵍ B) (a : f.X A) :
    f.R v (g ▷ᵍ a) = g ▷ᵍ f.R v a := by
  have h := f.gx.tendsto_glide_project a
  refine tail_id (f.tendsto_R v hd (h.gact g)) ((f.tendsto_R v hd h).gact g) fun t => ?_
  rw [← Horizon.glide_act, ← Horizon.project_act, f.R_glide v hd, f.R_glide v hd,
    ← Horizon.glide_act]
  congr 1
  refine (f.R_one v hd _).eq ((f.R_one v hd _).gact (f.ly v) g) fun u => ?_
  rw [((S.Y v).act_isometry g).gflow (S.dir_act v g _), Horizon.D_act]

lemma R_ten (a : f.X A) (b : f.X B) :
    f.R v (a ⊗ᵍ b) = f.R v a ⊗ᵍ f.R v b := by
  have ha := f.gx.tendsto_glide_project a
  have hb := f.gx.tendsto_glide_project b
  refine tail_id (f.tendsto_R v hd (ha.gten hb))
    ((f.tendsto_R v hd ha).gten (f.tendsto_R v hd hb)) fun t => ?_
  simp only [← Horizon.glide_ten, ← Horizon.project_ten, f.R_glide v hd]
  congr 1
  refine (f.R_one v hd _).eq ((f.R_one v hd _).gten (f.ly v) (f.R_one v hd _)) fun u => ?_
  rw [ten_flow (S.dir_ten v _ _), Horizon.D_ten]

lemma R_stack (I : Slots) (a : I → f.X A) :
    f.R v (stack I a) = stack I (fun i => f.R v (a i)) := by
  refine tail_id (f.tendsto_R v hd (tendsto_stack I fun i => f.gx.tendsto_glide_project (a i)))
    (tendsto_stack I fun i => f.tendsto_R v hd (f.gx.tendsto_glide_project (a i))) fun t => ?_
  simp only [← Horizon.glide_stack, ← Horizon.project_stack, f.R_glide v hd]
  congr 1
  refine (f.R_one v hd _).eq ((f.ly v).lim_stack I fun i => f.R_one v hd _) fun u => ?_
  rw [stack_flow I (S.dir_stack v I _), Horizon.D_stack]

lemma R_mix (I : Slots) (g : I.GLQ) (a : f.X (S.F.copy I ▣ A)) :
    f.R v (mix I g a) = mix I g (f.R v a) := by
  have h := f.gx.tendsto_glide_project a
  refine tail_id (f.tendsto_R v hd (((continuous_mix I g).tendsto a).comp h))
    (((continuous_mix I g).tendsto _).comp (f.tendsto_R v hd h)) fun t => ?_
  simp only [Function.comp_apply, ← Horizon.glide_mix, ← Horizon.project_mix, f.R_glide v hd]
  congr 1
  refine (f.R_one v hd _).eq ((f.R_one v hd _).gmix (f.ly v) I g) fun u => ?_
  rw [(isometry_mix I g).gflow (S.dir_mix v I g _), Horizon.D_mix]

/-- The transverse bare stage. -/
@[implicit_reducible] def bare : Bare ν where
  F := S.F
  pos := S.pos
  X := f.X
  Y := f.Y
  R v := f.R v
  solar v := f.solar v hd
  R_act v := f.R_act v hd
  R_ten v := f.R_ten v hd
  R_stack v := f.R_stack v hd
  R_mix v := f.R_mix v hd

end OAI.NumberTheory.HeckeWeil.G.Focus
