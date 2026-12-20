module
public import OAI.NumberTheory.HeckeWeil.G.LiftStep
public import OAI.NumberTheory.HeckeWeil.G.Replicate
public import OAI.NumberTheory.HeckeWeil.G.ScaleStage
public import OAI.NumberTheory.HeckeWeil.G.Spectator

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Installing a flip by replication -/

open OAI.NumberTheory.HeckeWeil.AR Web

namespace Scene

variable {P : Type} {ν : P → ℝ} {F : Frame} {A B : F}
variable {S T V : Scene ν F}

open scoped Real
variable {W : Web S.st.F} {D : Web T.st.F} {D' : Web V.st.F}

/-- New flip, witnessing a quantitative split approximation at a link's image. -/
structure Link.Installs (a : Link S T W D) (n : ℕ) : Prop where
  fixed {A : F} {x : W (S.r A)} (hx : Center x) : T.f.gate n A ▷ᵍ a.pt x = a.pt x
  approx {A B : F} {x : W (S.r (A ▣ B))} (hx : Center x) :
    ∃ y : D (T.r A), ∃ z : D (T.r B), Center y ∧ Center z ∧
      dist (a.pt x) (T.r.zip A B ▷ᵍ (y ⊗ᵍ z)) ≤
        √2 * dist (a.pt x) (T.f.part n A B ▷ᵍ a.pt x)

/-- New quantitative flip, on generic and local spaces. -/
structure Arrow.Installs (a : Arrow S T) (n : ℕ) : Prop where
  gen : a.gen.Installs n
  loc (v : P) : (a.loc v).Installs n

lemma Link.Installs.pre (a : Link S T W D) {b : Link T V D D'} {n} (h : b.Installs n) :
    (a.trans b).Installs n where
  fixed hx := h.fixed (a.center hx)
  approx hx := h.approx (a.center hx)

lemma Arrow.Installs.pre (a : Arrow S T) {b : Arrow T V} {n} (h : b.Installs n) :
    (a.trans b).Installs n :=
  ⟨h.gen.pre a.gen, fun v => (h.loc v).pre (a.loc v)⟩

namespace Double

abbrev twice (F : Frame) := (Recode.refl F).cons

def embed (W : Web F) [CompleteCat W] :
    CEmb W (W.scaled (√2)⁻¹) (twice F) where
  pt x := scalePt _ (x ⊗ᵍ x)
  zero A := by simp; rfl
  center hx := (center_scalePt ..).mpr (hx.ten hx)
  dist {A x y} hx hy := by
    change dist (scalePt _ (x ⊗ᵍ x)) (scalePt _ (y ⊗ᵍ y)) = _
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Scaled.dist_eq, val_scalePt, val_scalePt,
      Rescale.factor_eq (by positivity), mul_pow, hx.dist_sq_ten hy, inv_pow,
      Real.sq_sqrt (by positivity)]
    ring
  act g x _ := congrArg (scalePt _) (act_par W g g x x).symm
  ten {A B x y} _ _ := congrArg (scalePt _) (show _ =
    (F.shuffle _ _ _ _ ≫ᵍ F.id _ ⊠ᵍ F.id _) ▷ᵍ ((x ⊗ᵍ x) ⊗ᵍ (y ⊗ᵍ y)) by simp)

/-- Replication by two. -/
def step [RescaleAPI.{1}] (s : Stage ν) : Step s (s.scaled (√2)⁻¹) where
  r := twice _
  gen := embed s.X
  loc v := embed (s.Y v)
  solar v x _ := congrArg (scalePt _) (s.R_ten v x x).symm
  height {A x} _ := by
    change (↑(Rescale.factor (√2)⁻¹ ^ 2 : ℝ) * s.h (x ⊗ᵍ x)) ≤ s.h x
    rw [s.isHeight.h_ten, Rescale.factor_eq (by positivity), inv_pow,
      Real.sq_sqrt (by positivity), WT.mul_add,
      ← WT.add_mul (by positivity) (by positivity)]
    norm_num

/-- Keep prior flips except at index n, where we use the replica swap. -/
def flips (S : Scene ν F) (n : ℕ) : Flips (S.r.trans (twice _)) where
  gate m A := if m = n then S.st.F.swap _ _ else (S.f.push (twice _)).gate m A
  sq m A := by
    split
    · simp only [Recode.trans, Recode.refl]
      chase_gate
    exact Flips.sq ..
  natural m _ _ g := by
    split
    · simp only [Recode.trans, Recode.refl]
      chase_gate
    exact (S.f.push (twice _)).natural _ g
  zip m A B := by
    split
    · simp only [Recode.trans, Recode.refl]
      chase_gate
    exact (S.f.push (twice _)).zip _ _ _

lemma gate_new (S : Scene ν F) (n : ℕ) (A) :
    (flips S n).gate n A = S.st.F.swap (S.r A) (S.r A) := ite_eq_left rfl

/-- Partial flip displacement on x² computes the swap defect. -/
lemma part_gate (S : Scene ν F) (n : ℕ) (A B : F) :
    S.st.F.swap (S.r (A ▣ B)) _ ≫ᵍ (flips S n).part n A B ≫ᵍ
      (S.r.zip A B)⁻¹ᵍ ⊠ᵍ (S.r.zip A B)⁻¹ᵍ =
    (S.r.zip A B)⁻¹ᵍ ⊠ᵍ (S.r.zip A B)⁻¹ᵍ ≫ᵍ S.st.F.swapRight _ _ := by
  unfold Flips.part
  rw [gate_new]
  simp only [Recode.trans, Recode.refl]
  chase_gate

lemma dist_part (x : W (S.r (A ▣ B))) (n : ℕ) :
    dist (x ⊗ᵍ x) ((flips S n).part n A B ▷ᵍ (x ⊗ᵍ x)) =
      swapDefect ((S.r.zip A B)⁻¹ᵍ ▷ᵍ x) := by
  let g : S.r (A ▣ B) ▣ S.r (A ▣ B) ⟶ᵍ _ := (flips S n).part n A B
  change dist _ (g ▷ᵍ (x ⊗ᵍ x)) = _
  have h := congrArg (fun f => f ▷ᵍ (x ⊗ᵍ x)) (part_gate S n A B)
  simp only [act_seq, act_swap, act_par] at h
  rw [swapDefect, ← h, ← act_par, dist_act]

variable [RescaleAPI.{1}] (S) (n : ℕ)

@[implicit_reducible] def out : Scene ν F := S.liftWith (step S.st) (flips S n)

def link [CompleteCat W] : Link S (out S n) W (W.scaled (√2)⁻¹) :=
  S.liftLink (step S.st) (flips S n) (embed W)

lemma installs [CompleteCat W] (hW : Factor W) : (link S n (W := W)).Installs n where
  fixed {A x} _ := by
    apply Rescale.ext
    change (flips S n).gate n A ▷ᵍ (x ⊗ᵍ x) = _
    rw [gate_new]
    exact W.act_swap x x
  approx {A B x} hx := by
    obtain ⟨y, z, hy, hz, h⟩ := hW _ (hx.act (S.r.zip A B)⁻¹ᵍ)
    let a := link S n (W := W)
    refine ⟨a.pt y, a.pt z, a.center hy, a.center hz, ?_⟩
    rw [← a.ten hy hz, a.metric hx ((hy.ten hz).act _)]
    have k := dist_part x n
    rw [← k] at h
    rw [← W.dist_act (S.r.zip A B) _ (y ⊗ᵍ z), act_inv] at h
    refine h.trans ?_
    change _ ≤ √2 * (Rescale.factor (√2)⁻¹ * dist (x ⊗ᵍ x)
      ((flips S n).part n A B ▷ᵍ (x ⊗ᵍ x)))
    rw [Rescale.factor_eq (by positivity), mul_inv_cancel_left₀ (by positivity)]

lemma exists_installs_of_factor (hx : Factor S.st.X) (hy : ∀ v, Factor (S.st.Y v)) :
    ∃ T, ∃ a : Arrow S T, a.Pres n ∧ a.Installs n := by
  refine ⟨out S n, S.liftArrowWith _ _, ?_,
    installs S n hx, fun v => installs S n (hy v)⟩
  intro m hm
  apply S.lift_sync_with
  funext A
  exact ite_eq_right hm.ne

end Double

/-! Prep with spectator amplification. -/

def _root_.OAI.NumberTheory.HeckeWeil.G.Emb.onCenter {W D : Web F} (e : Emb W D) : CEmb W D (Recode.refl F) where
  pt := e.map
  zero := e.zero
  center hx := (e.center _).mpr hx
  dist _ _ := e.dist ..
  act g x _ := e.act g x
  ten _ _ := (e.ten ..).trans (act_id _ _).symm

def _root_.OAI.NumberTheory.HeckeWeil.G.Exhibit.step [Amplifier] {s : Stage ν} (d : Exhibit s) :
    Step s d.stage where
  r := Recode.refl _
  gen := d.gen.onCenter
  loc v := (s.Y v).inc.onCenter
  solar v x _ := (d.solar v x).symm
  height _ := d.height _

/-- Installing a new flip and preserving all earlier flips. -/
lemma exists_installs [RescaleAPI.{1}] [SpectatorAPI] (S : Scene ν F) (n : ℕ) :
    ∃ T, ∃ a : Arrow S T, a.Pres n ∧ a.Installs n := by
  let d := SpectatorAPI.exhibit S.st
  obtain ⟨T, a, ha, h⟩ := Double.exists_installs_of_factor (S.lift d.step) n
    (HeightFactor.factor d.factor)
    (fun v => Amplifier.factor (S.st.Y v))
  exact ⟨T, (S.liftArrow d.step).trans a,
    .trans (fun _ _ => S.lift_sync _ _) ha, h.pre _⟩

end OAI.NumberTheory.HeckeWeil.G.Scene
