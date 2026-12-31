module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Film
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticPrismField

/-!
# Structural identities for exterior histories

Smoothness, confinement, echo with rotation, parity for signed
parameter and half-turn on the fast circle. Bundling all field
values as a single `pixel` makes the latter two uniform; such identities
on a neighborhood give corresponding identities on jet inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Ultra Stab.Laser Stab.Laser.GlobalK WJ EAlg
open Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed
open scoped ContDiff Topology

sb_fix_matrix

local notation "X4" => V 4
local notation "Cd" => ContDiffAt ℝ ∞

section
variable {w : Theater} {r : Ask} {n : ℕ}

lemma Row.clean {h : Hy (Duo Film)} (hu : Row w r n h) (hX : Ev (w.site.exterior ⊆ Cyl.X)) :
    Ev (∀ i, ∀ y ∈ w.site.exterior, ∀ θ, (h i).Clean y θ) := by
  filter_upwards [hu.g.sm, hu.p.sm, hu.v.sm, hu.β.sm, hu.j.sm, hX]
    with _ hg hp hv hb hj hX i y hy θ
  have hx := hX hy
  exact ⟨hg y hy hx i, hp y hy hx i, hv y hy hx i θ, hb y hx hx i, hj y hx hx i⟩

lemma Shift.clean {u : Hist (Duo Film)} (hu : Shift w r n (@u)) (hX : Ev (w.site.exterior ⊆ Cyl.X)) :
    Ev (∀ b i, ∀ y ∈ w.site.exterior, ∀ θ, (u b i).Clean y θ) := by
  induction hu with
  | zero => filter_upwards with _ b i y hy θ; exact .zero ..
  | mono _ _ h =>
    filter_upwards [h.clean hX] with _ h b i y hy θ
    exact ((h i y hy θ).smul _).smul _
  | add _ _ hx hy =>
    filter_upwards [hx,hy] with _ hx hy b i y h θ
    exact (hx b i y h θ).add (hy b i y h θ)
  | congr _ e hx =>
    filter_upwards [e,hx] with _ e hx
    rwa [← e]

end

open scoped Real

/-! ## Rotation -/

namespace Spin

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

lemma unit (f : Duo E) (i) : rotate 1 f i = f i := by
  cases i <;> simp [rotate, Replay.probe]

lemma zero (z : ℂ) (i) : rotate z (fun _ => (0 : E)) i = 0 := by simp [rotate]

lemma add (z : ℂ) (f g : Duo E) (i) :
    rotate z (fun j => f j + g j) i = rotate z f i + rotate z g i := by
  rw [rotate, smul_add, smul_add, add_sub_add_comm]; rfl

lemma sub (z : ℂ) (f g : Duo E) (i) :
    rotate z (fun j => f j - g j) i = rotate z f i - rotate z g i := by
  rw [rotate, smul_sub, smul_sub, sub_sub_sub_comm]; rfl

lemma smul (z : ℂ) (a : ℝ) (f : Duo E) (i) :
    rotate z (fun j => a • f j) i = a • rotate z f i := by
  rw [rotate, rotate, smul_sub, smul_comm _ a, smul_comm _ a]

lemma congr {f g : Duo E} (z : ℂ) (h : ∀ j, f j = g j) (i) :
    rotate z f i = rotate z g i := by rw [funext h]

end Spin

/-! ## Input patterns -/

section

variable {s : Site} {z : ℂ} {c : Cue}
  {E : Type} [AddCommGroup E] [Module ℝ E]
  {f g : Duo (X4 → E)}

structure Pattern (s : Site) (z : ℂ) (c : Cue) (f : Duo (X4 → E)) : Prop where
  twist : Twist s z s.exterior f
  support (x) (hx : x ∈ s.exterior) (he : x ∉ c.shape) (i : Bool) : f i x = 0

lemma Pattern.zero : Pattern s z c (fun _ _ => (0 : E)) :=
  ⟨fun _ _ i => (Spin.zero z i).symm, fun _ _ _ _ => rfl⟩

lemma Pattern.add (hf : Pattern s z c f) (hg : Pattern s z c g) :
    Pattern s z c (fun i x => f i x + g i x) where
  twist x hx i := by simp only [hf.twist x hx, hg.twist x hx, Spin.add]
  support x hx he i := by rw [hf.support x hx he, hg.support x hx he, add_zero]

lemma Pattern.smul (hf : Pattern s z c f) (a : ℝ) :
    Pattern s z c (fun i x => a • f i x) where
  twist x hx i := by simp only [hf.twist x hx, Spin.smul]
  support x hx he i := by rw [hf.support x hx he, smul_zero]

variable {F : Type} [AddCommGroup F] [Module ℝ F] {p : Duo (X4 → F)}
lemma Pattern.pair (hf : Pattern s z c f) (hp : Pattern s z c p) :
    Pattern s z c (fun i x => (f i x, p i x)) where
  twist x hx i := Prod.ext (hf.twist x hx i) (hp.twist x hx i)
  support x hx he i := Prod.ext (hf.support x hx he i) (hp.support x hx he i)

end

variable {w : Theater} {r : Ask} {n : ℕ} {u : Hist (Duo Film)} {bg : Hist Film}

lemma Sound.pattern {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (Duo (X4 → E))} {Ω : Hy (Set X4)} (hf : Sound w r Ω f)
    (he : Ev (w.site.exterior ⊆ Ω)) :
    Ev (Pattern w.site r.z r.cue f) := by
  filter_upwards [hf.twist, hf.support, he] with _ ht hs e
  exact ⟨fun x hx => ht x (e hx), fun x hx => hs x (e hx)⟩

local notation "G" => Ten ℝ

/-- Field values (not including the knob). -/
def pixel (x : X4) (θ : ℝ) : Film →ₗ[ℝ] ((G × ℝ × G) × X4 × G) where
  toFun h := ((h.g x, h.p x, h.v (x,θ)), h.β x, h.j x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma Shift.pattern (hu : Shift w r n (@u)) (he : Ev (w.site.exterior ⊆ Cyl.X)) :
    Ev (∀ b θ, Pattern w.site r.z r.cue (fun i x => pixel x θ (u b i))) := by
  induction hu with
  | zero =>
    filter_upwards with _ b θ
    exact Pattern.zero
  | mono _ _ hr =>
    have h : Ev (w.site.exterior ⊆ w.site.exterior) := .of_forall fun h => h
    filter_upwards [hr.g.pattern h, hr.p.pattern h, hr.β.pattern he, hr.j.pattern he,
      hr.v.twist, hr.v.support] with _ g p β j t s b θ
    simp only [Pi.smul_apply, map_smul]
    exact .smul (.smul ((g.pair (p.pair (p := fun i x => _)
      ⟨t θ, fun x hx hn i => s x hx hn i θ⟩)).pair (β.pair j)) _) _
  | add _ _ x y =>
    filter_upwards [x,y] with _ hx hy b θ
    exact (hx b θ).add (hy b θ)
  | congr _ e hx =>
    filter_upwards [e,hx] with _ e hx
    rwa [← e]

lemma Row.pixel_half {a : Hy (Duo Film)} (ha : Row w r n a) :
    Ev (∀ x ∈ w.site.exterior, ∀ i θ,
      pixel x (θ + π) (a i) = (-1:ℝ)^n • pixel x θ (a i)) := by
  obtain ⟨_, hm⟩ := ha.v.music
  rcases Nat.even_or_odd n with h|h
  · filter_upwards [hm] with _ hm x hx i θ
    rw [h.neg_one_pow, one_smul]
    have e := (hm x hx i).parity θ
    rw [h.neg_one_pow, one_smul] at e
    exact Prod.ext (Prod.ext rfl (Prod.ext rfl e)) rfl
  · filter_upwards [hm, ha.odd h] with _ hm hw x hx i θ
    rw [hw i]
    have z {E : Type} [AddCommGroup E] [Module ℝ E] : (0:E) = (-1:ℝ)^n • 0 :=
      (smul_zero _).symm
    exact Prod.ext (Prod.ext z (Prod.ext z ((hm x hx i).parity θ))) z

lemma Shift.pixel_half (hu : Shift w r n (@u)) :
    Ev (∀ b, ∀ x ∈ w.site.exterior, ∀ i θ,
      pixel x (θ + π) (u b i) = pixel x θ (u (-b) i)) := by
  induction hu with
  | zero =>
    filter_upwards with _ b x hx i θ
    rfl
  | @mono m _ _ _ _ _ h =>
    filter_upwards [h.pixel_half] with _ h b x hx i θ
    simp only [Pi.smul_apply, map_smul, Real.log_neg_eq_log, h x hx i θ]
    rw [neg_pow b, mul_comm _ (b^m), mul_smul, smul_comm _ ((-1:ℝ)^m)]
  | add _ _ x y =>
    filter_upwards [x,y] with _ hx hy b z hz i θ
    simp only [Pi.add_apply, map_add, hx b z hz i θ, hy b z hz i θ]
  | congr _ e hx =>
    filter_upwards [e,hx] with _ e hx
    rwa [← e]

lemma Shift.knob_even (hu : Shift w r n (@u)) :
    Ev (∀ b, knob (u (-b)) = knob (u b)) := by
  induction hu with
  | zero => exact .of_forall fun _ => rfl
  | @mono m _ _ a _ _ h =>
    rcases Nat.even_or_odd m with e|e
    · filter_upwards with _ b
      rw [e.neg_pow, Real.log_neg_eq_log]
    · filter_upwards [h.odd e] with _ hw b
      have q (i) : (a i).q = 0 := by rw [hw i]; rfl
      have k : knob a = 0 := Complex.ext (q false) (q true)
      simp only [map_smul, k, smul_zero]
  | add _ _ x y =>
    filter_upwards [x,y] with _ hx hy b
    simp only [Pi.add_apply, map_add, hx b, hy b]
  | congr _ e hx =>
    filter_upwards [e,hx] with _ e hx
    rwa [← e]

lemma Shift.off_beam (hu : Shift w r n (@u)) {d : ℝ} (hd : 0 < d) :
    Ev (∀ x ∈ w.site.exterior, x ∉ w.site.beam d →
      ∀ᶠ y in 𝓝 x, ∀ b i θ, (u b i).v (y,θ) = 0) := by
  induction hu with
  | zero => exact .of_forall fun _ _ _ => .of_forall fun _ _ _ _ => rfl
  | mono _ _ h =>
    filter_upwards [h.v.lane d hd] with _ h x hx hb
    filter_upwards [h x hx hb] with y hy b i θ
    simp only [Pi.smul_apply, map_smul, hy, smul_zero]
  | add _ _ hx hy =>
    filter_upwards [hx,hy] with _ h g x hx hb
    filter_upwards [h x hx hb, g x hx hb] with y h g b i θ
    simp only [Pi.add_apply, map_add, h,g, add_zero]
  | congr _ e hx =>
    filter_upwards [e,hx] with _ e hx
    rwa [← e]

lemma Shift.reserve_quiet (hu : Shift w r n (@u)) :
    Ev (∀ x ∈ w.settle.reserve r.pin, ∀ b i, (u b i).β x = 0 ∧ (u b i).j x = 0) := by
  induction hu with
  | zero => exact .of_forall fun _ _ _ _ => ⟨rfl,rfl⟩
  | mono _ _ h =>
    filter_upwards [h.β.quiet, h.j.quiet] with _ p q x hx b i
    simp only [Pi.smul_apply, map_smul, p x hx, q x hx, smul_zero, and_self]
  | add _ _ h g =>
    filter_upwards [h,g] with _ p q x hx b i
    simp only [Pi.add_apply, map_add, p x hx, q x hx, add_zero, and_self]
  | congr _ e hx =>
    filter_upwards [e,hx] with _ e hx
    rwa [← e]

lemma Shift.off_surround (hu : Shift w r n (@u)) :
    Ev (∀ x ∈ w.site.exterior, x ∉ w.site.surround → ∀ b i, (u b i).p x = 0) := by
  induction hu with
  | zero => exact .of_forall fun _ _ _ _ _ => rfl
  | mono _ _ h =>
    filter_upwards [h.p.lane] with _ p x hx he b i
    simp only [Pi.smul_apply, map_smul, p x hx he, smul_zero]
  | add _ _ h g =>
    filter_upwards [h,g] with _ p q x hx he b i
    simp only [Pi.add_apply, map_add, p x hx he, q x hx he, add_zero]
  | congr _ e hx =>
    filter_upwards [e,hx] with _ e hx
    rwa [← e]

/-! ## Translation laws for the input jet -/

section
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma shift_DD (f : X → E) (a x v : X) :
    fderiv ℝ (fun z => fderiv ℝ f (z + a) v) x =
      fderiv ℝ (fun z => fderiv ℝ f z v) (x + a) :=
  fderiv_comp_add_right (f := fun z => fderiv ℝ f z v) a

lemma shift_j2 (f : X4 → E) (a x : X4) :
    j2 (fun z => f (z+a)) x = j2 f (x+a) := by
  unfold j2 j1 hess grad pd
  simp only [fderiv_comp_add_right, shift_DD]

lemma shift_jCov (f : X4 → ℝ) (a x : X4) :
    jCov (fun z => f (z+a)) x = jCov f (x+a) := by
  unfold jCov hess grad pd
  simp only [fderiv_comp_add_right, shift_DD]

lemma shift_jFast (f : X4 × ℝ → E) (a x : X4 × ℝ) :
    jFast (fun z => f (z+a)) x = jFast f (x+a) := by
  unfold jFast dTheta dSpace
  simp only [fderiv_comp_add_right, shift_DD]

end

section
variable {c : Bool} {y : X4} {k : ℤ}

lemma shift_put_germ {E : Type} {f g : X4 → E}
    (e : ∀ᶠ x in 𝓝 (putAt c y), f (dy k x) = g x) :
    (fun z => (f ∘ putAt c) (z + tx (shift k) 0)) =ᶠ[𝓝 y] g ∘ putAt c :=
  ((contDiff_putAt _).continuous.continuousAt.eventually e).mono fun z e => by
    simpa only [Function.comp_apply, putAt_dy] using e

variable [Bank.API] {A B : Film}

lemma shift_dp {β γ : Cmd} {τ σ : Fabric}
    (e : ∀ᶠ x in 𝓝 (putAt c y), β (dy k x) = γ x)
    (t : τ (dy k (putAt c y)) = σ (putAt c y)) :
    Bank.dp c β τ (y + tx (shift k) 0) = Bank.dp c γ σ y :=
  (Bank.dp_shift c β τ y k).trans (Bank.dp_congr (β := β ∘ dy k)
    (γ := γ) (τ := τ ∘ dy k) (r := σ) (b := c) (y := y) e t)

set_option backward.isDefEq.respectTransparency.types false in
lemma Film.dargs_translate {t : ℝ}
    (e : ∀ᶠ x in 𝓝 (putAt c y), ∀ θ, pixel (dy k x) (θ+t) A = pixel x θ B) (θ : ℝ) :
    A.dargs c (y + tx (shift k) 0, θ+t) = B.dargs c (y,θ) := by
  have h : ∀ᶠ x in 𝓝 (putAt c y),
      A.g (dy k x) = B.g x ∧
      A.p (dy k x) = B.p x ∧
      (∀ θ, A.v (dy k x, θ+t) = B.v (x,θ)) ∧
      A.β (dy k x) = B.β x ∧
      A.j (dy k x) = B.j x := by
    filter_upwards [e] with x ex
    simp only [pixel, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at ex
    exact ⟨(ex θ).1.1, (ex θ).1.2.1, fun t => (ex t).1.2.2, (ex θ).2⟩
  simp only [Film.dargs, Bank.dargs, Prod.mk.injEq, true_and]
  refine ⟨⟨shift_dp (h.mono fun _ h => h.2.2.2.1)
    (congrArg Neg.neg h.self_of_nhds.2.2.2.2), ?_⟩, ?_, ?_⟩
  · rw [← shift_j2]
    exact j2_congr (shift_put_germ (h.mono fun _ h => h.1))
  · rw [← shift_jCov]
    exact jCov_congr (shift_put_germ (h.mono fun _ h => h.2.1))
  · rw [← Prod.mk_add_mk, ← shift_jFast]
    apply jFast_congr
    filter_upwards [continuousAt_fst.eventually
      ((contDiff_putAt _).continuous.continuousAt.eventually h)] with z hz
    simp only [Prod.fst_add, Prod.snd_add, putAt_dy]
    exact hz.2.2.1 z.2

lemma Film.dargs_angle {t : ℝ}
    (e : ∀ᶠ x in 𝓝 (putAt c y), ∀ θ, pixel x (θ+t) A = pixel x θ B) (θ : ℝ) :
    A.dargs c (y, θ+t) = B.dargs c (y,θ) := by
  simpa using (Film.dargs_translate (c := c) (y := y) (k := 0)
    (A := A) (B := B) (t := t) (by simpa) θ)

lemma Film.rotate_dargs {u : Duo Film} {w : X4 × ℝ}
    (hu : ∀ i, (u i).Clean (putAt c w.1) w.2) (z : ℂ) (i : Bool) :
    (rotate z u i).dargs c w = rotate z (fun j => (u j).dargs c w) i := by
  simp only [rotate, sub_eq_add_neg, ← neg_smul]
  rw [Film.dargs_add ((hu false).smul _) ((hu true).smul _),
      Film.dargs_smul (hu false), Film.dargs_smul (hu true)]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic
