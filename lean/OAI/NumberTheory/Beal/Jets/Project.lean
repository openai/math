module

public import OAI.NumberTheory.Beal.Jets.BuildProfile
public import OAI.NumberTheory.Beal.Profile.Laws
import OAI.NumberTheory.Beal.ProbeCalculus.Push

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets.Build

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ a : ℝ} {Z : ScaledModel v κ} {b : Budget v.resPrime}

/-- Stage writable as quotient of a shape, supporting all strips. -/
structure Project (Z : ScaledModel v κ) (b : Budget v.resPrime) (a : ℝ) (S : Shape)
    {Y : Z.ι → Type} [∀ j, CommRing (Y j)]
    (q : ∀ j, S.X (Z.R j) →+ Y j) : Prop where
  pos : 0 < a
  surj (j) : Function.Surjective (q j)
  mul : ∃ β : Shape.Bilin S S S, ∀ j x y, q j (β.f x y) = q j x * q j y
  kills (I : Sector) (g : Strip b) (W : World Z.series) (x : W.Val (fun j => S.X (Z.R j))) :
    W.Has (Probe.tap 0 : Probe Z.series I _) x → (∀ j ω, q j (x j ω) = 0) →
    W.Has (Z.win I S 0 (fun r => g (r/a))) x

lemma radial_strip (ha : 0 < a) (g : Strip b) : Radial 0 (fun r => g (r/a)) := by
  simpa only [div_eq_inv_mul] using g.win.toRadial.dilate (inv_pos.mpr ha)

lemma energy_strip (ha : 0 < a) {g : Strip b} {E E' : ℝ}
    (hg : g.Low E) (h : a * E ≤ E') (r : ℝ) (hr : 0 < r) :
    r * (g (r/a) - 0) ≤ E' := by
  rw [sub_zero]
  refine le_trans ?_ h
  simpa only [← mul_assoc, mul_div_cancel₀ _ ha.ne'] using
    mul_le_mul_of_nonneg_left (hg _ (div_pos hr ha)) ha.le

namespace Project

variable [Z.WindowLaws]
variable {I : Sector} {S : Shape}
variable {Y : Z.ι → Type} [∀ j, CommRing (Y j)] [∀ j, Finite (Y j)]
variable {q : ∀ j, S.X (Z.R j) →+ Y j} (P : Project Z b a S q)

private lemma tracks_win (ha : 0 < a)
    {F : Strip b → BProbe Z.series I (fun j => S.X (Z.R j))}
    (h : ∀ g, (F g).raw = Z.win I S 0 (fun r => g (r/a))) : Tracks F where
  ceil {t g} hc := by
    rw [BProbe.Ceil, h]
    exact Z.win_le_tap (radial_strip ha g) (fun _ hr => hc _ (div_pos hr ha))
  sup {f g k} hs := by
    apply BProbe.raw_injective
    rw [BProbe.raw_sup, h, h, h, Z.win_sup (radial_strip ha f) (radial_strip ha g),
      show k = f ⊔ g from Strip.ext_pos hs]
    rfl
  cool {f g t} ht hc := by
    apply BProbe.raw_injective
    have ht' : 0 + -t ≤ 0 := by simpa
    have hf := radial_strip ha f
    rw [BProbe.raw_cool _ ht, h, h, ← up_neg, Z.win_shift hf,
      ← up_zero, Z.win_raise (hf.shift _) ht']
    exact Z.win_congr ((hf.shift _).raise ht') (radial_strip ha g)
      (fun _ hr => (hc _ (div_pos hr ha)).symm)
  curved := by
    intro t f g k hc _ _ _ x
    rw [h, h, h]
    exact Z.interp_win (radial_strip ha f) (radial_strip ha g) (radial_strip ha k)
      hc.1 (fun _ hr => (hc.2 _ (div_pos hr ha)).le)
      (Eventually.of_forall fun _ => Env.typed_atom)

include P in
private lemma pull_push (I : Sector) (g : Strip b) :
    ((Z.win I S 0 (fun r => g (r/a))).push q).pull 0 q =
      Z.win I S 0 (fun r => g (r/a)) := by
  have hf := Z.tap_le_win_zero (S := S) (I := I) (radial_strip P.pos g)
  refine le_antisymm (Probe.pull_push_le P.surj hf) (Probe.le_iff.mpr fun W x hx => ?_)
  obtain ⟨ht,hy⟩ := World.has_pull.mp hx
  obtain ⟨y,hy,he⟩ := (World.has_push P.surj).mp hy
  have hd := P.kills I g W (x-y) (ht.sub (hy.mono hf)) (fun j ω => by
    rw [Pi.sub_apply, Pi.sub_apply, map_sub, sub_eq_zero]
    exact congrFun (congrFun he.symm j) ω)
  simpa only [sub_add_cancel] using hd.add hy

include P in
private lemma len_push (I : Sector) (g : Strip b) :
    ((Z.win I S 0 (fun r => g (r/a))).push q).len =
      BProbe.scale Z.U I (Nat.card S.D * g.area) := by
  have hf := Z.tap_le_win_zero (S := S) (I := I) (radial_strip P.pos g)
  rw [← Probe.cap_zero, ← Probe.cap_pull_of_surjective q _
    (Probe.tap_le_push P.surj hf) (Eventually.of_forall P.surj), P.pull_push]
  simp only [div_eq_inv_mul]
  have h := inv_pos.mpr P.pos
  rw [Z.win_cap_zero (g.win.dilate h), logHaar_integral_mul h,
    mul_comm _ I.mass, mul_assoc, BProbe.scale_apply, Strip.area]

/-- The descended height probe. -/
def heights (I : Sector) (g : Strip b) : BProbe Z.series I Y where
  raw := (Z.win I S 0 (fun r => g (r/a))).push q
  floor := Probe.tap_le_push P.surj (Z.tap_le_win_zero (radial_strip P.pos g))
  bd := ⟨_, (P.len_push I g).le⟩

lemma cap (I : Sector) (g : Strip b) :
    (P.heights I g).cap = Nat.card S.D * g.area := by
  apply BProbe.scale_inj Z.U I
  rw [BProbe.scale_cap]
  exact P.len_push I g

lemma pull (I : Sector) (g : Strip b) :
    ((P.heights I g).pull q).raw = Z.win I S 0 (fun r => g (r/a)) :=
  P.pull_push I g

lemma tracks (I : Sector) : Tracks (P.heights I) :=
  tracks_of_pull P.surj (tracks_win P.pos (P.pull I))

variable {W : World Z.series} {g : Strip b}

lemma has {x : W.Val Y} :
    W.Has (P.heights I g).raw x ↔
    ∃ x', W.Has (Z.win I S 0 (fun r => g (r/a))) x' ∧ (fun j ω => q j (x' j ω)) = x :=
  World.has_push P.surj

lemma has_focus (c : Cut) (g : Strip b)
    (x : W.Val (fun j => S.X (Z.R j))) :
    W.Has (Z.view c S 0 (fun r => g (r/a))) x ↔
      W.Has (Probe.tap 0 : Probe Z.series c.I _) x ∧
      W.Has ((P.heights c.J g).raw.focus c.I 0) (fun j ω => q j (x j ω)) := by
  rw [ScaledModel.view, up_zero, ← P.pull, BProbe.raw_pull, ← Probe.pull_focus _ _ _ c.le,
    World.has_pull]

lemma has_mul (z : ∀ j, Y j) {x : W.Val Y} (hx : W.Has (P.heights I g).raw x) :
    W.Has (P.heights I g).raw (fun j ω => z j * x j ω) := by
  obtain ⟨β,hβ⟩ := P.mul
  choose t ht using fun j => P.surj j (z j)
  obtain ⟨x,hx',rfl⟩ := P.has.mp hx
  obtain ⟨_,hy⟩ := World.has_pull.mp (hx'.mono (Z.win_pull_bilin_le (radial_strip P.pos g) β t))
  exact P.has.mpr ⟨_,hy,funext fun j => funext fun _ => by rw [hβ, ht]⟩

lemma gate (d : Angle) {f g h : Strip b} (he : Strip.Gate d f g h)
    {x y : W.Val Y} (hx : W.Has (P.heights d.left f).raw x)
    (hy : W.Has (P.heights d.right g).raw y) :
    W.Has ((P.heights d.mid h).raw.focus d.all 0) (x * y) := by
  have he' : EnergyLe d.left d.right d.mid f g h := by
    intro s hs t ht u hu _ _ _ _ _ hr ha hv
    obtain ⟨h₁,h₂⟩ := d.radii hs ht hu hr.le ha hv
    exact he hr ha h₁ h₂
  obtain ⟨β,hβ⟩ := P.mul
  obtain ⟨x',hx',rfl⟩ := P.has.mp hx
  obtain ⟨y',hy',rfl⟩ := P.has.mp hy
  have hz := Z.has_view_bilin (c := ⟨d.all,d.mid,d.mid_le⟩)
    (radial_strip P.pos f) (radial_strip P.pos g) (radial_strip P.pos h)
    d.left_le d.right_le
    (by simpa only [div_eq_inv_mul] using he'.dilate (inv_pos.mpr P.pos))
    β hx' hy'
  exact ((P.has_focus _ _ _).mp hz).2.congr
    (Eventually.of_forall fun _ => funext fun _ => hβ ..)

end Project
end OAI.NumberTheory.Beal.Jets.Build
