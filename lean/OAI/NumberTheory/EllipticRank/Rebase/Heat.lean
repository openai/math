module
public import OAI.NumberTheory.EllipticRank.Rebase.Through
public import OAI.NumberTheory.EllipticRank.Rebase.Spiral

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open VF OAI.NumberTheory.RankCircuits.HX.Obj

section
variable {G : Scale} {kx : Sig G} {C : HX G kx} {X Y Z : C.Obj}

theorem dim_image_add_le (f g : X ⟶ₕ Y) (U : X.Sub) :
    ((f+g).image U).dim ≤ (f.image U).dim + (g.image U).dim := by
  have h : (f+g).image U ≤ f.image U ⊔ g.image U := by
    rw [Hom.image_le]
    intro _ x hx
    rw [Hom.mem_preimage, Hom.add_apply]
    exact Sub.mem_sup.mpr ⟨_,f.mem_image_of_mem hx,_,g.mem_image_of_mem hx,rfl⟩
  rw [← Sub.dim_inf_add_sup]
  exact le_add_of_nonneg_of_le (Sub.dim_nonneg _) (Sub.dim_mono h)

variable [C.Rolls]

/-- One free reservoir consumed by two readings:
* full bar images through f;
* h-prefix images through g (on f-kernel);
if a free subbar D doesn't register, both fit in the complementary mass. -/
theorem twin_bound {B h m : G.R} (h₀ : 0 < h) (hB : h ≤ B)
    {D T : X.Sub} (dt : D ≤ T) (fd : D.Free B m)
    (k : T.roll B = ⊥)
    {f : X ⟶ₕ Y} (df : D ≤ f.ker)
    {g : X ⟶ₕ Z} (dg : g.image D ≤ Z.rollKer (B-h)) :
    (f.image T).dim / B + (g.image ((T ⊓ f.ker).roll (B-h))).dim / h ≤
      T.dim / B - m := by
  have b := h₀.trans_le hB
  let S := T ⊓ f.ker
  have i : D.roll (B-h) ≤ S.roll (B-h) ⊓ g.ker := by
    rw [Hom.image_le, Hom.preimage_rollKer, ← Sub.roll_le] at dg
    exact le_inf (Sub.roll_mono _ (le_inf dt df)) dg
  have l : S.roll B = ⊥ := bot_unique ((Sub.roll_mono B inf_le_left).trans k.le)
  have chord : (S.roll (B-h)).dim ≤ h * (S.dim / B) := by
    simpa using Sub.roll_chord l (mul_div_cancel₀ S.dim b.ne').symm
      (sub_nonneg.mpr hB) (show B-h ≤ B by linarith)
  have cost := Sub.dim_mono i
  rw [fd.dim_roll,max_eq_left (sub_nonneg.mpr hB),sub_sub_cancel,max_eq_left h₀.le] at cost
  rw [← f.dim_inf_ker_add_image T]
  have e : (g.image (S.roll (B-h))).dim / h ≤ S.dim/B - m := by
    rw [div_le_iff₀' h₀,mul_sub]
    linarith [g.dim_inf_ker_add_image (S.roll (B-h))]
  rw [add_div]
  unfold S at e
  linarith

end

namespace Plates
variable {plain : Bool} (z : Plates plain)

/-- Arc-measured image dimension. -/
def heat (p : HPrime) (x : ℝˢ) (U : (z.Vy x p).Sub) (a b : ℝˢ) :=
  ((z.arc p x a b).image U).dim

@[legal] theorem legal_heat : Legal z.heat := by unfold heat; legal

variable [DigitPage z] {p : HPrime} (hp : z.Has p)
include hp
variable {x : ℝˢ} (hx : z.Width x)
include hx

theorem heat_add (U : (z.Vy x p).Sub) {a b c} (r : SliceOK p a c) (l : a ≤ b) (w : b ≤ c) :
    z.heat p x U a c ≤ z.heat p x U a b + z.heat p x U b c := by
  unfold heat
  rw [show z.arc p x a c = z.arc p x a b + z.arc p x b c by
    rw [← z.arc_step hp hx r.1 l w r.2.2,RadialView.slice]; abel]
  exact dim_image_add_le ..

theorem heat_zero (U : (z.Vy x p).Sub) {a} (ha : 0 < a) : z.heat p x U a a = 0 := by
  rw [heat,(z.arc_on hp hx ha).left, Sub.dim_eq_zero]
  apply bot_unique
  rw [Hom.image_le]
  intro _ _ _
  simp

theorem heat_compl (U : (z.Vy x p).Sub) {a b} (r : SliceOK p a b) :
    U.dim ≤ z.heat p x U a b + z.heat p x U b (a*p.num) := by
  apply le_trans _ (z.heat_add hp hx U (SliceOK.shell p r.1) r.2.1 r.2.2)
  rw [heat,(z.arc_on hp hx r.1).right,image_identity]

end Plates

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
include u

/-- Reservoir after reducing the cold kernel. -/
theorem capacity {p} (hp : z.Has p) {w s}
    (hs : z.Extra s) (e : w = s.t * p.log) (hw : z.Width w) (w₂ : w ≤ z.loft^2) :
    ∃ (m : z.G.R) (D : (z.Vy w p).Sub),
      D ≤ z.bind U p w ∧ D.Free z.B m ∧
      z.mass U * z.G.res w - m ≤ z.mass U * z.G.res s.mu ∧
      ∀ x h, z.Width x → x ≤ w → 0 ≤ h → h ≤ z.bar →
        z.G.res (x+h*s.b) < z.G.res w →
        ((z.arc p x s.a s.b).comp (z.cut p w x)).image D ≤ (z.Vy x p).rollIm (z.G.res h) := by
  let E := z.restrict U w ⊓ (z.ev s w).ker
  refine ⟨E.dim,z.onMiddle p E, z.onMiddle_mono p inf_le_left,z.free_onMiddle hp E,?_,?_⟩
  · have v := Sub.dim_mono (u.ev_extra hs hw.1 w₂)
    have mu : z.Width s.mu := by
      trop [hs.1,z.loft_mod]
    rw [u.dim_restrict mu] at v
    rw [← u.dim_restrict hw, ← (z.ev s w).dim_inf_ker_add_image, add_sub_cancel_left]
    exact v
  · intro x h hx xw h₀ hb j
    obtain ⟨_,a⟩ := Rooted.has_air (z := z)
    exact le_trans (Hom.image_mono _ (z.onMiddle_mono p inf_le_right))
      (a.aux_spec hs hp e hx.1 h₀ hb j xw)

/-- In the final width-1 segment the second reading captures an arc
through h; the first reading reads nothing. -/
theorem second_reading {p} (hp : z.Has p) {x w a}
    (hx : z.Width x) (hw : z.Width w) (h : x+1 ≤ w)
    (ha : 0 < a) (b t) :
    let f y := (z.arc p y a b).comp (z.cut p w y)
    z.heat p 1 ((z.bind U p 1).roll t) a b ≤
      ((f (x+1)).image ((z.bind U p w ⊓ (f x).ker).roll t)).dim := by
  intro f
  let g := z.cut p w (x+1)
  let S := z.bind U p w ⊓ (f x).ker
  let v := z.vy p 1 (x+1) (z.powMat p (z.step p x))
  have h₁ : z.Width 1 := by trop
  have hy : z.Width (x+1) := by trop
  have yw : x+1 ≤ₐ[z.sharp.v] w := by trop
  have e : 1 + z.fare p (z.step p x) =ₐ[z.sharp.v] x+1 := by trop
  have i : v.Injective := z.vy_power_inj hp h₁ hy (by trop)
  have piece : v.image (z.bind U p 1) ≤ g.image S := by
    unfold v
    rw [← (u.cut_split hp hx h₁ hy (by trop) (e := z.step p x) (by trop)).2]
    intro _ y my
    obtain ⟨ym,yk⟩ := Sub.mem_inf.mp my
    rw [← u.cut hp hy hw yw] at ym
    obtain ⟨d,md,rfl⟩ := Hom.mem_image.mp ym
    apply g.mem_image_of_mem
    refine Sub.mem_inf.mpr ⟨md,?_⟩
    rw [Hom.mem_ker,← Hom.comp_apply,z.cut_comp hp hx hy hw (by trop) yw] at yk
    rw [Hom.mem_ker,Hom.comp_apply,yk,Hom.apply_zero]
  rw [Plates.heat, ← i.dim_image, ← Hom.image_comp]
  unfold v
  rw [← z.arc_shift_vy hp h₁ hy e ha b, Hom.image_comp]
  unfold f
  rw [Hom.image_comp, Hom.image_roll, Hom.image_roll (z.cut p w (x+1))]
  exact Sub.dim_mono (Hom.image_mono _ (Sub.roll_mono _ piece))

end Sync
end OAI.NumberTheory.RankCircuits.Square
