module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Crest

/-!
# Nest unimodal windows, including overlaps, below a single window
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open Stars Real Filter
open scoped Topology

namespace Canvas

/-- Collar and rim. -/
structure Size (r : ℝ) where
  c : ℝ
  d : ℝ
  pos : 0 < d
  le : d ≤ c
  room : c ≤ r

/-- One leaf's nested window family, with maxima wide enough
for overlap. -/
structure Loom (r : ℝ) where
  w : Size r → Window
  crest (a) : Crest (w a) r
  nest (a b) (gap : b.c + b.d + 2*a.d ≤ a.c) {t t' : ℝ}
    (p : 0 < w b t') (near : |t-t'| ≤ 2*a.d) :
    w b t' + (a.c-b.c) ≤ w a t

variable {r : ℝ}

instance : Inhabited (Loom r) where
  default := {
    w := fun _ => 0
    crest a := ⟨fun _ _ _ _ _ => min_le_left ..,0,r+1,by linarith,fun _ => le_rfl,fun _ => le_rfl⟩
    nest _ _ _ _ _ p _ := ((lt_irrefl _) p).elim
  }

structure Loom.Valid (F : Loom r) (w : Window) (bw : ℝ) : Prop where
  le a : F.w a ≤ w
  mass (a) (s : ℝ) (hs : |s| ≤ r) (u : Window)
    (eq : ∀ t, u t = min (F.w a t) (F.w a (t-s))) : bw < u.mass

lemma Loom.exists_valid (w : Window) (hp : Pitch w) {bw : ℝ} (lt : bw < w.mass)
    {U : ℝ} (up : 0 < U) (supp : ∀ t, 0 < w t → |t| ≤ U) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ F : Loom r, F.Valid w bw := by
  -- flatten, staying supercritical
  have : ∀ᶠ x in 𝓝[>] (0:ℝ), bw + 2*U * (3*x) < w.mass :=
    eventually_nhdsWithin_of_eventually_nhds
      ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa))
  obtain ⟨δ,p,e⟩ := (eventually_mem_nhdsWithin.and this).exists
  obtain ⟨v,s,sp,crest,le,loss⟩ := Crest.cap hp (show 0 < δ from p)
  have margin : bw < v.mass := by
    unfold Window.mass at *
    linarith only [e,mass_loss le loss up supp]
  obtain ⟨C,hC⟩ := v.smooth.lipschitzWith_of_hasCompactSupport v.compact (by simp)
  let L : ℝ := C
  have lp : 0 ≤ L := C.coe_nonneg
  have lip (x y : ℝ) {z} (h : |x-y| ≤ z) : v x - v y ≤ L * z :=
    (le_abs_self _).trans ((show |v x - v y| ≤ L * |x-y| from hC.dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_left h lp))
  -- trim down, at slope paying for shifts as well as vertical margin
  have : ∀ᶠ r in 𝓝[>] (0:ℝ), bw + 2*U * ((2*L+3)*r) < v.mass :=
    eventually_nhdsWithin_of_eventually_nhds
      ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa))
  filter_upwards [this, eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds sp)] with r area rs
  choose f hf using fun a : Size r =>
    exists_trim v (mul_nonneg (show 0 ≤ L+2 by linarith) (sub_nonneg.mpr a.room)) a.pos
  let F : Loom r := {
    w := f
    crest a := (crest.mono rs).trim (hf a)
    nest a b gap t t' p near := by
      have h : 2*a.d ≤ a.c-b.c := by linarith only [gap,b.pos]
      linarith only [(hf b).margin _ p,(hf a).loss t,h,a.pos,
        mul_le_mul_of_nonneg_left h lp, lip t' t ((abs_sub_comm _ _).trans_le near)]
  }
  refine ⟨F,fun a => (hf a).le.trans le,?_⟩
  intro a z hz u eq
  change ∀ t, u t = min (f a t) (f a (t-z)) at eq
  have small : u ≤ v := fun t => (eq t).le.trans ((min_le_left ..).trans ((hf a).le t))
  have diff t : v t - u t ≤ (2*L+3)*r := by
    have near (x) (h : |t-x| ≤ r) : v t - (2*L+3)*r ≤ f a x := by
      linarith only [(hf a).loss x, a.le.trans a.room,lip _ _ h,
        mul_nonneg (show 0 ≤ L+2 by linarith) (a.pos.le.trans a.le)]
    rw [eq]
    exact sub_le_comm.mp (le_min (near t (by simpa using (abs_nonneg z).trans hz))
      (near _ (by simpa)))
  have := mass_loss small diff up (fun t p => supp t (p.trans_le (le t)))
  unfold Window.mass at *
  linarith only [area,this]

end Canvas

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
