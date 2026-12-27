module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gauss
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BoxSector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TimeClip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WindowCtrl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Orbit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber

/-!
# Making room at the walls

Notch spokes by smooth cutoffs around the walls of an interval.
Thus get spokes where cutting into the inside and outside is a smooth operation,
with a controlled guard. Compatible with geometry budgets if inverse notch width is
at most exponential.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 P3.Stars Filter Topology BSD.Bound

namespace Spoke
variable {w : Spoke} {s : Set ℝ} {F : Level}
variable {I : Type} {u : I → ℝ} {W : I → Spoke}

def Gapped (w : Spoke) (s : Set ℝ) : Prop :=
  ∀ g x, ∀ᶠ y in 𝓝 x, w g y ≠ 0 → (y ∈ s ↔ x ∈ s)

lemma Gapped.compl (h : w.Gapped s) : w.Gapped sᶜ :=
  fun g x => (h g x).mono fun _ k n => not_congr (k n)

open Classical in
lemma Gapped.loc (h : w.Gapped s) (g x) :
    s.indicator (w g) =ᶠ[𝓝 x] if x ∈ s then (w g : ℝ → ℝ) else 0 := by
  filter_upwards [h g x] with y k
  by_cases n : w g y = 0
  · simp [Set.indicator,n]; split <;> simp [n]
  simp only [Set.indicator,k n]
  split <;> rfl

def Gapped.slice (h : w.Gapped s) : Spoke := fun g => {
  toFun := s.indicator (w g)
  nonneg' := fun _ => Set.indicator_nonneg (fun x _ => (w g).nonneg x) _
  smooth' := by
    classical
    apply contDiff_iff_contDiffAt.mpr
    intro x
    apply ContDiffAt.congr_of_eventuallyEq _ (h.loc g x)
    split
    · exact (w g).smooth.contDiffAt
    · exact contDiffAt_const
  compact' := (w g).compact.mono (by rw [Set.support_indicator]; exact Set.inter_subset_right)
}


lemma Gapped.apply (h : w.Gapped s) (g x) : h.slice g x = s.indicator (w g) x := rfl

lemma Gapped.le (h : w.Gapped s) : h.slice ≤ w :=
  fun g x => by by_cases e : x ∈ s <;> simp [h.apply,e,(w g).nonneg]

lemma Gapped.times (h : w.Gapped s) : h.slice.times ⊆ s := by
  rintro t ⟨g,p⟩
  by_contra e
  simp [h.apply,e] at p

lemma AtLevel.slice (a : w.AtLevel F) (h : w.Gapped s) : h.slice.AtLevel F := by
  intro g j e; ext; rw [h.apply,h.apply,a e]

lemma Valid.slice (a : w.Valid) (h : w.Gapped s) : h.slice.Valid :=
  a.imp fun _ b => b.slice h

lemma Gapped.sum (h : w.Gapped s) (a : w.Valid) :
    h.slice.seam + h.compl.slice.seam = w.seam := by
  ext
  simp [(a.slice _).apply,a.apply,Gapped.apply]

lemma Gapped.apart (h : w.Gapped s) (a : w.Valid) : apart h.slice.seam h.compl.slice.seam := by
  rw [Seam.apart_def]
  intro z
  by_cases k : z.t ∈ s <;> simp [(a.slice _).apply,Gapped.apply,k]

lemma Ctrl.slice (a : Ctrl u W) {S : I → Set ℝ} (h : ∀ i, (W i).Gapped (S i)) :
    Ctrl u (fun i => (h i).slice) where
  level := a.level.imp fun _ b i => (b i).slice _
  radius := a.radius.imp fun _ => And.imp_right fun b i g t p =>
    b i g t (p.trans_le ((h i).le ..))
  deriv k := by
    classical
    obtain ⟨c,l,b⟩ := a.deriv k
    refine ⟨_,l,fun i g t => ?_⟩
    change |iteratedDeriv k ((S i).indicator _) t| ≤ _

    rw [((h i).loc g t).iteratedDeriv_eq]
    split
    · exact b i g t
    simpa using (abs_nonneg _).trans (b i g t)

open Guard Rx
private lemma cost_slice (g : w.Gapped s) (hw : w.Valid) (v : FPlace F)
    (short : ShortWind (Real.log v.p.val) w) :
    cost F (.finite v) (ofSeam g.slice.seam) (ofSeam g.compl.slice.seam) = 0 := by
  rw [seam_toProfile,seam_toProfile]
  apply cost_fin_zero
  intro x y hx hy r
  change 0 < g.slice.profile (F.liftTime x) at hx
  change 0 < g.compl.slice.profile (F.liftTime y) at hy
  rw [(hw.slice _).apply] at hx hy
  obtain ⟨l,u,h,f⟩ := short
  obtain ⟨x₁,x₂⟩ := f _ x.t (hx.trans_le (g.le ..))
  obtain ⟨y₁,y₂⟩ := f _ y.t (hy.trans_le (g.compl.le ..))
  have e := r.t_eq ((abs_le.mpr (by constructor <;> linarith)).trans_lt h)
  exact (show y.t ∈ sᶜ from g.compl.times ⟨_,hy⟩)
    (e ▸ (show x.t ∈ s from g.times ⟨_,hx⟩))

lemma Ctrl.guard_slice (h : Ctrl u W) (p : I → Nat.Primes)
    {S : I → Set ℝ} (a : ∀ i, (W i).Gapped (S i))
    (short : ∀ i, ShortWind (Real.log (p i).val) (W i)) :
    ∃ G, Controlled u G ∧ ∀ i,
      Guards (ofSeam (a i).slice.seam) (ofSeam (a i).compl.slice.seam) (G i) ∧
      apart (G i) (Pole.atBase (.finite (ratPlace (p i)))) := by
  obtain ⟨F,e⟩ := h.level
  have l := h.slice a
  have r := h.slice (fun i => (a i).compl)
  have d i := (a i).apart (h.valid i)
  refine ⟨_, controlled_leastGuard (F:=F) l.seam r.seam
    l.short r.short (fun _ => seam_nonneg _) (fun _ => seam_nonneg _) d, fun i => ?_⟩
  have hb {t} (f : (W i).Gapped t) : (ofSeam f.slice.seam).AtLevel F :=
    ⟨((e i).slice f).profile,.zero _,.zero _⟩
  have g := (finiteCosts_apart (seam_nonneg _) (seam_nonneg _) (d i)
    (compact _) (compact _)).guardsAt (hb _) (hb _)
  refine ⟨g.guards, Pole.apart_def.mpr ?_⟩
  rintro (x|x)
  · rw [Pole.atBase_inl]
    split
    next hx =>
      left
      rw [← g.level.down_res]
      apply leastGuard_zero
      rw [← x.below F] at hx
      generalize x.res F = v at *
      cases v with
      | infinite => cases hx
      | finite w =>
        have e : w.p = p i := by
          simpa using! congrArg FPlace.p
            (show FPlace.below ℚ w = ratPlace (p i) from Place.finite.inj hx)
        exact cost_slice _ (h.valid i) w (e.symm ▸ short i)
    · right; rfl
  · right; simp

abbrev plat (d p : ℝ) := Window.plateau (p-d) (p+d) d

def dent (w : Window) (d p : ℝ) : Window where
  toFun x := w x * (1 - plat d p x)
  smooth' := w.smooth.mul (contDiff_const.sub (plat d p).smooth)
  nonneg' x := mul_nonneg (w.nonneg x) (sub_nonneg.mpr (Window.plateau_le_one ..))
  compact' := w.compact.mul_right

private lemma dent_le (w : Window) (d p x : ℝ) : dent w d p x ≤ w x :=
  mul_le_of_le_one_right (w.nonneg x) (sub_le_self _ ((plat d p).nonneg _))

private lemma dent_ctrl (h : Ctrl u W) {d : I → ℝ} (p : I → ℝ)
    (pos : ∀ i, 0 < d i) (hi : ExpLin u (fun i => (d i)⁻¹)) :
    Ctrl u (fun i g => dent (W i g) (d i) (p i)) := by
  apply h.zip h (fun i w _ => dent w (d i) (p i))
  let v (i : I × GQ) := u i.1
  have b : Window.LocalSmooth v (fun i => plat (d i.1) (p i.1)) :=
    .plateau _ _ (fun _ => pos _) (hi.comp Prod.fst)
  refine h.ctrl_window.times
    ((Window.LocalSmooth.const (.const _ 1)).add ((Window.LocalSmooth.const
      (.const _ (-1))).mul b)) ?_
  rintro ⟨i,g⟩ t
  rw [neg_one_mul,← sub_eq_add_neg]
  rfl


variable {d p x : ℝ}

private lemma dent_out (w : Window) (pos : 0 < d)
    (h : x ∉ Set.Icc (p-2*d) (p+2*d)) : dent w d p x = w x := by
  have e : plat d p x = 0 := by
    refine le_antisymm (le_of_not_gt (fun a => h ?_)) ((plat d p).nonneg x)
    obtain ⟨l,r⟩ := (Window.plateau_pos pos).mp a
    constructor <;> linarith
  simp [dent,e]

private lemma dent_in (w : Window) (pos : 0 < d) (h : |x-p| < d) :
    dent w d p x = 0 := by
  have e : plat d p x = 1 := by
    rw [abs_lt] at h
    exact Window.plateau_one pos ⟨by linarith, by linarith⟩
  simp [dent,e]

def notch (w : Spoke) (d : ℝ) (z : Bool → ℝ) : Spoke :=
  fun g => dent (dent (w g) d (z false)) d (z true)

lemma notch_le (w : Spoke) (d z) : w.notch d z ≤ w :=
  fun _ _ => (dent_le ..).trans (dent_le ..)

lemma Ctrl.notch (h : Ctrl u W) {d : I → ℝ} (z : I → Bool → ℝ)
    (pos : ∀ i, 0 < d i) (hi : ExpLin u (fun i => (d i)⁻¹)) :
    Ctrl u (fun i => (W i).notch (d i) (z i)) :=
  dent_ctrl (dent_ctrl h (fun i => z i false) pos hi) (fun i => z i true) pos hi

variable {z : Bool → ℝ}

lemma notch_out (w : Spoke) (pos : 0 < d) (h : ∀ b, x ∉ Set.Icc (z b-2*d) (z b+2*d)) (g) :
    w.notch d z g x = w g x :=
  (dent_out _ pos (h _)).trans (dent_out _ pos (h _))

lemma gapped_notch (w : Spoke) (pos : 0 < d)
    (ends : ∀ x y : ℝ, (∀ b, |x-y| < |x-z b|) → (x ∈ s ↔ y ∈ s)) :
    (w.notch d z).Gapped s := by
  intro g x
  filter_upwards [Metric.ball_mem_nhds x pos] with y h ne
  rw [Metric.mem_ball, Real.dist_eq] at h
  refine ends y x (fun b => ?_)
  by_contra! e
  cases b
  · exact ne (le_antisymm ((dent_le ..).trans (dent_in _ pos (e.trans_lt h)).le) ((w.notch d z g).nonneg _))
  · exact ne (dent_in _ pos (e.trans_lt h))

end Spoke

namespace Ribbon
open Time

def notch (X : Ribbon) (d : ℝ) (z : ℝ → Bool → ℝ) : Ribbon :=
  {X with star := {X.star with wind := fun i => (X.star.spoke i).notch d (z i)}}

lemma shrink_notch (X : Ribbon) (d z) : X.Shrink (X.notch d z) :=
  ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => Spoke.notch_le _ _ _⟩

def splinter (X : Ribbon) (d : ℝ) (z : ℝ → Bool → ℝ) (j : ↥X.leaves × Bool) : Set (ℝ → ℝ) :=
  slab j.1.val X.star.root (z j.1 j.2) (2*d)

lemma splinter_sector (X : Ribbon) (d z j) : IsSector X.star.face (X.splinter d z j) :=
  .slab (X.mem_leaves.mp j.1.property).1 X.star.root_mem ..

lemma clip_notch (X : Ribbon) {d : ℝ} (pos : 0 < d) (z) :
    X.Clip (X.notch d z) (⋃ j, X.splinter d z j)ᶜ :=
  ⟨shrink_notch ..,(IsSector.iUnion (X.splinter_sector d z)).compl,
    fun _ ht i hi => Spoke.notch_out _ pos fun b h => ht.2 (Set.mem_iUnion.mpr ⟨(⟨i,hi⟩,b),h⟩)⟩

variable {I : Type} {C : Context} {u : I → ℝ} {X : I → Ribbon}

lemma Skinny.notch (hx : Skinny C u X) {d : I → ℝ} (z : I → ℝ → Bool → ℝ)
    (pos : ∀ i, 0 < d i) (hi : ExpLin u (fun i => (d i)⁻¹)) :
    Skinny C u (fun i => (X i).notch (d i) (z i)) := by
  refine hx.of_shrink (fun _ => shrink_notch ..)
    ((hx.edges.notch (fun i => z i.1 i.2) (fun _ => pos _) (hi.comp Prod.fst)).congr ?_)
  rintro ⟨i,j⟩
  rw [edge,edge,← (shrink_notch ..).leaves]
  split
  · rfl
  · exact le_antisymm (Spoke.notch_le _ _ _) (fun _ _ => Window.nonneg _ _)

end Ribbon
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
