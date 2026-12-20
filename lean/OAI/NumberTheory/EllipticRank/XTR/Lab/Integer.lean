module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Bend

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

section

variable {V : C.Obj} {X Y A : V.Flag} {s : Stage X Y} {f : Stage.Fn}

@[xderive] theorem stage_zfloor (e : s.Eval A f) :
    s.Eval A.zfloor (fun x y => hfloor (f x y)) := e.rescore ..

@[xderive] theorem stage_integral (e : s.Eval A f) :
    s.Two A.Integral (fun x y => ↑(hfloor (f x y)) = f x y) := by
  refine Iff.trans ?_ ((stage_zfloor e).eq_iff e)
  exact ⟨fun h => HX.Obj.Flag.ext (fun t => by rw [Flag.cut_zfloor,h]),
    fun h => h ▸ A.integral_zfloor⟩

@[xderive] theorem stage_ZOn (e : s.Eval A f) (a b) :
    s.Two (A.ZOn a b) (fun x y => ↑(hfloor (f x y)) = f x y ∧ ↑a ≤ f x y ∧ f x y ≤ ↑b) := by
  refine ⟨fun h i k => ⟨(stage_integral e).mp h.integral i k,
    (e.within_iff ..).mp h.within i k⟩, fun h => ?_⟩
  exact ⟨(stage_integral e).mpr (fun i k => (h i k).1),
    (e.within_iff ..).mpr (fun i k => (h i k).2)⟩

end

variable {p : G.R} {X X' Y Y' Z W : E.Ray}

namespace Ray

def Integral (X : E.Ray) := ∀ w, (X w).Integral
/-- Integer scores, radius r. -/
def ZBox (X : E.Ray) (r : ℤˢ) := ∀ w, (X w).ZOn (-r) r
def Whole (p : G.R) (X : E.Ray) := ∃ r : ℤˢ, 0 ≤ r ∧ (r : ℝˢ) ≼ₐ[p.val] 1 ∧ X.ZBox r

variable {r s : ℤˢ}

theorem ZBox.whole (h : X.ZBox r) (n : 0 ≤ r) (m : (r : ℝˢ) ≼ₐ[p.val] 1) :
    X.Whole p := ⟨r,n,m,h⟩

theorem ZBox.mono (h : X.ZBox r) (m : r ≤ s) : X.ZBox s :=
  fun w => (h w).mono (neg_le_neg m) m

theorem ZBox.add (h : X.ZBox r) (k : Y.ZBox s) : (X + Y).ZBox (r+s) := by
  intro w; rw [neg_add]
  exact (h w).add (k w)

theorem ZBox.zero : (0:E.Ray).ZBox 0 := fun _ => by rw [neg_zero]; exact Flag.zOn_zero
theorem ZBox.integral (h : X.ZBox r) : X.Integral := fun w => (h w).integral

theorem Whole.zero : (0:E.Ray).Whole p := ⟨0,le_rfl, by push_cast; trop, .zero⟩

theorem Whole.add (h : X.Whole p) (k : Y.Whole p) : (X + Y).Whole p := by
  obtain ⟨r,n,m,h⟩ := h
  obtain ⟨s,n',m',k⟩ := k
  exact (h.add k).whole (add_nonneg n n') (by push_cast; trop)

theorem Whole.fits (h : X.Whole p) (k : Y.Whole p) :
    ∃ r : ℤˢ, 0 ≤ r ∧ (r : ℝˢ) ≼ₐ[p.val] 1 ∧ X.ZBox r ∧ Y.ZBox r := by
  obtain ⟨r,n,m,h⟩ := h
  obtain ⟨s,n',m',k⟩ := k
  rcases le_total r s with e|e
  · exact ⟨s,n',m',h.mono e,k⟩
  · exact ⟨r,n,m,h,k.mono e⟩

theorem Whole.integral (h : X.Whole p) : X.Integral := h.choose_spec.2.2.integral

theorem ZBox.energy (h : X.ZBox r) (m : G.Mod r) : X.energy ≤ G.res' r m ^ 2 := by
  pilot E; intro w; stage (X w) (X w) [h w]
  push_cast; intros; xtrop

theorem Whole.mild (h : X.Whole p) : X.Mild p := by
  obtain ⟨r,_,m,h⟩ := h
  have b : G.res r ≼ₐ[p] 1 := by rtrop only [m]
  trop only [b, h.energy (by rtrop only [m])]

end Ray

namespace Curve

/-- Through-p moderate inputs have moderate outputs. -/
def Tame (p : G.R) (f : Curve G) :=
  ∀ ⦃x⦄, x ≼ₐ[p.val] (1:ℝˢ) → f x ≼ₐ[p.val] 1

def Whole (f : Curve G) := ∀ x : ℤˢ, ↑(hfloor (f x)) = f x

variable {f : Curve G}

theorem Tame.flip (t : f.Tame p) : f.flip.Tame p :=
  fun x m => by rw [flip_run]; trop only [t (x := -x) (by trop)]

private theorem fb (x : ℝˢ) : ↑(hfloor x) ≤ x ∧ x ≤ ↑(hfloor x) + 1 := by
  standardize; exact ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩

private theorem fill {g : ℝˢ → ℝˢ} (l : Legal g) (m : Monotone g)
    {b : ℝˢ} (n : 0 ≤ b) (mb : b ≼ₐ[p.val] 1) (h : ∀ x, |g x| ≤ b) :
    ∃ (f' : Curve G), f'.Gentle p (2*b) ∧ ∀ x : ℤˢ, f' x = g x := by
  let i (x : ℝˢ) : ℝˢ := hfloor x
  let u x := min (g (i x + 1)) (g (i x) + 2*b*(x-i x))
  have lo (x) : g (i x) ≤ u x :=
    le_min (m (by trop)) (le_add_of_nonneg_right
      (mul_nonneg (by trop) (sub_nonneg.mpr (fb x).1)))
  have hi (x) : u x ≤ g (i x + 1) := min_le_left ..
  have small (x) : u x ≼ₐ[p.val] 1 := by
    trop only [h (i x),h (i x + 1),lo x,hi x,mb]
  have both {x y} (k : x ≤ y) : u x ≤ u y ∧ u y - u x ≤ 2*b*(y-x) := by
    have cases : i y = i x ∨ i x + 1 ≤ i y := by unfold i; xrtrop +cash only [k]
    rcases cases with e|e
    · unfold u
      rw [e]
      xtrop only [k,n]
    refine ⟨(hi x).trans ((m e).trans (lo y)), ?_⟩
    rcases e.eq_or_lt with e|e
    · unfold u
      rw [← e]
      have ex : x ≤ i x+1 := (fb x).2
      xtrop only [h (i x),h (i x+1),n,ex]
    · have e' : 1 ≤ y-x := by unfold i at e; xrtrop +cash only [e]
      xtrop only [h (i x),h (i y + 1),lo x,hi y,n,e']
  let f' : Curve G :=
    ⟨u,fun _ _ e => (both e).1,fun x _ => by rtrop only [small x],by unfold u i; legal⟩
  refine ⟨f',⟨fun k => (both k).2,by trop,small 0⟩,fun x => ?_⟩
  have e : i x = x := by unfold i; standardize; simp
  change u x = g x
  unfold u
  rw [e,sub_self,mul_zero,add_zero,min_eq_right (m (by trop))]

theorem Tame.bound (t : f.Tame p) (r : ℝˢ) (m : r ≼ₐ[p.val] 1) :
    ∃ b : ℤˢ, 0 ≤ b ∧ (b : ℝˢ) ≼ₐ[p.val] 1 ∧ ∀ x, -r ≤ x → x ≤ r → |f x| ≤ b := by
  let q := |f r| + |f (-r)|
  have h : q ≼ₐ[p.val] 1 := by unfold q; trop only [t m,t (x := -r) (by trop)]
  have n : 0 ≤ q := by unfold q; trop
  refine ⟨hfloor q+1, by xrtrop +cash, by push_cast; trop only [h, fb q], ?_⟩
  intro x a b; push_cast
  exact le_trans (show |f x| ≤ q by unfold q; trop only [f.mono a,f.mono b]) (fb q).2

theorem Tame.gentle (t : f.Tame p) (h : X.Whole p) (k : Y.Whole p) :
    ∃ (g : Curve G) (d : ℝˢ), g.Gentle p d ∧ X.bend f = X.bend g ∧
      Y.bend f = Y.bend g ∧ Y.bend f.flip = Y.bend g.flip := by
  obtain ⟨r,_,m,x,y⟩ := h.fits k
  obtain ⟨b,n,bm,e⟩ := t.bound r m
  have nn : (0:ℝˢ) ≤ b := by exact_mod_cast n
  let u z := max (-(b:ℝˢ)) (min (f z) b)
  obtain ⟨g,l,q⟩ := fill (g := u) (by unfold u; legal)
    (fun _ _ h => max_le_max le_rfl (min_le_min (f.mono h) le_rfl))
    nn bm (by intro; unfold u; trop)
  have agree (z : ℤˢ) (a : -(r:ℝˢ) ≤ z) (b : (z:ℝˢ) ≤ r) : f z = g z := by
    rw [q]; unfold u; trop only [e _ a b]
  have eq (Z : E.Ray) (k : Z.ZBox r) : Z.bend f = Z.bend g := by
    pilot E; intro w; stage (Z w) (Z w) [k w]
    push_cast
    rintro z _ _ _ ⟨hz,a,b⟩
    rw [← hz]
    exact agree _ (by rwa [hz]) (by rwa [hz])
  refine ⟨g,_,l,eq _ x,eq _ y,?_⟩
  pilot E; intro w; stage (Y w) (Y w) [y w]
  push_cast
  rintro z _ _ _ ⟨hz,a,b⟩
  rw [flip_run,flip_run,← hz,← hintCast_neg]
  congr 1
  exact agree _ (by push_cast; trop) (by push_cast; trop)

end Curve

namespace Ray
variable {f : Curve G}

theorem Integral.bend (k : f.Whole) (h : X.Integral) : (X.bend f).Integral := by
  intro w; rw [bend_val]; stage (X w) (X w) [h w]
  intro x _ _ _ hx; rw [← hx]; exact k _

theorem Whole.bend (t : f.Tame p) (k : f.Whole) (h : X.Whole p) : (X.bend f).Whole p := by
  have hz := h.integral.bend k
  obtain ⟨r,_,m,h⟩ := h
  obtain ⟨b,n,bm,g⟩ := t.bound _ m
  refine ⟨b,n,bm,fun w => ⟨hz w,?_⟩⟩
  rw [bend_val]
  stage (X w) (X w) [h w]
  push_cast
  rintro x _ _ _ ⟨_,a,b⟩
  exact abs_le.mp (g _ a b)

theorem Near.bendZ (t : f.Tame p) (h : X.Whole p) (k : Y.Whole p) (e : X ≈ᵣ[p] Y) :
    X.bend f ≈ᵣ[p] Y.bend f := by
  obtain ⟨_,_,g,x,y,_⟩ := t.gentle h k
  rw [x,y]; exact e.bend g

end Ray

namespace Bay
variable {F : Bay E p} {f : Curve G} (t : f.Tame p)
include t

theorem Cal.bendZ (h : X.Whole p) (c : F.Cal X) : F.Cal (X.bend f) := by
  obtain ⟨_,_,g,x,_,_⟩ := t.gentle h h; rw [x]; exact c.bend g

theorem Beam.bendZ (h : X.Whole p) (k : X'.Whole p) (b : F.Beam X X') :
    F.Beam (X.bend f) (X'.bend f.flip) := by
  obtain ⟨_,_,g,x,_,y⟩ := t.gentle h k; rw [x,y]; exact b.bend g

theorem Span.bendZ (h : X.Whole p) (b : F.Span X) : F.Span (X.bend f) := by
  obtain ⟨_,_,g,x,_,_⟩ := t.gentle h h; rw [x]; exact b.bend g

end Bay
end OAI.NumberTheory.RankCircuits.XTR.Lab
