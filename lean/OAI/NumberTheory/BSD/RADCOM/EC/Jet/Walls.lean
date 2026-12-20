module
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Direction
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Supported
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Thick
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Lin
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.WidthAPI
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Basic

/-!
# Axis directions and wall cutting

Also provides service WidthKernel.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve.Kernel

open CategoryTheory AG AG.Space AG.Kernel
open scoped Classical

variable {ι : Type} (E : Curve) (A : Type) [CommRing A] [E.Smooth A]
    (a : Color) (c : ι → Color)

/-- The unit direction along axis i, or zero if colors do not match. -/
def dir (i : ι) : (a.curve E).X A ⟶ E.powX A c :=
  Hom.pi fun j => if j = i then E.colorId A (c j) a else 0

theorem dir_additive (i : ι) : (dir E A a c i).Additive :=
  .pi fun j => by split; exact E.colorId_additive ..; exact .zero

variable {E A a c} {b : Color} {i j : ι} {I : OptI A} {v : QRow ι}

theorem dir_axis :
    dir E A a c i ≫ E.axis A c j = if j = i then E.colorId A (c j) a else 0 := rfl

theorem dir_axisAt (hi : c i = a) :
    dir E A a c i ≫ E.axisAt A a c i = 𝟙 _ := by
  subst a
  rw [axisAt_self, dir_axis, ite_eq_left rfl, colorId_self]

theorem dir_axisAt_ne (h : j ≠ i) :
    dir E A a c i ≫ E.axisAt A b c j = 0 := by
  rw [axisAt, ← Category.assoc, dir_axis, ite_eq_right h]
  exact (E.colorId_additive ..).zero_comp

theorem dir_row :
    dir E A a c i ≫ E.row I b c v = E.colorId A (c i) a ≫ E.scalar I b (c i) (v () i) := by
  obtain ⟨s,hs⟩ := v.exists_cols
  rw [E.row_of_cols I b c (hs.mono (Finset.subset_insert i s)), Hom.comp_sum,
      Finset.sum_eq_single_of_mem i (Finset.mem_insert_self ..)]
  · rw [← Category.assoc, dir_axis, ite_eq_left rfl]
  · intro j _ h
    rw [← Category.assoc, dir_axis, ite_eq_right h]
    exact (E.scalar_additive ..).zero_comp

theorem dir_row_one {g : Prop} (hv : v.Integral g (fun _ => a) c) (hi : v () i = 1) :
    dir E A a c i ≫ E.row I a c v = 𝟙 _ := by
  have hc : a = c i := hv.color (show v () i ≠ 0 by rw [hi]; exact one_ne_zero)
  rw [hc, dir_row, hi, scalar_one, colorId_self, Category.id_comp]

theorem dir_row_zero (hi : v () i = 0) :
    dir E A a c i ≫ E.row I b c v = 0 := by
  rw [dir_row, hi, scalar_zero, Hom.comp_zero]

variable {E' : Curve} [E'.Smooth A] {X : Space A} [X.Group]

theorem cartier_direction {d : E.X A ⟶ X} (hd : d.Additive) {u} (hu : Moved d u) : X.Cartier u :=
  (CanCut.direction (i := ()) (t := ∅) (u := fun _ => u) hd hu (by simp)).cartier

theorem Two.direction {d : E.X A ⟶ X} (hd : d.Additive) {u} (hu : Moved d u)
    {d' : E'.X A ⟶ X} (hd' : d'.Additive) {v} (hv : Moved d' v)
    (h : Held d' u) : Two u v :=
  Two.intro (CanCut.direction hd hu (by simp))
    (CanCut.direction hd' hv (by simpa [pair] using h))

section Coordinate

variable [IsLocalRing A]
variable {u : (E.powX A c).Fn} {r : ℕ} {P : (a.curve E).Proj A}

theorem moved_axis (hi : c i = a)
    (hu : Associated u ((E.axisAt A a c i).comap ((a.curve E).zAt P)^r)) :
    Moved (dir E A a c i) u :=
  .of_associated hu (.pow (.zAt_id (E.axisAt_additive ..) (dir_axisAt hi) _) _)

theorem held_axis (h : i ≠ j)
    (hu : Associated u ((E.axisAt A a c i).comap ((a.curve E).zAt P)^r)) :
    Held (dir E A b c j) u :=
  .of_associated hu (.pow (.comap (E.axisAt_additive ..) (dir_axisAt_ne h) (zAt_mem ..)) _)

theorem Two.axis {v : (E.powX A c).Fn} {s : ℕ} {Q : (b.curve E).Proj A}
    (hij : i ≠ j) (hi : c i = a) (hj : c j = b)
    (hu : Associated u ((E.axisAt A a c i).comap ((a.curve E).zAt P)^r))
    (hv : Associated v ((E.axisAt A b c j).comap ((b.curve E).zAt Q)^s)) :
    Two u v :=
  .direction (dir_additive ..) (moved_axis hi hu)
    (dir_additive ..) (moved_axis hj hv) (held_axis hij hu)

/-- Family of axis walls, not necessarily indexed by axes. -/
theorem cuts_axis {J : Type} {u : J → (E.powX A c).Fn} {s : Finset J}
    {i : J → ι} (hinj : Set.InjOn i s)
    (hu : ∀ j ∈ s, ∃ a P, ∃ r : ℕ, c (i j) = a ∧
      Associated (u j) ((E.axisAt A a c (i j)).comap ((a.curve E).zAt P)^r)) :
    Cuts u s := by
  intro j hj t ht hjt _ _
  obtain ⟨a,P,r,hc,h⟩ := hu j hj
  refine CanCut.direction (dir_additive ..) (moved_axis hc h) ?_
  intro k hk
  obtain ⟨b,Q,t,-,h'⟩ := hu k (ht hk)
  refine held_axis (fun he => hjt ?_) h'
  exact hinj (ht hk) hj he ▸ hk

theorem moved_row {g : Prop} (hv : v.Integral g (fun _ => a) c) (hi : v () i = 1)
    (hu : Associated u ((E.row I a c v).comap ((a.curve E).zAt P)^r)) :
    Moved (dir E A a c i) u :=
  .of_associated hu (.pow (.zAt_id (E.row_additive ..) (dir_row_one hv hi) _) _)

theorem held_row (hi : v () i = 0)
    (hu : Associated u ((E.row I a c v).comap ((a.curve E).zAt P)^r)) :
    Held (dir E A b c i) u :=
  .of_associated hu (.pow (.comap (E.row_additive ..) (dir_row_zero hi) (zAt_mem ..)) _)

end Coordinate

/-! ## Two-wall thickening in geometric coordinates -/

omit [X.Group] in
theorem thick_zAt [IsLocalRing A] {f g h : X ⟶ E.X A} {P Q R : E.Proj A}
    {u v w : X.Fn} {r s k : ℕ}
    (hu : Associated u (f.comap (E.zAt P)^r))
    (hv : Associated v (g.comap (E.zAt Q)^s))
    (hw : h.comap (E.zAt R)^k ∣ w)
    (hk : r+s ≤ k)
    (hz : ∀ ⦃S⦄ (x : X S), f x = P.map (algebraMap A S) →
      g x = Q.map (algebraMap A S) → h x = R.map (algebraMap A S))
    {S} (x : X S) (hx : u x = 0) (hx' : v x = 0) :
    w x = 0 := by
  refine zero_pow_dvd hw (thick_two
    (Line.comap_mem _ f (E.zAt_mem P)) (Line.comap_mem _ g (E.zAt_mem Q))
    (Line.comap_mem _ h (E.zAt_mem R)) ?_ hk (nil_of_wall hu hx) (nil_of_wall hv hx'))
  intro S x
  simpa only [Hom.comap_apply, zAt_eq_zero] using hz x

theorem widthKernel [RR] [CubeLaw] [DivLES] : WidthKernel where
  bpf := by
    intro E A _ _ I _ _ _ T L M hT hL hM hs hLs hMs hpos u v x hu hv hb hx
    rw [E.width_sub I hL, E.width_sub I hM]
    exact Supported.bpf (.standard hT hs) (.standard hL hLs) (.standard hM hMs)
      hpos hu hv hb hx
  triangle := by
    intro E A _ _ _ I ι c s T L M hT hL hM hs hLs hMs hpos hLn hMn
      u v x hu hv hx d i j hij _ _ hi hj P Q r t k hk hur hvt hxk
    refine (Two.axis hij hi hj hur hvt).width hT hs hL hLs hM hMs hpos hLn hMn hu hv hx ?_
    intro S
    exact thick_zAt hur hvt hxk hk (fun _ _ h h' => by
      rw [Hom.add_apply, h, h', Proj.map_add])

end OAI.NumberTheory.BSD.RADCOM.Curve.Kernel
