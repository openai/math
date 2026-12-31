module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Round
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserApertureEcho
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Fleet.ApertureClear
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture.Outer.Whole
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Table
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture

open scoped Names

open_stabilization_methods

open scoped Extensions.Matrix

/-!
# Painting in corrections

Suppose we have corrections supported in the diamonds (vanishing on the
clear part at their edge). Copy them periodically in time and space; or
with a twist in time, for complex fields.

Despite the sharp cutoff in the formula, we preserve high regularity.
We keep track of this also jointly with respect to parameters.
-/

@[expose] public section

set_option autoImplicit false

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter
open scoped Topology ContDiff

noncomputable section

open Set Branching.Ultra SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

namespace Paint

open Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Branching.Micro SmoothBranching.Micro

variable {n : ℕ} (f : Fleet n)

/-- Geometry for such corrections. -/
structure Frame : Prop where
  loc : f.LocalOK
  time : f.Framed
  small : f.radI ≤ 1/4

abbrev Tile := ℤ × Λ 3

/-- Translation by time step and lattice. -/
def shift : Tile →+ V 4 where
  toFun d := tx (d.1*f.P) (grid d.2)
  map_zero' := by simp [tx_zero_zero]
  map_add' := by intro a b; simp [grid_add, add_mul, tx_add]

def patch (i : Fin n) : Set (V 4) := f.diamond i (7*f.L)

/-- Open region where we won't make corrections. -/
def safe : Set (V 4) :=
  {x | ∃ k : Λ 3, x - shift f (0,k) ∈ f.clear ∧ ‖sp (x - shift f (0,k))‖ < 2/3}

lemma sp_shift (d) : sp (shift f d) = grid d.2 := sp_tx ..

lemma time_shift (d) : shift f d 0 = d.1*f.P := rfl

lemma shift_step (m) : shift f (m,0) = f.step m :=
  congrArg (tx _) grid_zero

lemma shift_grid (k) : shift f (0,k) = tx 0 (grid k) :=
  congrArg (fun t => tx t _) (by simp)

lemma split_shift (x d) :
    x - shift f d = x - shift f (0,d.2) - f.step d.1 := by
  rw [← shift_step, sub_sub, ← map_add]
  simp

lemma safe_of_visible {x} (h : x ∈ f.clear) (c : sp x ∈ Ha.cube) : x ∈ safe f := by
  refine ⟨0, ?_⟩
  rw [Prod.mk_zero_zero, map_zero, sub_zero]
  exact ⟨h,lt_of_le_of_lt (mem_closedBall_zero_iff.mp c) (by norm_num)⟩

private lemma finite_choice {I : Type*} [Finite I] {p : Hy (I → Prop)}
    (h : Ev (∃ i, p i)) : ∃ i : I, Ev (p i) := by
  by_contra! l
  have e : Ev (∀ i, ¬p i) := eventually_all.mpr fun i => ev_not.mpr (l i)
  obtain ⟨_,⟨i,hi⟩,g⟩ := (h.and e).exists_point
  exact g i hi

namespace Frame

variable {f} (g : Frame f) {i j : Fin n} {d e : Tile} {x : V 4}
include g

lemma patch_max (i) : patch f i ⊆ f.diamond i f.maxT :=
  f.diamond_mono _ g.loc.seven_lt_maxT.le

lemma slim (h : x ∈ patch f i) : ‖sp x‖ < 1/4 :=
  (norm_le_rad _).trans_lt
    (lt_of_lt_of_le (g.loc.diamond_subset _ (g.patch_max _ h)) g.small)

lemma patch_open (i) : IsOpen (patch f i) :=
  g.loc.diamond_open _ g.loc.seven_lt_maxT.le

lemma safe_open : IsOpen (safe f) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨k,h,l⟩
  have c := (continuous_id'.sub (continuous_const (y := shift f (0,k)))).tendsto x
  filter_upwards [c.eventually (g.loc.clear_open.eventually_mem h),
    ((continuous_sp.norm.tendsto _).comp c).eventually (gt_mem_nhds l)]
    with y h l
  exact ⟨k,h,l⟩

private lemma unique_grid (h : x - shift f d ∈ patch f i) (l : ‖sp (x - shift f e)‖ < 2/3) :
    d.2 = e.2 := by
  by_contra ne
  have lt : ‖sp (x - shift f e) - sp (x - shift f d)‖ < 1 :=
    (norm_sub_le ..).trans_lt ((add_lt_add l (g.slim h)).trans (by norm_num))
  rw [sp_sub, sp_sub, sp_shift, sp_shift, sub_sub_sub_cancel_left, ← grid_sub] at lt
  exact lt.not_ge (one_le_norm_grid (sub_ne_zero.mpr ne))

private lemma unique (h : x - shift f d ∈ patch f i) (l : x - shift f e ∈ patch f j) :
    i = j ∧ d = e := by
  have he := g.unique_grid h ((g.slim l).trans (by norm_num))
  rw [split_shift, he] at h
  rw [split_shift] at l
  have p := g.loc.diamond_unique (g.patch_max _ h) (g.patch_max _ l)
  exact ⟨p.1, Prod.ext p.2 he⟩

lemma clear_of_safe (h : x - shift f d ∈ patch f i) (l : x ∈ safe f) :
    x - shift f d ∈ f.clear := by
  obtain ⟨k,c,l⟩ := l
  have hk : d.2 = k := g.unique_grid h l
  rw [split_shift, hk, sub_eq_add_neg _ (f.step _), ← f.step_neg, f.add_step_mem_clear]
  exact c

lemma cover (x) : x ∈ safe f ∨ ∃ i d, x - shift f d ∈ patch f i := by
  obtain ⟨k,l⟩ := exists_norm_add_grid_le (sp x)
  rcases g.loc.clear_cover (x - shift f (0,-k)) with c | ⟨i,m,h⟩
  · refine .inl ⟨-k,c,?_⟩
    simp only [sp_sub, sp_shift, grid_neg, sub_neg_eq_add]
    exact l.trans_lt (by norm_num)
  · exact .inr ⟨i,(m,-k), by rwa [split_shift]⟩

lemma cover_ev (x : Hy (V 4)) : Ev (x ∈ safe f) ∨
    ∃ i : Fin n, ∃ d : Hy Tile, Ev (x - shift f d ∈ patch f i) := by
  have h : Ev (x ∈ safe f ∨ ∃ i d, x - shift f d ∈ patch f i) :=
    .of_forall (g.cover x)
  rcases ev_or.mp h with h | h
  · exact .inl h
  right
  obtain ⟨i,h⟩ := finite_choice h
  exact ⟨i, ev_exists.mp h⟩

lemma tile_short {x : Hy (V 4)} {d : Hy Tile}
    (h : Ev (x - shift f d ∈ patch f i))
    {M : ℝ} (hx : Ev (|x 0| ≤ M)) :
    ∃ m : ℤ, Ev (d.1 = m) := by
  obtain ⟨N,b⟩ := exists_int_gt ((M + f.P) / f.P)
  rw [div_lt_iff₀ g.loc.P_pos] at b
  have h' : Ev (∃ m : Set.Icc (-N) N, d.1 = m.1) := by
    filter_upwards [h,hx] with _ h hx
    have t := g.time.diamond_time (g.patch_max _ h)
    rw [Pi.sub_apply, time_shift] at t
    obtain ⟨a,c⟩ := abs_le.mp hx
    obtain ⟨t,t'⟩ := t
    refine ⟨⟨d.1, ?_, ?_⟩,rfl⟩
    · exact_mod_cast (show -(N : ℝ) ≤ d.1 from (mul_le_mul_iff_left₀ g.loc.P_pos).mp
        (by linarith only [b,t',a]))
    · exact_mod_cast (show (d.1 : ℝ) ≤ N from (mul_le_mul_iff_left₀ g.loc.P_pos).mp
        (by linarith only [b,t,c,g.loc.P_pos]))
  obtain ⟨m,hm⟩ := finite_choice h'
  exact ⟨_,hm⟩

end Frame

/-! ## Piecewise fields -/

variable {E : Type*}

abbrev Ink (n : ℕ) (E : Type*) := Fin n → V 4 → E

def Hit (x : V 4) (a : Fin n × Tile) : Prop :=
  x - shift f a.2 ∈ patch f a.1

section

variable [Zero E]

open Classical in
/-- Paint patches. Each patch receives the ink corresponding to its
echo number. -/
def paint (u : ℤ → Ink n E) (x : V 4) : E :=
  if h : ∃ a, Hit f x a then
    u h.choose.2.1 h.choose.1 (x - shift f h.choose.2)
  else 0

/-- Vanishes on the clear collar. -/
def Wash (v : Ink n E) : Prop :=
  ∀ i, ∀ x ∈ patch f i, x ∈ f.clear → v i x = 0

namespace Frame

variable {f} (g : Frame f) {i : Fin n} {d : Tile} {x : V 4}
include g

lemma paint_patch (u : ℤ → Ink n E) (h : x - shift f d ∈ patch f i) :
    paint f u x = u d.1 i (x - shift f d) := by
  have l : ∃ a, Hit f x a := ⟨(i,d),h⟩
  obtain ⟨p,q⟩ := g.unique l.choose_spec h
  rw [paint, dite_eq_left l, p,q]

lemma paint_central (u : ℤ → Ink n E) (h : x ∈ patch f i) :
    paint f u x = u 0 i x := by
  simpa using g.paint_patch u (x := x) (d := 0) (by simpa using h)

lemma paint_safe {u : ℤ → Ink n E} (w : ∀ k, Wash f (u k)) (l : x ∈ safe f) :
    paint f u x = 0 := by
  unfold paint
  split
  · rename_i h
    exact w _ _ _ h.choose_spec (g.clear_of_safe h.choose_spec l)
  · rfl

lemma paint_shift (u v : ℤ → Ink n E) (e : Tile) (x : V 4)
    (hu : ∀ m, u (m + e.1) = v m) :
    paint f u (x + shift f e) = paint f v x := by
  by_cases h : ∃ a, Hit f x a
  · obtain ⟨⟨i,d⟩,h⟩ := h
    change x - shift f d ∈ patch f i at h
    have l : (x + shift f e) - shift f (d+e) ∈ patch f i := by
      rwa [map_add, add_sub_add_right_eq_sub]
    rw [g.paint_patch _ h, g.paint_patch _ l, map_add, add_sub_add_right_eq_sub,
      Prod.fst_add, hu]
  · have l : ¬ ∃ a, Hit f (x + shift f e) a := by
      rintro ⟨⟨i,d⟩,hm⟩
      apply h
      refine ⟨(i,d-e),?_⟩
      change x - shift f (d-e) ∈ patch f i
      rwa [map_sub, sub_sub_eq_add_sub]
    rw [paint, dite_eq_right l, paint, dite_eq_right h]

lemma paint_per (u : ℤ → Ink n E) : (Ground.curry (paint f u)).Per univ := by
  intro t _ x k
  simpa [Ground.curry, shift_grid, ← tx_add] using
    g.paint_shift u u (0,k) (tx t x) (by simp)

lemma paint_time (u v : ℤ → Ink n E) (hu : ∀ m, u (m + 1) = v m) (t : ℝ) :
    Ground.curry (paint f u) (t + f.P) = Ground.curry (paint f v) t := by
  funext x
  simpa [Ground.curry, shift_step, Fleet.step, ← tx_add] using
    g.paint_shift u v (1,0) (tx t x) hu

end Frame

/-- Periodic correction. -/
def plain (u : Ink n E) : Ground E :=
  Ground.curry (paint f fun _ => u)

lemma plain_eq (u : Ink n E) :
    (plain f u).uncurry = paint f fun _ => u := Ground.uncurry_curry _

lemma Frame.plain_central {f} (g : Frame f) (u : Ink n E)
    {i x} (h : x ∈ patch f i) : (plain f u).uncurry x = u i x := by
  rw [plain_eq]
  exact g.paint_central _ h

lemma Frame.plain_safe {f} (g : Frame f) {u : Ink n E} {x}
    (w : Wash f u) (h : x ∈ safe f) : (plain f u).uncurry x = 0 := by
  rw [plain_eq]
  exact g.paint_safe (fun _ => w) h

lemma Frame.plain_per {f} (g : Frame f) (u : Ink n E) :
    (plain f u).Per univ := g.paint_per _

lemma Frame.plain_time {f} (g : Frame f) (u : Ink n E) :
    Function.Periodic (plain f u) f.P := g.paint_time _ _ (fun _ => rfl)

end

section
variable [AddCommGroup E] [Module ℝ E]

/-- Twisted correction. -/
def tint (z : ℂ) (u : Cx (Ink n E)) : Cx (Ground E) := Cx.ofLinear
  { toFun w := Ground.curry (paint f fun m => u (w * z^m))
    map_add' a b := by
      funext t x
      simp only [Pi.add_apply, Ground.curry, paint]
      split
      · rw [add_mul, map_add]; rfl
      · rw [add_zero]
    map_smul' a w := by
      funext t x
      simp only [RingHom.id_apply, Pi.smul_apply, Ground.curry, paint]
      split
      · rw [smul_mul_assoc, map_smul]; rfl
      · rw [smul_zero] }

lemma tint_eq (z : ℂ) (u : Cx (Ink n E)) (w : ℂ) :
    (tint f z u w).uncurry = paint f fun m => u (w * z^m) :=
  Ground.uncurry_curry (paint f fun m => u (w * z^m))

namespace Frame

variable {f} (g : Frame f) {z : ℂ}
include g

lemma tint_central (u : Cx (Ink n E)) (w : ℂ) {i x} (h : x ∈ patch f i) :
    (tint f z u w).uncurry x = u w i x := by
  rw [tint_eq, g.paint_central _ h, zpow_zero, mul_one]

lemma tint_safe {u : Cx (Ink n E)} (hu : ∀ w, Wash f (u w)) (w : ℂ) {x} (h : x ∈ safe f) :
    (tint f z u w).uncurry x = 0 := by
  rw [tint_eq]; exact g.paint_safe (fun _ => hu _) h

lemma tint_per (u : Cx (Ink n E)) (w : ℂ) : (tint f z u w).Per univ :=
  g.paint_per (fun m => u (w * z^m))

lemma tint_time (u : Cx (Ink n E)) (hz : z ≠ 0) (w : ℂ) (t : ℝ) :
    tint f z u w (t + f.P) = tint f z u (w*z) t :=
  g.paint_time (fun m => u (w * z^m)) (fun m => u (w*z * z^m))
    (fun m => by rw [add_comm m, zpow_add₀ hz, zpow_one, mul_assoc]) t

end Frame
end

/-! ## Jet estimates, including negligible ones -/

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} {k : ℕ}
variable {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Coat (R : Hy ℝ → Hy ℝ → Prop) (k : ℕ) (u : Hy (X → E)) (x : Hy X) : Prop where
  cd : Ev (ContDiffAt ℝ k u x)
  bound : R (jnorm k u x) 1

namespace Coat

variable {x y : Hy X} {u v : Hy (X → E)}

lemma big (h : JetAt b k 1 u x) : Coat b.Bound k u x := ⟨h.cd,h.bound⟩

lemma little {s : Scale} (h : Far.FadesAt s u x) : Coat s.poly.Little k u x :=
  ⟨(h k).1,(h k).2.little⟩

variable [rel : GRel R b]
include rel

lemma jet (h : Coat R k u x) : JetAt b k 1 u x :=
  ⟨h.cd,GRel.bound h.bound⟩

lemma via {a : Hy ℝ} (l : R a 1) (h : JetAt b k a u x) : Coat R k u x :=
  ⟨h.cd,GRel.pre h.bound l⟩

omit rel in
private lemma exact_jet (b : Budget) (h : Coat R k u x) : JetAt b k (jnorm k u x) u x :=
  ⟨h.cd,.rfl⟩

lemma zero : Coat R k (fun _ => 0 : Hy (X → E)) x := via GRel.zero .zero

lemma congr (h : Coat R k u x) (e : Ev (v =ᶠ[𝓝 x] u)) : Coat R k v x :=
  via h.bound ((h.exact_jet b).congr e)

lemma slide (h : Coat R k u y) {d : Hy X} (e : Ev (x - d = y))
    (l : Ev (v =ᶠ[𝓝 x] fun z => u (z-d))) : Coat R k v x :=
  via h.bound ((h.exact_jet b).slide e l)

lemma lower (h : Coat R k u x) {m : ℕ} (hm : m ≤ k) : Coat R m u x :=
  via h.bound ((h.exact_jet b).of_le (.of_forall hm))

lemma smul {c : Hy ℝ} (h : Coat R k u x) (hc : c ≲ 1) :
    Coat R k (fun z => c • u z) x :=
  via h.bound (by simpa only [one_mul] using
    (h.exact_jet b).const_smul (b.of_bound hc))

omit rel in
private lemma joint (b : Budget) (h : Coat R k u x) (l : Coat R k v x) :
    ∃ a : Hy ℝ, R a 1 ∧ JetAt b k a u x ∧ JetAt b k a v x := by
  rcases bound_total (jnorm k u x) (jnorm k v x) with c | c
  · exact ⟨_, l.bound, ⟨h.cd,b.of_bound c⟩, l.exact_jet b⟩
  · exact ⟨_, h.bound, h.exact_jet b, l.cd,b.of_bound c⟩

lemma add (h : Coat R k u x) (l : Coat R k v x) :
    Coat R k (fun z => u z + v z) x :=
  let ⟨_,a,m,n⟩ := joint b h l
  via a (m.add n)

lemma sub (h : Coat R k u x) (l : Coat R k v x) :
    Coat R k (fun z => u z - v z) x :=
  let ⟨_,a,m,n⟩ := joint b h l
  via a (m.sub n)

lemma slice {p : Hy P} {a : Hy (P × X → E)} (h : Coat R k a (p,x)) :
    Coat R k (fun z => a (p,z)) x := by
  refine via h.bound ((h.exact_jet b).comp_centered
    (f := fun z => (p,z)) ?_ (.const _))
  have y : JetAt b k 1 (fun z => z-x) x :=
    (JetAt.id (x := (0 : Hy X)) (by simpa using b.of_bound (Bound.const 0))).slide
      (v := x) (.of_forall (sub_self _)) (.of_forall (.of_forall fun _ => rfl))
  refine (JetAt.zero.prodMk y).congr ?_
  exact .of_forall (.of_forall fun _ => Prod.ext (sub_self _) rfl)

variable {w : Hy (Ground E)}

lemma iso {T : Set ℝ} (s : Ground.Span T)
    (h : ∀ x : Hy (V 4), Ev (x 0 ∈ T) → Coat R k w.uncurry x) :
    GBound R (Ground.Iso k T) w 1 := by
  have hc : Ev (∀ x : V 4, x 0 ∈ T → ContDiffAt ℝ k w.uncurry x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => (h x hx).cd
  obtain ⟨c,small,pos,bound⟩ := GRel.uniform (fun x : V 4 => x 0 ∈ T)
    (jnorm k w.uncurry) (fun _ => 1) (fun x hx => (h x hx).bound)
  refine ⟨c,?_,small⟩
  filter_upwards [hc,pos,bound] with _ hc pos bound
  have cl : w.Class k T := fun t ht x => hc _ ht
  exact (Ground.Iso_jnorm_iff s cl).mpr
    ⟨pos.le, fun x hx => (le_abs_self _).trans
      (by simpa only [abs_one, mul_one] using bound x hx)⟩

lemma iso_univ (h : ∀ x : Hy (V 4), Coat R k w.uncurry x) :
    GBound R (Ground.Iso k univ) w 1 :=
  iso .univ fun x _ => h x

lemma iso_stint (h : ∀ x : Hy (V 4), (∃ M : ℝ, Ev (|x 0| ≤ M)) → Coat R k w.uncurry x)
    (M : ℝ) : GBound R (Ground.Iso k (Icc (-M) M)) w 1 := by
  have pos : 0 < max M 1 := zero_lt_one.trans_le (le_max_right ..)
  exact (iso (.Icc ((neg_lt_zero.mpr pos).trans pos))
    (fun x hx => h x ⟨_,hx.mono fun l => abs_le.mpr l⟩)).map
    (.of_forall fun _ hy => Ground.Iso_mono hy
      (Icc_subset_Icc (neg_le_neg (le_max_left ..)) (le_max_left ..)))

end Coat

/-! ## Estimates for the corrections -/

namespace Frame

variable {f} (g : Frame f) [rel : GRel R b]
include g rel

lemma plain_joint {u : Hy (P → Ink n E)} {p : Hy P}
    (wash : Ev (∀ᶠ q in 𝓝 p, Wash f (u q)))
    (h : ∀ i, ∀ x : Hy (V 4), Ev (x ∈ patch f i) →
      Coat R k (fun (q,y) => u q i y) (p,x))
    (x : Hy (V 4)) :
    Coat R k (fun (q,y) => (plain f (u q)).uncurry y) (p,x) := by
  rcases g.cover_ev x with l | ⟨i,d,l⟩
  · apply Coat.zero.congr
    filter_upwards [wash,l] with _ w l
    filter_upwards [(continuous_fst.tendsto (p,x)).eventually w,
      (continuous_snd.tendsto (p,x)).eventually (g.safe_open.eventually_mem l)]
      with _ w l
    exact g.plain_safe w l
  · refine (h i _ l).slide (d := (0,shift f d))
      (.of_forall (Prod.ext (sub_zero _) rfl)) ?_
    filter_upwards [l] with _ l
    filter_upwards [((continuous_snd.sub continuous_const).tendsto (p,x)).eventually
      ((g.patch_open i).eventually_mem l)] with ⟨q,y⟩ hy
    change (plain f (u q)).uncurry y = u (q - 0) i _
    rw [plain_eq, g.paint_patch _ hy, sub_zero]
    rfl

variable {u : Hy (Cx (Ink n E))} {z w : Hy ℂ}

lemma tint_coat (hwash : Ev (∀ v, Wash f (u v)))
    (h : ∀ v : Hy ℂ, ‖v‖ ≲ 1 → ∀ i, ∀ x : Hy (V 4), Ev (x ∈ patch f i) →
      Coat R k (u v i) x)
    (hw : ‖w‖ ≲ 1)
    {x : Hy (V 4)}
    (hz : Ev (‖z‖ = 1) ∨
      ((∀ m : ℤ, ‖z^m‖ ≲ 1) ∧ ∃ M : ℝ, Ev (|x 0| ≤ M))) :
    Coat R k (tint f z u w).uncurry x := by
  rcases g.cover_ev x with l | ⟨i,d,l⟩
  · apply Coat.zero.congr
    filter_upwards [hwash,l] with _ hw l
    exact (g.safe_open.eventually_mem l).mono fun _ hy => g.tint_safe hw w hy
  have bnd : ‖z^d.1‖ ≲ 1 := by
    rcases hz with unit | ⟨pow,_,hx⟩
    · apply Bound.of_ev_eq
      filter_upwards [unit] with _ e
      rw [norm_zpow,e,one_zpow]
    obtain ⟨m,p⟩ := g.tile_short l hx
    refine Bound.trans (Bound.of_ev_eq ?_) (pow m)
    filter_upwards [p] with _ e
    rw [e]
  have hv : ‖w*z^d.1‖ ≲ 1 := by
    simpa only [norm_mul, mul_one] using hw.mul bnd
  refine (h _ hv i _ l).slide (.of_forall rfl) ?_
  filter_upwards [l] with _ l
  filter_upwards [((continuous_id'.sub continuous_const).tendsto x).eventually
    ((g.patch_open i).eventually_mem l)] with y hy
  rw [tint_eq, g.paint_patch _ hy]

omit rel in
/-- Regularity even with unbounded growth in time. -/
lemma tint_regular (hwash : Ev (∀ v, Wash f (u v)))
    (h : ∀ v : Hy ℂ, ‖v‖ ≲ 1 → ∀ i, ∀ x : Hy (V 4), Ev (x ∈ patch f i) →
      Coat R k (u v i) x) :
    Ev ((tint f z u w).Class k univ) := by
  have all (v : ℂ) : Ev (∀ i, ∀ x ∈ patch f i, ContDiffAt ℝ k (u v i) x) :=
    eventually_all.mpr fun i => ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      (h v (.const _) i x hx).cd
  filter_upwards [hwash, all 1, all (-Complex.I)] with _ wash h₁ h₂
  have cd (x : V 4) : ContDiffAt ℝ k (tint f z u w).uncurry x := by
    rcases g.cover x with l | ⟨i,d,l⟩
    · exact contDiffAt_const.congr_of_eventuallyEq
        ((g.safe_open.eventually_mem l).mono fun _ hy => g.tint_safe wash w hy)
    have ha (v : ℂ) : ContDiffAt ℝ k (u v i) (x - shift f d) := by
      rw [u.formula v]
      exact (contDiffAt_const.smul (h₁ i _ l)).sub (contDiffAt_const.smul (h₂ i _ l))
    refine ((ha (w * z^d.1)).comp x (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq ?_
    filter_upwards [((continuous_id'.sub continuous_const).tendsto x).eventually
      ((g.patch_open i).eventually_mem l)] with y hy
    rw [tint_eq, g.paint_patch _ hy]
    rfl
  exact fun _ _ _ => cd _

end Frame

end Paint

end

end

/-!
# Interior solutions to be glued

Local solutions (approximate to all powers) after interior evaluation.
To merge these with the exterior we will overwrite both fields and their
defects. This interface separates that overwriting from the specifics of
evaluation.
-/

@[expose] public section

set_option autoImplicit false

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter
open scoped Topology ContDiff

noncomputable section

open Set Branching.Ultra SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

open Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Branching.WJ SmoothBranching.WJ

open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-- Wave operator with pointwise parameters. -/
def op (p : V 4 → Reduced.Param) (u : MeanFn) : MeanFn :=
  fun x => Reduced.form.resid (p x, j2 u x)

/-- Linearization at the same parameters. -/
def dop (p : V 4 → Reduced.Param) (u v : MeanFn) : MeanFn :=
  fun x => fderiv ℝ Reduced.form.resid (p x, j2 u x) (0, j2 v x)

variable [Base] [Keys]

abbrev Jar (e : Cal.Env) := Paint.Ink (Base.count e) (Ten ℝ)

/-- The collections over sites of interior solutions, and their
sources encoding the residual defects. -/
class Color where
  u (e : Cal.Env) : Hy (Cue e → Jar e)
  s (e : Cal.Env) : Hy (Cue e → Jar e)
  du {e} (r : Request e) : Hy (Cx (Jar e))
  ds {e} (r : Request e) : Hy (Cx (Jar e))

namespace Color

open Outer (path patch Due response)
open Ray.Layout (fleet)
open Paint (Coat)

variable [Plan] [Layout] [Outer] [Color] {e : Cal.Env}

/-- Interior control at one parameter point. -/
structure Wet (p : Hy (Cue e)) : Prop where
  field (i) (x : Hy (V 4)) (hx : Ev (x ∈ patch e i)) :
    Coat pulse.poly.Bound (order e.θ + 20) (fun (q,y) => u e q i y) (p,x)
  source (i) (x : Hy (V 4)) (hx : Ev (x ∈ patch e i)) :
    Coat pulse.poly.Little (order e.θ + 20) (fun (q,y) => s e q i y) (p,x)
  close (i) (x : Hy (V 4)) (hx : Ev (x ∈ patch e i)) :
    ‖u e p i x - (key e).base x‖ ≺ 1
  good : Ev (∀ i, ∀ x ∈ patch e i, Reduced.Good (u e p i x))
  eqn : Ev (∀ i, EqOn (op (key e).param (u e p i)) (s e p i) (patch e i))
  align : Ev (∀ i, EqOn (u e p i) (path e p).u.uncurry (patch e i ∩ (fleet e).clear))

structure Tint (r : Request e) : Prop where
  field (w : Hy ℂ) (hw : ‖w‖ ≲ 1) (i) (x : Hy (V 4)) (hx : Ev (x ∈ patch e i)) :
    Coat pulse.poly.Bound (order e.θ) (du r w i) x
  source (w : Hy ℂ) (hw : ‖w‖ ≲ 1) (i) (x : Hy (V 4)) (hx : Ev (x ∈ patch e i)) :
    Coat pulse.poly.Little (order e.θ) (ds r w i) x
  eqn : Ev (∀ w i, EqOn (dop (key e).param (u e r.point i) (du r w i))
    (ds r w i + pulse.a ^ 4 • (r.force w).uncurry) (patch e i))
  align : Ev (∀ w i, EqOn (du r w i) (response r w).u.uncurry
    (patch e i ∩ (fleet e).clear))

variable [Album.Base]

structure Sample (e : Cal.Env) : Prop where
  wet (p : Hy (Cue e)) (hp : Ev (‖p‖ < 6)) : Wet p
  origin : Ev (∀ i, EqOn (u e 0 i) (key e).base (patch e i))
  tint (r : Request e) (hr : Due r) : Tint r

class API [Requested] : Prop where
  sample {e : Cal.Env} (he : Requested.valid e) : Sample e

/-- The gluing overwrites exactly on these patches. -/
class Line [Data] [Requested] : Prop where
  patchwise {e : Cal.Env} (he : Requested.valid e) (p : Hy (Cue e))
    (hp : Ev (‖p‖ < 6)) :
    Ev (∀ i,
      EqOn ((band e).fn p).u.uncurry (u e p i) (patch e i) ∧
      EqOn ((Base.show0 e).scene.env ((band e).fn p).u).uncurry
        (key e).param (patch e i))

end Color

end

end

/-!
# Locality for overwriting

We merge exterior and interior solutions, overwriting the former on
patches strictly inside the wedge. The wave operator includes nonlocal
terms. The patches, however, are clear of sensors and senders. Thus we
can glue: we have ordinary local behavior on patches and unchanged
nonlocal data on the exterior. We detail the pointwise identities to
be used in the gluing, including those for variations.

We also need to glue on every echo of a patch, so we record behavior
under time shifts.
-/

@[expose] public section

set_option autoImplicit false

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter
open scoped Topology ContDiff

noncomputable section

open Set Branching.Ultra SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

open Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Branching.WJ SmoothBranching.WJ

open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

namespace Locality

abbrev Field := Ground (Ten ℝ)
abbrev Wired := Ground Reduced.Param

private def applyLin (p d : Reduced.Param) (j k : Jet2 (Ten ℝ)) : Ten ℝ :=
  fderiv ℝ Reduced.form.resid (p,j) (d,k)

variable {θ : Turf}

def env (τ : Take θ) (b : Band θ) : Wired :=
  τ.scene.env b.u

def denv (τ : Take θ) (b c : Band θ) : Wired :=
  τ.scene.denv b.u c.u

def param (τ : Take θ) : V 4 → Reduced.Param :=
  (τ.scene.env τ.u).uncurry

def res (τ : Take θ) (b : Band θ) : MeanFn :=
  (b.take τ).F.uncurry

/-- Variation of the residual; includes the actuator perturbation. -/
def dres (τ : Take θ) (b c : Band θ) (a : ℝ) (m : Wired) : MeanFn :=
  ((b.take τ).dF c.u + a • (b.take τ).extra m).uncurry

structure SetUp (τ : Take θ) : Prop where
  off : τ.k = 0
  shrink : τ.scene = τ.setup.shrink
  periodic : τ.scene.Periodic τ.P

namespace SetUp

variable {τ : Take θ} (g : SetUp τ) {b b' c c' : Band θ} {x : V 4}
include g

private lemma F (b : Band θ) :
    (b.take τ).F = τ.scene.F b.u := by
  change _ + τ.damp.op τ.k _ = _
  rw [g.off, He.Damp.op_off, add_zero]
  rfl

private lemma dF (b c : Band θ) :
    (b.take τ).dF c.u = τ.scene.dF b.u c.u := by
  change _ + τ.damp.op τ.k _ = _
  rw [g.off, He.Damp.op_off, add_zero]
  rfl

private lemma read (b : Band θ) (x : V 4) : res τ b x =
    Reduced.form.resid ((env τ b).uncurry x, j2 b.u.uncurry x) := by
  rw [res, g.F, ← Ground.uncurry_j2]
  simp only [env, Ground.uncurry_apply]
  rfl

private lemma read_lin (b c : Band θ) (a : ℝ) (m : Wired) (x : V 4) :
    dres τ b c a m x =
    applyLin ((env τ b).uncurry x) ((denv τ b c).uncurry x)
      (j2 b.u.uncurry x) (j2 c.u.uncurry x) +
    a • applyLin ((env τ b).uncurry x) (m.uncurry x) (j2 b.u.uncurry x) 0 := by
  rw [dres, g.dF, ← Ground.uncurry_j2, ← Ground.uncurry_j2]
  simp only [applyLin, env, denv, Ground.uncurry_apply]
  rfl

variable {U : Set (V 4)} {a : ℝ} {m : Wired}

private lemma probe_germ (ho : IsOpen U) (hu : τ.setup.locus ⊆ U)
    (hb : EqOn b.u.uncurry b'.u.uncurry U) (n : ℤ) :
    EqOn b.u.j1.uncurry b'.u.j1.uncurry (τ.scene.probe n) := by
  rw [g.shrink, Ground.uncurry_j1, Ground.uncurry_j1]
  intro x hx
  have hs := hx.2
  rw [τ.setup.shrink_sensors] at hs
  exact j1_congr (hb.eventuallyEq_of_mem (ho.mem_nhds (hu (τ.setup.sensors_subset hs))))

lemma env_congr (ho : IsOpen U) (hu : τ.setup.locus ⊆ U)
    (hb : EqOn b.u.uncurry b'.u.uncurry U) : env τ b = env τ b' := by
  have he : Ha.orthodox.signals τ.scene b.u = Ha.orthodox.signals τ.scene b'.u :=
    Ha.Signals.at_ext fun n => Ha.orthodox.signals_congr (g.probe_germ ho hu hb n)
  exact congrArg (fun v => τ.scene.envBase + τ.scene.act v) he

lemma denv_congr (ho : IsOpen U) (hu : τ.setup.locus ⊆ U)
    (hb : EqOn b.u.uncurry b'.u.uncurry U) (hc : EqOn c.u.uncurry c'.u.uncurry U) :
    denv τ b c = denv τ b' c' := by
  have he : Ha.orthodox.dsignalsξ τ.scene b.u c.u 0 =
      Ha.orthodox.dsignalsξ τ.scene b'.u c'.u 0 :=
    Ha.Signals.at_ext fun n => Ha.orthodox.dsignalsξ_congr
      (g.probe_germ ho hu hb n) (g.probe_germ ho hu hc n) rfl
  exact congrArg τ.scene.act he

lemma res_congr (ho : IsOpen U) (hu : τ.setup.locus ⊆ U)
    (hb : EqOn b.u.uncurry b'.u.uncurry U) :
    EqOn (res τ b) (res τ b') U := by
  intro x hx
  rw [g.read, g.read, g.env_congr ho hu hb,
    j2_congr (hb.eventuallyEq_of_mem (ho.mem_nhds hx))]

lemma dres_congr (ho : IsOpen U) (hu : τ.setup.locus ⊆ U)
    (hb : EqOn b.u.uncurry b'.u.uncurry U) (hc : EqOn c.u.uncurry c'.u.uncurry U) :
    EqOn (dres τ b c a m) (dres τ b' c' a m) U := by
  intro x hx
  rw [g.read_lin, g.read_lin, g.env_congr ho hu hb, g.denv_congr ho hu hb hc,
    j2_congr (hb.eventuallyEq_of_mem (ho.mem_nhds hx)),
    j2_congr (hc.eventuallyEq_of_mem (ho.mem_nhds hx))]

private lemma send (hx : x ∉ τ.setup.locus) : x ∉ τ.scene.senders := by
  rw [g.shrink, τ.setup.shrink_senders]
  exact fun h => hx (τ.setup.senders_subset h)

lemma env_free (hx : sp x ∈ Ha.cube) (hs : x ∉ τ.setup.locus) :
    (env τ b).uncurry x = param τ x :=
  ((Ha.orthodox.env_outside b.u hx (g.send hs)).trans
    (Ha.orthodox.env_outside τ.u hx (g.send hs)).symm).eq_of_nhds

private lemma denv_free (hx : sp x ∈ Ha.cube) (hs : x ∉ τ.setup.locus) :
    (denv τ b c).uncurry x = 0 :=
  (Ha.eventually_zero_of_notMem_footprint hx fun h => g.send hs
    (Ha.orthodox.denvξ_subset τ.scene b.u c.u 0 h)).eq_of_nhds

variable {u v : MeanFn}

lemma res_free (hx : sp x ∈ Ha.cube) (hs : x ∉ τ.setup.locus)
    (hb : b.u.uncurry =ᶠ[𝓝 x] u) :
    res τ b x = op (param τ) u x := by
  rw [g.read, g.env_free hx hs, j2_congr hb]
  rfl

lemma dres_free (hx : sp x ∈ Ha.cube) (hs : x ∉ τ.setup.locus)
    (hm : Ha.footprint m ⊆ τ.setup.locus)
    (hb : b.u.uncurry =ᶠ[𝓝 x] u) (hc : c.u.uncurry =ᶠ[𝓝 x] v) :
    dres τ b c a m x = dop (param τ) u v x := by
  have e : m.uncurry x = 0 :=
    (Ha.eventually_zero_of_notMem_footprint hx fun h => hs (hm h)).eq_of_nhds
  have z (p j) : applyLin p 0 j 0 = 0 := by
    unfold applyLin
    exact ContinuousLinearMap.map_zero _
  rewrite [g.read_lin, g.env_free hx hs, g.denv_free hx hs, e, z, smul_zero, add_zero,
    j2_congr hb, j2_congr hc]
  rfl

end SetUp

def step (τ : Take θ) (k : ℤ) : V 4 := tx (k*τ.P) 0

variable {τ : Take θ} {x : V 4} {k : ℤ}

section
variable {E : Type*}

private lemma at_step (τ : Take θ) (f : Ground E) (x : V 4) (k : ℤ) :
    f.uncurry (x + step τ k) = f (x 0 + k*τ.P) (sp x) := by
  rw [Ground.uncurry_apply, sp_add, step, sp_tx, add_zero]
  rfl

lemma periodic_step {f : Ground E} (hf : Function.Periodic f τ.P) (x : V 4) (k : ℤ) :
    f.uncurry (x + step τ k) = f.uncurry x := by
  rw [at_step, hf.int_mul]
  rfl

/-- Twist in time on a family indexed by probes. -/
def Spin (τ : Take θ) (z : ℂ) (f : ℂ → Ground E) : Prop :=
  ∀ w t, f w (t + τ.P) = f (w*z) t

variable {f : ℂ → Ground E} {z : ℂ}

private lemma twist_at (hz : z ≠ 0) (hf : Spin τ z f) (k : ℤ) (w : ℂ) (t : ℝ) :
    f w (t + k*τ.P) = f (w*z^k) t := by
  induction k using Int.induction_on generalizing t with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one₀ hz, ← mul_assoc, ← hf, ← ih]
    congr 1
    push_cast; ring
  | pred k ih =>
    have e : w*z^(-k-1 : ℤ) * z = w*z^(-k : ℤ) := by
      rw [mul_assoc, ← zpow_add_one₀ hz]
      simp
    rw [← sub_add_cancel t τ.P, hf _ (t - τ.P), e, ← ih]
    congr 1
    push_cast; ring

private lemma twist_step (hz : z ≠ 0) (hf : Spin τ z f) (k : ℤ) (w : ℂ) (x : V 4) :
    (f w).uncurry (x + step τ k) = (f (w*z^k)).uncurry x := by
  rw [at_step, twist_at hz hf]
  rfl

end

namespace SetUp

variable (g : SetUp τ) {b : Band θ}
include g

lemma echo (hb : Band.Time τ.P b)
    (h : res τ b (x - step τ k) = b.source.uncurry (x - step τ k)) :
    res τ b x = b.source.uncurry x := by
  rw [← sub_add_cancel x (step τ k), periodic_step hb.source, ← h]
  rw [res, g.F, at_step]
  unfold Ha.Scene.F
  rw [g.periodic.eval_shift, funext (hb.u.int_mul k)]
  rfl

variable {a : ℝ}

omit g in
private def combine (a : ℝ) (r : Ten ℝ) (s : Reduced.Param × Jet2 (Ten ℝ)) (p : Reduced.Param) :=
  r + a • fderiv ℝ Reduced.form.resid s (p,0)

private lemma raw (c : Band θ) (x : V 4) (m : Wired) :
    dres τ b c a m x = combine a ((Ha.orthodox.deval τ.scene b.u c.u).uncurry x)
      ((Ha.orthodox.state τ.scene b.u).uncurry x) (m.uncurry x) := by
  rw [dres, g.dF]
  simp only [Ground.uncurry_apply]
  rfl

variable {m : ℂ → Wired} {q : ℂ → Field} {c : Cx (Band θ)} {z : ℂ}

private lemma dstep (hb : Band.Time τ.P b) (hc : Band.Twist τ.P z c)
    (hz : z ≠ 0) (hm : Spin τ z m) (x : V 4) (k : ℤ) (w : ℂ) :
    dres τ b (c w) a (m w) (x + step τ k) =
      dres τ b (c (w*z^k)) a (m (w*z^k)) x := by
  have eu : (fun t => (c w).u (t + k*τ.P)) = (c (w*z^k)).u :=
    funext (twist_at (τ := τ) (f := fun v => (c v).u) hz hc.u k w)
  rewrite [g.raw, g.raw, twist_step hz hm, at_step, at_step,
    g.periodic.state_shift, g.periodic.deval_shift, funext (hb.u.int_mul k), eu]
  simp only [Ground.uncurry_apply]

lemma decho (hb : Band.Time τ.P b) (hc : Band.Twist τ.P z c)
    (hz : z ≠ 0) (hm : Spin τ z m) (hq : Spin τ z q)
    (h : ∀ w, dres τ b (c w) a (m w) (x - step τ k) =
      (c w).source.uncurry (x - step τ k) + a • (q w).uncurry (x - step τ k)) (w : ℂ) :
    dres τ b (c w) a (m w) x = (c w).source.uncurry x + a • (q w).uncurry x := by
  have es (y) : (c w).source.uncurry (y + step τ k) =
      (c (w*z^k)).source.uncurry y :=
    twist_step (τ := τ) (f := fun v => (c v).source) hz hc.source k w y
  rewrite [← sub_add_cancel x (step τ k), es, twist_step hz hq, g.dstep hb hc hz hm]
  exact h _

end SetUp
end Locality

/-! ## Locality for the actual assembly -/

namespace Inlay

open Port.Control.Base (count show0)
open Color (u s du ds)
open Ray.Layout (fleet)
open Outer (patch path outside response Due paid)
open Paint (Coat safe)
open Locality

variable [Base] [Keys] [Layout]

abbrev seat (e : Cal.Env) := (show0 e).toTake
abbrev Disk {e : Cal.Env} (p : Hy (Cue e)) := Ev (‖p‖ < 6)

def wire {e : Cal.Env} (r : Request e) : Hy (ℂ → Wired) :=
  fun w => r.act w

variable [Album.Base] [Plan] [Cusp.Engine] [Outer] [Color]
variable {e : Cal.Env}

structure Workplace (e : Cal.Env) : Prop where
  service : SetUp (seat e)
  frame : Paint.Frame (fleet e)
  distant {i x} : x ∈ patch e i → x ∉ (seat e).setup.locus
  core : (key e).Core
  model : (seat e).Basic
  base : (Album.Base.zero e).band.u = (seat e).u
  size : 0 < Album.Base.venue e + 4
  table : Outer.Good e
  inter : Color.Sample e

/-- Equality of fields on the indicated portions. -/
structure Coherent (p : Hy (Cue e)) (b : Hy (Band e.θ)) : Prop where
  time : Ev (Band.Time (seat e).P b)
  u_patch : Ev (∀ i, EqOn b.u.uncurry (u e p i) (patch e i))
  s_patch : Ev (∀ i, EqOn b.source.uncurry (s e p i) (patch e i))
  u_safe : Ev (EqOn b.u.uncurry (path e p).u.uncurry (safe (fleet e)))
  s_safe : Ev (EqOn b.source.uncurry (path e p).source.uncurry (safe (fleet e)))

structure Twists (r : Request e) (c : Hy (Cx (Band e.θ))) : Prop where
  twist : Ev (Band.Twist (seat e).P r.twist c)
  u_patch : Ev (∀ w i, EqOn (c w).u.uncurry (du r w i) (patch e i))
  s_patch : Ev (∀ w i, EqOn (c w).source.uncurry (ds r w i) (patch e i))
  u_safe : Ev (∀ w, EqOn (c w).u.uncurry (response r w).u.uncurry (safe (fleet e)))
  s_safe : Ev (∀ w, EqOn (c w).source.uncurry (response r w).source.uncurry (safe (fleet e)))

section
omit [Layout] [Base] [Album.Base] [Plan] [Cusp.Engine] [Outer] [Color]

lemma disk_zero (e : Cal.Env) : Disk (0 : Hy (Cue e)) :=
  .of_forall (by norm_num)

lemma limited {p : Hy (Cue e)} (hp : Disk p) : Limited p :=
  .trans (.of_le (.of_forall (norm_nonneg _))
    (hp.mono fun h => h.le)) (.const _)

end

namespace Workplace

variable (g : Workplace e)
include g
variable {p : Hy (Cue e)} {r : Request e}

lemma cube {i x} (hx : x ∈ patch e i) : sp x ∈ Ha.cube :=
  mem_closedBall_zero_iff.mpr ((g.frame.slim hx).le.trans (by norm_num))

lemma patch_zone {i x} (hx : x ∈ patch e i) : x ∈ (key e).zone :=
  g.core.geometry.diamond _ (g.frame.patch_max _ hx)

lemma wet (hp : Disk p) : Color.Wet p := g.inter.wet _ hp
lemma tint (hr : Due r) : Color.Tint r := g.inter.tint _ hr
lemma site (hp : Disk p) : Outer.Site p := g.table.site _ hp
lemma chair (hp : Disk p) :
    Band.Chair (seat e) (Album.Base.venue e + 4) (order e.θ) (path e p) (outside e p) :=
  g.table.cradle.chair _ hp

private lemma safe_out (hp : Disk p) : Ev (outside e p ⊆ safe (fleet e)) :=
  (g.site hp).central.mono fun hc _ hx =>
    Paint.safe_of_visible _ hx.2 (hc hx.1)

lemma safe_locus : (seat e).setup.locus ⊆ safe (fleet e) := by
  apply ev_const.mp
  filter_upwards [g.safe_out (disk_zero _), g.table.cradle.locus _ (disk_zero _)]
    with _ s h using h.trans s

private def edge (e : Cal.Env) (i : Fin (count e)) :=
  patch e i ∩ (fleet e).clear

private lemma edge_open (i) : IsOpen (edge e i) :=
  (g.frame.patch_open i).inter g.frame.loc.clear_open

private lemma edge_out (hp : Disk p) :
    Ev (∀ i, edge e i ⊆ outside e p) :=
  (g.site hp).contains.mono fun h i x hx =>
    ⟨h i x 0 (by simpa using hx.1), hx.2⟩

/-- Either we're outside the holes or in an echo of a patch. -/
private lemma cover (hp : Disk p) :
    Ev (∀ x ∈ Outer.zone e p,
      (x ∈ outside e p ∧ x ∈ safe (fleet e)) ∨ ∃ i k, x - step (seat e) k ∈ patch e i) := by
  filter_upwards [g.safe_out hp] with _ s x hx
  rcases g.frame.loc.clear_cover x with h | h
  · exact .inl ⟨⟨hx,h⟩,s ⟨hx,h⟩⟩
  exact .inr h

/-- Persistence of the enlarged zone. -/
lemma persists (hp : Disk p) :
    Ev (∀ x ∈ Outer.zone e p, ∀ᶠ t in 𝓝 p, x ∈ Outer.zone e t) := by
  have all : Ev (∀ q : Cue e, ‖q‖ < 6 → ∀ i x k,
      x - step (seat e) k ∈ patch e i → x ∈ Outer.zone e q) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun h => (g.site h).contains
  filter_upwards [hp, g.cover hp, g.table.cradle.persists _ hp, all]
    with _ hp cover persists all x hx
  rcases cover x hx with ⟨h,_⟩ | ⟨i,k,h⟩
  · exact (persists x h).mono fun _ h => h.1
  exact (continuous_norm.continuousAt.eventually (gt_mem_nhds hp)).mono
    fun q hq => all q hq i x k h

/-! ### Consistency of sources -/

omit [Keys] [Album.Base] [Cusp.Engine] [Outer] [Color] g in
lemma param_eq : (key e).param = param (seat e) := by
  simp only [key, keyAt, Key.station, param, seat]

lemma edge_source (hp : Disk p) :
    Ev (∀ i, EqOn (s e p i) (path e p).source.uncurry
        (patch e i ∩ (fleet e).clear)) := by
  filter_upwards [(g.wet hp).align, (g.wet hp).eqn, g.edge_out hp, (g.chair hp).eqn]
    with _ align eqn sub out i x hx
  rw [param_eq] at eqn
  calc
    s e p i x = _ := (eqn i hx.1).symm
    _ = res (seat e) (path e p) x :=
      (g.service.res_free (g.cube hx.1) (g.distant hx.1)
        ((align i).symm.eventuallyEq_of_mem ((g.edge_open i).mem_nhds hx))).symm
    _ = _ := out (sub i hx)

variable {w : Hy ℂ}

omit [Layout] [Plan] [Cusp.Engine] [Outer] [Color] g in
private lemma wire_spec (hr : Due r) :
    Ev (Spin (seat e) r.twist (wire r) ∧
      ∀ w, Ha.footprint (wire r w) ⊆ (seat e).setup.locus) :=
  hr.good.ok.act.twist.and hr.good.ok.locus

/-- The updated force matches inside since the actuator columns
are supported away from the diamonds. -/
private lemma paid_eqn (hr : Due r) :
    Ev (∀ w i, EqOn (dop (key e).param (u e r.point i) (du r w i))
      (ds r w i + pulse.a ^ 4 • (paid r w).uncurry) (patch e i)) := by
  have h : Ev (∀ i z, EqOn (paid r z).uncurry (r.force z).uncurry
      ((fleet e).diamond i (15 * Layout.L e))) :=
    eventually_all.mpr (g.table.diamond _ hr)
  filter_upwards [h, (g.tint hr).eqn] with _ h inside w i x hx
  have b : x ∈ (fleet e).diamond i (15 * Layout.L e) := (fleet e).diamond_mono i
    (mul_le_mul_of_nonneg_right (by norm_num) g.core.geometry.L_pos.le) hx
  rw [Pi.add_apply, Pi.smul_apply, h i w b]
  exact inside w i hx

private lemma d_out (hr : Due r) (hw : ‖w‖ ≲ 1) :
    Ev (EqOn (dres (seat e) (path e r.point) (response r w) (pulse.a ^ 4) (wire r w))
      ((response r w).source.uncurry + pulse.a ^ 4 • (paid r w).uncurry)
      (outside e r.point)) :=
  (g.table.answer _ hr).eqn _ hw

private lemma edge_var (hr : Due r) (hw : ‖w‖ ≲ 1) :
    Ev (∀ i, EqOn (ds r w i) (response r w).source.uncurry (edge e i)) := by
  filter_upwards [(g.wet hr.disk).align, (g.tint hr).align, g.paid_eqn hr,
    wire_spec hr, g.edge_out hr.disk, g.d_out hr hw]
    with _ a d eqn spec sub out i x hx
  have nh := (g.edge_open i).mem_nhds hx
  rw [param_eq] at eqn
  apply add_right_cancel (b := pulse.a ^ 4 • (paid r w).uncurry x)
  exact (eqn w i hx.1).symm.trans ((g.service.dres_free
    (g.cube hx.1) (g.distant hx.1) (spec.2 w)
    ((a i).symm.eventuallyEq_of_mem nh) ((d w i).symm.eventuallyEq_of_mem nh)).symm.trans
    (out (sub i hx)))

lemma edge_variation (hr : Due r) :
    Ev (∀ w i, EqOn (ds r w i) (response r w).source.uncurry
      (patch e i ∩ (fleet e).clear)) := by
  filter_upwards [g.edge_var hr (w := 1) (.const _),
    g.edge_var hr (w := -Complex.I) (.const _)] with _ h l w i x hx
  rw [(ds r).formula w, (response r).formula w, map_sub, map_smul, map_smul]
  exact congrArg₂ (fun x y => w.re • x - w.im • y) (h i hx) (l i hx)

/-! ### Equation and sensors -/

variable {b : Hy (Band e.θ)} {c : Hy (Cx (Band e.θ))}

lemma env_eq (h : Coherent p b) :
    Ev (env (seat e) b = env (seat e) (path e p)) :=
  h.u_safe.mono fun h => g.service.env_congr g.frame.safe_open g.safe_locus h

lemma denv_eq (h : Coherent r.point b) (l : Twists r c) :
    Ev (∀ w, denv (seat e) b (c w) = denv (seat e) (path e r.point) (response r w)) := by
  filter_upwards [h.u_safe,l.u_safe] with _ h l w
  exact g.service.denv_congr g.frame.safe_open g.safe_locus h (l w)

lemma patch_env (b : Hy (Band e.θ)) :
    Ev (∀ i, EqOn (env (seat e) b).uncurry (key e).param (patch e i)) := by
  rw [param_eq]
  exact .of_forall fun _ _ hx => g.service.env_free (g.cube hx) (g.distant hx)

lemma good (hp : Disk p) (h : Coherent p b) :
    Ev (∀ x ∈ Outer.zone e p, Reduced.Good (b.u.uncurry x)) := by
  filter_upwards [g.cover hp,h.u_safe,h.u_patch,h.time,(g.wet hp).good,
    g.table.cradle.good _ hp] with _ cover safe patch time inside outside x hx
  rcases cover x hx with ⟨ho,hs⟩ | ⟨i,k,l⟩
  · rw [safe hs]
    exact outside x ho
  rw [← sub_add_cancel x (step (seat e) k), periodic_step time.u, patch i l]
  exact inside i _ l

lemma equation (hp : Disk p) (h : Coherent p b) :
    Ev (EqOn (res (seat e) b) b.source.uncurry (Outer.zone e p)) := by
  filter_upwards [g.cover hp,h.u_safe,h.s_safe,h.u_patch,h.s_patch,h.time,
    (g.wet hp).eqn,(g.chair hp).eqn]
    with _ cover us ss up sp time inside outside x hx
  rcases cover x hx with ⟨ho,hs⟩ | ⟨i,k,l⟩
  · rw [ss hs, g.service.res_congr g.frame.safe_open g.safe_locus us hs]
    exact outside ho
  apply g.service.echo (k := k) time
  have nh := (g.frame.patch_open i).mem_nhds l
  rw [sp i l, g.service.res_free (g.cube l) (g.distant l) ((up i).eventuallyEq_of_mem nh)]
  rw [param_eq] at inside
  exact inside i l

end Workplace

section
omit [Layout] [Plan] [Cusp.Engine] [Outer] [Color]

variable {r : Request e}

private lemma annulus (hr : Due r) : ∃ a b : ℝ, 0 < a ∧ Ev (‖r.twist‖ ∈ Icc a b) := by
  by_cases p : r.kind = .pin
  · exact ⟨_,_,Real.exp_pos _, (hr.good.pin p).mono fun h => h.2.2.1⟩
  exact ⟨1,1,one_pos, (hr.good.unit p).mono fun h => ⟨h.ge,h.le⟩⟩

lemma twist_ne (hr : Due r) : Ev (r.twist ≠ 0) := by
  obtain ⟨a,b,ha,h⟩ := annulus hr
  exact h.mono fun l => norm_pos_iff.mp (ha.trans_le l.1)

lemma twist_pow (hr : Due r) (k : ℤ) : ‖r.twist ^ k‖ ≲ 1 := by
  obtain ⟨a,b,ha,h⟩ := annulus hr
  have c : ContinuousOn (fun t : ℝ => t ^ k) (Icc a b) :=
    continuousOn_id.zpow₀ k (fun _ ht => .inl (ha.trans_le ht.1).ne')
  obtain ⟨y,hy⟩ := (isCompact_Icc.image_of_continuousOn c).bddAbove
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (.const y)
  filter_upwards [h] with _ hx
  rw [norm_zpow]
  exact hy ⟨_,hx,rfl⟩

end

namespace Workplace

variable (g : Workplace e)
include g
variable {r : Request e} {w : Hy ℂ} {b : Hy (Band e.θ)} {c : Hy (Cx (Band e.θ))}

lemma response_eq (hr : Due r) (hw : ‖w‖ ≲ 1)
    (h : Coherent r.point b) (l : Twists r c) :
    Ev (EqOn (dres (seat e) b (c w) (pulse.a ^ 4) (wire r w))
      ((c w).source.uncurry + pulse.a ^ 4 • (paid r w).uncurry)
      (Outer.zone e r.point)) := by
  filter_upwards [g.cover hr.disk,h.u_safe,l.u_safe,l.s_safe,h.u_patch,l.u_patch,l.s_patch,
    h.time,l.twist,twist_ne hr,g.paid_eqn hr,wire_spec hr,(g.table.target _ hr).force.twist,
    g.d_out hr hw]
    with _ cover us dus dss up dup dsp time twist ne inside spec force outside x hx
  rcases cover x hx with ⟨ho,hs⟩ | ⟨i,k,z⟩
  · rw [Pi.add_apply,dss w hs,
      g.service.dres_congr g.frame.safe_open g.safe_locus us (dus w) hs]
    exact outside ho
  have nh := (g.frame.patch_open i).mem_nhds z
  refine g.service.decho (q := fun v => paid r v) (k := k) time twist ne spec.1 force ?_ w
  intro v
  rw [dsp v i z, g.service.dres_free (g.cube z) (g.distant z) (spec.2 v)
    ((up i).eventuallyEq_of_mem nh) ((dup v i).eventuallyEq_of_mem nh)]
  rw [param_eq] at inside
  exact inside v i z

/-! ### Initial point -/

lemma s_zero : Ev (∀ i, EqOn (s e 0 i) 0 (patch e i)) := by
  filter_upwards [g.inter.origin,(g.wet (disk_zero _)).eqn] with _ u eqn i x hx
  rw [← eqn i hx, op, j2_congr ((u i).eventuallyEq_of_mem ((g.frame.patch_open i).mem_nhds hx))]
  exact g.core.wave (g.patch_zone hx)

lemma origin (h : Coherent (0 : Hy (Cue e)) b) :
    Ev (EqOn b.u.uncurry (Album.Base.zero e).band.u.uncurry (Outer.zone e 0)) := by
  filter_upwards [h.u_safe,h.u_patch,h.time,g.inter.origin,g.table.copy,g.cover (disk_zero _)]
    with _ safe patch time origin copy cover x hx
  rcases cover x hx with ⟨ho,hs⟩ | ⟨i,k,l⟩
  · exact (safe hs).trans (copy.u ho)
  rw [g.base, ← sub_add_cancel x (step (seat e) k), periodic_step time.u,
    patch i l, periodic_step g.model.period]
  exact origin i l

end Workplace
end Inlay

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture
