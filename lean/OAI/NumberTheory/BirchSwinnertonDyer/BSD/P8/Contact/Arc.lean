module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Patterns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ChartTopology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lattice

/-!
# Real calculation for the even construction

We follow the upper branch through the three marks; we don't
need to determine the other real points. For a fixed n-division
point x of the first mark y, we compare signs ("color") along
the path of the entry times a parameter to account for the
incidence with y (so we are comparing leading coefficients
of the pole-cleared function). By even n this is also the sign
of the stamp with a suitable flag for that incidence, no matter
which chart we use for the incidence with x. Thus the sign is
constant by continuity. And the parameter is positive at
the second mark. Hence the two pertinent entries have the same
sign, as needed for the real contribution to the mixed pairing
to be zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact

open BSD.Common Cubic CategoryTheory AlgebraicGeometry

variable {V : WeierstrassCurve ℤ} {S T K : Type}
variable [CommRing S] [CommRing T] [Field K]
variable {E : EC ℚ} {P : Biext E.toGS E.toGS}
variable {n : ℕ}

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Flag

open Sch Topology
open scoped Analytic

variable {I : Type} [TopologicalSpace I]

abbrev real := algebraMap ℤ ℝ
abbrev path (I : Type) [TopologicalSpace I] := plotRing real I
abbrev eval (i : I) : (sm V).pt (path I) →+ (sm V).pt real := (sm V).map (plotEv ℝ i) rfl

abbrev restrict (A : Set I) : (sm V).pt (path I) →+ (sm V).pt (path A) :=
  (sm V).map (plotMap ℝ ⟨_,continuous_subtype_val⟩) rfl

@[simp] lemma eval_restrict (A : Set I) (x : (sm V).pt (path I)) (i : A) :
    eval i (restrict A x) = eval (i : I) x :=
  GS.map_map_eq _ rfl x

lemma shrink (D : Flag) (x : (sm V).pt (path I)) (i : I) (h : D.Contains (eval i x)) :
    ∃ A ∈ 𝓝 i, ∀ C ⊆ A, D.Contains (restrict C x) := by
  have g (O : (sm V).space.OpenSub) (h : O.contains (eval i x)) :
      ∃ A ∈ 𝓝 i, ∀ C ⊆ A, O.contains (restrict C x) := by
    obtain ⟨A,o,m,k⟩ := O.ι.exists_plot_lift x i ((O.range_ι_app _).mpr h)
    exact ⟨A,o.mem_nhds m,fun C c => (O.range_ι_app _).mp (k C c)⟩
  cases D
  · exact g (affOpen _) h
  · exact g (nearOpen _) h

namespace Scroll

variable (Q : Scroll V) (n : ℕ) [NeZero n]

def color (x y v : (sm V).pt real) : SignType :=
  SignType.sign ((Q.entry (fun _ : ZMod n => x) y v * here.loss (v-y) : ℝˣ) : ℝ)

variable {n} (hn : Even n)
include hn

lemma color_eq {x y v : (sm V).pt real} {D : Flag} (e : n • x = y)
    (h : On x v (tab D)) (g : On y v (tab here)) :
    Q.color n x y v = SignType.sign (Q.stampAt n x y v D : ℝ) := by
  rw [color, Q.entry_stampAt e h g, mul_right_comm, div_mul_cancel,
      Units.val_mul, Units.val_pow_eq_pow_val, sign_mul,
      sign_eq_one_iff.mpr (hn.pow_pos (D.loss (v-x)).ne_zero), mul_one]

lemma continuous_color_chart {x y v : (sm V).pt (path I)} {D : Flag} (e : n • x = y)
    (h : On x v (tab D)) (g : On y v (tab here)) :
    Continuous fun i => Q.color n (eval i x) (eval i y) (eval i v) := by
  let f : C(I,ℝ) := Q.stampAt n x y v D
  have c : Continuous fun i => SignType.sign (f i) := by
    rw [continuous_iff_continuousAt]
    intro i
    have : f i ≠ 0 := ((Q.stampAt n x y v D).isUnit.map (plotEv ℝ i)).ne_zero
    exact (continuousAt_sign_of_ne_zero this).comp f.continuous.continuousAt
  refine c.congr fun i => ?_
  rw [Q.color_eq hn (by rw [← map_nsmul,e]) (h.map _ _) (g.map _ _)]
  exact congrArg SignType.sign (Q.map_stampAt e h g (plotEv ℝ i) rfl)

lemma continuous_color {x y v : (sm V).pt (path I)} (e : n • x = y)
    (ax : Aff x) (ay : Aff y) (av : Aff v) (near : ∀ i, Near (eval i v - eval i y)) :
    Continuous fun i => Q.color n (eval i x) (eval i y) (eval i v) := by
  rw [continuous_iff_continuousAt]
  intro i
  let D := spot (eval i (v-x))
  obtain ⟨A,a,ha⟩ := shrink D (v-x) i (contains_spot _)
  obtain ⟨F,b,hb⟩ := shrink here (v-y) i (by rw [map_sub]; exact near _)
  let C := A ∩ F
  have h : On (restrict C x) (restrict C v) (tab D) :=
    .of_aff (ax.map _ _) (av.map _ _) (by rw [← map_sub]; exact ha C Set.inter_subset_left)
  have g : On (restrict C y) (restrict C v) (tab here) :=
    .of_aff (ay.map _ _) (av.map _ _) (by rw [← map_sub]; exact hb C Set.inter_subset_right)
  exact (_root_.continuousOn_iff_continuous_domRestrict.mpr
    ((Q.continuous_color_chart hn (by rw [← map_nsmul,e]) h g).congr fun j => by
      simp only [eval_restrict]; rfl)).continuousAt (Filter.inter_mem a b)

end Scroll

section

variable [PreconnectedSpace I]

lemma path_color [NeZero n] (Q : Scroll V) (hn : Even n)
    {x y : (sm V).pt real} (e : n • x = y) (ax : Aff x) (ay : Aff y)
    {v : (sm V).pt (path I)} (av : Aff v) (near : ∀ i, Near (eval i v - y)) (i j : I) :
    Q.color n x y (eval i v) = Q.color n x y (eval j v) := by
  let up : (sm V).pt real →+ (sm V).pt (path I) :=
    (sm V).map (algebraMap ℝ C(I,ℝ)) rfl
  have ev (i : I) (w) : eval i (up w) = w :=
    (GS.map_map _ _ _ _ _ _).trans (GS.map_id _ _)
  have c := Q.continuous_color hn (x := up x) (y := up y) (by rw [← map_nsmul,e])
    (ax.map _ _) (ay.map _ _) av (fun i => by rw [ev]; exact near i)
  simp only [ev] at c
  exact isPreconnected_univ.constant c.continuousOn (Set.mem_univ i) (Set.mem_univ j)

omit [PreconnectedSpace I] in
private lemma pos {s t : ℝˣ} (e : SignType.sign s.val = SignType.sign t.val) :
    0 < s.val / t.val := by
  rcases lt_or_gt_of_ne t.ne_zero with h | h
  · exact div_pos_of_neg_of_neg (sign_eq_neg_one_iff.mp (e.trans (sign_eq_neg_one_iff.mpr h))) h
  · exact div_pos (sign_eq_one_iff.mp (e.trans (sign_eq_one_iff.mpr h))) h

lemma Book.arc [NeZero n] (B : Book V E P) (hn : Even n)
    {y z : Mark V} (d : z.pt ℚ ≠ y.pt ℚ)
    (h : ∃ x, n • x = y.pt ℝ)
    {v : (sm V).pt (path I)} (av : Aff v) (near : ∀ i, Near (eval i v - y.pt ℝ))
    (i j : I) (ey : eval i v = y.pt ℝ) (ez : eval j v = z.pt ℝ)
    (positive : 0 < t (z.pt ℝ - y.pt ℝ)) :
    ∃ s r : ℝˣ, B.Diagonal n y y s ∧ B.Diagonal n y z r ∧ 0 < s.val / r.val := by
  obtain ⟨x,e⟩ := h
  have ax : Aff x := aff_iff.mpr fun k => (y.aff real).ne (by rwa [k,smul_zero,eq_comm] at e)
  let w (p : Mark V) := B.Q.entry (fun _ : ZMod n => x) (y.pt ℝ) (p.pt ℝ)
  have g (p : Mark V) : B.Diagonal n y p (w p) :=
    B.diagonal_remove e 1 (by rw [one_pow, mul_one])
  have m : here.Contains (z.pt ℝ - y.pt ℝ) := by rw [← ez]; exact near j
  have u : 0 < (here.loss (z.pt ℝ - y.pt ℝ) : ℝ) := by
    rw [m.loss_val (y.disjoint z d _)]
    exact positive
  have c := path_color B.Q hn e ax (y.aff _) av near i j
  rw [ey, ez, Scroll.color, Scroll.color, sub_self, loss_zero, mul_one,
      Units.val_mul, sign_mul, sign_eq_one_iff.mpr u, mul_one] at c
  exact ⟨_, _, g y, g z, pos c⟩

lemma divide_path [NeZero n] (v : (sm V).pt (path I)) (i j : I) :
    ∃ x, n • x = eval i v - eval j v := by
  let G := (sm V).bc real
  let f : I → G.pt (.id ℝ) := fun k => eval k v
  have c : Continuous f := continuous_plotEval (X := G.space) (f := RingHom.id ℝ) v
  have h : f i - f j ∈ Set.range G.exp := by
    rw [G.range_exp]
    have k : Continuous (fun t => f t - f j) := c.sub continuous_const
    exact (isPreconnected_range k).subset_connectedComponent ⟨j,sub_self _⟩ ⟨i,rfl⟩
  obtain ⟨a,r⟩ := h
  have m : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  change ∃ x, n • x = f i - f j
  refine ⟨G.exp ((n:ℝ)⁻¹ • a), ?_⟩
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ m, r]

lemma divide_on_three [NeZero n] (hn : n.Coprime 3)
    (v : (sm V).pt (path I)) (i j k : I)
    (e : eval i v + eval j v + eval k v = 0) :
    ∃ x, n • x = eval i v := by
  apply coprime_div _ hn
  obtain ⟨a,ha⟩ := divide_path (n := n) v i j
  obtain ⟨b,hb⟩ := divide_path (n := n) v i k
  refine ⟨a+b,?_⟩
  rw [smul_add, ha,hb,← sub_zero (3 • eval i v),← e]
  abel

end

namespace Pattern

variable (r : Pattern)

def rad (x : ℝ) := (r.b : ℝ)^2 + 4*x*(x-r.D)*(x-2*r.D)

lemma rad_pos {x : ℝ} (h : 0 ≤ x) (k : x ≤ 2*r.D) : 0 < r.rad x := by
  unfold rad
  rcases le_total x r.D with d | d
  · exact add_pos_of_pos_of_nonneg (by have := r.bpos; positivity)
      (mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr d)) (sub_nonpos.mpr k))
  · have g : 4*(x-r.D)*(2*r.D-x) ≤ (r.D:ℝ)^2 := by
      linarith [sq_nonneg (2*x-3*r.D)]
    have : 2*(r.D:ℝ)^3 < (r.b:ℝ)^2 := by exact_mod_cast r.big
    linarith [mul_le_mul_of_nonneg_left g h,
      mul_le_mul_of_nonneg_right k (sq_nonneg (r.D:ℝ))]

abbrev Interval := Set.Icc (0 : ℝ) (2*r.D)

def abscissa : C(r.Interval,ℝ) := ⟨_,continuous_subtype_val⟩

def ordinate : C(r.Interval,ℝ) :=
  ⟨fun i => (Real.sqrt (r.rad i) - r.b)/2, by unfold rad; fun_prop⟩

lemma ordinate_pos (i : r.Interval) : 0 < r.ordinate i + r.b := by
  change 0 < (Real.sqrt _ - _)/2 + _
  have h : 0 < (r.b:ℝ) := by exact_mod_cast r.bpos
  linarith [Real.sqrt_nonneg (r.rad i)]

lemma exists_path : ∃ v : (sm r.second).pt (path r.Interval), XY v r.abscissa r.ordinate := by
  have e : (r.second.map (path r.Interval)).toAffine.Equation r.abscissa r.ordinate := by
    rw [r.second_eq]
    ext i
    simp [ordinate,abscissa,show (2 : C(r.Interval,ℝ)) i = 2 from rfl]
    have h := Real.sq_sqrt (r.rad_pos i.prop.1 i.prop.2).le
    unfold rad at *
    linear_combination h/4
  refine exists_xy e ?_
  intro K _ f
  have : CharZero K :=
    ⟨fun _ _ h => Nat.cast_injective (R := ℝ)
      ((f.comp (algebraMap ℝ _)).injective (by rw [map_natCast,map_natCast,h]))⟩
  exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp (e.map f)

def track := r.exists_path.choose

lemma track_xy : XY r.track r.abscissa r.ordinate :=
  r.exists_path.choose_spec

lemma track_eval (i : r.Interval) : XY (eval i r.track) i (r.ordinate i) :=
  r.track_xy.map (plotEv ℝ i) rfl

lemma track_zero (i : r.Interval)
    (h : (i:ℝ) = 0 ∨ (i:ℝ) = r.D ∨ (i:ℝ) = 2*r.D) :
    XY (eval i r.track) i.val 0 := by
  have e : r.rad i = (r.b:ℝ)^2 := by rcases h with h|h|h <;> simp [rad,h]
  have f : r.ordinate i = 0 := by
    change (Real.sqrt _ - _)/2 = 0
    rw [e,Real.sqrt_sq (by positivity),sub_self,zero_div]
  exact f ▸ r.track_eval i

lemma track_near (i : r.Interval) : Near (eval i r.track - r.start.pt ℝ) := by
  rcases i.prop.1.eq_or_lt with e|e
  · have h := r.track_zero i (.inl e.symm)
    rw [← e] at h
    rw [show eval i r.track = r.start.pt ℝ from h.unique (r.start_xy _),sub_self]
    exact near_zero
  let s := (r.ordinate i + r.b) / i
  have hs : 0 < s := div_pos (r.ordinate_pos i) e
  have d : 0 < (r.D:ℝ) := by exact_mod_cast r.pos
  exact (r.near_field (r.track_eval i) (div_mul_cancel₀ _ e.ne') e.ne'
    hs.ne' (by nlinarith [i.prop.2])).1

/-- Divisions in the real group; diagonal values with positive ratio. -/
theorem real_pair (B : Book r.second E P) [NeZero n] (hn : Even n) (cop : n.Coprime 3) :
    (∃ x, n • x = r.start.pt ℝ) ∧ (∃ x, n • x = r.middle.pt ℝ) ∧
      ∃ s w : ℝˣ, B.Diagonal n r.start r.start s ∧ B.Diagonal n r.start r.middle w ∧
        0 < s.val / w.val := by
  have d : 0 < (r.D:ℝ) := by exact_mod_cast r.pos
  have : PreconnectedSpace r.Interval :=
    Subtype.preconnectedSpace isPreconnected_Icc
  let i : r.Interval := ⟨0,le_rfl,by positivity⟩
  let j : r.Interval := ⟨r.D,d.le, by linarith⟩
  let k : r.Interval := ⟨2*r.D,by positivity,le_rfl⟩
  have a : eval i r.track = r.start.pt ℝ :=
    (r.track_zero i (.inl rfl)).unique (r.start_xy _)
  have b : eval j r.track = r.middle.pt ℝ :=
    (r.track_zero j (.inr (.inl rfl))).unique (r.middle_xy _)
  have c : eval k r.track = r.finish.pt ℝ :=
    (r.track_zero k (.inr (.inr rfl))).unique (r.finish_xy _)
  have g := divide_on_three cop r.track i j k (by rw [a,b,c]; exact r.collinear _)
  have h := divide_on_three cop r.track j i k (by
    rw [a,b,c,add_comm (r.middle.pt ℝ)]
    exact r.collinear _)
  rw [a] at g
  rw [b] at h
  refine ⟨g,h,B.arc hn r.apart_rat g r.track_xy.aff r.track_near i j a b ?_⟩
  rw [(r.touch _).2]
  exact div_pos d (by exact_mod_cast r.bpos)

end Pattern
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact
