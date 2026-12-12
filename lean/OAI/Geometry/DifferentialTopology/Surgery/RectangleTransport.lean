import OAI.Geometry.DifferentialTopology.Orientation
import OAI.Geometry.DifferentialTopology.Surgery.PathTransport

/-!
Subdivide a rectangle around finitely many punctures and express transport along its boundary in
terms of the smaller circuits.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

abbrev RealPlane := ℝ × ℝ

structure OrientedInterval where
 left : ℝ
 right : ℝ
 lt : left < right

namespace OrientedInterval

abbrev interval (c : OrientedInterval) := Icc c.left c.right

abbrev interior (c : OrientedInterval) := Ioo c.left c.right

def param (c : OrientedInterval) (t : Time) := (1-t.val)*c.left+t.val*c.right

variable {q c d : OrientedInterval}

lemma left_mem (q : OrientedInterval) : q.left ∈ q.interval := left_mem_Icc.2 q.lt.le

lemma right_mem (q : OrientedInterval) : q.right ∈ q.interval := right_mem_Icc.2 q.lt.le

@[simp] lemma param_zero (q : OrientedInterval) : q.param 0 = q.left := by simp[param]

@[simp] lemma param_one (q : OrientedInterval) : q.param 1 = q.right := by simp[param]

@[fun_prop] lemma continuous_param (q : OrientedInterval) : Continuous q.param := by
  unfold param;fun_prop

lemma interval_param (q : OrientedInterval) (t : Time) : q.param t ∈ q.interval :=
 convex_Icc _ _ (𝕜 := ℝ) q.left_mem q.right_mem (sub_nonneg.mpr t.prop.2) t.prop.1 (by ring)

structure Subdivision (q c d : OrientedInterval) : Prop where
 seam : c.right = d.left
 left : q.left = c.left
 right : q.right = d.right

lemma Subdivision.paths (h : Subdivision q c d) :
    ∃ r, q.param ∘ subinterval 0 r = c.param ∧ q.param ∘ subinterval r 1 = d.param := by
  have a := c.lt
  have b := d.lt
  rw [←h.left] at a
  rw [←h.right, ←h.seam] at b
  have p := sub_pos.mpr q.lt
  refine ⟨⟨(c.right-q.left)/(q.right-q.left), ⟨by positivity, (div_le_one p).mpr (by linarith)⟩⟩, ?_, ?_⟩ <;>
    ext <;> simp [param, subinterval, ←h.right, ←h.left, ←h.seam] <;>
    field_simp <;> ring

lemma Subdivision.left_subset (h : Subdivision q c d) : c.interval ⊆ q.interval :=
 Icc_subset_Icc h.left.le (le_of_lt (h.right.symm ▸ h.seam.symm ▸ d.lt))

lemma Subdivision.right_subset (h : Subdivision q c d) : d.interval ⊆ q.interval :=
 Icc_subset_Icc (le_of_lt (h.left.symm ▸ h.seam ▸ c.lt)) h.right.symm.le

def lower {t} (h : t ∈ q.interior) : OrientedInterval := ⟨q.left, t, h.1⟩

def upper {t} (h : t ∈ q.interior) : OrientedInterval := ⟨t, q.right, h.2⟩

lemma span {t} (h : t ∈ q.interior) : Subdivision q (lower h) (upper h) := ⟨rfl, rfl, rfl⟩

end OrientedInterval

def rect (x y : OrientedInterval) := x.interval×ˢ y.interval

def rectInterior (x y : OrientedInterval) := x.interior×ˢy.interior

def lowerLeft (x y : OrientedInterval) : RealPlane := (x.left, y.left)

def horizontalPath (x : OrientedInterval) (a : ℝ) := fun t => (x.param t, a)

def verticalPath (x : OrientedInterval) (a : ℝ) := fun t => (a, x.param t)

structure BoundaryPaths (U : Set RealPlane) (x y : OrientedInterval) : Prop where
   bottom : ContinuousInto (horizontalPath x y.left) U
   right : ContinuousInto (verticalPath y x.right) U
   top : ContinuousInto (horizontalPath x y.right) U
   left : ContinuousInto (verticalPath y x.left) U

variable {x y p q : OrientedInterval}
variable {U : Set RealPlane} {G : Type} [Group G] {H : (Time → RealPlane) → G}

def circuit (H : (Time→RealPlane)→G) (x y : OrientedInterval) :=
   H (horizontalPath x y.left) * H (verticalPath y x.right) * (H (horizontalPath x y.right))⁻¹ *
     (H (verticalPath y x.left))⁻¹

lemma BoundaryPaths.base (h : BoundaryPaths U x y) : lowerLeft x y ∈ U := by
   simpa[horizontalPath, lowerLeft] using h.bottom.mem 0

lemma PathCharacter.circuit (h : PathCharacter U H) (v : rect x y ⊆ U) :
   circuit H x y = 1 := by
   have k := h.square (show ContinuousInto (fun z => (x.param z.1, y.param z.2)) U from
         ⟨by fun_prop, fun z=>v ⟨x.interval_param _,y.interval_param _⟩⟩)
   simp only [OrientedInterval.param_zero, OrientedInterval.param_one] at k
   change H (horizontalPath x y.left) * H (verticalPath y x.right) = H (verticalPath y x.left)*H
     (horizontalPath x y.right) at k
   unfold Surgery.circuit
   rw [k]
   group

lemma PathCharacter.horizontal_concat (h : PathCharacter U H) {t} (v : x.Subdivision p q)
    (i : ContinuousInto (Surgery.horizontalPath x t) U) :
    H (Surgery.horizontalPath x t) = H (Surgery.horizontalPath p t) *
      H (Surgery.horizontalPath q t) := by
   obtain ⟨r, c, d⟩ := v.paths
   have w := h.subinterval_concat i 0 r 1
   simp only [show subinterval 0 1 = id from funext subinterval_unit, comp_id] at w
   unfold Surgery.horizontalPath at *
   rw[←c, ←d];exact w.symm

lemma PathCharacter.vertical_concat (h : PathCharacter U H) {t} (v : x.Subdivision p q)
    (i : ContinuousInto (Surgery.verticalPath x t) U) :
    H (Surgery.verticalPath x t) = H (Surgery.verticalPath p t) * H (Surgery.verticalPath q t) := by
   obtain ⟨r, c, d⟩ := v.paths
   have w := h.subinterval_concat i 0 r 1
   simp only [show subinterval 0 1 = id from funext subinterval_unit, comp_id] at w
   unfold Surgery.verticalPath at *
   rw [←c, ←d];exact w.symm

lemma BoundaryPaths.circuit_horizontal (h : PathCharacter U H) (v : x.Subdivision p q)
    (i : BoundaryPaths U x y) :
   circuit H x y = ((H (horizontalPath p y.left)) ◩ circuit H q y) * circuit H p y := by
 unfold circuit
 rw[h.horizontal_concat v i.bottom, h.horizontal_concat v i.top, v.left, v.seam, v.right,
     MulAut.conj_apply]
 group

lemma BoundaryPaths.circuit_vertical (h : PathCharacter U H) (v : y.Subdivision p q)
    (i : BoundaryPaths U x y) :
   circuit H x y = circuit H x p * ((H (verticalPath p x.left)) ◩ circuit H x q) := by
 unfold circuit
 rw[h.vertical_concat v i.left, h.vertical_concat v i.right, v.left, v.seam, v.right,
     MulAut.conj_apply]
 group

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

variable {x y p q : OrientedInterval}
variable {U : Set RealPlane} {G : Type} [Group G] {H : (Time → RealPlane) → G}

variable {K : Finset RealPlane}

structure InteriorPunctures (U : Set RealPlane) (K : Finset RealPlane) (x y : OrientedInterval) :
    Prop where
   inside : ↑K ⊆ rectInterior x y
   punctured_subset : rect x y \ ↑K ⊆ U

lemma InteriorPunctures.supported_boundary (s : InteriorPunctures U K x y) :
   BoundaryPaths U x y := by
 constructor
 · exact ⟨by unfold horizontalPath; fun_prop,
     fun t => s.punctured_subset ⟨⟨x.interval_param _, y.left_mem⟩, fun w => lt_irrefl _ (s.inside w).2.1⟩⟩
 · exact ⟨by unfold verticalPath; fun_prop,
     fun t => s.punctured_subset ⟨⟨x.right_mem, y.interval_param _⟩, fun w => lt_irrefl _ (s.inside w).1.2⟩⟩
 · exact ⟨by unfold horizontalPath; fun_prop,
     fun t => s.punctured_subset ⟨⟨x.interval_param _, y.right_mem⟩, fun w => lt_irrefl _ (s.inside w).2.2⟩⟩
 · exact ⟨by unfold verticalPath; fun_prop,
     fun t => s.punctured_subset ⟨⟨x.left_mem, y.interval_param _⟩, fun w => lt_irrefl _ (s.inside w).1.1⟩⟩

lemma InteriorPunctures.trim (s : InteriorPunctures U K x y) {P : RealPlane→Prop}[DecidablePred P]
    (j : rect p q ⊆ rect x y)
    (t : ∀z ∈ K, P z → z ∈ rectInterior p q)
    (v : ∀z ∈ K, z ∈ rect p q→P z) :
    InteriorPunctures U (K.filter P) p q :=
  ⟨fun _ z => t _ (Finset.mem_filter.1 z).1 (Finset.mem_filter.1 z).2, fun _ l =>
     s.punctured_subset ⟨j l.1, fun i => l.2 (Finset.mem_filter.2 ⟨i, v _ i l.1⟩)⟩⟩

lemma InteriorPunctures.cut_vertical (s : InteriorPunctures U K x y) {r}
    (t : r ∈ x.interior) (a : ∀z ∈ K, z.1 ≠ r) :
  InteriorPunctures U (K.filter fun z => z.1 < r) (x.lower t) y ∧
  InteriorPunctures U (K.filter fun z=>¬z.1 < r) (x.upper t) y := by
 refine ⟨s.trim (prod_mono (OrientedInterval.span t).left_subset Subset.rfl)
        (fun z i v => ⟨⟨(s.inside i).1.1, v⟩, (s.inside i).2⟩)
        (fun z i v => lt_of_le_of_ne v.1.2 (a z i)),
        s.trim (prod_mono (OrientedInterval.span t).right_subset Subset.rfl)
        (fun z i v => ⟨⟨lt_of_le_of_ne (le_of_not_gt v) (a z i).symm, (s.inside i).1.2⟩, (s.inside i).2⟩)
        (fun _ _ v => not_lt.2 v.1.1)⟩

lemma InteriorPunctures.cut_horizontal (s : InteriorPunctures U K x y) {r}
    (t : r ∈ y.interior) (a : ∀z ∈ K, z.2 ≠ r) :
  InteriorPunctures U (K.filter fun z => z.2 < r) x (y.lower t) ∧
  InteriorPunctures U (K.filter fun z=>¬z.2 < r) x (y.upper t) := by
 refine ⟨s.trim (prod_mono Subset.rfl (OrientedInterval.span t).left_subset)
        (fun z i v => ⟨(s.inside i).1, ⟨(s.inside i).2.1, v⟩⟩)
        (fun z i v => lt_of_le_of_ne v.2.2 (a z i)),
        s.trim (prod_mono Subset.rfl (OrientedInterval.span t).right_subset)
        (fun z i v => ⟨(s.inside i).1, ⟨lt_of_le_of_ne (le_of_not_gt v) (a z i).symm, (s.inside i).2.2⟩⟩)
        (fun _ _ v => not_lt.2 v.2.1)⟩

def Bisect (x : OrientedInterval) (K : Finset RealPlane) (f : RealPlane→ℝ) :=
 ∃ r ∈ x.interior, (∀z ∈ K, f z ≠ r) ∧
    (K.filter fun z => f z < r) ⊂ K ∧
    (K.filter fun z=>¬f z < r) ⊂ K

private lemma bisect_between {f : RealPlane→ℝ} (m : ∀z ∈ K, f z ∈ x.interior)
    {a b : RealPlane}(i : a ∈ K)(j : b ∈ K)(h : f a ≠ f b) : Bisect x K f := by
 wlog w : f a < f b generalizing a b
 · exact this j i h.symm (lt_of_le_of_ne (le_of_not_gt w) h.symm)
 obtain ⟨r, s, t⟩ := (Ioo_infinite w).exists_notMem_finset (K.image f)
 refine ⟨r, ⟨(m _ i).1.trans s.1, s.2.trans (m _ j).2⟩, fun z n l => t
     (Finset.mem_image.mpr ⟨_, n, l⟩),
      (Finset.ssubset_iff_of_subset (Finset.filter_subset ..)).2 ⟨b, j,
          fun n => s.2.not_gt (Finset.mem_filter.1 n).2⟩,
      (Finset.ssubset_iff_of_subset (Finset.filter_subset ..)).2
         ⟨a, i, fun n => (Finset.mem_filter.1 n).2 s.1⟩⟩

lemma InteriorPunctures.exists_cut (s : InteriorPunctures U K x y) (w : 1 < K.card) :
    Bisect x K Prod.fst ∨ Bisect y K Prod.snd := by
 obtain ⟨a, i, b, j, v⟩ := Finset.one_lt_card.mp w
 by_cases h : a.1 = b.1
 · exact .inr <| bisect_between (fun _ k=>(s.inside k).2) i j
      (fun k => v (Prod.ext h k))
 exact .inl <| bisect_between (fun _ k=>(s.inside k).1) i j h

structure UnionProduct (K : Finset RealPlane) (D : Finset RealPlane→Set G) : Prop where
  one_mem : 1 ∈ D ∅
  mul_mem : ∀{l m g h}, l ⊆ K→m ⊆ K→ Disjoint l m→g ∈ D l→h ∈ D m→g*h ∈ D (l∪m)

variable {D : Finset RealPlane→Set G} {b : RealPlane}

theorem rectangle_circuit_mem
 (h : PathCharacter U H)(t : UnionProduct K D)
 (a : ∀z ∈ K, ∀x y : OrientedInterval, InteriorPunctures U {z} x y → ∀ g ∈ transportValues U H b
     (lowerLeft x y),
      (g ◩ circuit H x y) ∈ D {z})
 (v : InteriorPunctures U K x y) :
    ∀g ∈ transportValues U H b (lowerLeft x y), (g ◩ circuit H x y) ∈ D K := by
 induction K using Finset.strongInductionOn generalizing x y
 rename_i K ih
 intro g i
 have sub (j : Finset RealPlane)(m : j ⊂ K)
   {p q : OrientedInterval} (v : InteriorPunctures U j p q) :=
    ih j m ⟨t.one_mem, fun l r d => t.mul_mem (l.trans m.subset) (r.trans m.subset) d⟩
         (fun z k => a z (m.subset k)) v
 rcases lt_trichotomy K.card 1 with w|w|w
 · obtain rfl : K=∅:=Finset.card_eq_zero.mp (by omega)
   rw[h.circuit (by simpa using v.punctured_subset), map_one]
   exact t.one_mem
 · obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp w
   exact a z (Finset.mem_singleton_self _) x y v g i
 rcases v.exists_cut w with ⟨r,s,z,d,e⟩ | ⟨r,s,z,d,e⟩
 · obtain ⟨l, o⟩ := v.cut_vertical s z
   rw[v.supported_boundary.circuit_horizontal h (OrientedInterval.span s), map_mul, ←conj_mul]
   have j :
       H (horizontalPath (OrientedInterval.lower s) y.left) ∈ transportValues U H (lowerLeft x y)
         (lowerLeft (x.upper s) y) :=
          by simpa[horizontalPath,lowerLeft,OrientedInterval.lower,OrientedInterval.upper] using l.supported_boundary.bottom.mem_transportSet (H:=H)
   have HH := t.mul_mem e.subset d.subset
     (Finset.disjoint_filter_filter_not _ _ _).symm (sub _ e o _ (h.chain i j)) (sub _ d l _ i)
   rw [Finset.union_comm, Finset.filter_union_filter_not_eq] at HH
   exact HH
 · obtain ⟨l, o⟩ := v.cut_horizontal s z
   rw[v.supported_boundary.circuit_vertical h (OrientedInterval.span s), map_mul, ←conj_mul]
   have j :
       H (verticalPath (OrientedInterval.lower s) x.left) ∈ transportValues U H (lowerLeft x y)
         (lowerLeft x (y.upper s)) :=
         by simpa[verticalPath,lowerLeft,OrientedInterval.lower,OrientedInterval.upper] using l.supported_boundary.left.mem_transportSet (H:=H)
   simpa only[Finset.filter_union_filter_not_eq] using t.mul_mem d.subset e.subset
      (Finset.disjoint_filter_filter_not _ _ _) (sub _ d l _ i) (sub _ e o _ (h.chain i j))

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

section
variable {X Y : Type}[TopologicalSpace X][TopologicalSpace Y]

omit [TopologicalSpace X][TopologicalSpace Y] in
lemma pathConcat_rel {p a : Time→X} {q b : Time→Y} {P : X→Y→Prop}
  (j : ∀z, P (p z) (q z)) (k : ∀z, P (a z) (b z)) :
  ∀z, P ((p |>+ a) z) ((q |>+ b) z) := by
 intro z; unfold loopJoin;split
 · exact j _
 exact k _

end

def contour (x y : OrientedInterval) :=
 horizontalPath x y.left |>+ verticalPath y x.right |>+
     (horizontalPath x y.right ∘ unitInterval.symm) |>+ (verticalPath y x.left ∘ unitInterval.symm)

variable {x y p q : OrientedInterval}
variable {U : Set RealPlane} {G : Type} [Group G] {H : (Time → RealPlane) → G}

@[simp] lemma contour_zero (x y : OrientedInterval) : contour x y 0 = lowerLeft x y := by
  simp[contour, horizontalPath, lowerLeft]

@[simp] lemma contour_one (x y : OrientedInterval) : contour x y 1 = lowerLeft x y := by
  simp[contour, verticalPath, lowerLeft]

lemma BoundaryPaths.supported_boundary (a : BoundaryPaths U x y) :
     ContinuousInto (contour x y) U := by
 exact a.bottom.concat (a.right.concat ((a.top.comp_left unitInterval.continuous_symm).concat
      (a.left.comp_left unitInterval.continuous_symm) (by simp[horizontalPath,verticalPath]))
      (by simp[horizontalPath,verticalPath])) (by simp[horizontalPath,verticalPath])

lemma contour_val (h : PathCharacter U H) (a : BoundaryPaths U x y) :
     H (contour x y) = circuit H x y := by
 let j := (a.top.comp_left unitInterval.continuous_symm).concat
          (a.left.comp_left unitInterval.continuous_symm) (by simp[horizontalPath, verticalPath])
 let m := a.right.concat j (by simp[horizontalPath, verticalPath])
 rw [contour, h.map_concat a.bottom m (by simp[horizontalPath, verticalPath]),
     h.map_concat a.right j (by simp[horizontalPath, verticalPath]),
     h.map_concat (a.top.comp_left unitInterval.continuous_symm)
       (a.left.comp_left unitInterval.continuous_symm) (by simp[horizontalPath, verticalPath]),
     h.map_reverse a.top, h.map_reverse a.left]
 simp [circuit, mul_assoc]

lemma rect_convex (x y : OrientedInterval) : Convex ℝ (rect x y) :=
    (convex_Icc ..).prod (convex_Icc ..)

lemma contour_rect (x y : OrientedInterval) : ContinuousInto (contour x y) (rect x y) :=
  (show InteriorPunctures (rect x y) ∅ x
      y from ⟨by simp, sdiff_subset⟩).supported_boundary.supported_boundary

variable {z : RealPlane}

lemma contour_avoids (m : z ∈ rectInterior x y) (n : z ∈ rectInterior p q)
    (s : Time) :
    ∀t, (1-s.val) • contour x y t+s.val • contour p q t ≠ z := by
 have w : s.val ∈ Icc (0 : ℝ) 1 := s.prop
 have h := sub_nonneg.2 w.2
 have u := w.1
 let P := fun a b => (1-s.val) • (a : RealPlane)+s.val • (b : RealPlane) ≠ z
 refine pathConcat_rel (P := P) ?_ (pathConcat_rel (P := P) ?_ (pathConcat_rel (P := P) ?_ ?_))
 · have T := convex_Iio (𝕜 := ℝ) z.2 m.2.1 n.2.1 h u (by ring)
   exact fun _ e => ne_of_lt T (congr_arg Prod.snd e)
 · have T := convex_Ioi (𝕜 := ℝ) z.1 m.1.2 n.1.2 h u (by ring)
   exact fun _ e => T.ne' (congr_arg Prod.fst e)
 · have T := convex_Ioi (𝕜 := ℝ) z.2 m.2.2 n.2.2 h u (by ring)
   exact fun _ e => T.ne' (congr_arg Prod.snd e)
 · have T := convex_Iio (𝕜 := ℝ) z.1 m.1.1 n.1.1 h u (by ring)
   exact fun _ e => ne_of_lt T (congr_arg Prod.fst e)

variable {T : Type} [TopologicalSpace T] {J : (Time→T)→G} {V : Set T}

lemma PathCharacter.conjugate_homotopic {f : Time×Time→T} (k : PathCharacter V J)
   (a : ContinuousInto f V)(e : ∀ t, f (0, t) = f (1, t)) :
   ∃ g ∈ transportValues V J (f (0, 0)) (f (0, 1)),
      J (fun t => f (t, 0)) = g ◩ J (fun t => f (t, 1)) := by
  let p : ContinuousInto (fun t => f (0, t)) V :=
    a.comp_left (show Continuous (fun t => (0, t)) by fun_prop)
  have m := k.square a
  rw[←funext e] at m
  exact ⟨_, p.mem_transportSet, by rw[MulAut.conj_apply, ←m, mul_inv_cancel_right]⟩

lemma InteriorPunctures.circuit_conjugate (h : PathCharacter U H)
   (a : InteriorPunctures U {z} x y)
   (b : z ∈ rectInterior p q)
   (d : rect p q ⊆ rect x y) :
   ∃ g ∈ transportValues U H (lowerLeft x y) (lowerLeft p q), circuit H x y =
     g ◩ circuit H p q := by
 let f : Time×Time→RealPlane := fun u => (1-u.2.val) • contour x y u.1+u.2.val • contour p q u.1
 have m := a.inside (Finset.mem_singleton_self _)
 have l := contour_rect x y
 have r := (contour_rect p q).mono d
 have u : ContinuousInto f U := by
  constructor
  · have := l.continuous
    have c := r.continuous
    unfold f; fun_prop
  rintro ⟨t, s⟩
  exact a.punctured_subset ⟨rect_convex _ _ (l.mem t) (r.mem t) (sub_nonneg.mpr s.prop.2)
    s.prop.1 (by ring),by simpa [f] using contour_avoids m b s t⟩
 have v : InteriorPunctures U {z} p q := ⟨by simpa, fun _ k => a.punctured_subset ⟨d k.1, k.2⟩⟩
 rw [←contour_val h a.supported_boundary, ←contour_val h v.supported_boundary]
 simpa only [f, show (0 : Time).val = (0 : ℝ) from rfl, show (1 : Time).val = (1 : ℝ) from rfl,
     sub_zero, contour_zero,
       sub_self, zero_smul, one_smul, add_zero, zero_add] using
       h.conjugate_homotopic u (by simp [f])

def centeredRange : OrientedInterval := ⟨-1, 1, by norm_num⟩

def radiusRange (x r : ℝ) (v : 0 < r) : OrientedInterval := ⟨x-r, x+r, by linarith⟩

lemma ball_band {r : ℝ} (v : 0 < r) (x : ℝ) : (radiusRange x r v).interval = closedBall x r := by
 ext y; simp only [radiusRange, OrientedInterval.interval, mem_Icc, mem_closedBall, Real.dist_eq, abs_le];constructor
 all_goals intro _;constructor <;> linarith

lemma interior_eq_ball {r : ℝ} (v : 0 < r) (x : ℝ) : (radiusRange x r v).interior = ball x r := by
 ext y;simp [radiusRange, OrientedInterval.interior, mem_ball, Real.dist_eq, abs_lt];constructor
 all_goals intro _;constructor <;> linarith

lemma rect_ball {r : ℝ} (v : 0 < r) (z : RealPlane) :
    rect (radiusRange z.1 r v) (radiusRange z.2 r v) = closedBall z r := by
 ext y; simp only [rect, ball_band, mem_closedBall, Prod.dist_eq, max_le_iff];rfl

def unitSquareLoop := contour centeredRange centeredRange

lemma comp_loopJoin {X Y : Type} (f : X→Y) (p q : Time→X) :
 f∘(p|>+q) = (f∘p)|>+(f∘q) := by
 ext;rw[comp_apply]; unfold loopJoin;split <;> rfl

def translateScale (z : RealPlane) (r : ℝ) := fun y : RealPlane => z+r • y

lemma contour_crop (z : RealPlane) {r : ℝ} (d : 0 < r) :
    translateScale z r ∘ unitSquareLoop = contour (radiusRange z.1 r d) (radiusRange z.2 r d) := by
 unfold unitSquareLoop contour
 rw [comp_loopJoin, comp_loopJoin, comp_loopJoin]
 congr 1
 on_goal 2 => congr 1
 on_goal 3 => congr 1
 all_goals
   ext
   all_goals simp [translateScale, comp_apply, horizontalPath, verticalPath, radiusRange, centeredRange, OrientedInterval.param]
   all_goals ring

lemma contour_transportValues (h : PathCharacter U H)
   (a : InteriorPunctures U {z} x y)
   (r : ℝ)(v : 0 < r)(w : closedBall z r ⊆ rect x y) :
   ∃ g ∈ transportValues U H (lowerLeft x y) (translateScale z r (unitSquareLoop 0)),
       circuit H x y = g ◩ H (translateScale z r ∘ unitSquareLoop) := by
 let p := radiusRange z.1 r v
 let q := radiusRange z.2 r v
 have d:rect p q⊆ rect x y:=by rwa[rect_ball]
 have b:z∈rectInterior p q:=⟨by rw[interior_eq_ball];exact mem_ball_self v,
                         by rw[interior_eq_ball];exact mem_ball_self v⟩
 have u : InteriorPunctures U {z} p q := ⟨by simpa, fun _ t => a.punctured_subset ⟨d t.1, t.2⟩⟩
 rw [show translateScale z r (unitSquareLoop 0) = (translateScale z r∘ unitSquareLoop) 0 from rfl,
     contour_crop _ v, contour_zero, contour_val h u.supported_boundary]
 exact a.circuit_conjugate h b d

variable {K : Finset RealPlane} {D : Finset RealPlane→Set G}

lemma small_rectangle_circuit_mem {b : RealPlane}
    (h : PathCharacter U H)(t : UnionProduct K D)
    (a : ∀ z ∈ K, ∀ᶠ r : ℝ in 𝓝[>] 0,
         ∀g ∈ transportValues U H b (translateScale z r (unitSquareLoop 0)),
             (g ◩ H (translateScale z r ∘ unitSquareLoop)) ∈ D {z})
    (v : InteriorPunctures U K x y) :
    ∀g ∈ transportValues U H b (lowerLeft x y), (g ◩ circuit H x y) ∈ D K := by
 refine rectangle_circuit_mem h t ?_ v
 intro z i p q j g l
 have u := j.inside (Finset.mem_singleton_self z)
 have m : rect p q∈𝓝 z := prod_mem_nhds_iff.mpr
   ⟨Icc_mem_nhds u.1.1 u.1.2, Icc_mem_nhds u.2.1 u.2.2⟩
 obtain ⟨w, f, k⟩ := nhds_basis_closedBall.mem_iff.mp m
 obtain ⟨r, a1, a2, a3⟩ := (Eventually.and (f := 𝓝[>] (0 : ℝ)) self_mem_nhdsWithin
    ((eventually_le_nhds f).filter_mono nhdsWithin_le_nhds |>.and (a z i))).exists
 obtain ⟨y, t, d⟩ := contour_transportValues h j r a1
    ((closedBall_subset_closedBall a2).trans k)
 rw[d, ←conj_mul]; exact a3 _ (h.chain l t)

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Meridians near a puncture. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

variable {z : RealPlane} {U V : Set RealPlane}
variable {W : Set RealPlane} {G : Type} [Group G] {H : (Time → RealPlane) → G}

def squareLoop (z : RealPlane) (r : ℝ) := translateScale z r ∘ unitSquareLoop

lemma squareLoop_closed (r : ℝ) : squareLoop z r 1 = squareLoop z r 0 := by
  simp[squareLoop, unitSquareLoop]

lemma eventually_punctured_iff {X : Type*} [TopologicalSpace X] {x : X} {P : X→Prop} :
   (∀ᶠ y in 𝓝[≠] x, P y) ↔ (∀ᶠy in 𝓝 x, y ≠ x→P y) :=
 eventually_nhdsWithin_iff

lemma squareLoop_small (u : U∈𝓝[≠] z) :
   ∀ᶠr : ℝ in 𝓝[>] 0, ContinuousInto (squareLoop z r) U := by
 obtain ⟨δ, m, k⟩ := nhds_basis_closedBall.mem_iff.mp (eventually_punctured_iff.mp u)
 filter_upwards[self_mem_nhdsWithin, (eventually_le_nhds m).filter_mono nhdsWithin_le_nhds] with r
   (s : 0 < r) t
 rw [squareLoop, contour_crop z s]
 suffices h :
     InteriorPunctures U {z} (radiusRange z.1 r s)
       (radiusRange z.2 r s) from h.supported_boundary.supported_boundary
 constructor
 · simp[rectInterior, interior_eq_ball, s]
 · rw[rect_ball]
   intro x i
   exact k (closedBall_subset_closedBall t i.1) (by simpa using i.2)

lemma HomotopicOn.conjugate {X Y : Type}[TopologicalSpace X][TopologicalSpace Y] {V : Set X}
    {A R : Set Y}
 {f g : Y→X}{J : (Time→X)→G}
 {p : Time→Y}
 (k : PathCharacter V J) (q : DifferentialTopology.HomotopicOn f g A V R)
   (b : ContinuousInto p A)(l : p 1 = p 0) :
 ∃d ∈ transportValues V J (f (p 0)) (g (p 0)), J (f∘p) = d ◩ J (g ∘ p) := by
 obtain ⟨a, t⟩ := q
 have := b.continuous
 let m : Time×Time→X := fun z => a (z.2.val, p z.1)
 have w : ContinuousInto m V :=
      ContinuousInto.comp_right (g := a) (show ContinuousInto (fun z : Time×Time => (z.2.val, p z.1))
           (timeInterval×ˢA) from ⟨by fun_prop,fun z=>⟨z.2.prop,b.mem _⟩⟩) t.cont t.maps
 have n := k.conjugate_homotopic w (by simp [m, l])
 have c1 (r) : m (r, 0) = f (p r) := t.left (b.mem r)
 have c2 (r) : m (r, 1) = g (p r) := t.right (b.mem r)
 simpa only [c1, c2, comp_def] using n

variable {f : RealPlane→RealPlane}

def lineAt (M : RealPlane→L[ℝ] RealPlane) (z : RealPlane) := fun y => M (y-z)

lemma linearize
 (k : U∈𝓝[≠] (0 : RealPlane))(a : RegularAt f z)(e : f z = 0) :
 ∃V∈𝓝[≠] z, DifferentialTopology.HomotopicOn f (lineAt (ambientDeriv f z) z) V U := by
 let m : RealPlane→L[ℝ]RealPlane := ambientDeriv f z
 let g : ℝ×RealPlane→RealPlane := fun q => (1-q.1) • f q.2 + q.1 • m (q.2-z)
 have ef (s):g (s,z)=0:=by simp[g,e]
 have d (s) : RegularAt (track g) (s, z) := by
    have fs := a.smoothAt
    have : SmoothAt g (s,z):= by unfold g;fun_prop
    refine RegularAt.track (RegularAt.of_invertible (this.right) ?_) this
    convert! a.invertible using 1
    apply ContinuousLinearMap.ext
    intro v
    unfold g
    simp [ambientDerivProc]
    rw [sub_smul, one_smul]; exact sub_add_cancel _ _
 have K :=
   OAI.Topology.Compactness.eventually_forall_of_prod_nhds (isCompact_Icc (a := (0 : ℝ)) (b := 1))
     (y := z)
    (q := fun u t => ContinuousAt g (t, u) ∧ (u ≠ z→g (t, u) ∈ U))
 have w :
     ∀ t : ℝ, ∀ᶠv : RealPlane×ℝ in 𝓝 (z, t), ContinuousAt g (v.2, v.1) ∧
       (v.1 ≠ z→g (v.2, v.1) ∈ U) := by
   intro t
   have l : Tendsto Prod.swap (𝓝 (z, t)) (𝓝 (t, z)) := continuous_swap.continuousAt
   obtain ⟨P, o, j⟩ := (d t).toImmersionAt.inj
   have h: SmoothAt g (t,z):=by have := a.smoothAt; unfold g;fun_prop
   filter_upwards[l.eventually h.eventually, l.eventually o,
       (show Tendsto (fun v : RealPlane×ℝ => (v.2, z)) (𝓝 (z, t)) (𝓝 (t, z)) from continuousAt_snd.prodMk_nhds tendsto_const_nhds).eventually o,
       (h.cont.tendsto.comp l).eventually (ef t ▸ eventually_punctured_iff.mp k)] with v l i r m
   refine ⟨l.cont, fun u => m (fun b => u (congr_arg Prod.snd (j i r (Prod.ext rfl ?_))))⟩
   exact b.trans ((ef _).trans (ef _).symm)
 specialize K (fun t _ => w t)
 refine ⟨{u| u≠z ∧ ∀ t∈timeInterval, ContinuousAt g (t,u) ∧ (u≠z→g (t,u)∈U)},
      eventually_punctured_iff.mpr (K.mono fun _ b e' => ⟨e', b⟩), g, ?_⟩
 exact ⟨fun p h => (h.2.2 _ h.1).1.continuousWithinAt,
      fun _ h => (h.2.2 _ h.1).2 h.2.1,
      fun _ _=>by simp[g],
      fun _ _=>by simp[g,m,lineAt],
      fun _ _ _ _ i => i.elim⟩

variable {M : RealPlane→L[ℝ]RealPlane}

lemma homotopic_linear_of_sign
 (k : U∈𝓝[≠] (0 : RealPlane))(a : RegularAt f z)(e : f z = 0)
 (b : M.IsInvertible)(m : detSign M = detSign (ambientDeriv f z)) :
 ∃V∈𝓝[≠] z, DifferentialTopology.HomotopicOn f (lineAt M z) V U := by
 obtain ⟨V, l, w⟩ := linearize k a e
 obtain ⟨p, c, i, j, r⟩ := exists_invertible_path a.invertible b m
 let g : ℝ×RealPlane→RealPlane := fun s => p s.1 (s.2-z)
 have B:Continuous g:=by unfold g;fun_prop
 have K :=
   OAI.Topology.Compactness.eventually_forall_of_prod_nhds (isCompact_Icc (a := (0 : ℝ)) (b := 1))
     (y := z)
    (q := fun u t => u ≠ z→g (t, u) ∈ U)
    (fun t _ => show ∀ᶠv in 𝓝 (z, t), v.1 ≠ z→g (v.2, v.1) ∈ U from
       ((show Tendsto (g∘Prod.swap) (𝓝 (z, t)) (𝓝 0) from by
         have := (B.comp continuous_swap).tendsto (z, t)
         simpa [g] using this).eventually (eventually_punctured_iff.mp k)).mono fun v h hne =>
           h (fun y=>sub_ne_zero.mpr hne ((r v.2).injective (by simpa [g] using y))))
 let T := {u | u≠z∧∀ t∈timeInterval,g (t,u)∈U}
 refine ⟨V∩T, inter_mem l (eventually_punctured_iff.mpr (K.mono fun _ h e' => ⟨e',
         fun t u => h t u e'⟩)),
   (w.weaken inter_subset_left Subset.rfl Subset.rfl).trans
     ⟨g,B.continuousOn,fun _ h=>h.2.2.2 _ h.1,fun _ _=>by simp[g,i,lineAt],
        fun _ _=>by simp[g,j,lineAt],fun _ _ _ _ n=>n.elim⟩⟩

def swapCoords := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap

lemma invertible_swapCoords : swapCoords.IsInvertible := ⟨_, rfl⟩

lemma detSign_swapCoords : detSign swapCoords = -1 := by
 let P := ContinuousLinearMap.fst ℝ ℝ ℝ
 let Q := ContinuousLinearMap.snd ℝ ℝ ℝ
 let N := (P+Q).prod (P-Q)
 let J : ℝ→L[ℝ]ℝ := (-1 : ℝ) • (1 : ℝ→L[ℝ]ℝ)
 have i : J.det < 0 := by
    have := LinearMap.det_smul (-1 : ℝ) (1 : ℝ→ₗ[ℝ]ℝ)
    show LinearMap.det ((-1 : ℝ)•(1 : ℝ→ₗ[ℝ]ℝ)) < _
    rw [this]
    simp
 let K := (1 : ℝ→L[ℝ]ℝ).prodMap J
 have u : N.IsInvertible := invertible_inj (by
    rintro ⟨x, y⟩ ⟨u, v⟩ h
    simp[N, P, Q] at *
    constructor <;> linarith)
 have v : K.IsInvertible := by
    apply invertible_inj
    rintro ⟨x, y⟩ ⟨u, v⟩ h
    simpa[K, J] using h
 have e: swapCoords ∘L N=N ∘L K:=by ext <;> simp[swapCoords,N,K,P,Q,J]
 exact mul_right_cancel (show detSign swapCoords*detSign N = -1*detSign N by
       rw [←detSign_comp invertible_swapCoords u, e, detSign_comp u v,
           detSign_prod (invertible_one ℝ)
         (invertible_det.mpr i.ne), detSign_minus i, detSign_one, one_mul, mul_comm])

lemma contour_swapCoords (h : PathCharacter U H) {x : OrientedInterval} (b : BoundaryPaths U x x) :
   H (swapCoords ∘ contour x x) = (H (contour x x))⁻¹ := by
 let P := b.right.comp_left unitInterval.continuous_symm
 let Q := b.bottom.comp_left unitInterval.continuous_symm
 have i := P.concat Q (by simp[horizontalPath, verticalPath])
 have j := b.top.concat i (by simp[horizontalPath, verticalPath])
 rw [contour_val h b, contour, comp_loopJoin, comp_loopJoin, comp_loopJoin]
 change H (verticalPath x x.left |>+ horizontalPath x x.right |>+
    (verticalPath x x.right∘unitInterval.symm) |>+ (horizontalPath x x.left∘unitInterval.symm)) = _
 rw [h.map_concat b.left j (by simp[horizontalPath, verticalPath]),
   h.map_concat b.top i (by simp[horizontalPath, verticalPath]),
   h.map_concat P Q (by simp[horizontalPath, verticalPath]),
   h.map_reverse b.right, h.map_reverse b.bottom]
 simp[circuit, mul_assoc]

lemma transport_swapCoords (h : PathCharacter U H) (u : U∈𝓝[≠](0 : RealPlane)) :
    ∀ᶠr in 𝓝[>] 0, H (swapCoords ∘ squareLoop 0 r) = (H (squareLoop 0 r))⁻¹ := by
 obtain ⟨δ, m, k⟩ := nhds_basis_closedBall.mem_iff.mp (eventually_punctured_iff.mp u)
 filter_upwards[self_mem_nhdsWithin, (eventually_le_nhds m).filter_mono nhdsWithin_le_nhds] with r
   (s : 0 < r) l
 rw [squareLoop, contour_crop _ s]
 suffices b :
     InteriorPunctures U {0} (radiusRange (0 : RealPlane).1 r s)
       (radiusRange (0 : RealPlane).2 r s) from
    contour_swapCoords h b.supported_boundary
 constructor
 · simp[rectInterior, interior_eq_ball, s]
 rw[rect_ball]
 intro x i
 exact k (closedBall_subset_closedBall l i.1) (by simpa using i.2)

lemma squareLoop_fix
 (h : PathCharacter U H) (k : U∈𝓝[≠] (0 : RealPlane))(a : RegularAt f z)(e : f z = 0)
 (b : M.IsInvertible)(m : detSign M = detSign (ambientDeriv f z)) :
 ∀ᶠr in 𝓝[>]0, ∃g ∈ transportValues U H (f (squareLoop z r 0)) (M (squareLoop 0 r 0)),
   H (f∘squareLoop z r) =
   g ◩ H (M ∘ squareLoop 0 r) := by
  obtain ⟨V, v, j⟩ := homotopic_linear_of_sign k a e b m
  filter_upwards[squareLoop_small v] with r i
  simpa[squareLoop, lineAt, translateScale, comp_def] using! HomotopicOn.conjugate h j i
    (squareLoop_closed r)

theorem squareLoop_detSign
 (h : PathCharacter U H) (k : U∈𝓝[≠] (0 : RealPlane))(a : RegularAt f z)(e : f z = 0) :
 ∀ᶠr in 𝓝[>]0, ∃g ∈ transportValues U H (f (squareLoop z r 0)) (squareLoop 0 r 0),
   H (f∘squareLoop z r) =
   g ◩ ((H (squareLoop 0 r)) ^ (detSign (ambientDeriv f z) : ℤ)) := by
 rcases detSign_split a.invertible with ⟨s,-⟩|⟨s,-⟩
 · erw[s];simpa[show ⇑(1 : RealPlane→L[ℝ]RealPlane) = id from rfl] using squareLoop_fix h k a e (invertible_one RealPlane) ((detSign_one RealPlane).trans s.symm)
 filter_upwards[transport_swapCoords h k, squareLoop_fix h k a e invertible_swapCoords
     (detSign_swapCoords.trans s.symm)] with r u v
 have Z:swapCoords (squareLoop 0 r 0)=squareLoop 0 r 0:=by simp[swapCoords,squareLoop,unitSquareLoop,translateScale,lowerLeft]
 erw [s]; simpa [Z, u] using v

end

end OAI.Geometry.DifferentialTopology.Surgery
