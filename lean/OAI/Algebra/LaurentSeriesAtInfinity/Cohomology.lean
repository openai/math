import OAI.Algebra.LaurentSeriesAtInfinity.Grading

/-!
Lifting primitives coefficient by coefficient gives a cohomology comparison after localization.
-/

namespace OAI.Algebra.LaurentSeriesAtInfinity

noncomputable section

open BigradedComplex OAI.CategoryTheory.BigradedDG

section
variable {X : Cochain} {r : Degree} {x : X}

lemma class_sub {y : X} (hx : X.d x = 0) (hy : X.d y = 0) :
    X.cl (x-y) (by rw [map_sub, hx, hy, sub_self]) = X.cl x hx - X.cl y hy :=
  map_sub X.onto (⟨x, hx⟩ : X.cycles) ⟨y, hy⟩

lemma exists_primitive (g : x ∈ X.G (r+step)) (c : X.d x = 0) (e : X.cl x c = 0) :
    ∃ y ∈ X.G r, X.d y = x := by
  obtain ⟨v, hv⟩ := (X.cl_eq0 c).mp e
  exact ⟨X.cx.proj r v, X.cx.mem_component.mpr (X.cx.proj_idempotent ..), by
    rw [← add_sub_cancel_right r step, ← X.d_proj, hv, X.cx.mem_component.mp g]⟩

end

section Stroke
variable {I J : Type} {X : I → Cochain} {Y : J → Cochain} {W : Cochain}

structure ProductChainMap (X : I → Cochain) (W : Cochain) where
  op : (∀ i, X i) →ₗ[ℂ] W
  homogeneous {r x} : (∀ i, x i ∈ (X i).G r) → op x ∈ W.G r
  d (x) : W.d (op x) = op (fun i => (X i).d (x i))
  onCohomology : (∀ i, Morita.Cohomology (X i)) → Morita.Cohomology W
  map_class (x) (cx : ∀ i, (X i).d (x i) = 0) (c) :
    W.cl (op x) c = onCohomology (fun i => (X i).cl _ (cx i))
  proj (x r) :
    W.coh.cx.proj r (onCohomology x) = onCohomology (fun i => (X i).coh.cx.proj r (x i))

namespace ProductChainMap

lemma closed (F : ProductChainMap X W) {x} (h : ∀ i, (X i).d (x i) = 0) :
    W.d (F.op x) = 0 := by
  rw [F.d, show (fun i => (X i).d (x i)) = 0 by exact funext h, map_zero]

def fromComponent (i : I) (f : Hom (X i) W) : ProductChainMap X W where
  op := f.map.comp (LinearMap.proj i)
  homogeneous h := f.preservesDegree (h i)
  d x := (f.comm (x i)).symm
  onCohomology x := mapH f (x i)
  map_class _ _ _ := rfl
  proj x r := (hom_proj (mapH f) r (x i)).symm

def zero : ProductChainMap X W where
  op := 0
  homogeneous _ := Submodule.zero_mem _
  d _ := map_zero W.d
  onCohomology _ := 0
  map_class _ _ c := W.cl_zero c
  proj _ r := map_zero (W.coh.cx.proj r)

def sub (F G : ProductChainMap X W) : ProductChainMap X W where
  op := F.op - G.op
  homogeneous h := Submodule.sub_mem _ (F.homogeneous h) (G.homogeneous h)
  d x := by simp [F.d,G.d]
  onCohomology x := F.onCohomology x - G.onCohomology x
  map_class x cx c := (class_sub (F.closed cx) (G.closed cx)).trans (by rw [F.map_class x cx, G.map_class x cx])
  proj x r := by rw [map_sub, F.proj, G.proj]

lemma onCohomology_zero (F : ProductChainMap X W) : F.onCohomology 0 = 0 := by
  have cx : ∀ i, (X i).d 0 = 0 := fun _ => map_zero _
  rw [← show (fun i => (X i).cl _ (cx i)) = 0 from funext fun _ => Cochain.cl_zero ..]
  refine (F.map_class (0 : ∀ i, X i) cx (F.closed cx)).symm.trans ?_
  exact (W.cl_eq0 _).mpr ⟨0, (map_zero _).trans (map_zero _).symm⟩

def onProductCohomology (F : ∀ j, ProductChainMap X (Y j)) (x : ∀ i, Morita.Cohomology (X i)) :
    ∀ j, Morita.Cohomology (Y j) :=
  fun j => (F j).onCohomology x

structure CohomologyBounds (F : ∀ j, ProductChainMap X (Y j)) (p : Degree) : Prop where
  ker (x) : (∀ i, Morita.Homogeneous (p+step) (x i)) → onProductCohomology F x = 0 → x = 0
  surj (y) : (∀ j, Morita.Homogeneous p (y j)) → ∃ x, onProductCohomology F x = y

lemma bounds_of_bijective {F : ∀ j, ProductChainMap X (Y j)}
    (h : Function.Bijective (onProductCohomology F)) (p) :
    CohomologyBounds F p :=
  ⟨fun _ _ e => h.1 (e.trans (funext fun j => (F j).onCohomology_zero).symm),
   fun y _ => h.2 y⟩

lemma lift_boundary {F : ∀ j, ProductChainMap X (Y j)} {p : Degree}
    (hf : CohomologyBounds F (p+step))
    {e : ∀ i, X i} {o : ∀ j, Y j}
    (ge : ∀ i, e i ∈ (X i).G (p+step+step))
    (go : ∀ j, o j ∈ (Y j).G (p+step))
    (ce : ∀ i, (X i).d (e i) = 0)
    (co : ∀ j, (Y j).d (o j) = (F j).op e) :
    ∃ (x : ∀ i, X i) (y : ∀ j, Y j),
      (∀ i, x i ∈ (X i).G (p+step)) ∧ (∀ j, y j ∈ (Y j).G p) ∧
      (∀ i, (X i).d (x i) = e i) ∧
      ∀ j, (Y j).d (y j) + (F j).op x = o j := by
  have k := hf.ker (fun i => (X i).cl _ (ce i)) (fun i => (X i).cl_G _ (ge i))
    (funext fun j => ((F j).map_class e ce ((F j).closed ce)).symm.trans
      (((Y j).cl_eq0 _).mpr ⟨_, co j⟩))
  choose x gx dx using fun i => exists_primitive (ge i) (ce i) (congrFun k i)
  let v j := o j - (F j).op x
  have gv j : v j ∈ (Y j).G (p+step) := Submodule.sub_mem _ (go j) ((F j).homogeneous gx)
  have cv j : (Y j).d (v j) = 0 := by
    rw [show v j = _ from rfl, map_sub, co, (F j).d, funext dx, sub_self]

  obtain ⟨a, ha⟩ := hf.surj (fun j => (Y j).cl _ (cv j)) (fun j => (Y j).cl_G _ (gv j))
  choose u gu cu eu using fun i =>
    (X i).surj_G ((X i).coh.cx.mem_component.mpr ((X i).coh.cx.proj_idempotent (p+step) (a i)))
  have hv j : (Y j).cl _ ((F j).closed cu) = (Y j).cl _ (cv j) := by
    have h : (F j).onCohomology a = (Y j).cl _ (cv j) := congrFun ha j
    rw [(F j).map_class u cu, funext eu, ← (F j).proj, h]
    exact (Y j).coh.cx.mem_component.mp ((Y j).cl_G _ (gv j))
  let y j := Morita.primitiveOfEq (gv j) ((F j).homogeneous gu) (hv j).symm
  refine ⟨x+u, fun j => (y j).val, fun i => Submodule.add_mem _ (gx i) (gu i),
    fun j => by simpa using (y j).degree,
    fun i => by rw [Pi.add_apply, map_add, dx, cu, add_zero], fun j => ?_⟩
  rw [(y j).boundary, map_add]
  unfold v; abel

lemma lift_boundary_single {X Y : Cochain} {p : Degree} {f : Hom X Y} {e : X} {o : Y}
    (hf : Function.Bijective (mapH f))
    (ge : e ∈ X.G (p+step+step)) (go : o ∈ Y.G (p+step))
    (ce : X.d e = 0) (co : Y.d o = f e) :
    ∃ x ∈ X.G (p+step), X.d x = e ∧ ∃ y ∈ Y.G p, Y.d y + f x = o := by
  let F : Unit → ProductChainMap (fun _ : Unit => X) Y := fun _ => fromComponent () f
  have h : Function.Bijective (onProductCohomology F) :=
    ⟨fun _ _ h => funext fun | () => hf.1 (congrFun h ()), fun y =>
      (hf.2 (y ())).imp' (fun x _ => x) (fun _ h => funext fun | () => h)⟩
  obtain ⟨x, y, g, k, a, b⟩ := lift_boundary (e := fun _ => e) (o := fun _ => o)
    (bounds_of_bijective h (p+step)) (fun _ => ge) (fun _ => go) (fun _ => ce) (fun _ => co)
  exact ⟨x (), g (), a (), y (), k (), b ()⟩

end ProductChainMap
end Stroke

variable {X Y : Cochain} {D : Differential X} {E : Differential Y}
variable {r : Degree} {i : ℤ} {l : Bool}

namespace Differential

/-- Chain map of deformed complexes of a given leading symbol. -/
structure Lift (D : Differential X) (E : Differential Y)
    (F : LaurentSeriesAtInfinity X →ₗ[ℂ] LaurentSeriesAtInfinity Y) (f : Hom X Y) :
    Prop where
  symbol : Symbol F f
  homogeneous {r x : _} : Homogeneous r x → Homogeneous r (F x)
  d (x) : E.op (F x) = F (D.op x)

namespace Lift

variable {F : LaurentSeriesAtInfinity X →ₗ[ℂ] LaurentSeriesAtInfinity Y} {f : Hom X Y}

lemma lift_boundary (h : Lift D E F f) (hf : Function.Bijective (mapH f))
    {a : LaurentSeriesAtInfinity X} {b : LaurentSeriesAtInfinity Y}
      (ga : Homogeneous (r+step+step) a) (gb : Homogeneous (r+step) b)
    (ba : Bound a i) (bb : Bound b i) (ca : D.op a = 0) (cb : E.op b = F a) :
    ∃ x y, Homogeneous (r+step) x ∧ Homogeneous r y ∧ Bound x i ∧ Bound y i ∧
      D.op x = a ∧ E.op y + F x = b := by
  let ok j (p : LaurentSeriesAtInfinity X × LaurentSeriesAtInfinity Y) :=
    Homogeneous (r+step) p.1 ∧ Homogeneous r p.2 ∧
    Bound (a-D.op p.1) j ∧ Bound (b-(E.op p.2 + F p.1)) j
  let near j (p q : LaurentSeriesAtInfinity X × LaurentSeriesAtInfinity Y) :=
    Bound (q.1 - p.1) j ∧ Bound (q.2 - p.2) j
  have hz : ok i (0, 0) := ⟨homogeneous_zero, homogeneous_zero, by simpa, by simpa⟩
  have step' : ∀ j ≤ i, ∀ p, ok j p → ∃ q, ok (j-1) q ∧ near j p q := by
    rintro j _ ⟨x, y⟩ ⟨gx, gy, k, l⟩
    dsimp only at *
    let e := a-D.op x
    let o := b-(E.op y + F x)
    have ge : Homogeneous (r+step+step) e := ga.sub (D.homogeneous gx)
    have go : Homogeneous (r+step) o := gb.sub ((E.homogeneous gy).add (h.homogeneous gx))
    have ce : X.d (e j) = 0 := by
      rw [← D.symbol.top k]
      simp [ca, D.square_zero, zero_eq]

    have co : Y.d (o j) = f (e j) := by
      rw [← E.symbol.top l, ← h.symbol.top k]
      simp [cb, E.square_zero, h.d]
    obtain ⟨u, gu, du, v, gv, dv⟩ :=
      ProductChainMap.lift_boundary_single (p := r + degreeShift j) hf
      (by convert ge j using 2; abel) (by rw [add_right_comm]; exact go _) ce co
    have bu := bound_single j u; have bv := bound_single j v
    refine ⟨(x + single j u, y + single j v),
      ⟨gx.add (homogeneous_single (by rwa [add_right_comm])), gy.add (homogeneous_single gv), ?_, ?_⟩,
      by simpa, by simpa⟩
    · dsimp only; rw [map_add, ← sub_sub]
      refine bound_pred_iff.mpr ⟨k.sub (D.symbol.bound bu), ?_⟩
      rw [sub_eq, D.symbol.top bu, single_eq, ite_eq_left rfl, du, sub_self]
    · dsimp only; rw [map_add, map_add, add_add_add_comm, ← sub_sub]
      refine bound_pred_iff.mpr ⟨l.sub ((E.symbol.bound bv).add (h.symbol.bound bu)), ?_⟩
      rw [sub_eq, add_eq, E.symbol.top bv, h.symbol.top bu, single_eq, single_eq,
        ite_eq_left rfl, ite_eq_left rfl, dv, sub_self]
  obtain ⟨p, h0, g, n⟩ := exists_approximations ok near _ hz step'
  obtain ⟨x, gx, bx⟩ := exists_limit (fun i => (p i).1) (fun i => (g i).1) (fun i => (n i).1)
  obtain ⟨y, gy, by'⟩ := exists_limit (fun i => (p i).2) (fun i => (g i).2.1) (fun i => (n i).2)
  refine ⟨x,y,gx,gy,by simpa [h0] using bx 0,by simpa [h0] using by' 0,
    sub_eq_zero.mp (eq_zero_of_all_bounds i fun n => ?_),
    sub_eq_zero.mp (eq_zero_of_all_bounds i fun n => ?_)⟩
  · exact (by simpa using D.symbol.bound (bx n) : Bound _ _).trans (g n).2.2.1.symm
  · refine Bound.trans ?_ (g n).2.2.2.symm
    simpa only [map_sub, sub_add_sub_comm] using
      (E.symbol.bound (by' n)).add (h.symbol.bound (bx n))

lemma quasi (h : Lift D E F f) (hf : Function.Bijective (mapH f))
    (g : Hom (D.chain l) (E.chain l)) (hg : ∀ x, E.raw (g x) = F (D.raw x)) :
    Function.Bijective (mapH g) := by
  have chase' {p} {a : D.chain l} {b : E.chain l}
      (ga : a ∈ (D.chain l).G (p+step)) (gb : b ∈ (E.chain l).G p)
      (ca : (D.chain l).d a = 0) (cb : (E.chain l).d b = g a) :
      ∃ x ∈ (D.chain l).G p, (D.chain l).d x = a ∧ g x - b ∈ (E.chain l).cx.boundaries p := by
    obtain ⟨i, k, m, n⟩ : ∃ i, (l = false → i ≤ 0) ∧ Bound (D.raw a) i ∧ Bound (E.raw b) i := by
      cases l
      · exact ⟨0, by simp, D.bound_zero a, E.bound_zero b⟩
      obtain ⟨i, m⟩ := bound (D.raw a); obtain ⟨j, n⟩ := bound (E.raw b)
      exact ⟨max i j, by simp, m.weaken (le_max_left ..), n.weaken (le_max_right ..)⟩
    obtain ⟨x, y, gx, gy, bx, by', cx, cy⟩ := h.lift_boundary (r := p-step) hf
      (by rw [sub_add_cancel]; exact D.mem.mp ga)
      (by rw [sub_add_cancel]; exact E.mem.mp gb)
      m n (D.closed.mp ca) ((congrArg E.raw cb).trans (hg _))
    rw [sub_add_cancel] at gx
    refine ⟨D.pack gx (fun e => bx.weaken (k e)), D.mem_pack _ _, D.inj cx,
      E.pack gy.neg (fun e => by'.neg.weaken (k e)), E.mem_pack _ _, E.inj ?_⟩
    set_option backward.isDefEq.respectTransparency false in rw [map_sub, hg, D.raw_pack, E.raw_d, E.raw_pack, map_neg, ← cy]; abel
  apply mapH_bijective; intro i; rw [Function.Bijective, g.injective_iff, g.surjective_iff]
  constructor
  · rintro x ⟨gx, cx⟩ ⟨y, gy, cy⟩
    obtain ⟨z, u, v, _⟩ := chase' (by rw [sub_add_cancel]; exact gx) gy cx cy
    exact ⟨z, u, v⟩
  · rintro y ⟨gy, cy⟩
    obtain ⟨z, u, v, h⟩ := chase' (Submodule.zero_mem _) gy (map_zero _) (cy.trans g.map_zero.symm)
    exact ⟨z, ⟨u, v⟩, h⟩

end Lift

end Differential

def VanishesAt (X : Cochain) (r : Degree) : Prop :=
  ∀ x : Morita.Cohomology X, Morita.Homogeneous r x → x = 0

namespace Differential

lemma top_closed {a : LaurentSeriesAtInfinity X} (b : Bound a i) (c : D.op a = 0) :
    X.d (a i) = 0 := by rw [← D.symbol.top b, c]; rfl

lemma exists_primitive {a : LaurentSeriesAtInfinity X} (g : Homogeneous (r+step) a) (b : Bound a i)
    (c : D.op a = 0)
    (van : ∀ j ≤ i, VanishesAt X (r+step + degreeShift j)) :
    ∃ y, Homogeneous r y ∧ Bound y i ∧ D.op y = a := by
  let ok j x := Homogeneous r x ∧ Bound (a-D.op x) j
  let near (j : ℤ) (x y : LaurentSeriesAtInfinity X) := Bound (y-x) j
  have step' : ∀ j ≤ i, ∀ x, ok j x → ∃ y, ok (j-1) y ∧ near j x y := by
    rintro j hj x ⟨gx, bx⟩
    have ge := g.sub (D.homogeneous gx) j
    have ce := top_closed (D := D) bx (by rw [map_sub, c, D.square_zero, sub_self])
    obtain ⟨u, gu, du⟩ := LaurentSeriesAtInfinity.exists_primitive (r := r+degreeShift j) (by rw [add_right_comm]; exact ge)
      ce (van j hj _ (X.cl_G _ ge))
    have bu := bound_single j u
    refine ⟨x + single j u, ⟨gx.add (homogeneous_single gu), ?_⟩, by simpa [near]⟩
    rw [map_add, ← sub_sub]
    exact bound_pred_iff.mpr ⟨bx.sub (D.symbol.bound bu), by
      rw [sub_eq, D.symbol.top bu, single_eq, ite_eq_left rfl, du, sub_self]⟩
  obtain ⟨p, hz, k, n⟩ := exists_approximations ok near 0 ⟨homogeneous_zero, by simpa⟩ step'
  obtain ⟨y, gy, by'⟩ := exists_limit p (fun i => (k i).1) n
  refine ⟨y, gy, by simpa [hz] using by' 0, sub_eq_zero.mp (eq_zero_of_all_bounds i fun n => ?_)⟩
  exact (by simpa using D.symbol.bound (by' n) : Bound _ _).trans (k n).2.symm

lemma exists_primitive_of_top_exact {a : LaurentSeriesAtInfinity X} (g : Homogeneous r a)
    (b : Bound a i) (c : D.op a = 0)
    (zero : X.cl _ (top_closed b c) = 0)
    (van : ∀ j < i, VanishesAt X (r + degreeShift j)) :
    ∃ y, Homogeneous (r-step) y ∧ Bound y i ∧ D.op y = a := by
  obtain ⟨u, gu, du⟩ := LaurentSeriesAtInfinity.exists_primitive (r := r-step + degreeShift i)
    (by rw [add_right_comm, sub_add_cancel]; exact g i) _ zero
  have bu := bound_single i u
  obtain ⟨y, gy, k, e⟩ := Differential.exists_primitive (r := r-step)
    ((by rwa [sub_add_cancel] : Homogeneous _ a).sub (D.homogeneous (homogeneous_single gu)))
    (bound_pred_iff.mpr ⟨b.sub (D.symbol.bound bu), by
      rw [sub_eq, D.symbol.top bu, single_eq, ite_eq_left rfl, du, sub_self]⟩)
    (by rw [map_sub, c, D.square_zero, sub_self])
    (fun j hj => by rw [sub_add_cancel]; exact van j (by omega))
  exact ⟨_, gy.add (homogeneous_single gu), (k.weaken (by omega)).add
      bu, by rw [map_add, e, sub_add_cancel]⟩

lemma lift_cycle (D : Differential X) {x : X} (g : x ∈ X.G r) (c : X.d x = 0)
    (van : ∀ i < 0, VanishesAt X (r+step + degreeShift i)) :
    ∃ y : D.chain false, y ∈ (D.chain false).G r ∧ (D.chain false).d y = 0 ∧
      D.raw y 0 = x := by
  have b := bound_single 0 x
  obtain ⟨z, gz, bz, e⟩ := Differential.exists_primitive (D.homogeneous (homogeneous_const g))
    (bound_pred_iff.mpr ⟨D.symbol.bound b, by rw [D.symbol.top b, single_eq, ite_eq_left rfl, c]⟩)
    (D.square_zero _) (fun i h => van i (by omega))
  exact ⟨D.pack ((homogeneous_const g).sub gz) (b.sub (bz.weaken (by omega))).allowedPole,
      D.mem_pack _ _,
    D.closed.mpr (by rw [raw_pack, map_sub, e, sub_self]), by
      rw [raw_pack, sub_eq, single_eq, ite_eq_left rfl, bz (by omega), sub_zero]⟩

lemma reduce_surj (D : Differential X) {x : Morita.Cohomology X} (g : Morita.Homogeneous r x)
    (van : ∀ i < 0, VanishesAt X (r+step + degreeShift i)) :
    ∃ y, Morita.Homogeneous r y ∧ mapH D.reduce y = x := by
  obtain ⟨u, gu, cu, rfl⟩ := X.surj_G g
  obtain ⟨y, gy, cy, e⟩ := D.lift_cycle gu cu van
  exact ⟨(D.chain false).cl y cy, Cochain.cl_G _ _ gy, by rw [mapH_cl]; exact X.cl_congr e⟩

lemma reduce_ker {x} (g : Morita.Homogeneous r x) (e : mapH D.reduce x = 0)
    (van : ∀ i < 0, VanishesAt X (r + degreeShift i)) : x = 0 := by
  obtain ⟨u, gu, cu, rfl⟩ := Cochain.surj_G _ g
  obtain ⟨y, gy, k, c⟩ :=
    exists_primitive_of_top_exact (D.mem.mp gu) (D.bound_zero u) (D.closed.mp cu) e van
  exact (Cochain.cl_eq0 _ _).mpr ⟨D.pack gy k.allowedPole, D.inj c⟩

lemma reduce_inj {x y} (g : Morita.Homogeneous r x) (k : Morita.Homogeneous r y)
    (van : ∀ i < 0, VanishesAt X (r + degreeShift i)) (e : mapH D.reduce x = mapH D.reduce y) :
    x = y :=
  sub_eq_zero.mp (reduce_ker (g.sub k) (by rw [CochainMap.map_sub, e, sub_self]) van)

lemma lower_bound_mod_boundary {a : LaurentSeriesAtInfinity X} (g : Homogeneous r a)
    (b : Bound (D.op a) i)
    (van : ∀ j > i, VanishesAt X (r + degreeShift j)) :
    ∃ y, Homogeneous (r-step) y ∧ Bound (a-D.op y) i := by
  obtain ⟨k, hk⟩ := bound a
  obtain ⟨n, h⟩ : ∃ n : ℕ, Bound a (i+n) := ⟨(k-i).toNat, hk.weaken (by omega)⟩
  clear k hk
  induction n generalizing a with
  | zero => exact ⟨0,homogeneous_zero,by simpa using h⟩
  | succ n ih =>
    let j := i + (n+1 : ℕ)
    have c : X.d (a j) = 0 := (D.symbol.top h).symm.trans (b (by omega))
    obtain ⟨u, gu, du⟩ := LaurentSeriesAtInfinity.exists_primitive (r := r-step + degreeShift j)
      (by rw [add_right_comm, sub_add_cancel]; exact g j)
      c (van j (by omega) _ (X.cl_G _ (g j)))
    have bu := bound_single j u
    obtain ⟨y, gy, e⟩ := ih
      (g.sub (by simpa using D.homogeneous (homogeneous_single gu)))
      (by rw [map_sub, D.square_zero, sub_zero]; exact b)
      (by
        rw [show i + n = j-1 by omega]
        exact bound_pred_iff.mpr
          ⟨h.sub (D.symbol.bound bu), by rw [sub_eq,D.symbol.top bu,single_eq,ite_eq_left rfl,du,sub_self]⟩)
    exact ⟨_, (homogeneous_single gu).add gy, by rwa [map_add, ← sub_sub]⟩

lemma localize_ker {x} (g : Morita.Homogeneous r x) (e : mapH D.localize x = 0)
    (van : ∀ i > 0, VanishesAt X (r-step + degreeShift i)) : x = 0 := by
  obtain ⟨u, gu, cu, rfl⟩ := Cochain.surj_G _ g
  obtain ⟨v, gv, c⟩ := LaurentSeriesAtInfinity.exists_primitive (r := r-step) (by rw [sub_add_cancel]; exact D.localize.preservesDegree gu)
    (map_closed D.localize cu) e
  have h : D.op (D.raw v) = D.raw u := congrArg D.raw c
  obtain ⟨y, gy, b⟩ := lower_bound_mod_boundary (D.mem.mp gv) (by rw [h]; exact D.bound_zero u) van
  have g' := (D.mem.mp gv).sub (by simpa using D.homogeneous gy)
  exact (Cochain.cl_eq0 _ _).mpr ⟨D.pack g' b.allowedPole, D.inj (by
    rw [D.raw_d, D.raw_pack, map_sub, h, D.square_zero, sub_zero])⟩

lemma localize_inj {x y} (g : Morita.Homogeneous r x) (k : Morita.Homogeneous r y)
    (van : ∀ i > 0, VanishesAt X (r-step + degreeShift i)) (e : mapH D.localize x =
        mapH D.localize y) :
    x = y :=
  sub_eq_zero.mp (localize_ker (g.sub k) (by rw [CochainMap.map_sub, e, sub_self]) van)

lemma localize_surj {x} (g : Morita.Homogeneous r x) (van : ∀ i > 0,
      VanishesAt X (r + degreeShift i)) :
    ∃ y, Morita.Homogeneous r y ∧ mapH D.localize y = x := by
  obtain ⟨u, gu, cu, rfl⟩ := Cochain.surj_G _ g
  obtain ⟨y, gy, b⟩ := lower_bound_mod_boundary (D.mem.mp gu) (by rw [D.closed.mp cu]; exact LaurentSeriesAtInfinity.bound_zero) van
  let v := D.pack ((D.mem.mp gu).sub (by simpa using D.homogeneous gy)) (l := false) b.allowedPole
  have c : (D.chain false).d v = 0 := D.closed.mpr (by
    rw [show v = _ from rfl, raw_pack, map_sub, D.closed.mp cu, D.square_zero, sub_self])
  refine ⟨(D.chain false).cl v c, Cochain.cl_G _ _ (D.mem_pack ..), Eq.symm ?_⟩
  rw [mapH_cl]
  exact (Cochain.cl_eq ..).mpr
    ⟨D.pack gy (allowedPole_true _), D.inj
      (show D.op y = D.raw u - (D.raw u - D.op y) by abel)⟩

end Differential

end

end OAI.Algebra.LaurentSeriesAtInfinity
