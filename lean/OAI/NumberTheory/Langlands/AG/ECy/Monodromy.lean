module

public import OAI.NumberTheory.Langlands.AG.TopAPI

/-!
# A strictly positive étale cycle

A priori, normalization ratios under pullback might have monodromy. We show
instead that some global cycle has all coefficients strictly positive.
Indeed, take any such class locally on one atlas. To descend, on a second
chart take the **least** cycle whose pullback dominates this local datum on
the overlap. In coordinates one just takes a maximum of rational numbers.
The construction only needs that pullbacks preserve coefficients up to
pointwise positive ratios, and that there are finitely many generic points.

Finally one may multiply the resulting cycle by any profile pointwise.
-/

public section

namespace OAI.NumberTheory.Langlands.AG.ECy
open _root_.CategoryTheory Space

variable {k : Type} [Field k] [BM (Space k)] [Biv (Space k)] [ChartChow k]
variable [ChartDimAPI k] [ChartTopAPI k]

namespace Monodromy

open Langlands

section

variable {X Y U V : Space k} {f : X ⟶ Y} {n : ℤ}

/-- The maximum profile along the fibers of an étale surjection. -/
structure Maximum (f : X ⟶ Y) (n : ℤ) (c : CH X) (d : CH Y) : Prop where
  mem : d ∈ grade Y n
  le (x : X.Pt) (hx : HasDim x n) :
    topCoeff X x c ≤ topCoeff X x (etPull f d)
  eq (y : Y.Pt) (hy : HasDim y n) :
    ∃ x, HasDim x n ∧ ptMap f x = y ∧ topCoeff X x c = topCoeff X x (etPull f d)

variable (hx : PerfectQP X) (hy : PerfectQP Y) (hf : Etale f) (hd : DimLE Y n)
include hx hy hf hd

omit [ChartDimAPI k] in
lemma Maximum.unique {c : CH X} {d d' : CH Y}
    (h : Maximum f n c d) (h' : Maximum f n c d') : d = d' := by
  refine topCoeff_ext hy hd h.mem h'.mem fun y hy' => ?_
  have step {a b} (ha : Maximum f n c a) (hb : Maximum f n c b) :
      topCoeff Y y a ≤ topCoeff Y y b := by
    obtain ⟨x, hx', rfl, e⟩ := ha.eq y hy'
    obtain ⟨r, hr, H⟩ := topCoeff_etPull hx hy hf hd x hx'
    apply le_of_mul_le_mul_left _ hr
    rw [← H _ ha.mem, ← H _ hb.mem, ← e]
    exact hb.le x hx'
  exact le_antisymm (step h h') (step h' h)

lemma exists_maximum (hs : Function.Surjective (ptMap f)) (c : CH X) :
    ∃ d, Maximum f n c d := by
  choose! r hr H using topCoeff_etPull hx hy hf hd
  let g (x : X.Pt) := topCoeff X x c / r x
  have hmax (y : Y.Pt) (hy' : HasDim y n) :
      ∃ q, (∀ x, ptMap f x = y → g x ≤ q) ∧ (∃ x, ptMap f x = y ∧ g x = q) := by
    have hfin := hx.charted.finite_hasDim (hx.charted.dimLE_etale hy.charted hf hd)
    have hfib : Set.Finite {x | ptMap f x = y} := by
      refine hfin.subset fun x (e : ptMap f x = y) =>
        (hx.charted.hasDim_etale hy.charted hf x).mp ?_
      rwa [e]
    obtain ⟨x, e, h⟩ := Set.exists_max_image _ g hfib (hs y)
    exact ⟨_, h, x, e, rfl⟩

  choose! a ha hae using hmax
  obtain ⟨d, hm, hd'⟩ := exists_topCoeff hy hd a
  refine ⟨d, hm, ?_, ?_⟩
  · intro x hx'
    have hy' := (hx.charted.hasDim_etale hy.charted hf x).mpr hx'
    rw [H x hx' d hm, hd' _ hy']
    exact (div_le_iff₀' (hr x hx')).mp (ha _ hy' x rfl)
  · intro y hy'
    obtain ⟨x, rfl, e⟩ := hae y hy'
    have hx' := (hx.charted.hasDim_etale hy.charted hf x).mp hy'
    refine ⟨x, hx', rfl, ?_⟩
    rw [H x hx' d hm, hd' _ hy']
    rw [mul_comm]
    exact (div_eq_iff (hr x hx').ne').mp e

lemma Maximum.base {c : CH X} {d : CH Y} (hc : c ∈ grade X n)
    (h : Maximum f n c d)
    {u : U ⟶ X} {v : V ⟶ Y} {g : U ⟶ V}
    (sq : IsPullback u g f v) (hv : Etale v)
    (hU : PerfectQP U) (hV : PerfectQP V) :
    Maximum g n (etPull u c) (etPull v d) := by
  have hu := ChartedAPI.etale_base hv sq.flip
  have hg := ChartedAPI.etale_base hf sq
  have E : etPull g (etPull v d) = etPull u (etPull f d) := by
    rw [← etPull_comp hU hV hy hg hv, ← sq.w, etPull_comp hU hx hy hu hf]
  have hm := etPull_grade hy hx hf h.mem
  have hd' := hx.charted.dimLE_etale hy.charted hf hd
  refine ⟨etPull_grade hy hV hv h.mem, ?_, ?_⟩
  · intro p hp
    obtain ⟨r, hr, H⟩ := topCoeff_etPull hU hx hu hd' p hp
    rw [E, H _ hc, H _ hm]
    exact mul_le_mul_of_nonneg_left
      (h.le _ ((hU.charted.hasDim_etale hx.charted hu p).mpr hp)) hr.le
  · intro q hq
    obtain ⟨x, hx', e, e'⟩ := h.eq _ ((hV.charted.hasDim_etale hy.charted hv q).mpr hq)
    obtain ⟨p, rfl, rfl⟩ := sq.exists_pt _ _ e
    have hp := (hU.charted.hasDim_etale hx.charted hu p).mp hx'
    obtain ⟨r, -, H⟩ := topCoeff_etPull hU hx hu hd' p hp
    exact ⟨p, hp, rfl, by rw [E, H _ hc, H _ hm, e']⟩

omit [ChartDimAPI k] in
lemma Maximum.pos {c : CH X} {d : CH Y} (h : Maximum f n c d)
    (hc : ∀ x, HasDim x n → 0 < topCoeff X x c) (y : Y.Pt) (hy' : HasDim y n) :
    0 < topCoeff Y y d := by
  obtain ⟨x, hx', rfl, e⟩ := h.eq y hy'
  obtain ⟨r, hr, H⟩ := topCoeff_etPull hx hy hf hd x hx'
  apply pos_of_mul_pos_right _ hr.le
  rw [← H _ h.mem, ← e]
  exact hc x hx'

end

variable {X U V A : Space k} {n : ℤ}
variable (hx : Charted X) (hd : DimLE X n)
include hx hd

lemma overlap {a : A ⟶ X} (ha : PQPChart a) {c : CH A} (hc : c ∈ grade A n)
    {u : U ⟶ X} {v : V ⟶ X} (hu : PQPChart u) (hv : PQPChart v)
    {cu : CH U} {cv : CH V}
    (hcu : Maximum (pb.snd a u) n (etPull (pb.fst a u) c) cu)
    (hcv : Maximum (pb.snd a v) n (etPull (pb.fst a v) c) cv)
    (b : U ⟶ V) (e : b ≫ v = u) :
    etPull b cv = cu := by
  let t := pb.lift (pb.fst a u) (pb.snd a u ≫ b)
    (show pb.fst a u ≫ a = _ ≫ v from by
      rw [Category.assoc, e, (pb.isPullback a u).w])
  have htv : t ≫ pb.fst a v = pb.fst a u := rfl
  have sq : IsPullback t (pb.snd a u) (pb.snd a v) b :=
    .of_right (by rw [htv, e]; exact pb.isPullback ..) rfl (pb.isPullback ..)
  have ha' := ha.domain.rep hx a
  have hf := hu.base ha' (pb.isPullback ..)
  have hg := hv.base ha' (pb.isPullback ..)
  have hf' := ChartedAPI.etale_base ha.etale (pb.isPullback a u)
  have hg' := ChartedAPI.etale_base ha.etale (pb.isPullback a v)
  have hb := hu.etale_of hv e
  have h := Maximum.base hg.domain hv.domain hg' (hv.dimLE hx hd)
    (etPull_grade ha.domain hg.domain hg.etale hc) hcv sq hb hf.domain hu.domain
  rw [← etPull_comp hf.domain hg.domain ha.domain
    (ChartedAPI.etale_base hb sq.flip) hg.etale, htv] at h
  exact Maximum.unique hf.domain hu.domain hf' (hu.dimLE hx hd) h hcu

lemma exists_strict : ∃ z : ECy X n,
    ∀ ⦃U : Space k⦄ (u : U ⟶ X), PQPChart u →
    ∀ p, HasDim p n → 0 < topCoeff U p (eval u z) := by
  obtain ⟨A, a, ha, hs⟩ := hx.atlas
  obtain ⟨c, hc, h⟩ := exists_topCoeff ha.domain (ha.dimLE hx hd) (fun _ => 1)
  have hf {U} {u : U ⟶ X} (hu : PQPChart u) : PQPChart (pb.fst a u) :=
    hu.base (ha.domain.rep hx a) (pb.isPullback ..)
  have hg {U} (u : U ⟶ X) : Etale (pb.snd a u) :=
    ChartedAPI.etale_base ha.etale (pb.isPullback a u)
  have hex {U} (u : U ⟶ X) (hu : PQPChart u) :
      ∃ cu, Maximum (pb.snd a u) n (etPull (pb.fst a u) c) cu := by
    refine exists_maximum (hf hu).domain hu.domain (hg u) (hu.dimLE hx hd) ?_ _
    intro p
    obtain ⟨q, e⟩ := hs (ptMap u p)
    obtain ⟨r, -, e⟩ := (pb.isPullback ..).exists_pt _ _ e
    exact ⟨_, e⟩
  choose C hC using @hex
  obtain ⟨z, hz⟩ := exists_eval (fun u => C u) (fun _ u hu => (hC u hu).mem)
    (by intro _ _ u v hu hv; exact overlap hx hd ha hc hu hv (hC u hu) (hC v hv))
  refine ⟨z, ?_⟩
  intro U u hu
  rw [hz u hu]
  apply Maximum.pos (hf hu).domain hu.domain (hg u) (hu.dimLE hx hd) (hC u hu)
  intro p hp
  obtain ⟨r, hr, H⟩ := topCoeff_etPull (hf hu).domain ha.domain (hf hu).etale
    (ha.dimLE hx hd) p hp
  rw [H _ hc, h _ (((hf hu).hasDim ha.charted _).mpr hp), mul_one]
  exact hr

lemma exists_multiplier (z : ECy X n) (a : X.Pt → ℚ) :
    ∃ z' : ECy X n, ∀ ⦃U : Space k⦄ (u : U ⟶ X), PQPChart u →
      ∀ p, HasDim p n →
      topCoeff U p (eval u z') = a (ptMap u p) * topCoeff U p (eval u z) := by
  choose C hC eC using fun {U : Space k} (u : U ⟶ X) (hu : PQPChart u) =>
    exists_topCoeff hu.domain (hu.dimLE hx hd)
      (fun p => a (ptMap u p) * topCoeff U p (eval u z))
  have aux {U V : Space k} {u : U ⟶ X} {v : V ⟶ X} (hu : PQPChart u) (hv : PQPChart v)
      (b : U ⟶ V) (e : b ≫ v = u) : etPull b (C v hv) = C u hu := by
    have hb := hu.etale_of hv e
    refine topCoeff_ext hu.domain (hu.dimLE hx hd)
      (etPull_grade hv.domain hu.domain hb (hC _ _)) (hC _ _) fun p hp => ?_
    obtain ⟨r, -, H⟩ := topCoeff_etPull hu.domain hv.domain hb (hv.dimLE hx hd) p hp
    have hq := (hu.charted.hasDim_etale hv.charted hb p).mpr hp
    rw [H _ (hC _ _), eC v hv _ hq, eC u hu _ hp,
      ← ptMap_comp, e, ← compat hu hv b e, H _ (eval_grade _ _), mul_left_comm]
  obtain ⟨z', h⟩ := exists_eval (fun u => C u) (fun _ u => hC u) (fun _ _ _ _ => aux)
  refine ⟨z', ?_⟩
  intro U u hu
  rw [h u hu]
  exact eC u hu

lemma exists_profile (a : X.Pt → ℚ) :
    ∃ z : ECy X n, ∀ x, HasDim x n → coeff x z = a x := by
  obtain ⟨z, hz⟩ := exists_strict hx hd
  obtain ⟨z', h⟩ := exists_multiplier hx hd z (fun x => a x / coeff x z)
  refine ⟨z', ?_⟩
  intro x hx'
  let l := (nonempty_lift hx x).some
  have hc (w : ECy X n) : coeff x w = topCoeff _ l.p (eval l.u w) := by
    rw [coeff, dite_eq_left (nonempty_lift hx x)]
    rfl
  have hp : HasDim l.p n := (l.chart.hasDim hx _).mp (by rwa [l.eqn])
  rw [hc z', h l.u l.chart _ hp, l.eqn, hc z,
    div_mul_cancel₀ _ (hz l.u l.chart _ hp).ne']

lemma comparison {u : U ⟶ X} {v : V ⟶ X} (hu : PQPChart u) (hv : PQPChart v)
    (p : U.Pt) (hp : HasDim p n) (q : V.Pt) (e : ptMap u p = ptMap v q) :
    ∃ r : ℚ, 0 < r ∧ ∀ z : ECy X n,
      topCoeff U p (eval u z) = r * topCoeff V q (eval v z) := by
  have s := pb.isPullback u v
  obtain ⟨t, rfl, rfl⟩ := s.exists_pt _ _ e
  have hf := hv.base (hu.domain.rep hx u) s
  have hg := hu.base (hv.domain.rep hx v) s.flip
  have hw := hf.comp hu.etale
  have ht := (hf.hasDim hu.charted t).mp hp
  obtain ⟨a, ha, h₁⟩ := topCoeff_etPull hf.domain hu.domain hf.etale (hu.dimLE hx hd) t ht
  obtain ⟨b, hb, h₂⟩ := topCoeff_etPull hg.domain hv.domain hg.etale (hv.dimLE hx hd) t ht
  refine ⟨a⁻¹*b, mul_pos (inv_pos.mpr ha) hb, fun z => ?_⟩
  apply mul_left_cancel₀ ha.ne'
  rw [← h₁ _ (eval_grade ..), compat hw hu _ rfl, ← mul_assoc,
    ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul,
    ← h₂ _ (eval_grade ..), compat hw hv _ s.w.symm]

end Monodromy

variable (k) in
/-- Top-dimensional cycle theorem from perfect-QP input. -/
theorem api : ECyAPI k where
  exists_profile hx _ hd := Monodromy.exists_profile hx hd
  coeff_eval hx _ hd u hu p hp := by
    rw [coeff, dite_eq_left (nonempty_lift hx _)]
    let l := (nonempty_lift hx (ptMap u p)).some
    exact Monodromy.comparison hx hd hu l.chart p hp l.p l.eqn.symm

end OAI.NumberTheory.Langlands.AG.ECy
