module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.Restore
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.FreshPencil
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns
import OAI.NumberTheory.Langlands.FundamentalCurve.StagePencil
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Place.PlaceOps

/-!
# Fresh values in a window

In unit mode the power-bounded subring has many units. Otherwise we
supply fresh diffuse parameters to achieve unit values relative to
subrings of finite type. Both results are consequences of the audit.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.Window

open CategoryTheory Shadow

variable {k : Type} [Field k] [Points k] {X : Desk k} [X.Geared] (V : X.Window)

omit [Points k] in
private lemma strict_row (x : X.R) (p : X.B.Rows) (hx : X.s.Clear (X.act x)) :
    X.s.Clear (X.act (X.row p x)) :=
  (X.s.pres_move (X.B.rowMove p)).clear hx

omit [Points k] [X.Geared] in
private lemma diffuse_row {x : X.R} {i} (p : X.B.Rows)
    (hx : X.D.Diffuse {i} (X.act x)) :
    X.D.Diffuse {p i} (X.act (X.row p x)) := by
  simpa only [Finset.map_singleton] using! hx.motion (X.B.rowMove p)

omit [Points k] in
private lemma copies (X : Desk k) [X.Geared] (h : ¬ X.d.unitBills)
    (I : Finset X.pool.I) :
    ∃ (ι : Type) (_ : Infinite ι) (j : ι → X.pool.I) (x : ι → X.R),
      Function.Injective j ∧ (∀ l, j l ∉ I) ∧
      (∀ l, X.s.Clear (X.act (x l))) ∧ (∀ l, X.D.Diffuse {j l} (X.act (x l))) ∧
      ∀ l r, ∃ p : X.pool.Move, p (j l) = j r ∧ (∀ i ∈ I, p i = i) ∧
        X.D.move p (X.act (x l)) = X.act (x r) := by
  obtain ⟨i,x,_,hd,hx⟩ := X.gear.diffuse h
  let J := {l | X.B.color l = X.B.color i ∧ l ∉ I}
  have hJ : J.Infinite := by
    classical
    intro hJ
    obtain ⟨a,ha,h⟩ := X.B.fresh_finset (I ∪ hJ.toFinset) (X.B.color i)
    simp only [Finset.mem_union, hJ.mem_toFinset, not_or] at h
    exact h.2 ⟨ha,h.1⟩
  choose e he _ using fun l : J => Place.exists_swap l.2.1.symm
  refine ⟨J,hJ.to_subtype,_,_,Subtype.val_injective,fun l => l.2.2,
    fun l => strict_row _ (e l).val hx, fun l => he l ▸ diffuse_row _ hd, fun l r => ?_⟩
  obtain ⟨f,hf,hf'⟩ := Place.exists_swap (l.2.1.trans r.2.1.symm)
  refine ⟨X.B.rowMove f.val,hf,fun t ht =>
    hf' t (fun h => l.2.2 (h ▸ ht)) (fun h => r.2.2 (h ▸ ht)),?_⟩
  change X.D.move _ (X.D.move (X.B.rowMove (e l).val) (X.act x)) = X.D.move (X.B.rowMove (e r).val) (X.act x)
  rw [← X.D.move_mul]
  apply X.D.move_congr hd.mem
  intro t ht
  rw [Finset.mem_singleton] at ht
  change f.val ((e l).val t) = (e r).val t
  rw [ht, he, he, hf]

omit [X.Geared] in
private lemma covers {A : Subalgebra k V.S} {n} {u : Fin n → A}
    (hu : Ideal.span (Set.range u) = ⊤) : LeftCover (fun i => V.act (u i)) := by
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (show (1:A) ∈ Ideal.span (Set.range u) from by rw [hu]; trivial)
  exact ⟨fun i => V.act (c i), by
    simpa using! congrArg (V.act.comp A.val) hc⟩

omit [X.Geared] in
private lemma unit {z : V.dec.Pb}
    (h : ∃ y ∈ V.dec.pb, V.dec.inc z * y = 1) : IsUnit z := by
  obtain ⟨y,hy,he⟩ := h
  exact isUnit_iff_exists_inv.mpr ⟨⟨y,hy⟩, Subtype.ext he⟩

private lemma fresh_family {R} {f : R ⟶ V.dec.Pb}
    {A} (hle : V.base ≤ A) {g} (hg : V.Key g) (hA : ∀ x ∈ A, g*x ∈ V.base)
    (hf : ∀ r, V.dec.inc (f r) ∈ A)
    {I} (hI : ∀ r, V.act (V.dec.inc (f r)) ∈ X.D.onWord I)
    (hgI : V.act g ∈ X.D.onWord I)
    {ι : Type} [Infinite ι] {j : ι → X.pool.I} (x : ι → V.S)
    (hj : Function.Injective j) (hjI : ∀ l, j l ∉ I) (hx : ∀ l, x l ∈ V.base)
    (hc : ∀ l, X.s.Clear (V.act (x l)))
    (hd : ∀ l, X.D.Diffuse {j l} (V.act (x l)))
    (hm : ∀ l r, ∃ p : X.pool.Move, p (j l) = j r ∧ (∀ i ∈ I, p i = i) ∧
      X.D.move p (V.act (x l)) = V.act (x r))
    (l : ι) : FreshUnit f ⟨x l, V.base_le (hx l)⟩ := by
  have := X.gear.pencils
  let a i : A := ⟨x i, hle (hx i)⟩
  have ha : Pairwise fun i j => IsUnit (a i - a j) := by
    intro i k h
    obtain ⟨p,he,_,hp⟩ := hm i k
    have h₁ := (hd i).diff p (by
      rw [Finset.map_singleton, Place.emb_apply, he]; simpa using hj.ne h)
    rw [hp, ← map_sub] at h₁
    obtain ⟨y,hy,hy'⟩ := V.base_inverse (sub_mem (hx i) (hx k))
      (by rw [map_sub]; exact (hc i).sub (hc k)) h₁
    exact isUnit_iff_exists_inv.mpr ⟨⟨y,hle hy⟩, Subtype.ext hy'⟩
  intro n b hb
  let u i : A := ⟨_, hf (b i)⟩
  have hu : Ideal.span (Set.range u) = ⊤ :=
    Trop.span_range ((f ≫ V.dec.inc).hom.codRestrict A hf) b hb
  let z i := poly (fun i => (u i).val) (x i)
  have hi i : IsUnit (V.act (z i)) := by
    unfold z
    rw [map_poly]
    exact Model.Pencils.diffuse_unit (hd i) (Finset.disjoint_singleton_left.mpr (hjI i)) _
      (fun _ => hI _) (fun _ _ => (Commute.all ..).map V.act) (V.covers hu)
  apply V.unit
  rw [show V.dec.inc _ = z l from map_poly V.dec.inc.hom _ _]
  refine (V.reciprocals hg hA u hu a ha z (fun i => map_poly A.val u _) hi).2
    inferInstance l (fun r => ?_)
  obtain ⟨p,_,hp,he⟩ := hm l r
  have hs {y} (h : y ∈ X.D.onWord I) : X.D.move p y = y :=
    (X.D.move_congr (q := 1) h hp).trans (X.D.move_one y)
  refine ⟨p,hs hgI,?_⟩
  unfold z
  rw [map_poly, map_poly, map_poly, he]
  congr 1
  exact funext fun _ => hs (hI _)

variable [HaveComponent k] [ClockRead k]

lemma fresh [Points.AccessAPI k] (h : ¬ V.dec.unitBills) (p : Phi V.dec.Pb) :
    ∃ R, ∃ f : R ⟶ V.dec.Pb, ∃ q, Phi.map f q = p ∧
      ∃ x : V.dec.Pb, FreshUnit f x ∧ FreshUnit f (x+1) ∧ IsUnit x ∧
        X.s.Clear (V.act (V.dec.inc x)) := by
  classical
  obtain ⟨s,hs,hp⟩ := Phi.finite_supp p
  obtain ⟨A,hA,hA'⟩ := V.shelf_finite (hs.image V.dec.inc)
    (Set.image_subset_iff.mpr fun x _ => x.2)
  obtain ⟨g,hg,hg'⟩ := hA.bounded
  have hall : ∀ᶠ I in Filter.atTop,
      V.act g ∈ X.D.onWord I ∧ ∀ r ∈ s, V.act (V.dec.inc r) ∈ X.D.onWord I := by
    have he y : ∀ᶠ I in Filter.atTop, y ∈ X.D.onWord I := by
      obtain ⟨J,hJ⟩ := X.D.cover y
      exact Filter.eventually_atTop.mpr ⟨J,fun I hi => X.D.mono hi hJ⟩
    exact (he _).and ((Filter.eventually_all_finite hs).mpr fun _ _ => he _)
  obtain ⟨I,hgI,hI⟩ := hall.exists
  let B := (A ⊓ (X.D.onWord I).comap V.act).comap V.dec.inc.hom
  let f : CommAlgCat.of k B ⟶ V.dec.Pb := CommAlgCat.ofHom B.val
  obtain ⟨q,hq⟩ := hp f Subtype.val_injective fun r hr =>
    ⟨⟨r, hA' ⟨_,hr,rfl⟩, hI r hr⟩,rfl⟩
  refine ⟨_,f,q,hq,?_⟩
  obtain ⟨ι,hι,j,w,hj,hjI,hc,hd,hm⟩ := copies X (by rwa [← V.bills]) I
  let l : ι := Classical.ofNonempty
  let x i := V.map (w i)
  have hx i : x i ∈ V.base := ⟨_,(hc i).strict,rfl⟩
  have he i : V.act (x i) = X.act (w i) := V.act_map _
  simp only [← he] at hc hd hm
  have hf := V.fresh_family (f := f) (j := j) hA.le hg hg'
    (fun r => r.2.1) (I := I) (fun r => r.2.2) hgI
  have hx' := hf x hj hjI hx hc hd hm l
  refine ⟨_,hx', ?_, Pairing.unit_of_fresh hx', hc l⟩
  refine hf (fun i => x i + 1) hj hjI (fun i => add_mem (hx i) (one_mem _))
    (fun i => ?_) (fun i => ?_) (fun i j => ?_) l
  · rw [map_add, map_one]; exact (hc i).add X.s.clear_one
  · rw [map_add, map_one]; exact Pairing.diff_plus (hd i)
  · simpa using hm i j

lemma many_units (h : V.dec.unitBills) : Trop.ManyUnits k V.dec.Pb := by
  intro n b hb
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (show (1:V.dec.Pb) ∈ Ideal.span (Set.range b) from by rw [hb]; trivial)
  obtain ⟨A,hA,hA'⟩ := V.shelf_finite
    (((Set.finite_range b).union (Set.finite_range c)).image V.dec.inc)
    (Set.image_subset_iff.mpr fun x _ => x.2)
  let u i : A := ⟨_,hA' ⟨_,.inl ⟨i,rfl⟩,rfl⟩⟩
  have hu : Ideal.span (Set.range u) = ⊤ := by
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun]
    let t i : A := ⟨_,hA' ⟨_,.inr ⟨i,rfl⟩,rfl⟩⟩
    refine ⟨t, (show Function.Injective A.val from Subtype.val_injective) ?_⟩
    simp only [map_sum, map_mul, map_one]
    simpa using! congrArg V.dec.inc.hom hc
  let z (i : k) := ∑ j : Fin n, i ^ j.val • b j
  let x := algebraMap k A
  have hz i : (poly u (x i)).val = V.dec.inc (z i) := by
    change A.val _ = V.dec.inc.hom _
    simp only [poly, x, ← map_pow, ← Algebra.smul_def, z, map_sum, map_smul]
    rfl
  let s := {i | IsUnit (V.act (V.dec.inc (z i)))}
  have hs : (sᶜ).Countable :=
    Meter.Regular.primitive (m := X.probe.meter) (V.act.comp V.dec.inc.hom) (fun _ => V.rat _) n b hb
  obtain ⟨g,hg,hg'⟩ := hA.bounded
  have hx : Pairwise fun i j : s => IsUnit (x i - x j) := by
    intro i j h
    rw [← map_sub]
    exact IsUnit.map x (isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr (Subtype.val_injective.ne h)))
  have hr := (V.reciprocals hg hg' u hu (fun i : s => x i) hx
    (fun i => V.dec.inc (z i)) (fun _ => hz _) (fun i => i.2)).1 h
  have : {i | ¬ IsUnit (z i)}.Countable := by
    refine (hs.union (hr.image Subtype.val)).mono fun i hi => ?_
    by_cases e : i ∈ s
    · exact .inr ⟨⟨i,e⟩, fun h => hi (V.unit h), rfl⟩
    · exact .inl e
  have hk := Meter.Regular.uncountable (m := X.probe.meter)
  intro fin
  exact Set.not_countable_univ ((fin.countable.union this).mono (fun i _ => em (IsUnit (z i))))
