module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Lisse
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Sub
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocalization.StrictDense
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.StrictPoint
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Locus

/-! Generic stalk transport; kernel in unibranch case is punctual.
For the specialization estimate in the upper bound. -/

set_option autoImplicit false

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper

open CategoryTheory Site Filter Topology NumberTheory.Langlands.AG Space

variable {X D Y : Spc}

public structure Branch (U : Set X.Pt) (p : etale.Pt X) where
  q : etale.Pt X
  map (F : Sh etale X) : F.pt p →+ F.pt q
  hom {F G} (f : Sh.Hom F G) (x) : map G (f.pt _ x) = f.pt _ (map F x)
  pair {F G H} (f : Sh.Pair F G H) (x y) :
    map H (f.pt _ x y) = f.pt _ (map F x) (map G y)
  test {F} {Y} {u : Y ⟶ X} (hu : etale.Chart u)
    {s} (hs : F.Mem u s) (t : etale.Pt Y) (e : t.map u = p) :
    ∃ r : etale.Pt Y, (r.map u).loc ∈ U ∧ (map F (F.transport e (s t)) = 0 ↔ s r = 0)

namespace Branch

private lemma of_split (v : Y ⟶ X) (a b : etale.Pt Y) (ha : a.Split)
    (lift : ∀ {Z} {u : Z ⟶ X}, etale.Chart u → ∀ t : etale.Pt Z, t.map u = a.map v →
      ∃ w, w ≫ u = v ∧ a.map w = t)
    {U} (hb : (b.map v).loc ∈ U) : Nonempty (Branch U (a.map v)) := by
  let ev (G : Sh etale Y) (x : etale.Pt Y) : G.Γ →+ G.pt x :=
    { toFun := fun z => z.val x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let gen (G : Sh etale Y) : G.pt a →+ G.pt b :=
    (ev G b).comp (AddEquiv.ofBijective (ev G a) (G.split_eval a ha)).symm.toAddMonoidHom
  have rv (G : Sh etale Y) {s} (h : G.Global s) : gen G (s a) = s b :=
    congrArg (ev G b) ((AddEquiv.ofBijective (ev G a) _).symm_apply_apply ⟨s,h⟩)
  refine ⟨b.map v, (fun F => gen (F.pull v)), ?_, ?_, ?_⟩
  · intro F G f x
    obtain ⟨⟨s,h⟩,rfl⟩ := ((F.pull v).split_eval a ha).2 x
    rw [rv _ h]
    exact rv (G.pull v) (f.mem h)
  · intro F G H f x y
    obtain ⟨⟨s,h⟩,rfl⟩ := ((F.pull v).split_eval a ha).2 x
    obtain ⟨⟨t,k⟩,rfl⟩ := ((G.pull v).split_eval a ha).2 y
    rw [rv _ h, rv _ k]
    exact rv (H.pull v) (f.mem h k)
  · intro F Z u hu s hs t e
    obtain ⟨w,rfl,rfl⟩ := lift hu t e
    exact ⟨b.map w,hb, eq_iff_eq_cancel_right.mpr (rv (F.pull (w ≫ u)) (F.mem_pull hs w))⟩

public lemma acquire [Concrete] [AffineLimitLaw] [QcqsScheme X]
    {U : Set X.Pt} (ho : IsOpen U) (hc : IsCompact U) (hd : Dense U) (p : etale.Pt X) :
    Nonempty (Branch U p) := by
  obtain ⟨(K : GeoFld), (x : spec K ⟶ X)⟩ := p
  obtain ⟨L⟩ := StrictLocalization.exists_model x
  obtain ⟨y,hy⟩ := L.meet_dense ho hc hd
  obtain ⟨b,rfl⟩ := loc_surjective etale _ y
  let a : etale.Pt (spec L.R) := ⟨K, sp L.q⟩
  suffices Nonempty (Branch U (a.map L.u)) from
    (congrArg (Pt.mk (S := etale) K) L.fac : a.map L.u = ⟨K,x⟩) ▸ this
  refine of_split _ _ b (StrictLocal.split_point L.q) ?_ (by rw [Pt.loc_map]; exact hy)
  intro Z u hu t e
  obtain ⟨P,t⟩ := t
  have h : P = K := congrArg Pt.probe e
  subst P
  have e' : t ≫ u = sp L.q ≫ L.u := eq_of_heq ((Pt.mk.inj e).2)
  obtain ⟨w,h,k⟩ := StrictLocal.lift L.q (Concrete.et hu) t L.u e'
  exact ⟨w,k,congrArg (Pt.mk _) h⟩

variable [Concrete] {j : D ⟶ X} {F : Sh etale X}

/-- Vanishing of one value on an irreducible space implies vanishing on good locus. -/
public lemma vanish (hj : etale.Chart j) (h : (F.pull j).Apart)
    [PreirreducibleSpace Y.Pt] {u : Y ⟶ X} {s} (hs : F.Mem u s)
    {p : etale.Pt Y} (hp : s p = 0) (r : etale.Pt Y)
    (hr : (r.map u).loc ∈ Set.range (ptMap j)) : s r = 0 := by
  by_contra H
  have hz : ∀ᶠ q in 𝓝 r, s q ≠ 0 := by
    obtain ⟨z,hz⟩ := map_lift etale hj _ hr
    obtain ⟨t,rfl,-⟩ := Pt.exists_pb hz.symm
    have ap : (F.pull (pb.fst u j ≫ u)).Apart := by
      rw [pb.condition]; exact h.pull (pb.snd u j)
    have h' : (F.pull (pb.fst u j ≫ u)).Global _ := F.mem_pull hs (pb.fst u j)
    apply Pt.eventually_of_chart (etale.base_change (pb.isPullback u j) hj)
    exact ap.ne h' ((F.pull _).zero_mem _) H
  obtain ⟨P,hP,hP',hP''⟩ := mem_nhds_iff.mp (Sh.eventually_zero hs hp)
  obtain ⟨Q,hQ,hQ',hQ''⟩ := mem_nhds_iff.mp hz
  obtain ⟨V,hV,rfl⟩ := (loc_isInducing etale Y).isOpen_iff.mp hP'
  obtain ⟨W,hW,rfl⟩ := (loc_isInducing etale Y).isOpen_iff.mp hQ'
  obtain ⟨y,hy⟩ := nonempty_preirreducible_inter hV hW ⟨_,hP''⟩ ⟨_,hQ''⟩

  obtain ⟨t,rfl⟩ := loc_surjective etale Y y
  exact hQ (a := t) hy.2 (hP (a := t) hy.1)

end Branch

@[expose] public def Branched (X : Spc) : Prop :=
  ∀ {Y} {u : Y ⟶ X}, etale.Chart u → ∀ t : etale.Pt Y,
    t.Near (fun {Z} _ => PreirreducibleSpace Z.Pt)

namespace Branch
variable [Concrete] {j : D ⟶ X} {F : Sh etale X}

public lemma punctual (hb : Branched X)
    (hj : etale.Chart j) (h : (F.pull j).Apart)
    (b : ∀ p, Branch (Set.range (ptMap j)) p) :
    ∃ M : F.Subsheaf, (∀ p, M.pt p = ((b p).map F).ker) ∧
      ∀ p : etale.Pt X, p.loc ∈ Set.range (ptMap j) → Subsingleton (M.obj.pt p) := by
  let m (p) := ((b p).map F).ker
  have gen : ∀ P : ∀ p, F.pt p → Prop,
      (∀ {Y} (u : Y ⟶ X), etale.Chart u → ∀ s, F.Mem u s →
        (∀ q, s q ∈ m (q.map u)) →
        (∀ q, (q.map u).loc ∈ Set.range (ptMap j) → s q = 0) →
        ∀ q, P (q.map u) (s q)) →
      ∀ p x, x ∈ m p → P p x := by
    intro P hP
    refine F.induction_pt _ ?_
    intro Y u hu s hs t
    obtain ⟨Z,v,hv,hi,q,rfl⟩ := hb hu t
    intro H

    have hvu := etale.comp hv hu
    have hs' := F.mem_pull hs v
    obtain ⟨r,-,hr⟩ := (b _).test hvu hs' q rfl
    have hz := vanish hj h hs' (hr.mp H)
    refine hP _ hvu _ hs' ?_ hz q
    intro q'
    obtain ⟨r',hr',e⟩ := (b _).test hvu hs' q' rfl
    exact e.mpr (hz _ hr')
  let M := Sh.subOf m fun P hP => gen P fun _ hu _ hs h _ => hP _ hu _ hs h
  refine ⟨M,fun _ => rfl, ?_⟩
  have hh : ∀ p x, x ∈ m p → p.loc ∈ Set.range (ptMap j) → x = 0 :=
    gen _ fun _ _ _ _ _ he => he
  intro p hp
  exact ⟨fun x y => Subtype.ext ((hh p x.val x.property hp).trans (hh p y.val y.property hp).symm)⟩

public lemma kill [PreirreducibleSpace X.Pt] (hj : etale.Chart j) (h : (F.pull j).Apart)
    (p) (b : Branch (Set.range (ptMap j)) p) {s} (hs : F.Global s) (hz : ∃ t, s t = 0) :
    b.map F (s p) = 0 := by
  obtain ⟨t,hz⟩ := hz
  obtain ⟨r,hr,e⟩ := b.test (etale.id _) hs p rfl
  exact e.mpr (vanish hj h hs hz _ hr)

end Branch
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
