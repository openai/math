import OAI.Geometry.Skein.Projection.CrossingOrientation

/-!
On a sufficiently narrow strip the boundary values determine a continuous coloring of the strands.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

variable {D : CrossingDiagram} {E : D.Realization}
namespace ColorDetermination
open CrossingDiagram

/-- Test points. -/
def DeterminesColors (S U K : Set Space) :=
 K ⊆ S ∧ K.Finite ∧ ∀f g : Space→Bool, ContinuousOn f S→ContinuousOn g S→EqOn f g K→ EqOn f g (S∩U)

def DeterminedOutside (S : Set Space) (n : Space→ℝ) (l r : ℝ) :=
  ∃K, DeterminesColors S univ K ∧ ∀v ∈ K, n v ∉ Icc l r

variable {S : Set Space} {c : Space→ℝ} {l r : ℝ}

lemma eqOn_strip (d : DeterminedOutside S c l r) (v : ContinuousOn c S)
 {f g : Space→Bool} (p : ContinuousOn f (S∩c ⁻¹' Icc l r))
 (q : ContinuousOn g (S∩c ⁻¹' Icc l r))
 (t : ∀x ∈ S, c x = l ∨ c x = r→ f x = g x) :
   EqOn f g (S∩c ⁻¹' Icc l r) := by
 let F : Space→Bool := fun x => decide (c x ∈ Icc l r ∧ f x ≠ g x)
 have a :=
   (continuous_of_discreteTopology (f := fun x : Bool×Bool => decide (x.1 ≠ x.2))).comp_continuousOn
     (p.prodMk q)

 let A := S∩c ⁻¹' Icc l r
 have b : ContinuousOn F S := by
    have s:ContinuousOn F A:= a.congr fun x w=>by simp [F,-mem_Icc,show c x∈Icc l r from w.2]
    let B := S∩c ⁻¹' (Ioo l r)ᶜ
    have j : ContinuousOn F B := continuousOn_const.congr (f := fun _ => false) fun x w => by
       simp [F, -mem_Icc]
       exact fun z => t x w.1 ( Classical.byContradiction fun y => w.2
           ⟨lt_of_le_of_ne z.1 (fun e => y (Or.inl e.symm)), lt_of_le_of_ne z.2 (fun e => y (Or.inr e))⟩)
    intro x k
    by_cases m : x ∈ A
    · by_cases n : x ∈ B
      · exact ((s x m).union (j x n)).mono fun y b => if p : c y ∈ Ioo l r then .inl
          ⟨b, Ioo_subset_Icc_self p⟩ else .inr ⟨b, p⟩
      exact (s x m).mono_of_mem_nhdsWithin ((Filter.Eventually.and self_mem_nhdsWithin
          ((v x k).tendsto.eventually (isOpen_Ioo.eventually_mem
           (not_not.mp fun u => n ⟨k, u⟩)))).mono fun _ y => ⟨y.1, Ioo_subset_Icc_self y.2⟩)
    have i : c x ∈ (Icc l r)ᶜ := fun p => m ⟨k, p⟩

    exact (j x ⟨k, compl_subset_compl.mpr Ioo_subset_Icc_self i⟩).mono_of_mem_nhdsWithin
       ((Filter.Eventually.and self_mem_nhdsWithin
          ((v x k).tendsto.eventually (isClosed_Icc.isOpen_compl.eventually_mem i))).mono
          fun _ y => ⟨y.1, compl_subset_compl.mpr Ioo_subset_Icc_self y.2⟩)
 obtain ⟨_, m, t⟩ := d
 have i := m.2.2 F (fun _ => false) b continuousOn_const (fun x y => by simp [F, -mem_Icc, t x y])
 intro x h
 simpa [F, -mem_Icc, show c x ∈ Icc l r from h.2] using i ⟨h.1, mem_univ x⟩

lemma determined_by_boundary
 (p : DeterminedOutside D.support (fun x => (E.toCurve x).1) l r)
 (q : DeterminedOutside D.offCrossings (fun x => (E.toCurve x).1) l r)
 (n : l < r) : E.BoundaryDeterminesColors l r := by
 constructor
 · intro f g a b t
   exact eqOn_strip q (E.continuousOn_toCurve.fst.mono sdiff_subset) a b (fun x h w =>
     E.invOn.1 h.1 ▸
       (t _ (Set.mem_insert_iff.mpr w) _ (E.mapsTo_curve h.1)))
 have k:MapsTo E.toCurve (D.support∩E.toCurve ⁻¹' {v|v.1 ∈ Icc l r}) (E.curve.band l r):=fun x h=>
    ⟨E.mapsTo_curve h.1, uIcc_of_lt n ▸ h.2⟩
 intro f g a b t v h

 rw[←E.invOn.2 h.1]
 exact eqOn_strip p E.continuousOn_toCurve.fst
   (a.comp (E.continuousOn_toCurve.mono inter_subset_left) k)
   (b.comp (E.continuousOn_toCurve.mono inter_subset_left) k)
   (fun x m w => t _ (Set.mem_insert_iff.mpr w) _ (E.mapsTo_curve m))
   (show E.fromCurve v ∈ _ from ⟨E.mapsTo_support h.1, by rw[mem_preimage]; simp only [E.invOn.2 h.1]; exact uIcc_of_lt n ▸ h.2⟩)

-- Local construction witnesses from chart.
def LocalArc (S : Set Space) (x : Space) := ∃(v : ℝ→Space)(k : Space→ℝ)(a : ℝ), v a = x ∧ k x = a ∧
   (∀ᶠr in 𝓝 a, v r ∈ S ∧ k (v r) = r ∧ ContinuousAt v r) ∧
      (∀ᶠz in 𝓝[S] x, v (k z) = z) ∧ ContinuousWithinAt k S x

variable {R : Set Space} {z : ℝ}

lemma locally_determined {x : Space}
    (r : R ⊆ S) (g : (S\R).Finite) (p : (S∩c ⁻¹' {z}).Countable)
    (e : LocalArc S x) : ∃U∈𝓝 x, ∃K, DeterminesColors R U K ∧ ∀w ∈ K, c w ≠ z := by
   obtain ⟨v, k, a, va, ka, t, u, kx⟩ := e

   have i := t.self_of_nhds.2.2
   have j := (g.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds
      (show v a ∈ ((S\R)\{x})ᶜ by simp [va])
   obtain ⟨b, d, n, h⟩ := mem_nhds_iff_exists_Ioo_subset.mp (t.and (i.eventually j))
   have in_ {r} (e : r ∈ Ioo b d)(p : r ≠ a) : v r ∈ R := by
     exact not_not.mp fun w => (h e).2 ⟨⟨(h e).1.1, w⟩,
       fun y => p (((h e).1.2.1.symm.trans (congrArg k (mem_singleton_iff.mp y))).trans ka)⟩
   have vx {u w} (m : u < w)(l : Ioo u w ⊆ Ioo b d) : ∃h ∈ Ioo u w, c (v h) ≠ z := by
      by_contra! f
      exact (show ¬(Ioo u w).Countable by rw[←Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real m];exact Cardinal.aleph0_lt_continuum.not_ge) ((p.image k).mono (fun y e => show y ∈ k '' (S∩c ⁻¹' {z}) from ⟨v y, ⟨(h (l e)).1.1, f _ e⟩, (h (l e)).1.2.1⟩))

   obtain ⟨l, lp, nl⟩ := vx n.1 (Ioo_subset_Ioo le_rfl n.2.le)
   obtain ⟨w, qp, nw⟩ := vx n.2 (Ioo_subset_Ioo n.1.le le_rfl)
   obtain ⟨U, y, m⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (u.and (kx.tendsto.eventually (ka ▸ Ioo_mem_nhds lp.2 qp.1)))
   refine ⟨U, y, {v l, v w}, ⟨pair_subset (in_ (Ioo_subset_Ioo le_rfl n.2.le lp) lp.2.ne)
        (in_ (Ioo_subset_Ioo n.1.le le_rfl qp) qp.1.ne'),(finite_singleton _).insert _,?_⟩, by rintro _ (rfl|z); exact nl; cases z;exact nw⟩

   intro f g o q y a' p
   obtain ⟨e, d', t⟩ := m (show a' ∈ U∩S from ⟨p.2, r p.1⟩)
   rw [←e]
   have span (r) (n : uIcc (k a') r ⊆ Ioo b d) (z : ∀x ∈ uIcc (k a') r, x = k a' ∨ x ≠ a)
       (t : v r ∈ ({v l, v w} : Set Space)) : f (v (k a')) = g (v (k a')) := by
      have s : MapsTo v (uIcc (k a') r) R := fun w j => (z w j).elim
         (fun b => by rw [b, e]; exact p.1)
         (in_ (n j))
      have u : IsPreconnected (v '' uIcc (k a') r) :=
          isPreconnected_Icc.image _
             (fun z i => (h (n i)).1.2.2.continuousWithinAt)
      exact (u.constant (o.mono s.image_subset) (mem_image_of_mem _ left_mem_uIcc)
        (mem_image_of_mem _ right_mem_uIcc)).trans
         ((y t).trans (u.constant (q.mono s.image_subset) (mem_image_of_mem _ right_mem_uIcc)
             (mem_image_of_mem _ left_mem_uIcc)))

   rcases le_total (k a') a with m|m
   · apply span l <;> try rw [uIcc_of_gt d']
     · rintro _ ⟨p, q⟩; exact ⟨lp.1.trans_le p, q.trans_lt (m.trans_lt n.2)⟩
     · rintro _ ⟨p,q⟩; rcases q.eq_or_lt with h|h; exact Or.inl h; exact Or.inr (h.trans_le m).ne
     exact Or.inl rfl
   apply span w <;> try rw [uIcc_of_lt t]
   · rintro _ ⟨p, q⟩; exact ⟨n.1.trans_le (m.trans p), q.trans_lt qp.2⟩
   · rintro _ ⟨p,q⟩; rcases p.eq_or_lt with h|h; exact Or.inl h.symm; exact Or.inr (m.trans_lt h).ne'
   exact Or.inr rfl

lemma exists_determiningSet
   (d : IsCompact S) (r : R ⊆ S)(g : (S\R).Finite)(p : (S∩c ⁻¹' {z}).Countable)(e : ∀x ∈ S,
       LocalArc S x) :
   ∃K, DeterminesColors R univ K ∧ ∀w ∈ K, c w ≠ z := by
 choose U m K y z using fun x : S => locally_determined r g p (e _ x.prop)
 obtain ⟨s, w⟩ := d.elim_finite_subcover (fun i => interior (U i))
      (fun _ => isOpen_interior)
      fun x k => mem_iUnion.mpr ⟨⟨x, k⟩, mem_interior_iff_mem_nhds.mpr (m ⟨x, k⟩)⟩
 refine ⟨⋃i ∈ s, K i, ⟨iUnion₂_subset fun _ _ => (y _).1,
       s.finite_toSet.biUnion fun _ _ => (y _).2.1,
      fun f g u v h x t => ?_⟩, fun x n => ?_⟩
 · obtain ⟨i, n, h'⟩ := mem_iUnion₂.mp (w (r t.1))
   exact (y i).2.2 _ _ u v (h.mono (subset_biUnion_of_mem n)) ⟨t.1, interior_subset h'⟩
 obtain ⟨i, _, t⟩ := mem_iUnion₂.mp n
 exact z i _ t

variable {T : Set ℝ}

lemma locally_determinedOutside {c : ℝ×Space→ℝ} {t : ℝ}
   (d : IsCompact S)(r : R ⊆ S)(g : (S\R).Finite)(p : (S∩(fun x => c (t, x)) ⁻¹' {z}).Countable)
   (e : ∀x ∈ S, LocalArc S x)
   (v : ∀x ∈ R, ContinuousWithinAt (fun u => c (u, x)) T t) :
   ∃H∈𝓝 z, ∀ᶠ u in 𝓝[T] t, ∀l ∈ H, ∀r ∈ H, DeterminedOutside R (fun x => c (u, x)) l r := by
 obtain ⟨K, w, y⟩ := exists_determiningSet d r g p e
 have n : ∀ᶠ p in 𝓝[T] t ×ˢ (𝓝 z ×ˢ 𝓝 z),
         ∀x ∈ K, c (p.1, x) ∉ Icc p.2.1 p.2.2 := by
     rw[eventually_all_finite w.2.1]
     intro x m
     have h := (v x (w.1 m)).tendsto.prodMap (tendsto_id : Tendsto _ (𝓝 (z, z)) (𝓝 (z, z)))

     rw[←nhds_prod_eq, nhds_prod_eq (x := z)] at h
     exact h.eventually ((((isClosed_le continuous_snd.fst continuous_fst).inter
           (isClosed_le continuous_fst continuous_snd.snd)).isOpen_compl.eventually_mem)
           (show _ from fun k => y x m (le_antisymm k.2 k.1)))
 obtain ⟨U, m, V, g, h⟩ := mem_prod_iff.mp n
 obtain ⟨A, i, B, j, l⟩ := mem_prod_iff.mp g
 exact ⟨_, inter_mem i j, (eventually_mem_set.mpr m).mono fun _ k _ y _ t =>
        ⟨K, w, h (a := (_, _)) ⟨k, l (a := (_, _)) ⟨y.1, t.2⟩⟩⟩⟩

lemma locally_determined_by_boundary
  (E : ℝ→D.Realization) {t : ℝ}
  (h : ∀x ∈ D.support, LocalArc D.support x)
  (v : ∀x ∈ D.support, ContinuousWithinAt (fun u => (E u).toCurve x) T t)
  (n : ((E t).curve.fiber z).Countable) :
   ∃H∈𝓝 z, ∀ᶠ u in 𝓝[T] t, ∀l ∈ H, ∀r ∈ H, l < r→ (E u).BoundaryDeterminesColors l r := by
 let c(p : ℝ×Space) : ℝ := ((E p.1).toCurve p.2).1
 have g : (D.support\D.offCrossings).Finite :=
   ((D.crossings.finite_toSet.image Prod.fst).union (D.crossings.finite_toSet.image
         Prod.snd)).subset
   fun _ m => not_not.mp fun k => m.2 ⟨m.1, k⟩
 have p : (D.support∩(fun x => c (t, x)) ⁻¹' {z}).Countable :=
    ((n.image (fun x => (E t).fromCurve (z, x))).mono fun x m => by
       cases m.2
       exact ⟨_, (E t).mapsTo_curve m.1, (E t).invOn.1 m.1⟩)
 obtain ⟨U, y, i⟩ :=
   locally_determinedOutside D.compact subset_rfl (by simp) p h (fun x y => (v _ y).fst)
 obtain ⟨A, b, j⟩ :=
   locally_determinedOutside (R := D.offCrossings) D.compact sdiff_subset g p h
     (fun x y => (v _ y.1).fst)
 exact ⟨U∩A, inter_mem y b, (i.and j).mono fun _ d _ l _ r e => determined_by_boundary
     (d.1 _ l.1 _ r.1)
      (d.2 _ l.2 _ r.2) e⟩

theorem has_localArc {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
   {σ : J→FramedCurve} {p : J} (h : D.support = (σ p).support)
   (e : ∀x, GenericFiberAt σ p x) :
   ∀x ∈ D.support, LocalArc D.support x := by
 rw[h]
 rintro ⟨a, x⟩ m
 obtain ⟨f, s, u, v⟩ := (e a).locallyImplicit x m
 obtain ⟨C, b⟩ : ∃C, LocalCoordinate σ p (a, x) C f := by
    by_cases r : vx ((σ p).conormal (a, x)) = 0
    · exact ⟨cy, m, s.self_of_nhds.of_le (by simp),
            (by unfold IsCOneAt cy;fun_prop),u,v,fiberDeriv_y ..|>.trans_ne ((e a).generic.fold _ m r).1⟩
    exact ⟨cx, m, s.self_of_nhds.of_le (by simp),
            (by unfold IsCOneAt cx;fun_prop),u,v,fiberDeriv_x ..|>.trans_ne r⟩
 obtain ⟨g, n⟩ := b.exists_chart rfl
 refine ⟨fun r => g (p, r), fun w => C (p, w), _, n.root, rfl, ?_, ?_,
    b.coordinate_cOne.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_const.prodMk continuousWithinAt_id)⟩
 · exact ((continuousAt_const.prodMk continuousAt_id).eventually
     (n.mem_curve.and (n.right_inv.and (n.chart_cOne.eventually (by simp))))).mono fun _ i=>⟨i.1,i.2.1,
           i.2.2.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)⟩

 exact (((continuousWithinAt_const.prodMk continuousWithinAt_id).tendsto.eventually n.left_inv).and
     self_mem_nhdsWithin).mono fun _ m => m.1 m.2

end ColorDetermination

end

end OAI.Geometry.Skein.Projection
