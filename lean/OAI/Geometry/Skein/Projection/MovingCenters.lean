import OAI.Geometry.Skein.Projection.IsotopyExtension
import OAI.Geometry.Skein.Projection.MovingLinks

/-!
Transport small copies of the input links along paths avoiding the background surface.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

variable {n : ℕ} (C : LinkFamily n)
namespace LinkFamily
open IsotopyExtension

lemma smooth_center_path {w : ℝ→TransverseCenters n} (c : ContDiff ℝ ∞ w) (i) :
 ContDiff ℝ ∞ (C.centerWith i ∘ w) :=
 contDiff_const.prodMk ((contDiff_pi.mp (contDiff_id (E := TransverseCenters n)) i).comp c)

lemma exists_ambient_isotopy {w : ℝ→TransverseCenters n} {S : Set Space}
    (g : ContDiff ℝ ∞ w)
    (k : IsClosed S)
    (d : ∀i, ∀t ∈ unitSegment, C.centerWith i (w t) ∉ S) :
    ∃f : ℝ→Space→Space, DiffeomorphismFamily f ∧
    (∀x ∈ S, ∀ᶠ y in 𝓝 x, ∀t, f t y = y) ∧
    ∀i, ∀ᶠ p : SpaceTime in 𝓝ˢ (unitSegment ×ˢ {C.centerWith i (w 0)}),
     f p.1 p.2 = p.2 + (C.centerWith i (w p.1)-C.centerWith i (w 0)) := by
 let K := fun i => unitSegment ×ˢ ({C.centerWith i (w 0)} : Set Space)
 let p : Constraints (Fin n) ℝ Space := ⟨K, fun _ => isCompact_Icc.prod isCompact_singleton,
    Prod.snd ⁻¹' Sᶜ, k.isOpen_compl.preimage continuous_snd, fun _=>⊤⟩
 let A := fun (s : ℝ) i t v => v + (C.centerWith i (w (s*t))-C.centerWith i (w 0))

 have fresh(s i) : SmoothInvertible (DiffeomorphismFamily.act (A s i)) := by
   refine DiffeomorphismFamily.lift ⟨?_, contDiff_snd.add
       ((((C.smooth_center_path g i).comp (contDiff_const.mul contDiff_fst)).sub contDiff_const))⟩
   intro t
   rw [show A s i t = dilation 1 (C.centerWith i (w (s*t))-C.centerWith i (w 0)) by funext; simp[A, dilation]]
   exact dilation.f one_ne_zero _
 have aim(s i x)(b : x ∈ p.compactSets i) :
   (DiffeomorphismFamily.act (A s i) x).2 = C.centerWith i (w (s*x.1)) := by
    change A s i x.1 x.2 = _
    rw [show x.2 = _ from b.2]; dsimp[A];abel
 have z(s)(u : s ∈ unitSegment) : LocalIsotopy p A s := by
    refine ⟨⟨fun i x _ => ⟨Eventually.of_forall fun _ => (fresh s i).smooth.contDiffAt, ?_⟩,
         fun i => (fresh s i).bijective.1.injOn, ?_, ?_⟩, ?_, ?_⟩
    · exact (fresh s i).surjective_fderiv x
    · intro i x;rintro ⟨y, m, rfl⟩
      change _ ∉ S
      rw[aim _ _ _ m]
      exact d _ _ ⟨mul_nonneg u.1 m.1.1, (mul_le_of_le_one_left m.1.1 u.2).trans m.1.2⟩
    · intro i j l
      apply disjoint_left.mpr
      rintro _ ⟨x, a, rfl⟩ ⟨y, b, n⟩
      have h := congrArg Prod.snd n
      rw [aim _ _ _ a, aim _ _ _ b] at h
      have y := congrArg Prod.fst h
      exact C.distinct_x.ne (Ne.symm l) y
    · exact fun i _ _ => Eventually.of_forall fun _ => contDiffAt_snd.snd.add
       ((((C.smooth_center_path g i).contDiffAt.comp _ (contDiffAt_fst.mul contDiffAt_snd.fst))).sub contDiffAt_const)
    exact fun _ _ _ => Eventually.of_forall fun _ => trivial
 obtain ⟨f, ⟨L, k, o, m, h, _⟩, y⟩ :=
   connect isPreconnected_Icc z zero_mem_unitSegment one_mem_unitSegment
 refine ⟨f, h, fun x i => ?_, fun a => ?_⟩
 · refine ((k.image continuous_snd).isClosed.isOpen_compl.eventually_mem (x := x) ?_).mono ?_
   · rintro ⟨_, u, rfl⟩;exact o u i
   exact fun x n t => m (t, x) fun v => n (mem_image_of_mem _ v)
 filter_upwards [y a] with t e
 simpa [A] using e

end LinkFamily

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

lemma heightPreservingLoop_open(X : Set Space) (k : IsCompact X) {f : ℝ→Space→Space}
  (e : ∀ x ∈ X, ∀ᶠ u in 𝓝 x, f 0 u = u ∧ f 1 u = u)
  (u : ∀t ∈ unitSegment, ∀ x ∈ X, ∀ᶠ y in 𝓝 (t, x),
      (f y.1 y.2).1 = y.2.1 ∧ fderiv ℝ (f y.1) y.2 = ContinuousLinearMap.id ..)
  (j : ∀t ∈ unitSegment, ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X,
     ∀ᶠ w in 𝓝 ((t, x), y, z),
       projectXY w.1.2 = projectXY w.2.1 →
       ∃b : Space, f w.1.1 w.1.2 = w.1.2+b ∧ f w.1.1 w.2.1 = w.2.1+b ∧
       (BetweenProjectedPoints (f w.1.1 w.1.2) (f w.1.1 w.2.1) (f w.1.1 w.2.2) → f w.1.1 w.2.2 = w.2.2+b)) :
    ∃U, X ⊆ U ∧ HeightPreservingLoop f U 0 1 := by

 obtain ⟨B, b, D, d, L⟩ := exists_product_neighborhood isCompact_Icc k u
 obtain ⟨A, a, C, c, G⟩ := exists_product_neighborhood (isCompact_Icc.prod k) (k.prod k)
    (fun y h z i => j y.1 h.1 y.2 h.2 z.1 i.1 z.2 i.2)
 obtain ⟨P, v, R, g, w⟩ := exists_product_neighborhood isCompact_Icc k
    (fun _ m _ n => eventually_nhdsSet_iff.mp a _ ⟨m, n⟩)
 obtain ⟨E, m, F, n, t⟩ := exists_product_neighborhood k k
    (fun _ m _ n => eventually_nhdsSet_iff.mp c _ ⟨m, n⟩)
 let S:={v:Space | f 0 v=v ∧ f 1 v=v}
 let U := interior (S∩D∩R∩E∩F)
 have h:X⊆U:=fun _ i=>mem_interior_iff_mem_nhds.mpr <|
    inter_mem (inter_mem (inter_mem (inter_mem (e _ i)
      (eventually_nhdsSet_iff.mp d _ i)) (eventually_nhdsSet_iff.mp g _ i)) (eventually_nhdsSet_iff.mp m _ i)) (eventually_nhdsSet_iff.mp n _ i)
 refine ⟨U, h, isOpen_interior,
    fun _ i => (interior_subset i).1.1.1.1.1,
    fun _ i => (interior_subset i).1.1.1.1.2,
    fun _ z _ i => (L _ ((eventually_nhdsSet_iff.mp b _ z).self_of_nhds) _ (interior_subset i).1.1.1.2).1,
    fun _ z _ i => (L _ ((eventually_nhdsSet_iff.mp b _ z).self_of_nhds) _ (interior_subset i).1.1.1.2).2,
    ?_, ?_⟩
 · intro x y i j e d s l
   obtain ⟨b, a, g, _⟩ :=
     G _ (w _ ((eventually_nhdsSet_iff.mp v _ l).self_of_nhds) _ (interior_subset i).1.1.2)
      _ (t _ (interior_subset j).1.2 _ (interior_subset j).2) e
   dsimp only at a g
   rw [a, g]
   exact ⟨(congrArg (fun z => z+projectXY b) e), add_lt_add_left d _⟩
 intro x y z i j r e s l q
 obtain ⟨b, a, g, m⟩ :=
   G _ (w _ ((eventually_nhdsSet_iff.mp v _ l).self_of_nhds) _ (interior_subset i).1.1.2)
     _ (t _ (interior_subset j).1.2 _ (interior_subset r).2) e
 dsimp only at a g m
 rw [m q, a, g] at q
 have u : projectXY z+projectXY b = projectXY x+projectXY b := q.2.1
 have E := q.2.2
 simp at E
 exact ⟨e, add_right_cancel u, E⟩

@[local fun_prop] lemma continuous_projectXY : Continuous projectXY :=
  continuous_fst.prodMk continuous_snd.fst

def ProjectedBetweenness (f : ℝ→Space→Space) : Set ((ℝ×Space)×Space×Space) :=
 {z| projectXY (f z.1.1 z.1.2)=projectXY (f z.1.1 z.2.1) ∧
     projectXY (f z.1.1 z.2.2) = projectXY (f z.1.1 z.1.2) ∧
    (f z.1.1 z.2.2).2.2 ∈ Icc (f z.1.1 z.1.2).2.2 (f z.1.1 z.2.1).2.2}

namespace LinkFamily
variable {n : ℕ} (C : LinkFamily n)

lemma exists_ambient_loop {w : ℝ→TransverseCenters n} {L : FramedCurve}
    (k : IsCompact L.support)
    (c : ∀i, RegularFiber L.curve (C.centers i).1)
    (g : ContDiff ℝ ∞ w)(loop : w 1 = w 0)
    (m : ∀i, ∀v ∈ L.support, v.2.1 ≠ (w 0 i).1)
    (h : ∀i, ∀t ∈ unitSegment, C.centerWith i (w t) ∉ L.support) :
    ∃f : ℝ→Space→Space, DiffeomorphismFamily f ∧
     (∃U, HeightPreservingLoop f U 0 1 ∧ L.support ⊆ U ∧ ∀i, C.centerWith i (w 0) ∈ U) ∧
     (∀x ∈ L.support, ∀ᶠ y in 𝓝 x, ∀t, f t y = y) ∧
     (∀i, ∀ᶠ p : SpaceTime in 𝓝ˢ (unitSegment ×ˢ {C.centerWith i (w 0)}),
       f p.1 p.2=p.2+(C.centerWith i (w p.1)-C.centerWith i (w 0))):=by
 obtain ⟨f, d, X, R⟩ := C.exists_ambient_isotopy g k.isClosed h
 have cs : IsClosed (ProjectedBetweenness f) := by
    have v := d.smooth.continuous
    have h : Continuous (Function.uncurry f) := v
    have r (q : (SpaceTime×Space×Space)→Space)(c : Continuous q) :
        Continuous (fun z => f z.1.1 (q z)) := h.comp (continuous_fst.fst.prodMk c)

    let a := r _ continuous_fst.snd; let b := r _ continuous_snd.fst; let l := r _ continuous_snd.snd
    exact (isClosed_eq (continuous_projectXY.comp a) (continuous_projectXY.comp b)).inter
     ((isClosed_eq (continuous_projectXY.comp l) (continuous_projectXY.comp a)).inter
       ((isClosed_le a.snd.snd l.snd.snd).inter (isClosed_le l.snd.snd b.snd.snd)))
 let S := L.support∪range (fun i => C.centerWith i (w 0))
 let tag := fun v z => if e : ∃i, C.centerWith i (w 0) = v then
      C.centerWith e.choose (w z)-C.centerWith e.choose (w 0) else (0 : Space)

 have tz v (e : v ∈ L.support) : tag v = (fun _ => 0) := by
    funext; exact dite_eq_right (by rintro ⟨i, rfl⟩; exact h _ _ zero_mem_unitSegment e)
 have ti i : tag (C.centerWith i (w 0)) = (fun z => C.centerWith i (w z)-C.centerWith i (w 0)) := by
    funext z
    have n : ∃j, C.centerWith j (w 0) = C.centerWith i (w 0) := ⟨i, rfl⟩
    have d := congrArg Prod.fst n.choose_spec
    unfold tag;rw[dite_eq_left n, C.distinct_x d]
 have shift v (a : v ∈ S)(t)(e : t ∈ unitSegment) :
    ∀ᶠ y in 𝓝 (t, v), f y.1 y.2 = y.2+tag v y.1 := by
    rcases a with b|⟨i,rfl⟩
    · rw [tz _ b]
      simp
      exact (continuousAt_snd.eventually (X _ b)).mono fun y j => j _
    rw [ti]
    exact eventually_nhdsSet_iff.mp (R i) _ ⟨e, rfl⟩
 have tf v (a : v ∈ S)(t) : (tag v t).1 = 0 := by
    rcases a with b|⟨i,rfl⟩
    · rw [tz _ b];rfl
    rw[ti]; exact sub_self _
 have tb v (a : v ∈ S) : tag v 0 = 0 ∧ tag v 1 = 0 := by
    rcases a with b|⟨i,rfl⟩
    · rw [tz _ b]; simp
    simp[ti, loop]

 have whole x y z (i : x ∈ S)(j : y ∈ S)(l : z ∈ S)(r : projectXY x = projectXY y)
    t (a : t ∈ unitSegment) : tag x = tag y ∧
       (((t, x), y, z) ∈ ProjectedBetweenness f → tag x = tag z) := by
    constructor
    · rcases i with i|⟨u,rfl⟩ <;>rcases j with j|⟨v,rfl⟩
      · rw[tz _ i, tz _ j]
      · exact (m v _ i (congrArg Prod.snd r)).elim
      · exact (m u _ j (congrArg Prod.snd r.symm)).elim
      have n := congrArg (Prod.fst (β := ℝ)) r
      rw[C.distinct_x n]
    rintro ⟨T, U, b, g⟩
    change projectXY (f t x) = projectXY (f t y) at T
    change projectXY (f t z) = projectXY (f t x) at U
    have e : f t x = f t y ∨ tag x = tag z := by

        rcases i with i|⟨u,rfl⟩
        · rcases l with l|⟨v,rfl⟩
          · right;rw[tz _ i, tz _ l]
          rcases j with j|⟨w,rfl⟩
          · left
            rw[(X _ i).self_of_nhds, (X _ j).self_of_nhds]

            have r0 : f t (C.centerWith v (w 0)) = C.centerWith v (w t) := by
               have e :=
                 (eventually_nhdsSet_iff.mp (R v) (t, C.centerWith v (w 0)) ⟨a, rfl⟩).self_of_nhds
               rw[e];dsimp; abel
            rw[r0, (X _ i).self_of_nhds] at U
            have ex : (C.centers v).1 = x.1 := congrArg (Prod.fst (β := ℝ)) U
            have nx : x.1 = y.1 := congrArg (Prod.fst (β := ℝ)) r
            exact Prod.ext nx ((regularFiber_params (c v)).2 (show x.2 ∈
                  L.fiber (C.centers v).1 from
             by rw[ex];exact i)
              (show y.2 ∈ L.fiber (C.centers v).1 from by rw[ex, nx];exact j)
                 (congrArg Prod.snd r))
          exact (m w _ i (congrArg Prod.snd r)).elim
        rcases j with j|⟨w,rfl⟩
        · exact (m u _ j (congrArg Prod.snd r.symm)).elim
        have n := congrArg (Prod.fst (β := ℝ)) r
        left;rw[C.distinct_x n]
    rcases e with e|e
    · change (f t x).2.2 ≤ (f t z).2.2 at b
      change (f t z).2.2 ≤ (f t y).2.2 at g
      rw [←e] at g
      have p : z = x :=
        (d.invertible _).bijective.1 (Prod.ext (Prod.ext_iff.mp U).1
            (Prod.ext (Prod.ext_iff.mp U).2 (le_antisymm g b)))
      rw [p]
    exact e

 refine ⟨_, d, ?_, X, R⟩
 refine (heightPreservingLoop_open (f := f) S (k.union (finite_range _).isCompact) ?_ ?_ ?_).elim
   fun U ⟨u, e⟩ => ⟨_, e, subset_trans subset_union_left u, fun _ => u (.inr (mem_range_self _))⟩
 · intro x i
   filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
       (shift x i _ zero_mem_unitSegment),
     (continuousAt_const.prodMk continuousAt_id).eventually (shift x i _ one_mem_unitSegment)] with v m n
   exact ⟨by simpa [(tb _ i).1] using m, by simpa [(tb _ i).2] using n⟩
 · intro t a x i
   filter_upwards [(shift _ i _ a).eventually_nhds] with y m
   rw[m.self_of_nhds]
   refine ⟨by simp[tf _ i], ?_⟩
   refine (EventuallyEq.fderiv_eq ((continuousAt_const.prodMk continuousAt_id).eventually m :
      f y.1=ᶠ[𝓝 y.2]fun z => z+tag x y.1)).trans ?_
   exact (hasFDerivAt_id (𝕜 := ℝ) y.2 |>.add_const (tag x y.1)).fderiv
 intro t a x i y l z j
 by_cases e : projectXY x = projectXY y
 · have n := whole _ _ _ i l j e t a
   have g :
       ∀ᶠ p in 𝓝 ((t, x), y, z), BetweenProjectedPoints (f p.1.1 p.1.2) (f p.1.1 p.2.1)
         (f p.1.1 p.2.2)→tag x = tag z := by
      by_cases h : ((t, x), y, z) ∈ ProjectedBetweenness f
      · exact Eventually.of_forall fun _ _ => n.2 h
      exact (cs.isOpen_compl.eventually_mem h).mono fun _ v k => (v ⟨k.1, k.2.1, k.2.2.1.le,
            k.2.2.2.le⟩).elim
   filter_upwards [continuousAt_fst.eventually (shift _ i t a),
     (continuousAt_fst.fst.prodMk continuousAt_snd.fst).eventually (shift _ l t a),
     (continuousAt_fst.fst.prodMk continuousAt_snd.snd).eventually (shift _ j t a), g]
       with v w d b s _
   exact ⟨tag x _, w, n.1.symm ▸ d, fun k => (s k).symm ▸ b⟩
 have r:IsClosed {p:SpaceTime×Space×Space|projectXY p.1.2=projectXY p.2.1}:= isClosed_eq (by fun_prop) (by fun_prop)
 exact (r.isOpen_compl.eventually_mem e).mono fun _ d e => (d e).elim

end LinkFamily

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

variable {f g : ℝ→Space→Space} {t : ℝ} {W Z : FramedSurface}

lemma FramedSurface.pullback_sum {ι : Type} (S : Finset ι) (W : ι→FramedSurface)
    (a : SpaceTime→SpaceTime) :
    (∑i ∈ S, W i).pullback a=∑i ∈ S, (W i).pullback a := by
 classical induction S using Finset.induction_on <;> simp_all [pullback_zero, pullback_add]

lemma DiffeomorphismFamily.inverse_pullbacks_agree (d : DiffeomorphismFamily f)
    (e : DiffeomorphismFamily g) (z : W.ZeroOffSupport)
    (s : ∀v, (t, v) ∈ W.support → DiffeomorphismFamily.act f=ᶠ[𝓝 (t, v)] DiffeomorphismFamily.act
        g) :
    AgreeAtTime (W.pullback (DiffeomorphismFamily.act d.inv))
      (W.pullback (DiffeomorphismFamily.act e.inv)) t := by
 intro x
 have set :
     (DiffeomorphismFamily.act d.inv (t, x) ∈ W.support ↔ DiffeomorphismFamily.act e.inv (t, x) ∈
         W.support) := by
   change ((t, d.inv _ _) ∈ _ ↔ (t, e.inv _ _) ∈ W.support)
   constructor
   · intro m;rw[show e.inv t x = d.inv t x from ?_];exact m
     apply (e.invertible _).bijective.1
     rw [show g t (d.inv t x) = f t _ from (Prod.ext_iff.mp ((s _ m).eq_of_nhds)).2.symm]
     exact ((e.invertible t).right_inv _).trans ((d.invertible t).right_inv _).symm
   intro m
   rw [show d.inv t x = e.inv t x by
         apply (d.invertible _).bijective.1
         rw [show f t (e.inv t x) = g t _ from (Prod.ext_iff.mp ((s _ m).eq_of_nhds)).2]
         exact ((d.invertible t).right_inv _).trans ((e.invertible t).right_inv _).symm]
   exact m
 refine ⟨set, ?_⟩
 by_cases h : DiffeomorphismFamily.act d.inv (t, x) ∈ W.support
 · have v : DiffeomorphismFamily.act d.inv=ᶠ[𝓝 (t, x)]DiffeomorphismFamily.act e.inv := by
      filter_upwards [((d.back.lift).smooth.continuous.continuousAt (x := (t, x))).eventually
         (s _ h)] with y u
      exact Prod.ext rfl ((e.invertible y.1).bijective.1
        ((Prod.ext_iff.mp u).2.symm.trans (((d.invertible y.1).right_inv _).trans ((e.invertible y.1).right_inv _).symm)))
   change _ ∘L _ = _
   rw [v.eq_of_nhds, v.fderiv_eq];rfl
 rw [(z.etch (act d.inv) (t, x) h), (z.etch (act e.inv) (t, x) (mt set.mpr h))]

def translations (k : ℝ→Space) : ℝ→Space→Space := fun t x => x+k t

lemma smooth_translations {k} (h : ContDiff ℝ ∞ k) : DiffeomorphismFamily (translations k) :=
  ⟨fun t=> by unfold translations; simpa only [one_smul] using (show SmoothInvertible (fun x=> (1:ℝ) • x+k t) from dilation.f one_ne_zero _),
    contDiff_snd.add (h.comp contDiff_fst)⟩

lemma translate_movingLink {a b : ℝ→Space} (m : GenericLink) (r : ℝ) (z : ContDiff ℝ ∞ a)
    (q : ContDiff ℝ ∞ b) :
  (movingLink m (fun _ => r) a).pullback
    (DiffeomorphismFamily.act (smooth_translations (q.sub z)).inv) = movingLink m
      (fun _ => r) b := by
 let f := spatialDilation (fun _ => r⁻¹) (fun y => -r⁻¹ • a y)
 have c : ContDiff ℝ ∞ f :=
    contDiff_fst.prodMk (((contDiff_const (c := r⁻¹)).smul contDiff_snd).add
       ((contDiff_const (c := -r⁻¹)).smul (z.comp contDiff_fst)))
 unfold movingLink FramedSurface.adjust
 rw[pullback_comp _ (c.differentiable (by simp))
        ((smooth_translations (q.sub z)).back.lift.smooth.differentiable (by simp))]

 congr 1; funext y
 refine Prod.ext rfl ?_
 have w := ((smooth_translations (q.sub z)).invertible y.1).right_inv y.2
 change ((smooth_translations (q.sub z)).invertible _).inverse y.2+(b y.1-a y.1) = y.2 at w
 dsimp only [f, spatialDilation, Function.comp_apply, DiffeomorphismFamily.act,
     DiffeomorphismFamily.inv, dilation]
 rw[eq_sub_of_add_eq w]
 simp only [smul_sub, neg_smul];abel

namespace LinkFamily
variable {n : ℕ} (C : LinkFamily n)

lemma AddMovingLinks.move {L : FramedCurve}
    {r : ℝ} (v : r ≠ 0)
    {w : ℝ→TransverseCenters n} (c : ContDiff ℝ ∞ w)
    (b : (constantMovie L).ZeroOffSupport)
    (d : DiffeomorphismFamily f)
    {T : Set ℝ}
    (e : ∀y ∈ L.support, ∀ᶠ z in 𝓝 y, ∀t, f t z = z)
    (s : ∀t ∈ T, ∀i, ∀x ∈ C.copySupport r (w 0) i,
       ∀ᶠ z in 𝓝 (t, x), f z.1 z.2 = z.2+(C.centerWith i (w z.1)-C.centerWith i (w 0)))
    (m : t ∈ T) :
    AgreeAtTime
      ((C.AddMovingLinks (constantMovie L) (fun _ => r) (fun _ => w 0)).pullback
          (DiffeomorphismFamily.act d.inv))
      (C.AddMovingLinks (constantMovie L) (fun _ => r) w) t := by
 unfold AddMovingLinks movingSum
 rw [FramedSurface.pullback_add, FramedSurface.pullback_sum]
 refine AgreeAtTime.add ?_ (AgreeAtTime.sum _ ?_)
 · let y : DiffeomorphismFamily (J := ℝ) (fun _ (v : Space) => v) := .id
   have g : DiffeomorphismFamily.act y.inv = fun x => x :=
     funext fun z => Prod.ext rfl ((y.invertible z.1).right_inv _)
   nth_rw 2 [←(FramedSurface.pullback_id (constantMovie L))]
   rw[←g]
   apply d.inverse_pullbacks_agree _ b
   exact fun v m => (continuousAt_snd.eventually (e _ m)).mono fun _ h => Prod.ext rfl (h _)
 intro i
 rw[←translate_movingLink _ r (a := C.centerWith i ∘ fun _ => w 0) contDiff_const
     (C.smooth_center_path c i)]
 apply d.inverse_pullbacks_agree _ (movingLink_zeroOffSupport _ _ _)
 exact fun x u => (s t m i x ((C.support_movingLink (r := fun _ => r) (w := fun _ => w 0)
     (t := t) v i) ▸ u)).mono fun _ h => Prod.ext rfl h

lemma movingLink_constant (m : GenericLink) (r) (v) :
   (movingLink m (fun _ => r) (fun _ => v)).pullback (freezeTime t) = movingLink m (fun _ => r)
     (fun _ => v) := by
 unfold movingLink FramedSurface.adjust
 rw [pullback_comp _ (by change Differentiable ℝ (fun p : SpaceTime => (p.1, r⁻¹ • p.2 + -r⁻¹ • v)); fun_prop)
       (by unfold freezeTime;fun_prop)]
 let X := spatialDilation (fun _ => r⁻¹) (fun _ => -r⁻¹ • v)
 change (constantMovie _).pullback (X ∘ freezeTime _) = (constantMovie _).pullback X
 rw [pullback_constantMovie (c := (by unfold X spatialDilation freezeTime dilation;fun_prop)),
      pullback_constantMovie (c:=(by unfold X spatialDilation dilation;fun_prop))]
 rfl

lemma freeze (L) (r) (p) :
  let W := C.AddMovingLinks (constantMovie L) (fun _ => r) (fun _ => p)
  W = constantMovie (W.slice t) := by
 dsimp only
 rw [←pullback_freezeTime];unfold AddMovingLinks movingSum
 rw [FramedSurface.pullback_add, FramedSurface.pullback_sum, pullback_freezeTime,
     slice_constantMovie]
 simp_rw[Function.comp_def, movingLink_constant]

lemma identity_on_sum {w : ℝ→TransverseCenters n} (c : ContDiff ℝ ∞ w)
    (L : FramedCurve) (z : L.ZeroOffSupport)
    {r : ℝ} (v : r ≠ 0)
    (W : FramedSurface)(e : W = C.AddMovingLinks (constantMovie L) (fun _ => r) (fun _ => w 0))
    (reg : RegularSlice (fun _ : ℝ => W) 0 0)
    (u : W.genericSlice 0)
    (d : DiffeomorphismFamily f) (p : ∀y ∈ L.support, ∀ᶠ x in 𝓝 y, ∀t, f t x = x)
    {U} (g : HeightPreservingLoop f U 0 1) (k : L.support ⊆ U)
    (a : ∀i, C.copySupport r (w 0) i ⊆ U)
    (B : ∀i, ∀ᶠ z in 𝓝ˢ (unitSegment ×ˢ C.copySupport r (w 0) i),
       f z.1 z.2 = z.2+(C.centerWith i (w z.1)-C.centerWith i (w 0))) :
    ClosedMovieMap (C.AddMovingLinks (constantMovie L) (fun _ => r) w) 0 1
      (MovieMap.identity (closedWord (W.slice 0))) := by
 have b:(constantMovie L).ZeroOffSupport:=fun _ h=>by change L.conormal _ ∘L _=_;rw[z _ h];rfl
 have q : (W.slice 0).support ⊆ U := by
   rw [e]
   intro x h
   cases h with
   | inl j=>exact k j
   | inr j=>
     obtain ⟨i, y⟩ := (C.mem_movingSum (r := fun _ => r) v _).mp j
     exact a _ y
 have y : (W.slice 0).ZeroOffSupport := by
    have h : W.ZeroOffSupport := e ▸ b.add (C.zeroOffSupport_movingSum _ _)
    exact fun x e=> by change _ ∘L _=_;rw[h _ e];rfl
 obtain ⟨x, H⟩ := g.identity_map d q y (regular_of_slice reg u) u zero_lt_one
 have A := H.ends.1
 rw[pullbackMovie_id d q y g.op g.left] at A
 rw [←A]
 have i := d.back.lift.smooth.differentiable (by simp)
 rw [show Function.uncurry d.inv = Prod.snd ∘ DiffeomorphismFamily.act d.inv from rfl,
     ←pullback_constantMovie (c := i)] at H
 have m : W = constantMovie (W.slice 0) := e ▸ C.freeze ..
 rw [←m, e] at H
 refine H.isotopy_invariant (AgreeNearSlab.isotopic H.admissible (fun t u => ?_)).symm
 have N (i) : ∀ᶠ x in 𝓝 t, ∀ y ∈ C.copySupport r (w 0) i,
      ∀ᶠ z in 𝓝 (x, y), f z.1 z.2 = z.2+(C.centerWith i (w z.1)-C.centerWith i (w 0)) :=
   UpperCompactAt.near_uniform (C.copySupport_upperCompactAt i |>.compact) fun y b => (eventually_nhdsSet_iff.mp (B _) (t, y) ⟨u, b⟩).eventually_nhds
 exact (eventually_all.mpr N).mono fun t b => AddMovingLinks.move C v c ‹(constantMovie L).ZeroOffSupport› d p
   (T := {t})
      (fun _ i => i.symm ▸ b) rfl

theorem identity_moving_loop {w : ℝ→TransverseCenters n} (c : ContDiff ℝ ∞ w) (loop : w 1 = w 0)
    (L : FramedCurve) (z : L.ZeroOffSupport)(k : IsCompact L.support)
    (b : ∀i, RegularFiber L.curve (C.centers i).1)
    (m : ∀i, ∀v ∈ L.support, v.2.1 ≠ (w 0 i).1)
    (h : ∀i, ∀t ∈ unitSegment, C.centerWith i (w t) ∉ L.support) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
    let W := C.AddMovingLinks (constantMovie L) (fun _ => r) (fun _ => w 0)
    RegularSlice (fun _ : ℝ => W) 0 0 → W.genericSlice 0 →
     ClosedMovieMap (C.AddMovingLinks (constantMovie L) (fun _ => r) w) 0 1
       (MovieMap.identity (closedWord (W.slice 0))) := by
 obtain ⟨f, d, ⟨U, g, e, j⟩, x, y⟩ := C.exists_ambient_loop k b c loop m h

 have T (i) : ∃S∈𝓝 (C.centerWith i (w 0)), S ⊆ U ∧
    ∀ᶠ z in 𝓝ˢ (unitSegment×ˢ S), f z.1 z.2 = z.2+(C.centerWith i (w z.1)-C.centerWith i (w 0)) := by
    obtain ⟨K, l, A, a, v⟩ :=
      exists_product_neighborhood (K := unitSegment) isCompact_Icc (L := {C.centerWith i (w 0)})
        isCompact_singleton
      (fun _ m _ h => eventually_nhdsSet_iff.mp (y i) (_, _) ⟨m, h⟩)
    refine ⟨_, inter_mem
        (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr ((nhds_le_nhdsSet (mem_singleton _)) a)))
        (g.op.mem_nhds (j _)), inter_subset_right, eventually_nhdsSet_iff.mpr ?_⟩

    intro z e
    exact ((continuousAt_fst.eventually (eventually_nhdsSet_iff.mp l _ e.1)).and
     (continuousAt_snd.eventually (mem_interior_iff_mem_nhds.mp e.2.1))).mono fun _ d => v _ d.1 _ d.2

 choose S i j p using T
 have u(v) : ∀ᶠ r in 𝓝 (0 : ℝ), C.copySupport r (w 0) v ⊆ interior (S v) := by
   have E : C.copySupport 0 (w 0) v ⊆ interior (S v) := by
      rintro _ ⟨_, _, rfl⟩;simpa [dilation] using (mem_interior_iff_mem_nhds.mpr (i v))
   exact (continuousAt_id.prodMk continuousAt_const).eventually
     ((C.copySupport_upperCompactAt _).eventually_subset isOpen_interior E)
 refine eventually_nhdsWithin_iff.mpr ?_
 filter_upwards [eventually_all.mpr u] with r a w W R P
 exact C.identity_on_sum c L z (ne_of_gt w) _ rfl R P d x g e
      (fun i => subset_trans (a _) (subset_trans interior_subset (j i)))
      (fun i => nhdsSet_mono
        (prod_mono subset_rfl (subset_trans (a i) interior_subset)) (p i))

end LinkFamily

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

variable {J E : Type} [NormedAddCommGroup J][NormedSpace ℝ J]
   [NormedAddCommGroup E][NormedSpace ℝ E]
   {σ : J→FramedLocus E} {p : J}{x : E}

section
omit [NormedSpace ℝ J]
lemma eventually_surjective {f : J→E→L[ℝ]TransversePlane}
   (e : Function.Surjective (f p))(c : ContinuousAt f p) :
   ∀ᶠ t in 𝓝 p, Function.Surjective (f t) := by
 obtain ⟨u, h⟩ := e (1, 0)
 obtain ⟨v, w⟩ := e (0, 1)
 have L: ContinuousAt (fun y=> det (f y u) (f y v)) p:=by unfold det;fun_prop
 filter_upwards [L.eventually (isOpen_ne.mem_nhds (show det (f p u) (f p v) ≠
         0 from by simp[h, w, det]))]
    with t a q
 change (f t u).1*_-_ ≠ 0 at a
 refine ⟨(det q (f t v) / det (f t u) (f t v)) • u +
   (det (f t u) q / det (f t u) (f t v)) • v, ?_⟩
 ext <;> simp [det]
 · linear_combination q.1*(mul_inv_cancel₀ a)
 · linear_combination q.2*(mul_inv_cancel₀ a)

end

lemma FramedLocus.RegularAt.near (h : FramedLocus.RegularAt σ p x) :
    ∀ᶠ z in 𝓝 (p, x), RegularAt σ z.1 z.2 := by
 by_cases e : x ∈ (σ p).support
 · obtain ⟨f, n, a, b⟩ := h.form e
   have s := eventually_surjective (f := fiberDeriv f)
      ((b.self_of_nhds e).symm ▸ h.rank e)
      (continuous_fiberDeriv (n:=∞) n.self_of_nhds).continuousAt
   filter_upwards [s, n.eventually_nhds, a.eventually_nhds, b.eventually_nhds] with z i k l t
   refine ⟨?_, fun y => (t.self_of_nhds y) ▸ i, fun _ => ⟨_, k, l, t⟩⟩
   exact fun w => ((k.self_of_nhds.continuousAt.eventually
       (isOpen_ne.mem_nhds (mt l.self_of_nhds.mpr w))).and l).mono fun d r h => r.1 (r.2.mp h)
 exact (h.away e).eventually_nhds.mono fun _ i =>
    ⟨fun _ => i, fun e => (i.self_of_nhds e).elim, fun e => (i.self_of_nhds e).elim⟩

lemma RegularSlice.eventually_regularSlice {W : J→FramedSurface} {t : ℝ} (h : RegularSlice W p t) :
   ∀ᶠ y in 𝓝 (p, t), RegularSlice W y.1 y.2 := by
 obtain ⟨K, k, d⟩ := h.upperCompact.locally_compact_bound
 have b :=
   UpperCompactAt.near_uniform (P := fun (x : J×ℝ)(v : Space) => FramedLocus.RegularAt
       (Projection.framedLocus ∘ W) x.1 (x.2, v)) k
    (fun v _ => ((continuousAt_fst.fst (x := ((p, t), v))).prodMk (continuousAt_fst.snd.prodMk continuousAt_snd)).eventually (h.framedLocus v).near)
 filter_upwards [d.eventually_nhds, b] with x e i
 refine RegularSlice.of_framedLocus (fun y => ?_) ⟨K, k, e⟩
 by_cases m : y ∈ K
 · exact i y m
 refine ⟨fun _ => ?_, fun o => (m (e.self_of_nhds o)).elim, fun o => (m (e.self_of_nhds o)).elim⟩
 filter_upwards [((continuousAt_fst.prodMk continuousAt_snd.fst)).eventually e,
   continuousAt_snd.snd.eventually (k.isClosed.isOpen_compl.eventually_mem m)]
  with z u v
 exact fun l => v (u l)

lemma RegularMovie.eventually_regularMovie [FiniteDimensional ℝ J]
 {W : J→FramedSurface}{a b : ℝ} (h : RegularMovie W p a b) : ∀ᶠ y in 𝓝 p, RegularMovie W y a b := by
 filter_upwards [UpperCompactAt.near_uniform (p := p) (P := fun x t => RegularSlice W x t)
     isCompact_Icc
       (fun t u => (h.regularSlab t (show t ∈ Icc a b from u)).eventually_regularSlice),
     (continuousAt_id.prodMk continuousAt_const (x := p)).eventually
         ((h.regularSlab a (left_mem_Icc.mpr h.span.le)).eventually_generic h.begin),
     (continuousAt_id.prodMk continuousAt_const (x := p)).eventually
         ((h.regularSlab b (right_mem_Icc.mpr h.span.le)).eventually_generic h.end_)] with y d v w
 exact ⟨d, h.span, v, w⟩

lemma RegularMovie.locally_isotopic [FiniteDimensional ℝ J]
 {W : J→FramedSurface}{a b : ℝ} (h : RegularMovie W p a b) : ∀ᶠ y in 𝓝 p,
   (movieCondition a b).ConnectedBy (W y) (W p) := by
 let m : J×ℝ→J := fun z => z.2 • (p-z.1)+z.1
 have d: ContDiff ℝ ∞ m:=by unfold m;fun_prop
 refine (UpperCompactAt.near_uniform (K := unitSegment) (p := p)
     (P := fun y z => RegularMovie W (m (y, z)) a b) isCompact_Icc fun t _ =>
       (d.continuous.continuousAt (x := (p, t))).eventually (show ∀ᶠ z in 𝓝 (m (p, t)), RegularMovie W z a b from
       by simpa [m] using h.eventually_regularMovie)).mono fun s e=>⟨ W ∘ fun t=>m (s,t),fun t i=>?_,?_,?_⟩
 · exact RegularMovie.pull (e _ i) (Eventually.of_forall fun _ => d.contDiffAt.comp _
       (contDiffAt_const.prodMk contDiffAt_id))
 · simp[m]
 simp[m]

end

end OAI.Geometry.Skein.Projection
