module

import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.ConeContraction
public import OAI.NumberTheory.Langlands.BlochKato.Cart.Loft
import OAI.NumberTheory.Langlands.BlochKato.Section.StableClosure
import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunBasic
import OAI.ArithmeticGeometry.Langlands.BareProduct.BareScore

/-!
# Interactions against passive slots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section _root_.Filter _root_.Topology
open scoped Pointwise

section

variable {X : Type*} [MetricSpace X] {S : Set X} {f : X → ℝ}

private theorem level (v : GeoConcaveOn S f) (c) : GeoConvex (S ∩ {x | c ≤ f x}) := by
  rintro x ⟨hx,ix⟩ y ⟨hy,iy⟩ t ht kt
  exact ⟨v.1 hx hy ht kt, le_trans (le_trans (le_of_eq (by ring))
    (add_le_add (mul_le_mul_of_nonneg_left ix (sub_nonneg.mpr kt))
      (mul_le_mul_of_nonneg_left iy ht))) (v.2 hx hy ht kt)⟩

private theorem span_min [Zero X] (h : RaySpan S)
    (v : GeoConcaveOn S f) (cf : ContinuousOn f S)
    (b) (k : ∀ y ∈ S, b ≤ f y)
    {x} (hx : x ∈ S) : f 0 ≤ f x := by
  suffices S ⊆ S ∩ {x | f 0 ≤ f x} from (this hx).2
  refine h.spans _ (h.closed.isClosed_le continuousOn_const cf) (level v _) ?_
  rintro y ⟨hy,e⟩
  refine ⟨hy, ?_⟩
  have l : Tendsto (fun t : ℝ => (1-t)*f 0 + t*b) (𝓝[>] 0) (𝓝 (f 0)) := by
    have a : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using ((a.const_sub 1).mul_const (f 0)).add (a.mul_const b)
  refine le_of_tendsto l ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  obtain ⟨z,hz,rfl⟩ := e t ht.1 ht.2
  exact le_trans (by gcongr; exacts [ht.1.le,k z hz]) (v.2 h.zero hz ht.1.le ht.2)

end


open Section ArithmeticIntersections.Packet Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]


namespace Cart.Loft

open Langlands

variable {C : Cart F} {R : Scope F.Generic F.Model} {P : R.Pool}
  (h : C.Loft R P)
include h

variable [Scope.RoomAPI] [Scope.SunAPI] [Fam.SweepAPI]
  {x y : Score2 F.Generic} {p q : R.Room} {s : Set Wire}

/-- A fresh solar generator may be fed by a fresh score: rename hidden
wires away. Thus generator distance control extends by concavity. -/
theorem fresh (hs : Local s) (i : Supports s x) (hx : x.mean = 0)
    (hp : p ∈ away P.set s) : 0 ≤ R.J x p := by
  have a := h.stable.toPortable.ray_away h.stable.toRaySpan hs
  have m : GeoSpans P.set (Set.range R.sun) := by
    intro A c v k
    exact h.pool.hull (k ⟨h.pool.zero_mem,0,h.valid.sf.sun_zero⟩)
      (fun z e t => k ⟨h.pool.sun_mem e t, z.scale t,rfl⟩) c v
  suffices away P.set s ⊆ away P.set s ∩ {q | 0 ≤ R.J x q} from (this hp).2
  have n : GeoSpans (away P.set s) (Set.range R.sun) :=
    h.stable.span_away h.pool.closed h.pool.convex m hs
      (by rintro _ _ ⟨y,rfl⟩ g _; exact ⟨_,h.beam.ren.sun g y⟩)
  refine n _ (a.closed.inter (isClosed_le (continuous_const (y := (0:ℝ)))
    (h.valid.sf.lip_J_right x).continuous))
    (level (f := R.J x) ⟨a.convex, by
      intro u _ v _
      exact (h.valid.sf.J_concave x).2 (Set.mem_univ u) (Set.mem_univ v)⟩ 0) ?_
  rintro _ ⟨k,y,rfl⟩
  refine ⟨k, ?_⟩
  obtain ⟨g,e,d⟩ := move_apart hs k.2 (h.cart.sweep.bare.supported_score2 y)
  rw [Set.mem_ofPred_eq, ← e, ← h.beam.ren.sun]
  refine le_trans ?_ (h.valid.sf.J_sun ..)
  rw [Score2.pairing_eq, h.cart.sweep.bare.pair2_eq (d.of_support hs i).symm, hx, zero_mul]

theorem passive_right (hs : Local s) (i : Supports s x) (hx : x.mean = 0)
    (j : Supports s p) (hp : p ∈ P.set) (hq : q ∈ away P.set s) :
    R.J x (P.tensor p q) = R.J x p := by
  let S := away P.set s
  have a : RaySpan S := h.stable.toPortable.ray_away h.stable.toRaySpan hs
  have d z (hz : z ∈ S) : Apart p z := (hz.2.of_support hs j).symm
  let f z := R.J x (P.tensor p z)
  have iso : IsoPart S (P.tensor p) := h.stable.iso hs hp j
  have c : ContinuousOn f S := (h.valid.sf.lip_J_right x).continuous.comp_continuousOn iso.cont
  have v : GeoConcaveOn S f := by
    refine ⟨a.convex, ?_⟩
    intro _ hu _ hw t b k
    dsimp [f]
    rw [iso.affine a.convex hu hw b k]
    exact (h.valid.sf.J_concave x).2 trivial trivial b k
  rw [show R.J x p = f 0 from by simp only [f,h.stable.right hp]]
  apply le_antisymm
  · refine (h.stable.fresh_zero hs (S ∩ {z | f q ≤ f z}) Set.inter_subset_left ?_
      (a.closed.isClosed_le continuousOn_const c) (level v _) ⟨q,hq,le_refl (f q)⟩).2
    rintro g e z ⟨hz,(l : f q ≤ f z)⟩
    refine ⟨h.stable.smul_away e hz,l.trans ?_⟩
    have m := h.beam.ren.J g x (P.tensor p z)
    rw [h.stable.smul hp hz.1 (d _ hz),i g e,j g e] at m
    exact m.ge
  · refine span_min a v c (-(dist x 0 * dist p 0)) ?_ hq
    intro z hz
    have b := abs_le.mp (h.valid.sf.abs_J_right x (P.tensor p z) z)
    rw [h.stable.step hp hz.1 (d _ hz)] at b
    exact b.1.trans (sub_le_self _ (h.fresh hs i hx hz))

omit h [Scope.RoomAPI] [Scope.SunAPI] [Fam.SweepAPI] in
private theorem shrink {X : Type} [MetricSpace X] [Zero X]
    {f : X → ℝ} (cf : Continuous f) {S : Set X}
    (step : ∀ z ∈ S, ∃ w ∈ S, f z ≤ f w ∧ dist w 0 ^ 2 = dist z 0 ^ 2 / 2)
    {z} (hz : z ∈ S) : f z ≤ f 0 := by
  let A := S ∩ {x | f z ≤ f x}
  let B := (fun x => dist x 0 ^ 2) '' A
  have n : B.Nonempty := Set.Nonempty.image _ ⟨z,hz,le_refl (f z)⟩
  have b : BddBelow B := ⟨0, by rintro _ ⟨x,-,rfl⟩; positivity⟩
  have a : 2 * sInf B ≤ sInf B := by
    apply le_csInf n
    rintro _ ⟨x,⟨hx,i⟩,rfl⟩
    obtain ⟨w,hw,t,e⟩ := step x hx
    have k := csInf_le b (show dist w 0 ^ 2 ∈ B from ⟨w,⟨hw,le_trans i t⟩,rfl⟩)
    linarith
  have m : (0:X) ∈ closure A := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨_,⟨x,hx,rfl⟩,k⟩ := exists_lt_of_csInf_lt n (show sInf B < ε^2 by nlinarith)
    exact ⟨x,hx,(dist_comm ..).trans_lt ((sq_lt_sq₀ dist_nonneg hε.le).mp k)⟩
  exact closure_minimal Set.inter_subset_right (isClosed_le continuous_const cf) m

omit h [Scope.RoomAPI] [Scope.SunAPI] [Fam.SweepAPI] in
private theorem copy {X Y : Type} [MulAction Sym X] [MulAction Sym Y]
    {x : X} {y : Y} (d : Apart x y) : ∃ g : Sym, g • y = y ∧ Apart x (g • x) := by
  obtain ⟨s,t,hs,ht,i,j,k⟩ := d
  obtain ⟨g,e,f⟩ := move_apart hs (hs.apart_set.mpr ⟨_,ht,j,k.symm⟩)
    (show Supported x from ⟨_,hs,i⟩)
  exact ⟨g,e,(f.of_support hs i).symm⟩

omit [Scope.RoomAPI] in
theorem spectator (hy : y.mean = 0) (d : Apart y (x,p)) :
    R.J (y+x) p ≤ R.J x p := by
  let f (z : Score2 F.Generic) := R.J (z+x) p
  let S := {z : Score2 F.Generic | z.mean = 0 ∧ Apart z (x,p)}
  have cf : Continuous f := by
    simp only [f,← Score2.coneAdd_eq]
    exact (h.valid.sf.lip_J_left p).continuous.comp (continuous_id.coneAdd continuous_const)
  refine le_trans (shrink cf (S := S) ?_ ⟨hy,d⟩) (by simp [f])
  rintro z ⟨hz,a⟩
  obtain ⟨g,e,u⟩ := copy a
  have c : Apart (g • z) (x,p) := e ▸ a.smul g
  have ex : g • x = x := congrArg Prod.fst e
  have ep : g • p = p := congrArg Prod.snd e
  refine ⟨dilate (1/2) (z + g • z),⟨?_,?_⟩,?_,?_⟩
  · let z' : Centered F.Generic := ⟨z,hz⟩
    have b := (dilate (1/2) (z' + g • z')).mean_zero
    rw [Centered.val_dilate, Centered.val_add] at b
    exact b
  · refine ((a.symm.prod c.symm).map (fun r => dilate (1/2) (r.1 + r.2)) ?_).symm
    intro k
    rw [(Score2.isometry_smul k).dilate (Score2.smul_zero k), Score2.smul_add]
    rfl
  · have i := h.unfold.sector u a.fst c.fst p
    have k := h.beam.ren.J g (z + x) p
    rw [Score2.smul_add,ex,ep] at k
    rw [k] at i
    dsimp only [f]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
    rw [two_mul, ← h.valid.sf.J_dilate _ _ zero_le_two,
      ← Score2.coneAdd_eq (dilate _ _) x, dilate_coneAdd _ _ zero_le_two, Score2.coneAdd_eq,
      dilate_dilate _ zero_le_two (by norm_num)]
    norm_num
    exact i
  · rw [dist_dilate_zero _ (by norm_num), mul_pow, ← pairing_self, ← Score2.coneAdd_eq,
      pairing_coneAdd_self, pairing_self, pairing_self, Score2.pairing_eq,
      h.cart.sweep.bare.pair2_eq u,hz,
      show dist (g • z) 0 = dist z 0 from by simpa using Score2.dist_smul g z 0]
    ring

theorem passive_left (hy : y.mean = 0) (d : Apart y (x,p)) (hp : p ∈ P.set) :
    R.J (x+y) p = R.J x p := by
  apply le_antisymm
  · rw [← Score2.coneAdd_eq, coneAdd_comm, Score2.coneAdd_eq]
    exact h.spectator hy d
  · refine le_trans (le_add_of_nonneg_right ?_) (h.unfold.add d.fst.symm p)
    obtain ⟨s,t,hs,ht,i,j,k⟩ := d.snd
    exact h.fresh hs i hy ⟨hp,hs.apart_set.mpr ⟨_,ht,j,k.symm⟩⟩

end Cart.Loft

end OAI.NumberTheory.Langlands.BlochKato
