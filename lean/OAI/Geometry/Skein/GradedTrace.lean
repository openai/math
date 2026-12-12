import OAI.Geometry.Skein.TubeEvaluation

/-!
The Euler characteristic of the signed resolution cube equals the graded trace on homology. For a
connected link the value is two.
-/

/-! Used only on connected, all h×q. -/

namespace OAI.Geometry.Skein.EulerCharacteristic

open scoped ContDiff _root_.Manifold _root_.Topology Function Matrix DirectSum
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold Equiv.Perm
open Skein Khovanov
noncomputable section

open ExoticSphere.SectorClosure Khovanov.DoublePoints Khovanov.StrandCoordinates
  Khovanov.RegularProjection Khovanov.PlanarDiagram Khovanov.PlanarDiagram.ColumnSubdivision
  Khovanov.PlanarDiagram.ColumnSubdivision.Resolution
  Khovanov.PlanarDiagram.ColumnSubdivision.Resolution.Framing RadialCoordinates
open SeparatingCut
open Khovanov.PlanarDiagram.ColumnSubdivision.Profile
  Khovanov.PlanarDiagram.ColumnSubdivision.Profile.Shading
  Khovanov.PlanarDiagram.ColumnSubdivision.Resolution.Crossing

variable {D : FramedCurve} (e : Khovanov.PlanarDiagram.ColumnSubdivision D)

abbrev Compatible (R : Khovanov.Resolution (crossingCount e)) (x : SelectedFlag e → Bool) : Prop :=
  ∀ p : SelectedFlag e, x (resolutionPermutation e R p) = x p

lemma compatible_insert (R : Khovanov.Resolution (crossingCount e)) (x : SelectedFlag e→Bool) {i}
    (t : i ∉ R) (p : x (selectedFlag e (indexCrossing e i) true) =
      x (selectedFlag e (indexCrossing e i) false)) :
    Compatible e (insert i R) x ↔ Compatible e R x := by
 classical
 let a := indexCrossing e i
 have v (p : SelectedFlag e) :
     resolutionPermutation e (insert i R) p = Equiv.swap (selectedFlag e a true)
       (selectedFlag e a false) (resolutionPermutation e R p) := by
   let h := (surgery_of_insert e R i t).2;
   exact (Equiv.congr_fun h p).symm
 have k (y : SelectedFlag e) :
     x (Equiv.swap (selectedFlag e a true) (selectedFlag e a false) y) = x y := by
    by_cases t : y = selectedFlag e a true; rw [t, Equiv.swap_apply_left]; exact p.symm
    by_cases s : y = selectedFlag e a false; rw [s, Equiv.swap_apply_right]; exact p
    rw [Equiv.swap_apply_of_ne_of_ne t s]
 constructor
 · intro j p; rw [←k, ←v]; exact j _
 intro j p; rw [v, k]; exact j p

open Classical in
def selectedEnd (p : Flag e) : SelectedFlag e :=
  if h : Selected e p then ⟨p, h⟩ else ⟨otherEnd e p, (otherEnd_selected_iff e p).2 h⟩

lemma selectedEnd_self (p : SelectedFlag e) : selectedEnd e p.val = p := dite_eq_left p.prop

lemma selectedEnd_otherEnd (p : Flag e) : selectedEnd e (otherEnd e p) = selectedEnd e p := by
 classical
 by_cases i : Selected e p
 · unfold selectedEnd; rw [dite_eq_right (mt (otherEnd_selected_iff e p).mp (not_not.mpr i)), dite_eq_left i]; exact Subtype.ext (otherEnd_involutive e p)
 unfold selectedEnd; rw [dite_eq_left ((otherEnd_selected_iff e p).mpr i), dite_eq_right i]

lemma color_selectedEnd_resolveFlag (R : Khovanov.Resolution (crossingCount e)) (x : SelectedFlag e→Bool)
    (j : Compatible e R x) (p : Flag e) :
    x (selectedEnd e (resolveFlag e R p)) = x (selectedEnd e p) := by
 classical
 have h (p : Flag e) (i:¬Selected e p) :
     x (selectedEnd e (resolveFlag e R p)) = x (selectedEnd e p) := by
    have a := (otherEnd_selected_iff e p).2 i
    unfold selectedEnd; rw [dite_eq_left ((resolveFlag_selected_iff e R p).2 i), dite_eq_right i]
    let v : SelectedFlag e := ⟨otherEnd e p, a⟩
    exact (congrArg x (Subtype.ext (congrArg (resolveFlag e R) (otherEnd_involutive e p)) :
          resolutionPermutation e R v = ⟨resolveFlag e R p,
            (resolveFlag_selected_iff e R p).2 i⟩)).symm.trans (j v)
 by_cases k : Selected e p; swap; exact h _ k
 have v := h _ (mt (resolveFlag_selected_iff e R p).mp (not_not.mpr k)); rw [Resolution.resolveFlag_involutive] at v; exact v.symm

lemma colors_ne (R : Khovanov.Resolution (crossingCount e)) (x : SelectedFlag e→Bool)
    (j : Compatible e R x) (c : Crossing e) (t : x (selectedFlag e c true) ≠
      x (selectedFlag e c false)) {v} (p : c.Incident v) :
    x (selectedEnd e (v, true)) ≠ x (selectedEnd e (v, false)) := by
 classical
 have k : x (selectedEnd e (selectedVertex e c,true))≠ x (selectedEnd e (selectedVertex e c,false)) := by rw (transparency:=.default) [show _=_ from selectedEnd_self e (selectedFlag e c true), show _= _ from selectedEnd_self e (selectedFlag e c false)]; exact t
 by_cases a : v = selectedVertex e c; rw [a]; exact k
 have s : otherStrand e c v = selectedVertex e c := by
    rcases p with p|p; rw [p,otherStrand_top]; exact ((selected_incident _ _).resolve_left (fun m=> a (p.trans m.symm))).symm
    rw [p, otherStrand_bot]; exact ((selected_incident _ _).resolve_right (fun m => a (p.trans m.symm))).symm
 rw [←color_selectedEnd_resolveFlag e R x j (v, true), ←color_selectedEnd_resolveFlag e R x j (v, false), resolveFlag_of_incident e R _ c (show Incident c v from p), resolveFlag_of_incident e R _ c (show Incident c v from p), s]; cases seifertSmoothing e R c; exact k; exact Ne.symm k

lemma colors_eq (R : Khovanov.Resolution (crossingCount e)) (x : SelectedFlag e→Bool)
    (j : Compatible e R x)
    (v : e.Node) (p:¬∃ c : Crossing e, c.Incident v) : x (selectedEnd e (v, true)) =
      x (selectedEnd e (v, false)) := by
 have h := color_selectedEnd_resolveFlag e R x j (v, false); rw [empty_resolveFlag e R (v, false) p] at h; exact h

def canonical (p : SelectedFlag e) : Bool := p.val.2

lemma canonical_selectedEnd (b : Bool) (x : Flag e) (t : Selected e x ↔ b = true) :
    canonical e (selectedEnd e x) = if b then x.2 else !x.2 := by
 classical
 unfold canonical selectedEnd; split_ifs with m P
 · rfl
 · exact (P (t.mp m)).elim
 · exact (m (t.mpr (by assumption))).elim
 rcases x with ⟨x, b⟩; cases b <;> rfl

lemma canonical_ne (c : Crossing e) (v : e.Node) (p : c.Incident v) :
    canonical e (selectedEnd e (v, true)) ≠ canonical e (selectedEnd e (v, false)) := by
 classical
 have m (b : Bool) : Selected e (v, b) ↔ decide (v = selectedVertex e c) = true :=
   (selected_iff e c v p b).trans (by simp)
 rw [canonical_selectedEnd e _ _ (m true), canonical_selectedEnd e _ _ (m false)]
 cases decide (v = selectedVertex e c) <;> simp

lemma canonical_eq (v : e.Node) (p:¬∃ c : Crossing e, c.Incident v) :
    canonical e (selectedEnd e (v, true)) = canonical e (selectedEnd e (v, false)) := by
 classical
 have i : Selected e (v, true) ↔ ¬Selected e (v, false) :=
   shades_differ _ _ (unequal_colors_of_uncrossed e v (uncrossed p))
 by_cases h : Selected e (v, true); simp only [canonical, selectedEnd, dite_eq_left h, dite_eq_right (i.mp h), otherEnd_F]
 have m : Selected e (v, false) := of_not_not (mt i.mpr h); simp only [canonical, selectedEnd, dite_eq_right h, dite_eq_left m, otherEnd_T]

lemma agrees_along_strand (R : Khovanov.Resolution (crossingCount e)) (x : SelectedFlag e→Bool)
    (j : Compatible e R x)
    (t : ∀ c : Crossing e, x (selectedFlag e c true) ≠ x (selectedFlag e c false)) (v : e.Node) :
      (x (selectedEnd e (e.successor v, true)) = canonical e (selectedEnd e (e.successor v, true))) ↔
      (x (selectedEnd e (v, true)) = canonical e (selectedEnd e (v, true))) := by
 classical
 rw [←selectedEnd_otherEnd e (v, true), otherEnd_T]; let w := e.successor v
 by_cases m : ∃ c : Crossing e, c.Incident w
 · obtain ⟨c, a⟩ := m; have f := EulerCharacteristic.colors_ne e R x j c (t c) a; have d := canonical_ne e c w a; change (x _ = canonical e (selectedEnd e (w, true))) ↔ (x _ = canonical e (selectedEnd e (w, false)))
   exact (show ∀ a b c d : Bool, a ≠ b→c ≠ d→(a = c ↔ b = d) from by decide) _ _ _ _ f d
 rw [canonical_eq e w m, colors_eq e R x j w m]

lemma selectedEnd_arcStart (v : SelectedFlag e) : v = selectedEnd e (arcStart e v, true) := by
 rcases over_case e v with p|p
 · rw [←p, selectedEnd_self]
 rw [←selectedEnd_otherEnd, otherEnd_T, ←p, selectedEnd_self]

private lemma nonempty_selectedFlag (t : IsConnected D.support) : Nonempty (SelectedFlag e) := by
 obtain ⟨x, i⟩ := t.nonempty; obtain ⟨j, p⟩ := e.exists_arc i; exact ⟨selectFlag e j⟩

lemma same_orbit (t : IsConnected D.support) (a b : e.Node) :
    orbit e.successor a = orbit e.successor b :=
  LinkComponent.eq_of_intersection e a.val (LinkComponent.vertex_mem e a)
    ((LinkComponent.preconnected_subset e D.support Subset.rfl t.isPreconnected b.val (e.mem b)
        (LinkComponent.vertex_mem e b)) (e.mem a))

lemma eq_complement {b c : Bool} (i : b ≠ c) : b=!c := by cases b<;> cases c<;> simp_all

lemma eq_canonical_or_complement (T : IsConnected D.support)
    (R : Khovanov.Resolution (crossingCount e)) (x : SelectedFlag e→Bool) (j : Compatible e R x)
    (t : ∀ c : Crossing e, x (selectedFlag e c true) ≠ x (selectedFlag e c false)) : x =
      canonical e ∨ x = fun p => !canonical e p := by
 classical
 obtain ⟨a⟩ := nonempty_selectedFlag e T
 let f : e.Node→Bool :=
   fun v => decide (x (selectedEnd e (v, true)) = canonical e (selectedEnd e (v, true)))
 have m (a b : e.Node) : f a = f b := ColumnSubdivision.Resolution.orbits e.successor _ (fun v => (by unfold f; simp only [agrees_along_strand e R x j t v])) a b (same_orbit e T a b)
 have t (r : SelectedFlag e) : decide (x a = canonical e a) = decide (x r = canonical e r) := by
    simpa only [f, ←selectedEnd_arcStart e a, ←selectedEnd_arcStart e r] using m (arcStart e a)
      (arcStart e r)
 by_cases p : x a = canonical e a
 · exact Or.inl (funext (fun r => of_decide_eq_true ((t r).symm.trans (decide_eq_true p))))
 have i (r : SelectedFlag e) : x r ≠ canonical e r :=
   fun e => p (of_decide_eq_true ((t r).trans (decide_eq_true e)))
 exact Or.inr (funext fun r => eq_complement (i r))

open Classical in
def negativeCrossings :=
  Finset.univ.filter (fun c : Fin (crossingCount e) => ¬( (indexCrossing e) c).MirrorPositive)

lemma seifert_iff (u : Crossing e) (R : Khovanov.Resolution (crossingCount e)) :
    seifertSmoothing e R u = true ↔ ( ((indexCrossing e).symm u) ∈ negativeCrossings e ↔
        ((indexCrossing e).symm u) ∈ R) := by
 classical
 unfold negativeCrossings seifertSmoothing; by_cases i : u.MirrorPositive<;> simp [i]

lemma compatible_canonical_iff (R : Khovanov.Resolution (crossingCount e)) :
    Compatible e R (canonical e) ↔ R = negativeCrossings e := by
 classical
 constructor
 · intro p; ext i; refine Iff.symm ((seifert_iff e (indexCrossing e i) R).1 ?_ |> (by simpa only [Equiv.symm_apply_apply] using ·))
   let c := indexCrossing e i
   by_contra k; have z := Bool.eq_false_iff.mpr k
   have h := p ( (resolutionPermutation e R).symm (selectedFlag e c true)); rw [Equiv.apply_symm_apply] at h
   change (true : Bool) = (otherEnd e (resolveFlag e R (selectedVertex e c, true))).2 at h
   rw [resolveFlag_of_incident e R _ c (selected_incident e c), z] at h; exact Bool.noConfusion h
 rintro rfl p
 let v := otherEnd e p.val
 have l:v.2=!p.val.2:= by unfold v otherEnd; split_ifs with t; rw [t]; rfl; simp [t]
 change (resolveFlag e (negativeCrossings e) v).2 = p.val.2
 by_cases i : ∃ c : Crossing e, c.Incident v.1
 · obtain ⟨c, h⟩ := i; rw [resolveFlag_of_incident e _ _ c h, (seifert_iff e c (negativeCrossings e)).2 Iff.rfl]; change (!v.2) = p.val.2; rw [l, Bool.not_not]
 rw [empty_resolveFlag e _ _ i]; simp [l]
-- Color sum cancels in pairs.
open scoped BigOperators Classical

abbrev Coloring (e : Khovanov.PlanarDiagram.ColumnSubdivision D) := SelectedFlag e→Bool

instance (x : Coloring e) (R : Khovanov.Resolution (crossingCount e)) :
    Decidable (Compatible e R x) :=
  Classical.propDecidable _

def contribution (x : Coloring e) (R : Khovanov.Resolution (crossingCount e)) : ℂ :=
  if Compatible e R x then (-1 : ℂ)^((R.card : ℤ)-(normalizedCube e).negative) else 0

lemma card_negativeCrossings : (negativeCrossings e).card = (normalizedCube e).negative := by
 rw [← Finset.card_map (f := (indexCrossing e).toEmbedding)]
 change _ = negativeCount e; unfold negativeCount; apply congrArg Finset.card; ext i
 simp [negativeCrossings]

lemma sum_contributions (t : IsConnected D.support) (x : Coloring e) :
    ∑ R, contribution e x R = if x = canonical e ∨ x = fun p => !canonical e p then 1 else 0 := by
 split_ifs with v
 · have h (R : Khovanov.Resolution (crossingCount e)) :
       Compatible e R x ↔ R = negativeCrossings e := by
     rw [←compatible_canonical_iff]; rcases v with v|v; rw [v]; rw [v]; unfold Compatible; simp
   suffices w: (∑ R:Khovanov.Resolution (crossingCount e), contribution e x R) = contribution e x (negativeCrossings e) by rw [w]; unfold contribution; rw [ite_eq_left ((h _).2 rfl),card_negativeCrossings]; simp
   rw [Finset.sum_eq_single (negativeCrossings e)]; exact fun b i p => ite_eq_right (fun k => p ((h b).mp k)); exact fun h => (h (Finset.mem_univ _)).elim
 by_cases m : ∃ c : Crossing e, x (selectedFlag e c true) = x (selectedFlag e c false)
 swap
 · exact Finset.sum_eq_zero (fun y h => ite_eq_right
       (fun k => v (eq_canonical_or_complement e t y x k (by simpa only [not_exists] using m))))
 obtain ⟨c, w⟩ := m; let i := (indexCrossing e).symm c
 let f (R : Khovanov.Resolution (crossingCount e)) := if i ∈ R then R.erase i else insert i R
 have V : Involutive f:= fun y=> by unfold f; split_ifs with k <;> simp_all
 let g := contribution e x
 have j (R : Khovanov.Resolution (crossingCount e)) (a : i ∉ R) : g R = -g (insert i R) := by
    unfold g contribution
    simp only [compatible_insert e R x a (show _ from (by simpa [i] using w))]; split_ifs
    · rw [Finset.card_insert_of_notMem a, Nat.cast_add, Nat.cast_one, show (↑(Finset.card R) : ℤ) + 1 - (normalizedCube e).negative = ((↑(Finset.card R) : ℤ)- (normalizedCube e).negative) + 1 from (by abel), zpow_add₀ (by simp)]; simp;
    simp
 have l : (∑ R, g R) = ∑ R, -(g R) :=
   Fintype.sum_bijective f V.bijective g (fun R => - g R) (fun R => by
    by_cases i' : i ∈ R
    · have v := j (R.erase i) (by simp); rw [Finset.insert_erase i'] at v; change g R = -g (f R)
      rw [show f R = R.erase i from ite_eq_left i', v, neg_neg]
    exact (show g R= -g (f R) from (by rw [show f R=insert i R from ite_eq_right i']; exact j R i')))
 rw [Finset.sum_neg_distrib] at l
 apply Complex.ext
 · have t := congrArg Complex.re l; rw [Complex.neg_re] at t; change (∑ R, g R).re = 0; linarith
 have t := congrArg Complex.im l; rw [Complex.neg_im] at t; change (∑ R, g R).im = 0; linarith

lemma grid_equiv_compatible (R : Khovanov.Resolution (crossingCount e)) :
    Nonempty ((Cube.StateLabel (cube e) R) ≃ {x : Coloring e // Compatible e R x}) := by
 let P := resolutionPermutation e R
 refine ⟨{
  toFun := fun v => ⟨v ∘ orbit P, fun j => by change v (orbit P (P j)) = v (orbit P j); rw [orbit_next]⟩
  invFun := fun x => Quotient.lift (s := SameCycle.setoid P) x.val (fun y z t => ColumnSubdivision.Resolution.orbits P x.val x.prop y z (Quotient.sound t))
  left_inv:=fun x=> funext fun z=> by obtain ⟨z,rfl⟩:= orbit_surjective P z; exact rfl
  right_inv := fun x => Subtype.ext rfl }⟩

lemma sum_grid_eq_sum_colorings (R : Khovanov.Resolution (crossingCount e)) :
    ∑ v : Cube.StateLabel (cube e) R, (-1 : ℂ)^((normalizedCube e).gr ⟨R, v⟩).1=∑ x : Coloring e,
      contribution e x R := by
 obtain ⟨v⟩ := grid_equiv_compatible e R
 rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun x => Compatible e R x) ?_, ← Finset.sum_subtype_eq_sum_filter, show Finset.subtype (Compatible e R) Finset.univ = Finset.univ from (by ext; simp)]
 · exact Fintype.sum_equiv v _ _ fun x=> by change _= contribution e (v x).val R; unfold contribution; rw [ite_eq_left (v x).prop]; rfl
 exact fun x _ h => of_not_not (fun i => h (ite_eq_right i))

lemma cube_euler_eq_two (t : IsConnected D.support) :
    ∑ p : Cube.State (cube e), (-1 : ℂ)^((normalizedCube e).gr p).1 = 2 := by
 rw [Fintype.sum_sigma]
 simp_rw [sum_grid_eq_sum_colorings]; rw [Finset.sum_comm]
 simp_rw [sum_contributions e t]
 let u := fun p : SelectedFlag e => !canonical e p
 have a : u ≠ canonical e := by intro m; obtain ⟨p⟩:= nonempty_selectedFlag e t; have h : (!canonical e p)=(canonical e p):=congrFun m p; cases k:canonical e p <;> simp [k] at h
 have j (x:Coloring e) : (if x=canonical e ∨ x=u then 1 else 0)=(if x=canonical e then 1 else 0)+(if x=u then 1 else (0:ℂ)):= by by_cases k:x=canonical e<;> simp [k,Ne.symm a]
 change (∑ x : Coloring e, (if x = canonical e ∨ x = u then 1 else (0 : ℂ))) = 2
 simp_rw [j]
 rw [Finset.sum_add_distrib]
 simp; ring

end

end OAI.Geometry.Skein.EulerCharacteristic

namespace OAI.Geometry.Skein.EulerCharacteristic

open scoped ContDiff _root_.Manifold _root_.Topology Function Matrix DirectSum
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology _root_.Manifold Equiv.Perm
open Skein Khovanov
noncomputable section

open ExoticSphere.SectorClosure Khovanov.DoublePoints Khovanov.StrandCoordinates
  Khovanov.RegularProjection Khovanov.PlanarDiagram Khovanov.PlanarDiagram.ColumnSubdivision
  Khovanov.PlanarDiagram.ColumnSubdivision.Resolution
  Khovanov.PlanarDiagram.ColumnSubdivision.Resolution.Framing RadialCoordinates
open Sector Sector.Meridian Sector.Meridian.Transport Sector.Meridian.Transport.Supertrace
section compare
variable {G : Type} [Fintype G] [DecidableEq G] {n : ℕ}
  {C : Cube G n} (k : NormalizedCube C)

abbrev cycleRank (j : Skein.Bidegree) := Module.finrank ℂ (k.cycles j)

private def boundaryRank (j : Skein.Bidegree) := Module.finrank ℂ (k.boundaries j)

abbrev chainRank (j : Skein.Bidegree) := Module.finrank ℂ (k.gradedSpace j)

private lemma finrank_cycle (j : Skein.Bidegree) :
    Module.finrank ℂ (k.homology j)+ boundaryRank k j = cycleRank k j :=
  Submodule.finrank_quotient_add_finrank (k.boundaries j)

private lemma finrank_chain (j : Skein.Bidegree) :
    boundaryRank k (j+NormalizedCube.dShift)+ cycleRank k j = chainRank k j := by
 let f := (NormalizedCube.boundary C).comp (k.gradedSpace j).subtype
 have i : LinearMap.ker f= (k.cycles j).comap (k.gradedSpace j).subtype := by ext x; exact (and_iff_left x.prop).symm
 have w := f.finrank_range_add_finrank_ker
 have t := Submodule.comapSubtypeEquivOfLe (show k.cycles j ≤ k.gradedSpace j from inf_le_right)
 rw [i, t.finrank_eq] at w
 have p : boundaryRank k (j+NormalizedCube.dShift) = Module.finrank ℂ f.range := by
    unfold boundaryRank; apply LinearEquiv.finrank_eq; rw [NormalizedCube.boundaries, add_sub_cancel_right]
    let m := k.cycles (j+NormalizedCube.dShift)
    let b : LinearMap.range f=(k.gradedSpace j).map (NormalizedCube.boundary C) := by rw [LinearMap.range_comp,Submodule.range_subtype]

    exact (Submodule.comapSubtypeEquivOfLe (show (k.gradedSpace j).map (NormalizedCube.boundary C) ≤
          m from fun x ⟨y, s, t⟩ => t ▸ k.boundary_mem_cycles (x := y)
          ((add_sub_cancel_right j NormalizedCube.dShift).symm ▸ s))).trans
      (LinearEquiv.ofEq _ _ b.symm)
 rw [p]; exact w

private lemma region_eq_bot {j} (t : j ∉ k.degrees) : k.gradedSpace j=⊥ :=
  bot_unique fun x i => Submodule.mem_bot ℂ|>.mpr (funext fun a => (show x a =
        0 from i a (fun n => t (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, n⟩))))

private def signedBoundaryRank (j : Skein.Bidegree) : ℂ := sgn j.1 * boundaryRank k j

private lemma signedBoundaryRank_zero (j) (h : j ∉ k.degrees ∨ j-NormalizedCube.dShift ∉
      k.degrees) :
    signedBoundaryRank k j = 0 := by
 obtain h|h:=h
 · have a : k.cycles j=⊥:= bot_unique (inf_le_right.trans (region_eq_bot k h).le); unfold signedBoundaryRank boundaryRank; suffices p : Module.finrank ℂ (k.boundaries j)=0 by rw [p]; simp
   have v := finrank_cycle k j; rw [show cycleRank k j = 0 from (by unfold cycleRank; rw [a, finrank_bot])] at v; change boundaryRank k j = 0; omega
 unfold signedBoundaryRank; rw [show boundaryRank k j = 0 from ?_]; simp
 have i:= finrank_chain k (j-NormalizedCube.dShift); have v:chainRank k (j-NormalizedCube.dShift)=0:=by unfold chainRank; rw [region_eq_bot _ h,finrank_bot]
 rw [sub_add_cancel, v] at i; omega

private lemma weight_shift (j : Skein.Bidegree) : sgn (j+NormalizedCube.dShift).1 = - sgn j.1 := by
  rw [Prod.fst_add, sgn_add]; simp [sgn, SeparatingCut.koszulSign]

private lemma signed_homology_rank (j : Skein.Bidegree) :
    sgn j.1 * Module.finrank ℂ (k.homology j) = sgn j.1 * chainRank k j - signedBoundaryRank k j +
      signedBoundaryRank k (j+NormalizedCube.dShift) := by
 unfold signedBoundaryRank; rw [weight_shift, ←finrank_chain, Nat.cast_add, mul_add]; have i := congrArg (Nat.cast : ℕ→ ℂ) (finrank_cycle k j); push_cast at i; rw [←i]; ring

private lemma sum_signedBoundaryRank_shift :
    ∑ j ∈ k.degrees, signedBoundaryRank k (j+NormalizedCube.dShift) = ∑ j ∈ k.degrees,
      signedBoundaryRank k j := by
 let K' := k.degrees.image (· + NormalizedCube.dShift)
 have v : (∑ j ∈ k.degrees,signedBoundaryRank k (j+NormalizedCube.dShift))=∑ j ∈ K',signedBoundaryRank k j := by unfold K'; rw [Finset.sum_image (s:=k.degrees) (g:=fun x=> x+NormalizedCube.dShift) (fun x _ y _ p=> add_right_cancel p)]
 have A := k.degrees; rw [v, ← Finset.sum_subset (Finset.inter_subset_left : K'∩k.degrees ⊆ K'), ← Finset.sum_subset (s₁ := K'∩k.degrees) (s₂ := k.degrees) Finset.inter_subset_right]
 · intro j t p; apply signedBoundaryRank_zero; exact Or.inr (fun e => p (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨_, e, sub_add_cancel j NormalizedCube.dShift⟩, t⟩))
 intro j t p; exact signedBoundaryRank_zero _ _ (Or.inl (fun e => p (Finset.mem_inter.mpr ⟨t, e⟩)))

private def gradeProj (j : Skein.Bidegree) : Module.End ℂ (NormalizedCube.Space C) := {
 toFun x i := if k.gr i = j then x i else 0
 map_add' x y := funext fun t=> by by_cases e:k.gr t=j <;> simp [e]
 map_smul' c x := funext fun t=> by by_cases e:k.gr t=j <;> simp [e] }

lemma isProj_gradeProj (j : Skein.Bidegree) : LinearMap.IsProj (k.gradedSpace j) (gradeProj k j) :=
  ⟨fun _ i t => ite_eq_right t, fun x h => funext fun t => by
  by_cases i : k.gr t = j; exact ite_eq_left i
  change (if _ then _ else 0) = x t; rw [ite_eq_right i]; exact Eq.symm (h t i) ⟩

private lemma gradeProj_of_ne {j} {i : Cube.State C} (p : k.gr i ≠ j) :
    gradeProj k j (Pi.basisFun ℂ _ i) = 0 :=
  funext fun t => by
 by_cases e : k.gr t = j; swap; exact ite_eq_right e
 have u : t ≠ i := fun z => p (z ▸ e)
 exact (show (gradeProj k j) _ t = _ from ite_eq_left e).trans (by simp [Pi.single_eq_of_ne u])

private lemma gradeProj_self (i : C.State) :
    gradeProj k (k.gr i) (Pi.basisFun ℂ _ i) = Pi.basisFun ℂ _ i :=
  (isProj_gradeProj k _).2 _
    (fun t p => by simp [Pi.single_eq_of_ne (fun g => p (congrArg _ g) : t ≠ i)])

lemma euler_homology_eq_chain :
    ∑ j ∈ k.degrees, (sgn j.1*Module.finrank ℂ (k.homology j)) = ∑ i : C.State, sgn (k.gr i).1 := by
 let f : Module.End ℂ (NormalizedCube.Space C) := ∑ j ∈ k.degrees, sgn j.1 • gradeProj k j
 have a : ∑ j∈ k.degrees, (sgn j.1 * chainRank k j)=LinearMap.trace ℂ _ f := by unfold f; simp only [_root_.map_sum, map_smul]; simp_rw [(isProj_gradeProj k _).trace,smul_eq_mul]
 have u (i : C.State) : f (Pi.basisFun ℂ _ i) = sgn (k.gr i).1 • Pi.basisFun ℂ C.State i := by
    unfold f; rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem (k.gr i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), LinearMap.smul_apply, gradeProj_self]
    intro j t p; rw [LinearMap.smul_apply, gradeProj_of_ne _ (Ne.symm p), smul_zero]
 simp_rw [signed_homology_rank k]; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_signedBoundaryRank_shift, sub_add_cancel, a]
 rw [LinearMap.trace_eq_matrix_trace _ (Pi.basisFun ℂ C.State)]; unfold Matrix.trace; apply Finset.sum_congr rfl; intro i w
 rw [Matrix.diag_apply, LinearMap.toMatrix_apply, u]; simp

end compare
open Khovanov
variable (F : DiagramChoice) (G : F.BallOperations)
open Sector.Meridian.Transport.Supertrace
local notation "H"=> (F.labels G)
private lemma phase_eq_sum (K : FramedLink) :
    parityOperator H K = (∑ p ∈ (F K).normalizedCube.degrees,
        sgn p.1 • (DiskReading.includeLabel (F.labels G) K p).comp (DirectSum.component ℂ _ _ p)) := by
 let j := (F K).normalizedCube.degrees
 let f := fun p : Skein.Bidegree => DirectSum.component ℂ _ ((F.labels G).Label K) p
 apply DirectSum.linearMap_ext ℂ; intro p; apply LinearMap.ext; intro x
 change parityOperator H K (DiskReading.includeLabel (F.labels G) K p x) =
   (∑ q ∈ j, sgn q.1 • (DiskReading.includeLabel H K q).comp (f q)) (DiskReading.includeLabel H K p x)
 by_cases i : p ∈ j; swap
 · rw [show x = 0 from ((F K).normalizedCube.zero_off_support i x)]; simp
 rw [parity_homogeneous, LinearMap.sum_apply, Finset.sum_eq_single_of_mem p i]
 · rw [LinearMap.smul_apply, LinearMap.comp_apply, show f p (DiskReading.includeLabel H K p x) =
       x from DirectSum.component.lof_self ..]
 intro q t s; rw [LinearMap.smul_apply, LinearMap.comp_apply, show f q (DiskReading.includeLabel H K p x) = 0 from ?_, map_zero, smul_zero]
 unfold f; simp [DiskReading.includeLabel, DirectSum.component.of, Ne.symm s]

private lemma trace_eq_euler (K : FramedLink) :
    supertrace (parityOperator H K) LinearMap.id=∑ i : (ColumnSubdivision.Resolution.cube
        ((F K).projection)).State, sgn ((F K).normalizedCube.gr i).1 := by
 let : Module.Finite ℂ (DiskReading.Fiber H K) :=
   inferInstanceAs (Module.Finite ℂ ((F K).normalizedCube.totalHomology))
 have t (p) :
     LinearMap.trace ℂ _ ((DiskReading.includeLabel (F.labels G) K p).comp (DirectSum.component ℂ _ _ p)) =
       (Module.finrank ℂ ((F K).normalizedCube.homology p) : ℂ) := by
    have : Module.Finite ℂ ((F.labels G).Label K p) :=
      inferInstanceAs (Module.Finite ℂ (((F K).normalizedCube).homology p))
    rw [LinearMap.trace_comp_comm', DiskReading.includeLabel, DirectSum.component_comp_lof_same, LinearMap.trace_id]; rfl
 rw [supertrace_apply, LinearMap.comp_id, phase_eq_sum F G K, _root_.map_sum]; simp_rw [map_smul, t, smul_eq_mul]; exact euler_homology_eq_chain ..

open Khovanov.PlanarDiagram.ColumnSubdivision

lemma connected_trace_eq_two (K : FramedLink) (s : IsConnected K.sheet.support) :
    supertrace (parityOperator H K) LinearMap.id = 2 := by
 have i : IsConnected (F K).chart.drawing.support := by
    let P := (F K).chart
    have a : P.drawing.support = P.f.symm '' K.sheet.support := by
      change P.f.symm '' (P.f.target ∩ K.sheet.support) = _; rw [inter_eq_right.mpr P.covers_support]
    rw [show (F K).chart.drawing.support = _ from a]; exact s.image _ (P.f.symm.continuousOn.mono P.covers_support)
 rw [trace_eq_euler]; simp_rw [sgn, SeparatingCut.koszulSign, mul_one]; exact cube_euler_eq_two (F K).projection i

end

end OAI.Geometry.Skein.EulerCharacteristic
