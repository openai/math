import OAI.Geometry.Skein.Sector.RadialTransport

/-!
The transport of a sector respects the filling relations, radial rescaling and composition of
consecutive sectors.
-/

/-! All moves track *all the data*, not requiring exterior of intermediate height/X movement. -/

namespace OAI.Geometry.Skein.Sector.Meridian.Transport

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut Region Arc BoundaryLink
open DiskReading RadialCoordinates SeparatingCut.Straightening
open scoped Arc
variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} {h : R < 1}
variable {a : Arc} (l : ℝ)
variable (P : AxisChart) (q : P.PreservesOrientation T)
namespace AxisChart
open DiskReading.Filling
variable {m : PositiveDiffeomorph S}

structure InducedMotion (h : R < 1) (a : Arc) (l : ℝ) (T : FramedTube S.X) (P : AxisChart)
    (m : PositiveDiffeomorph S) where
  step : DiskDiffeomorph
  motion : Skein.Isotopy step
  positive : ℬ.PreservesOrientation ℬ step.toPartialDiffeomorph
  fixedOutside : ∀ x ∉ P.openImage a l R, ∀ᶠ y in 𝓝 x, ∀ t : ℝ, motion.step t y = y
  intertwines : ∀ x ∈ (P.sectorChart T l a).source, step (P.sectorChart T l a x) = P.sectorChart T l a (m.f x)

lemma inducedMotion (h : R < 1) (w : m.IsotopicIn (a.openSector T R)) :
    Nonempty (InducedMotion h a l T P m) := by
  obtain ⟨β, k⟩ := w
  let f (p : ℝ × S.X) := β.step p.1 p.2
  let V := closure {x | ∃ t : ℝ, β.step t x ≠ x}
  have g : V ⊆ a.openSector T R := by
    intro x w; by_contra t
    rw [mem_closure_iff_nhds] at w
    obtain ⟨z, u, _, v⟩ := w _ (k x t); exact v (u _)
  have ok : FixedOff f V := fun x m s => by by_contra k; exact m (subset_closure (show x∈{x | ∃ t : ℝ, β.step t x ≠ x} from ⟨s,k⟩))
  have ti : ∀ t, FamilyInverse AmbientSpace f (fun p : ℝ × S.X => (β.step p.1).symm p.2) t :=
    fun t => ⟨(β.step t).left_inv, (β.step t).right_inv, fun x => β.smooth (t, x), fun x => β.smooth_inv (t, x)⟩
  let c := P.sectorChart T l a
  have i : V ⊆ c.source :=
    g.trans ((a.openSector_subset_closedSector T).trans (P.sectorChart_wall T h l a))
  have j : IsCompact V := isClosed_closure.isCompact
  let trans := onChart.transfer c j i ok ti
  have d (x : S.X) : f (0,x)=x := by unfold f; dsimp; rw [β.starts]; rfl
  let M : Skein.Isotopy (trans 1).diffeo := {
    step t := (trans t).diffeo
    smooth p := (trans p.1).smooth p.2
    smooth_inv p := (trans p.1).inverse_smooth p.2
    starts := Diffeomorph.ext (onChart.atZero c d)
    ends := rfl }
  refine ⟨⟨_, M, (M.ends ▸ positive_step ℬ M 1), fun x n => ?_, fun x w => ?_⟩⟩
  · have p : x ∉ c '' V :=
      fun k => n (show x ∈ P.radialRegion l a.interiorInterval
          (openTube R) from (P.image_openSector T h l a) ▸ image_mono g k)
    filter_upwards [(j.image_of_continuousOn (c.continuousOn.mono i)).isClosed.isOpen_compl.mem_nhds
        p] with y v t
    exact onChart.fixed_off_image c ok y v t
  exact (onChart.apply c w 1 (f := f)).trans (congrArg c (DFunLike.congr_fun β.ends x))

namespace InducedMotion
variable (s : InducedMotion h a l T P m)
include s

lemma fixed {x} (p : x ∉ P.openImage a l R) :
    (s.step.toPartialDiffeomorph : AmbientSpace → AmbientSpace) =ᶠ[𝓝 x] refl AmbientSpace
      AmbientSpace := by
  filter_upwards [s.fixedOutside _ p] with y i
  exact s.motion.ends ▸ i 1

variable {E D : BoundaryLink R}
variable (f : Region.Filling (sector T h a E D))
  (i : m.SupportedIn (a.openSector T R))

lemma runsClosedShell :
    (P.shellSheet l f).pushforward s.step.toPartialDiffeomorph = P.shellSheet l (f.push m i) := by
  let c := P.sectorChart T l a
  apply FramedSubmanifold.ext_frame
  funext x
  by_cases j : x ∈ P.closedImage a l R
  · rw [closedImage, ← P.image_closedSector T h l a] at j; obtain ⟨x, j, rfl⟩ := j
    let y := m.f.symm x
    have k : y ∈ a.closedSector T R := i.symm.mapsTo (a.openSector_subset_closedSector T) j
    have p := P.sectorChart_wall T h l a k; have g := P.sectorChart_wall T h l a j
    have w (x) (i : x ∈ a.closedSector T R) : P.sectorChart T l a x ∈ P.closedImage a l R := by
      rw [closedImage, ← P.image_closedSector T h l a]; exact mem_image_of_mem _ i
    -- Compute in ambient x using the diffeo equation.
    have d := tangent_congr (x := y) (m.chart.trans c) (c.trans s.step.toPartialDiffeomorph)
      ((c.open_source.eventually_mem p).mono fun y k => (s.intertwines _ k).symm)
    have R₁ : m.f y = x := m.f.apply_symm_apply x
    have R₂ : m.chart y = x := R₁
    have C : y ∈ (m.chart.trans c).source := ⟨trivial, (show m.chart y ∈ c.source from R₂.symm ▸ g)⟩
    rw [tangent_trans _ _ C, tangent_trans _ _ (show y ∈
          (c.trans s.step.toPartialDiffeomorph).source from ⟨p, trivial⟩), R₂] at d
    apply DFunLike.ext
    intro z; obtain ⟨v, H⟩ := (c.tangentIso g).surjective z
    obtain ⟨v', H'⟩ := (m.chart.tangentIso (x := y) (show _ from trivial)).surjective v
    rw [← H, ← H']
    change ((P.shellSheet l f).pushforward s.step.toPartialDiffeomorph).frame (c x)
      (((c.tangent x).comp (m.chart.tangent y)) v') = (P.shellSheet l (f.push m i)).frame _ _
    have a : s.step.toPartialDiffeomorph (c y) = c x := (s.intertwines y p).trans (congrArg c R₁)
    rw [d, ← a, ContinuousLinearMap.comp_apply, (P.shellSheet l f).pushforward_frame_apply]; swap; trivial
    rw [P.closedImage_frame l f _ (w y k), a, P.closedImage_frame l (f.push m i) _ (w x j)]
    exact (f.sheet.pushforward_frame_apply c p v').trans
      (((f.push m i).sheet.pushforward_frame_apply c g _).trans
        (R₂ ▸ f.sheet.pushforward_frame_apply m.chart (x := y) (show _ from trivial) v')).symm
  · have k := s.fixed l P (mt (fun t => P.openImage_subset_closedImage a l t) j)
    have t :
        (s.step.toPartialDiffeomorph.symm : AmbientSpace → AmbientSpace) =ᶠ[𝓝 x] refl AmbientSpace
          AmbientSpace := by
      filter_upwards [k] with y i
      exact (congrArg s.step.symm i.symm).trans (s.step.symm_apply_apply _)
    rw [FramedSubmanifold.pushforward_frame _ _ (by trivial), t.self_of_nhds, tangent_congr _ _ t,
        tangent_refl, ContinuousLinearMap.comp_id]
    unfold shellSheet choiceFrame; dsimp only [refl_apply, FramedSubmanifold.ofLocalFrames]; simp only [ite_eq_right j]

include i in
lemma transportSlot_shift (p : SeparatingCut.Slot S) (k : p ∈ f.slots) :
    (shift (P.transportSlot a l q p) s.step s.positive).Same (P.transportSlot a l q
        (p.push m)) := by
  refine ⟨rfl, ?_⟩
  unfold Filling.shift; rw [Slot.rechart_port, transportSlot_port, transportSlot_port]

  have k' : p.push m ∈ (f.push m i).slots := List.mem_map.mpr ⟨p, k, rfl⟩
  have g := P.transportSlot_sub l f k
  rw [P.transportPort_eq _ _ q _ g, P.transportPort_eq _ _ q _ (P.transportSlot_sub _
        (f.push m i) k')]
  intro x hx; filter_upwards [ (p.port.chart.continuousAt (p.port.disk_subset_source hx)).eventually ((P.sectorChart T l a).open_source.mem_nhds (g ⟨x, hx, rfl⟩)) ] with y hy
  exact s.intertwines _ hy

lemma inputBall_shift (j : Bidegree) (x : S.ballData.Label (P.rimLink E) j) :
    let p := P.inputBall (E := E) (S := S) (a.lo+l) j x; (shift p s.step s.positive).Same p := by
  let t := roundPort (a.lo+l)
  refine ⟨rfl, ?_⟩; intro u k
  exact (t.chart.continuousAt (t.disk_subset_source k)).eventually (s.fixed l P (x := t.chart u)
    (mt (fun e => (P.openImage_openShell a l e).2) (by push Not; exact mem_image_of_mem _ k)))

set_option backward.isDefEq.respectTransparency false in
lemma inputBalls_moves (j : Bidegree) (x : S.ballData.Label (P.rimLink E) j) :
    List.Forall₂ Slot.Same ((P.inputBalls l q f j x).map fun h => shift h s.step s.positive)
      (P.inputBalls l q (f.push m i) j x) := by
  simp only [inputBalls, Filling.push_slots, List.map_append, List.map_map, List.map_cons,
      List.map_nil]
  refine List.rel_append (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
    (List.forall₂_same.mpr fun t k => s.transportSlot_shift l P q f i t k))) (.cons (s.inputBall_shift l P j x) .nil)

omit s in
def inducedBallMotion (w : InducedMotion h a (-a.hi) T P m)
    (j : Bidegree) (x : S.ballData.Label (P.rimLink E) j) : (P.ballDiagram q f j x).Isotopy
      (P.ballDiagram q (f.push m i) j x) :=
  ⟨w.step, w.positive, w.motion, fun _x p => w.fixedOutside _
      (fun v => p (finalInside a ▸ (P.openImage_openShell a (-a.hi) v).1)),
    w.inputBalls_moves (-a.hi) P q f i j x, w.runsClosedShell (-a.hi) P f i⟩

end InducedMotion
end AxisChart

end

end OAI.Geometry.Skein.Sector.Meridian.Transport

/-! Slots may be anywhere and have any links. -/

namespace OAI.Geometry.Skein.Sector.Meridian.Transport

open scoped ContDiff _root_.Manifold _root_.Topology Function Real DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut Region Arc BoundaryLink
open DiskReading RadialCoordinates DiskReading.Filling
open scoped Arc
variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} {h : R < 1}
variable {a : Arc} (l : ℝ)
variable (P : AxisChart) (q : P.PreservesOrientation T)
namespace AxisChart
variable {E D : BoundaryLink R} {f g t : Region.Filling (sector T h a E D)}
  (j : Bidegree) (x : S.ballData.Label (P.rimLink E) j)

include h in
lemma mem_closedImage {y} (u : y ∈ a.closedSector T R) :
    P.sectorChart T l a y ∈ P.closedImage a l R := by
  rw [closedImage, ← P.image_closedSector T h l a]; exact mem_image_of_mem _ u

lemma shellSheet_frame {y} (u : y ∈ a.closedSector T R) (v : AmbientSpace) :
    (P.shellSheet l f).frame (P.sectorChart T l a y) ((P.sectorChart T l a).tangent y v) =
      f.frame y v := by
  rw [P.closedImage_frame l f _ (P.mem_closedImage l (h := h) u)]; exact f.sheet.pushforward_frame_apply _ (P.sectorChart_wall T h l a u) v

lemma shellSheet_eq (d : EqOn f.frame g.frame (a.closedSector T R)) :
    P.shellSheet l f = P.shellSheet l g := by
  apply FramedSubmanifold.ext_frame; funext y
  by_cases u : y ∈ P.closedImage a l R
  · rw [closedImage, ← P.image_closedSector T h l a] at u; obtain ⟨z, i, rfl⟩ := u
    apply DFunLike.ext; intro v; obtain ⟨p, rfl⟩ := ((P.sectorChart T l a).tangentIso (P.sectorChart_wall T h l a i)).surjective v
    exact (P.shellSheet_frame l i p).trans ((DFunLike.congr_fun (d i) p).trans
        (P.shellSheet_frame l i p).symm)
  unfold shellSheet choiceFrame; dsimp only [FramedSubmanifold.ofLocalFrames]; rw [ite_eq_right u, ite_eq_right u]

def linearize {c d} (s : Filling.LinearCombination c d f g t) :
    LinearAt c d (P.ballDiagram q f j x) (P.ballDiagram q g j x) (P.ballDiagram q t j x) where
  l := s.prefixSlots.map (P.transportSlot a (-a.hi) q)
  r := s.suffixSlots.map (P.transportSlot a (-a.hi) q) ++ [P.inputBall (E := E) (S := S) (a.lo + -a.hi) j x]
  port := P.transportPort a (-a.hi) q s.port
  L := s.link
  j := s.deg
  x := s.x
  y := s.y
  first := by rw [ballDiagram_inputs,inputBalls,s.combined_slots]; simp [transportSlot]
  second := by rw [ballDiagram_inputs,inputBalls,s.left_slots]; simp [transportSlot]
  third := by rw [ballDiagram_inputs,inputBalls,s.right_slots]; simp [transportSlot]
  fg := P.shellSheet_eq (-a.hi) s.left_frame
  fk := P.shellSheet_eq (-a.hi) s.right_frame

lemma swap_inputs (s : Filling.Swap f g) :
    SignedPerm DiskReading.Slot.h (P.ballDiagram q f j x).holes (P.ballDiagram q g j x).holes
      s.sign := by
  apply SignedPerm.suffixWith; rw [s.slots_eq, s.slots_swapped, List.map_append, List.map_append]; exact .swap ..

variable (a) in
lemma transportSlot_reco {s t : SeparatingCut.Slot S} (u : s.port.body ⊆
      (P.sectorChart T l a).source) (d : s.Reparam t) :
    (P.transportSlot a l q s).Reparam (P.transportSlot a l q t) := by
  obtain ⟨k, r, e⟩ := d; have v := r.body ▸ u
  refine ⟨⟨k, ?_, ?_⟩⟩
  · rw [transportSlot_port, transportSlot_port, P.transportPort_eq _ _ q _ u,
        P.transportPort_eq _ _ q _ v]
    exact r.place ..
  exact congrArg (P.transportSlot a l q) e

private lemma forall₂_mono_of_mem {A B : Type*} {l : List A} {r : List B} {u v : A→ B → Prop}
    (e : List.Forall₂ u l r)
    (w : ∀ x ∈ l, ∀ y ∈ r, u x y → v x y) : List.Forall₂ v l r := by
  induction e with
  | nil => exact .nil
  | cons p _ ih => exact .cons (w _ List.mem_cons_self _ List.mem_cons_self p) (ih fun x k y u => w x (List.mem_cons_of_mem _ k) y (List.mem_cons_of_mem _ u))

lemma reparametrize_inputs (k : f.Reparametrization g) :
    (P.ballDiagram q f j x).Reparam (P.ballDiagram q g j x) := by
  constructor
  · refine List.rel_append (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      (forall₂_mono_of_mem k.slots fun _ p _ _ v => P.transportSlot_reco a (-a.hi) q (P.transportSlot_sub _ f p) v)))
      (.cons (DiskReading.Slot.reparam_of_same S.reparam_id (.refl _)) .nil)
  intro y d
  rw [P.ballDiagram_inputs, P.holes_inputBalls] at d
  rw [P.ballDiagram_sheet, P.ballDiagram_sheet]
  by_cases u : y ∈ P.closedImage a (-a.hi) R
  · rw [closedImage, ← P.image_closedSector T h (-a.hi) a] at u; obtain ⟨z, i, rfl⟩ := u
    have g :=
      k.frame (show z ∈ f.puncturedRegion from ⟨i, fun t => d (.inl (mem_image_of_mem _ t))⟩)
    apply DFunLike.ext; intro v; obtain ⟨p, rfl⟩ := ((P.sectorChart T (-a.hi) a).tangentIso (P.sectorChart_wall T h (-a.hi) a i)).surjective v
    exact (P.shellSheet_frame _ i p).trans ((DFunLike.congr_fun g p).trans
        (P.shellSheet_frame _ i p).symm)
  unfold shellSheet choiceFrame; dsimp only [FramedSubmanifold.ofLocalFrames]; rw [ite_eq_right u, ite_eq_right u]

namespace FillingFrom
variable (k : Region.Filling.Substitution f g)

lemma portSub : k.substitution.port.body ⊆ (P.sectorChart T l a).source :=
  P.transportSlot_sub _ f (p := k.substitution.parent) (by rw [k.parent_slots]; simp)

def wrapped : DiskReading.IndexedFilling S.ballData k.substitution.output :=
  ⟨k.substitution.count, k.substitution.input, k.substitution.deg, k.substitution.ball,
      k.substitution.labels⟩

def site : EmbeddedBall ℬ := P.transportPort a l q k.substitution.port

lemma site_placed :
    site l P q k = k.substitution.port.place (P.sectorChart T l a) (P.sectorChart_pos T l a q)
      (portSub l P k) :=
  P.transportPort_eq _ _ q _ _

lemma sites (i : Fin k.substitution.count) :
    ((wrapped k).child (site l P q k) i).Same (P.transportSlot a l q (k.substitution.child i)) := by
  refine ⟨rfl, ?_⟩; unfold IndexedFilling.child; rw [Slot.rechart_port, transportSlot_port, P.transportPort_eq _ _ q _
    (P.transportSlot_sub _ g (p:=k.substitution.child i) (by rw [k.child_slots]; simp only [Substitution.children,List.mem_append]; exact Or.inr (Or.inl (List.mem_ofFn.mpr ⟨_,rfl⟩)) )),site_placed]
  exact fun x _ => EventuallyEq.rfl

lemma children :
    List.Forall₂ Slot.Same ((wrapped k).children (site l P q k)) (k.substitution.children.map
        (P.transportSlot a l q)) := by
  rw [Substitution.children, List.map_ofFn]
  refine (show ∀ {n} (f g : Fin n → DiskReading.Slot S.ballData), (∀ i, Slot.Same (f i) (g i)) →
      List.Forall₂ Slot.Same (List.ofFn f) (List.ofFn g) from
    fun {_} f g h => List.forall₂_iff_get.mpr ⟨by simp,fun i e p => by simpa using h ⟨i,by simpa using e⟩⟩) _ _ (sites l P q k)

lemma inside : (site l P q k).inside = P.sectorChart T l a '' k.substitution.port.inside := by
  rw [site_placed, EmbeddedBall.place_inside]

lemma unchanged :
    EqOn (P.shellSheet l f).frame (P.shellSheet l g).frame (site l P q k).insideᶜ := by
  rw [inside]; intro y p
  by_cases w : y ∈ P.closedImage a l R
  · rw [closedImage, ← P.image_closedSector T h l a] at w; obtain ⟨z, i, rfl⟩ := w
    apply DFunLike.ext; intro v; obtain ⟨c, rfl⟩ := ((P.sectorChart T l a).tangentIso (P.sectorChart_wall T h l a i)).surjective v
    exact (P.shellSheet_frame _ i c).trans
      ((DFunLike.congr_fun (k.away ⟨i, fun q => p (mem_image_of_mem _ q)⟩) c).trans
        (P.shellSheet_frame _ i c).symm)
  unfold shellSheet choiceFrame; dsimp only [FramedSubmanifold.ofLocalFrames]; rw [ite_eq_right w, ite_eq_right w]

lemma stretched :
    EqOn ((wrapped k).ball.surface.pushforward (site l P q k).chart).frame (P.shellSheet l g).frame
      (site l P q k).inside := by
  rw [inside, site_placed]; rintro y ⟨z, i, rfl⟩
  let c := P.sectorChart T l a; have u : z∈a.closedSector T R := a.openSector_subset_closedSector T <| f.slots_in (s:=k.substitution.parent) (by rw [k.parent_slots]; simp) (k.substitution.port.inside_sub i)
  apply DFunLike.ext
  intro v; obtain ⟨p, H⟩ := (c.tangentIso (P.sectorChart_wall T h l a u)).surjective v
  rw [← H]; change (k.substitution.ball.surface.pushforward (k.substitution.port.chart.trans c)).frame _ _ = _
  rw [← FramedSubmanifold.pushforward_pushforward]; exact (k.substitution.insert.pushforward_frame_apply c (P.sectorChart_wall T h l a u) p).trans ((DFunLike.congr_fun (k.body i) p).trans (P.shellSheet_frame _ u p).symm)

end FillingFrom
open FillingFrom hiding inside

def substituteDiagram (k : Region.Filling.Substitution f g) :
    (P.ballDiagram q f j x).Substitution (P.ballDiagram q g j x) where
  L := k.substitution.output
  u := wrapped k
  t := site (-a.hi) P q k
  l := k.prefixSlots.map (P.transportSlot a (-a.hi) q)
  r := k.suffixSlots.map (P.transportSlot a (-a.hi) q) ++ [P.inputBall (E := E) (S := S) (a.lo + -a.hi) j x]
  first := by rw [ballDiagram_inputs,inputBalls,k.parent_slots]; simp [transportSlot, Substitution.parent, site,wrapped,IndexedFilling.parent,IndexedFilling.degree]; rfl
  second := by
    rw [ballDiagram_inputs, inputBalls, k.child_slots]; simp only [List.map_append, List.append_assoc]
    exact List.rel_append (List.forall₂_refl _) (List.rel_append (children (-a.hi) P q k)
        (List.forall₂_refl _))
  unchange := unchanged (-a.hi) P q k
  within := stretched (-a.hi) P q k

theorem respects_relations (p : EvaluationLaws S.ballData) :
    Filling.Respects (fun f : Region.Filling (sector T h a E D) => (P.ballDiagram q f j
          x).evaluation) where
  linearCombination i := p.linear (P.linearize q j x i)
  swap i := p.exchange (P.swap_inputs q j x i) (P.shellSheet_eq (-a.hi) i.frame_eq)
  reparametrization i := p.reparam (P.reparametrize_inputs q j x i)
  plug i := p.substitute (P.substituteDiagram q j x i)
  move f _m i := p.isotopy ((Classical.choice (P.inducedMotion (-a.hi) h i)).inducedBallMotion P q f i.within j x)

end AxisChart

end

end OAI.Geometry.Skein.Sector.Meridian.Transport

namespace OAI.Geometry.Skein.Sector.Meridian.Transport

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut Region Arc BoundaryLink DiskReading RadialCoordinates DiskReading.Filling
open scoped Arc
variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} {h : R < 1}
variable {a b : Arc} (l : ℝ)
variable (P : AxisChart) (q : P.PreservesOrientation T)
namespace AxisChart

include h in
/-- Chart comparison on arc inclusion in real coordinates (ignoring their new chart centers).
Near the edges of both carriers. -/
lemma extend_sectorChart (p : a.extent ⊆ b.extent) {x} (u : x ∈ a.closedSector T R) :
    (P.sectorChart T l a : S.X → AmbientSpace) =ᶠ[𝓝 x] P.sectorChart T l b := by
  rw [a.closedSector_eq_image T] at u
  obtain ⟨x, i, rfl⟩ := u
  exact ((P.charts_agree_locally T (product_subset_chart h a i) (product_subset_chart h b
          ⟨p i.1, i.2⟩)).fun_comp (radialDilation l))

lemma arc_inside (p : a.extent ⊆ b.extent) : a.closedSector T R ⊆ b.closedSector T R := by
  rw [a.closedSector_eq_image T, b.closedSector_eq_image T]; exact image_mono (Set.prod_mono p Subset.rfl)

variable {E D F G : BoundaryLink R} {f : Region.Filling (sector T h a E D)}
  {g : Region.Filling (sector T h b F G)}

lemma same_closedShell (u : a.extent ⊆ b.extent) (p : EqOn f.frame g.frame (a.closedSector T R)) :
    EqOn (P.shellSheet l f).frame (P.shellSheet l g).frame (closedShell a l) := by
  intro x i
  by_cases v : x ∈ P.closedImage a l R
  · rw [closedImage, ← P.image_closedSector T h l a] at v; obtain ⟨y, j, rfl⟩ := v
    have k := P.sectorChart_wall T h l a j; have t := P.extend_sectorChart l (h := h) u j
    apply DFunLike.ext; intro w; obtain ⟨v, rfl⟩ := ((P.sectorChart T l a).tangentIso k).surjective w
    refine (P.shellSheet_frame l j v).trans ((DFunLike.congr_fun (p j) v).trans ?_)
    change g.frame y v = (P.shellSheet l g).frame _ ((P.sectorChart T l a).tangent y v)
    rw [tangent_congr _ _ t, t.self_of_nhds]; exact (P.shellSheet_frame l (arc_inside u j) v).symm
  · have q : x ∈ closedShell b l := by
      have p := closedShell_ne_zero a l i
      rw [← radial.apply_symm_apply (show x ∈ radial.target from p)] at i ⊢
      have v := (closedShell_radial _ _).1 i; refine (closedShell_radial _ _).2 ⟨?_, ?_⟩
      · exact le_trans (by linarith [(u (left_mem_Icc.mpr a.pos.le)).1]) v.1
      exact le_trans v.2 (by linarith [(u (right_mem_Icc.mpr a.pos.le)).2])
    refine (P.frame_zero l f i v).trans (P.frame_zero l g q ?_).symm
    rintro ⟨x, m, rfl⟩; exact v ⟨x, ⟨(P.radialChartClosedShell a l).1 i, m.2⟩, rfl⟩

include h in
lemma transportSlot_larger (u : a.extent ⊆ b.extent) (p : SeparatingCut.Slot S)
    (k : p.port.body ⊆ a.closedSector T R) :
    (P.transportSlot a l q p).Same (P.transportSlot b l q p) := by
  refine ⟨rfl, ?_⟩
  rw [transportSlot_port, transportSlot_port, transportPort_eq _ _ _ q _
      (k.trans (P.sectorChart_wall T h l a)), transportPort_eq _ _ _ q _
    ((k.trans (arc_inside u)).trans (P.sectorChart_wall T h l b))]; intro x hx
  exact (p.port.chart.continuousAt (p.port.disk_subset_source hx)).eventually
    (P.extend_sectorChart l (h := h) u (k ⟨_, hx, rfl⟩))

lemma weight_transportSlot (s : List (SeparatingCut.Slot S)) (a : Arc) :
    weight DiskReading.Slot.h (s.map (P.transportSlot a l q)) = weight SeparatingCut.Slot.h s := by
  rw [weight, List.map_map]; rfl

end AxisChart

namespace RadialRescaling
variable (m : ℝ)

lemma mem_scaled_body (x) :
    radialDilation m x ∈ (roundPort (l+m)).body ↔ x ∈ (roundPort l).body := by
  rw [body_roundPort, body_roundPort, Metric.mem_closedBall, Metric.mem_closedBall, dist_zero_right,
      dist_zero_right, norm_dilation, Real.exp_add, mul_comm (Real.exp l),
      mul_le_mul_iff_right₀ (Real.exp_pos _)]

lemma mem_scaled_interior (x) :
    radialDilation m x ∈ (roundPort (l+m)).inside ↔ x ∈ (roundPort l).inside := by
  rw [inside_roundPort, inside_roundPort, Metric.mem_ball, Metric.mem_ball, dist_zero_right,
      dist_zero_right, norm_dilation, Real.exp_add, mul_comm (Real.exp l),
      mul_lt_mul_iff_right₀ (Real.exp_pos _)]

lemma radialChart_rescale (x) : P.radialChart (l+m) x = radialDilation m (P.radialChart l x) :=
  (radialDilation_compose _ _ _).symm

lemma sectorChart_rescale (t : FramedTube S.X) (a : Arc) (x) :
    P.sectorChart t (l+m) a x = radialDilation m (P.sectorChart t l a x) :=
  (radialDilation_compose _ _ _).symm

lemma mem_scaled_image {x} :
    radialDilation m x ∈ P.closedImage a (l+m) R ↔ x ∈ P.closedImage a l R := by
  constructor
  · rintro ⟨y, i, g⟩; rw [radialChart_rescale] at g; exact ⟨y, i, (radialDilation m).injective g⟩
  · rintro ⟨y, i, rfl⟩; exact ⟨y, i, radialChart_rescale ..⟩

variable {E D : BoundaryLink R} (f : Region.Filling (sector T h a E D))

lemma frame_rescale {x} (v : AmbientSpace) :
    (P.shellSheet (l+m) f).frame (radialDilation m x) (radialDilation m v) =
      (P.shellSheet l f).frame x v := by
  by_cases q : x ∈ P.closedImage a l R
  · obtain ⟨y, i, rfl⟩ :=
      (P.image_closedSector T h l a).symm ▸ (show x ∈ P.radialRegion l a.extent
          (closedTube R) from q)
    let c := P.sectorChart T l a; let d := P.sectorChart T (l+m) a
    have z :=
      tangent_congr (x := y) (c.trans (ofLinearEquiv (radialDilation m))) d
        (Eventually.of_forall fun x => (sectorChart_rescale l P m ..).symm)
    have k := P.sectorChart_wall T h l a i
    rw [tangent_trans _ _ (show y ∈ (c.trans (ofLinearEquiv (radialDilation m))).source from ⟨k,
            trivial⟩), tangent_ofLinearEquiv] at z
    obtain ⟨v, rfl⟩ := (c.tangentIso k).surjective v
    rw [← sectorChart_rescale]
    change (P.shellSheet (l+m) f).frame _ (((radialDilation m).toContinuousLinearMap.comp
          (c.tangent y)) v) = _
    rw [z]
    exact (P.shellSheet_frame (l+m) i v).trans (P.shellSheet_frame l i v).symm
  change P.choiceFrame _ f _ _ = P.choiceFrame l f x v
  classical
  unfold AxisChart.choiceFrame
  simp only [← add_assoc, mem_scaled_body, mem_scaled_interior, ite_eq_right q, mem_scaled_image]
  split_ifs with j k
  · exact DFunLike.congr_fun (cyl_pull _ m x) v
  · rfl
  exact DFunLike.congr_fun (cyl_pull _ m x) v

lemma shellSheet_rescale :
    (P.shellSheet l f).pushforward (roundPort m).chart = P.shellSheet (l+m) f := by
  apply FramedSubmanifold.ext_frame; funext x
  obtain ⟨x, rfl⟩ := (radialDilation m).surjective x
  apply DFunLike.ext; intro v; obtain ⟨v, rfl⟩ := (radialDilation m).surjective v
  refine Eq.trans ?_ (frame_rescale l P m f v).symm
  convert (P.shellSheet l f).pushforward_frame_apply (ofLinearEquiv (radialDilation m)) (show x ∈ _ from trivial) v using 1
  rw [tangent_ofLinearEquiv]; rfl

def rescaleBall {H : BallOperations} (p : DiskReading.Slot H) :=
  p.rechart (p.port.place (roundPort m).chart (roundPort m).preserves_orientation
      (fun _ _ => trivial))

lemma rescale_transportSlot (k : SeparatingCut.Slot S) (p : k ∈ f.slots) :
    (rescaleBall m (P.transportSlot a l q k)).Same (P.transportSlot a (l+m) q k) := by
  refine ⟨rfl, ?_⟩
  rw [rescaleBall, Slot.rechart_port, P.transportSlot_port, P.transportSlot_port,
      P.transportPort_eq _ _ q _ (P.transportSlot_sub _ f p), P.transportPort_eq _ _ q _
      (P.transportSlot_sub _ f p)]
  exact fun _ _ => Eventually.of_forall fun z => (sectorChart_rescale ..).symm

variable (E) (j : Bidegree) (x : S.ballData.Label (P.rimLink E) j)

lemma rescale_inputBall :
    rescaleBall m (P.inputBall (E := E) (S := S) l j x) = P.inputBall (E := E) (S := S)
      (l+m) j x := by
  apply congrArg (fun t : EmbeddedBall ℬ => (Slot.mk t _ _ x : DiskReading.Slot S.ballData))
    (place_roundPort l m)

lemma rescale_inputs :
    List.Forall₂ Slot.Same ((P.inputBalls l q f j x).map (rescaleBall m))
      (P.inputBalls (l+m) q f j x) := by
  simp only [AxisChart.inputBalls, List.map_append, List.map_map, List.map_cons, List.map_nil,
      ← add_assoc, rescale_inputBall]
  apply List.rel_append _ (List.forall₂_refl _); exact List.forall₂_map_left_iff.mpr
    (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun _ k => rescale_transportSlot l P q m f _ k))

lemma rescale_children {H : BallOperations} {L : FramedLink} (u : DiskReading.IndexedFilling H L) :
    u.list.holes.map (rescaleBall m) = u.children (roundPort m) := by
  change List.map (rescaleBall m) (List.ofFn u.slot) = _; rw [List.map_ofFn]; rfl

lemma rescale_diagram {H : BallOperations} {L : FramedLink} (s : DiskReading.Filling H L) :
    s.holes.map (rescaleBall m) = s.toIndexed.children (roundPort m) := by
  rw [← rescale_children m s.toIndexed, s.toIndexed_list]

end RadialRescaling

end

end OAI.Geometry.Skein.Sector.Meridian.Transport

namespace OAI.Geometry.Skein.Sector.Meridian.Transport

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut Region Arc BoundaryLink DiskReading RadialCoordinates DiskReading.Filling
open scoped Arc
variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} {h : R < 1}
variable {a b c : Arc} (l : ℝ)
variable (P : AxisChart) (q : P.PreservesOrientation T)
namespace AxisChart
variable (u : Concatenates a b c) {A B C : BoundaryLink R}
  (f : Region.Filling (sector T h a A B)) (g : Region.Filling (sector T h b B C))
  (j : Bidegree) (x : S.ballData.Label (P.rimLink A) j)
include u

namespace Composition

abbrev gluedFilling := (u.sectorGluing h).glueFilling g f

theorem frame_eqOn_second :
    EqOn (P.shellSheet l g).frame (P.shellSheet l (gluedFilling u f g)).frame
      (roundPort (b.lo+l)).insideᶜ := by
  intro y p; by_cases r : y ∈ (roundPort (b.hi+l)).body
  · exact P.same_closedShell l (g := gluedFilling u f g) u.right_subset
      (fun z i => ((u.sectorGluing h).glueFilling_left g f z i).self_of_nhds.symm) ⟨r, p⟩
  exact (P.frame_outer l g r).trans (P.frame_outer l (gluedFilling u f g) (u.close ▸ r)).symm

theorem frame_eqOn_first :
    EqOn (P.shellSheet l f).frame (P.shellSheet l (gluedFilling u f g)).frame
      (roundPort (b.lo+l)).body := by
  rw [← u.join]; intro y p; by_cases r : y ∈ (roundPort (a.lo+l)).inside
  · exact (P.frame_inner l f r).trans (P.frame_inner l (gluedFilling u f g) (u.start ▸ r)).symm
  exact P.same_closedShell l (g := gluedFilling u f g) u.left_subset
    (fun z i => ((u.sectorGluing h).glueFilling_right g f z i).self_of_nhds.symm) ⟨p, r⟩

-- Last opening of lower sheet.
theorem inputBalls_gluedFilling : List.Forall₂ Slot.Same
    (g.slots.map (P.transportSlot b l q) ++ P.inputBalls l q f j x)
      (P.inputBalls l q (gluedFilling u f g) j x) := by
  simp only [inputBalls, gluedFilling, Gluing.glueFilling_slots, List.map_append, List.append_assoc,
      u.start]
  refine List.rel_append ?_ ?_
  · exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
        (List.forall₂_same.mpr fun i t =>
      P.transportSlot_larger l q (h := h) u.right_subset i ((g.slots_in t).trans (b.openSector_subset_closedSector T))))
  apply List.rel_append _ (List.forall₂_refl _); exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun i t =>
    P.transportSlot_larger l q (h := h) u.left_subset i ((f.slots_in t).trans (a.openSector_subset_closedSector T))))

abbrev firstDiagram := P.ballDiagram q f j x

abbrev secondDiagram :=
  P.ballDiagram q g (firstDiagram P q f j x).degree (firstDiagram P q f j x).label

abbrev intermediateBall := roundPort (b.lo + -b.hi)

theorem add_offset : -a.hi + (b.lo + -b.hi) = -b.hi := by linarith [u.join]

omit u in
private lemma same_trans {p q r : DiskReading.Slot S.ballData} (h : p.Same q) (v : q.Same r) :
    p.Same r := by
  refine ⟨?_, h.2.trans v.2⟩
  refine v.1.trans ?_; rw [h.1]; rfl

omit u in
private lemma forall₂_same_trans {a b c : List (DiskReading.Slot S.ballData)}
    (p : List.Forall₂ Slot.Same a b) (u : List.Forall₂ Slot.Same b c) :
    List.Forall₂ Slot.Same a c := by
  induction p generalizing c with
  | nil => exact u
  | cons p _ i => cases u with | cons v t => exact .cons (same_trans p v) (i t)

def compose :
    (secondDiagram P q f g j x).Substitution (P.ballDiagram q (gluedFilling u f g) j x) where
  L := P.rimLink B
  u := (firstDiagram P q f j x).toIndexed
  t := intermediateBall (b := b)
  l := g.slots.map (P.transportSlot b (-b.hi) q)
  r := []
  first := rfl
  second := by
    rw [List.append_nil, ballDiagram_inputs, ← u.close, ← RadialRescaling.rescale_diagram
        (s := firstDiagram P q f j x), ballDiagram_inputs]
    have r := inputBalls_gluedFilling (-b.hi) P q u f g j x
    have p := RadialRescaling.rescale_inputs (-a.hi) P q (b.lo + -b.hi) A f j x
    rw [add_offset u] at p
    exact forall₂_same_trans (List.rel_append (List.forall₂_refl _) p) r
  unchange := by erw [ballDiagram_sheet,ballDiagram_sheet,← u.close]; exact frame_eqOn_second (-b.hi) P u f g
  within := by
    let y := firstDiagram P q f j x
    have e : y.toIndexed.ball.surface = y.sheet := rfl
    change EqOn (y.toIndexed.ball.surface.pushforward (roundPort (b.lo + -b.hi)).chart).frame _ _
    rw [e, show y.sheet = P.shellSheet (-a.hi) f from rfl, RadialRescaling.shellSheet_rescale,
        ballDiagram_sheet, ← u.close, add_offset u]
    exact (frame_eqOn_first (-b.hi) P u f g).mono (roundPort _).inside_sub

end Composition
end AxisChart

end

end OAI.Geometry.Skein.Sector.Meridian.Transport
