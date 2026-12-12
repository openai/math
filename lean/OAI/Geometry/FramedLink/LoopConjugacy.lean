import OAI.Geometry.FramedLink.StandardCrossing

/-!
Free homotopy of parametrized circles corresponds to conjugacy after changing basepoint. This allows
loop classes to be read from cycles of joined paths.
-/

namespace OAI.Geometry.FramedLink

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory
open scoped ContDiff
open Manifold.Surface (smoothCircle)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {M N : Manifold.Collars.OrientedManifold 3}

open Path.Homotopic.Quotient

namespace Conjugate
variable {d e j : BasedLoopClass X}

lemma refl (d : BasedLoopClass X) : Conjugate d d := ⟨.refl _, by rw [trans_refl, refl_trans]⟩

lemma symm : Conjugate d e → Conjugate e d := by
  rintro ⟨p, h⟩
  refine ⟨p.symm, ?_⟩
  calc
    _ = p.symm.trans ((p.trans e.2).trans p.symm) := by
      rw [trans_assoc, ← trans_assoc p.symm, symm_trans, refl_trans]
    _ = _ := by rw [← h, trans_assoc d.2, trans_symm, trans_refl]

lemma trans : Conjugate d e → Conjugate e j → Conjugate d j := by
  rintro ⟨p, h⟩ ⟨q, k⟩
  exact ⟨p.trans q, by rw [← trans_assoc, h, trans_assoc, k, trans_assoc]⟩

lemma cycle {x y : X} (p : PathClass x y) (q : PathClass y x) :
    Conjugate ⟨_, p.trans q⟩ ⟨_, q.trans p⟩ :=
  ⟨p, trans_assoc ..⟩

lemma map_trans {x y z : X} (p : PathClass x y) (q : PathClass y z) (u : C(X, Y)) :
    (p.trans q).map u = (p.map u).trans (q.map u) := by
  induction p using Path.Homotopic.Quotient.ind
  induction q using Path.Homotopic.Quotient.ind
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans _ _ u.continuous)

lemma post :
    Conjugate d e → (u : C(X, Y)) → Conjugate (postBasedLoopClass u d)
      (postBasedLoopClass u e) := by
  rintro ⟨p, h⟩ u
  refine ⟨p.map u, ?_⟩
  exact (map_trans _ _ _).symm.trans
    ((congrArg (fun q : PathClass d.1 e.1 => q.map u) h).trans (map_trans ..))

end Conjugate

lemma circleLoop_post (f : Circle → X) (cf : Continuous f) (u : C(X, Y)) :
    circleLoopBasedLoopClass (u ∘ f) (u.continuous.comp cf) = postBasedLoopClass u
      (circleLoopBasedLoopClass f cf) := rfl

variable {w v : Frame M.toOpenManifold} {l j : List (BasedLoopClass M.X)} {f : Circle → M.X}

lemma FramedComponent.congr (t : FramedComponent M w f) (e : ∀ x, w (f x) = v (f x)) :
    FramedComponent M v f := by
  obtain ⟨g, h, k⟩ := t
  refine ⟨g, h, fun x => ?_⟩
  rw [← k x, pullFrame, pullFrame, (h x).val, e]

lemma FramedComponent.carry (t : FramedComponent M w f)
    (p : Manifold.Collars.OrientedEmbedding M N) :
    FramedComponent N (pushFrame p w) (p.f ∘ f) := by
  obtain ⟨g, h, k⟩ := t
  exact ⟨p.f ∘ g, fun x => ⟨(h x).positive.comp (p.preservesOrientation.pointwise _),
    (h x).center.fun_comp _⟩, by
    intro x
    erw [← (h x).smoothAt.pullFrame_comp (placeHere p _).smoothAt, (PushesFrame.canonical ..).back']
    exact k x⟩

namespace RepresentsLink

lemma build {ι : Type} (e : ι ≃ Fin l.length) {g : ι → Circle → M.X}
    (inj : Injective (uncurry g)) (s : Skein.TangleCategory.support w = range (uncurry g))
    (tu : ∀ i, FramedComponent M w (g i))
    (dat : ∀ i, ∃ c : Continuous (g i),
      Conjugate (circleLoopBasedLoopClass (g i) c) (l.get (e i))) :
    RepresentsLink M w l := by
  let p := e.symm.prodCongr (Equiv.refl Circle)
  exact ⟨g ∘ e.symm, inj.comp p.injective,
    s.trans (p.surjective.range_comp (uncurry g)).symm, fun _ => tu _, fun i =>
    by simpa using dat (e.symm i)⟩

lemma zero (M : Manifold.Collars.OrientedManifold 3) : RepresentsLink M 0 [] := by
  refine ⟨fun i => Fin.elim0 i, fun x => Fin.elim0 x.1, ?_,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  ext
  exact ⟨fun h => (h rfl).elim, fun ⟨x, _⟩ => Fin.elim0 x.1⟩

lemma single {d : BasedLoopClass M.X} (inj : Injective f) (s : Skein.TangleCategory.support w = range f)
    (t : FramedComponent M w f) (c : Continuous f) (e : Conjugate (circleLoopBasedLoopClass f c)
        d) :
    RepresentsLink M w [d] := by
  refine ⟨fun _ => f, fun x y h => Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (inj h),
    s.trans ?_, fun _ => t, fun i => ⟨c, ?_⟩⟩
  · ext; exact ⟨fun ⟨x, h⟩ => ⟨((0 : Fin 1), x), h⟩, fun ⟨y, h⟩ => ⟨y.2, h⟩⟩
  · fin_cases i
    exact e

lemma reorder (t : RepresentsLink M w l) (e : Fin l.length ≃ Fin j.length)
    (h : ∀ i, Conjugate (l.get i) (j.get (e i))) :
    RepresentsLink M w j := by
  obtain ⟨_, p, q, r, s⟩ := t
  exact build e p q r fun i =>
    let ⟨c, d⟩ := s i
    ⟨c, d.trans (h i)⟩

lemma conj (t : RepresentsLink M w l) (h : List.Forall₂ Conjugate l j) :
    RepresentsLink M w j :=
  reorder t (finCongr h.length_eq) (fun i => h.get i.isLt ((finCongr h.length_eq) i).isLt)

private lemma perm_fin {α : Type} {l j : List α} (p : l.Perm j) :
    ∃ e : Fin l.length ≃ Fin j.length, ∀ i, l.get i = j.get (e i) := by
  induction p with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | trans _ _ h k =>
    obtain ⟨e, a⟩ := h
    obtain ⟨d, b⟩ := k
    exact ⟨e.trans d, fun i => (a i).trans (b _)⟩
  | @cons x l j _ h =>
    obtain ⟨e, a⟩ := h
    simp only [List.length_cons]
    refine ⟨(finSuccEquiv _).trans (e.optionCongr.trans (finSuccEquiv _).symm),
      Fin.cases ?_ (fun i => ?_)⟩
    · simp
    · simpa using a i
  | swap x y l =>
    simp only [List.length_cons]
    refine ⟨Equiv.swap 0 1, Fin.cases ?_ (Fin.cases ?_ (fun i => ?_))⟩
    · simp
    · simp
    · erw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (fun e => Fin.succ_ne_zero _ (Fin.succ_inj.mp e))]
      rfl

lemma perm (t : RepresentsLink M w l) (p : l.Perm j) : RepresentsLink M w j :=
  let ⟨e, a⟩ := perm_fin p
  reorder t e fun i => (a i) ▸ Conjugate.refl _

lemma carry (t : RepresentsLink M w l) (p : Manifold.Collars.OrientedEmbedding M N) :
    RepresentsLink N (pushFrame p w) (l.map (sendBasedLoopClass p)) := by
  obtain ⟨f, i, s, b, c⟩ := t
  apply build (finCongr (List.length_map ..).symm)
    (g := fun x => p.f ∘ f x) (p.inj.comp i) _ (fun x => (b x).carry p)
  · intro x
    obtain ⟨d, h⟩ := c x
    refine ⟨p.embedding.continuous.comp d, ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    exact h.post ⟨p.f, p.embedding.continuous⟩
  · rw [(PushesFrame.canonical ..).supp_eq, s, ← range_comp]; rfl

lemma add (t : RepresentsLink M w l) (r : RepresentsLink M v j)
    (d : Disjoint (Skein.TangleCategory.support w) (Skein.TangleCategory.support v)) :
    RepresentsLink M (w + v) (l ++ j) := by
  obtain ⟨f, fi, fs, ft, fc⟩ := t
  obtain ⟨g, gi, gs, gt, gc⟩ := r
  have wf (i x) : f i x ∈ Skein.TangleCategory.support w := fs.symm ▸ (show f i x ∈ _ from ⟨(i, x), rfl⟩)
  have vg (i x) : g i x ∈ Skein.TangleCategory.support v := gs.symm ▸ (show g i x ∈ _ from ⟨(i, x), rfl⟩)
  have dis (i x j y) : f i x ≠ g j y :=
    fun h => Set.disjoint_left.mp d (wf i x) (h.symm ▸ vg j y)
  refine build (finSumFinEquiv.trans (finCongr List.length_append.symm))
    (g := Sum.elim f g) ?_ ?_ ?_ ?_
  · rintro ⟨i|i,x⟩ ⟨j|j,y⟩ h
    · exact congrArg (Prod.map Sum.inl id) (@fi (i, x) (j, y) h)
    · exact absurd h (dis i x j y)
    · exact absurd h.symm (dis j y i x)
    · exact congrArg (Prod.map Sum.inr id) (@gi (i, x) (j, y) h)
  · rw [supp_join d, fs, gs]
    ext
    constructor
    · rintro (⟨⟨i,x⟩,h⟩ | ⟨⟨i,x⟩,h⟩)
      · exact ⟨(.inl i, x), h⟩
      · exact ⟨(.inr i, x), h⟩
    · rintro ⟨⟨i|i,x⟩,h⟩
      · exact .inl ⟨(i, x), h⟩
      · exact .inr ⟨(i, x), h⟩
  · rintro (i | i)
    · exact (ft i).congr (fun x => by
        rw [Pi.add_apply, zero_of_off (Set.disjoint_left.mp d (wf i x)), add_zero])
    · exact (gt i).congr (fun x => by
        rw [Pi.add_apply, zero_of_off (Set.disjoint_left.mp d.symm (vg i x)), zero_add])
  · rintro (i | i)
    · simpa [List.getElem_append_left] using fc i
    · simpa [List.getElem_append_right] using gc i

end RepresentsLink

end

end OAI.Geometry.FramedLink

/-!
## Paths and classes with loose endpoints

Relations used to track free and based homotopy classes in knot constructions.
-/

namespace OAI.Geometry.FramedLink

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory
open scoped ContDiff
open Manifold.Surface (smoothCircle)

open scoped unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x y z : X}

/-- Path exhibits a morphism in the fundamental groupoid. -/
def RepresentsPath (f : I → X) (q : PathClass x y) :=
  ∃ p : Path x y, (Path.Homotopic.Quotient.mk p = q) ∧ ⇑p = f

namespace RepresentsPath
variable {f : I → X} {q : PathClass x y}

lemma mk (p : Path x y) : RepresentsPath p (.mk p) := ⟨p, rfl, rfl⟩

lemma exists_class {f : I → X} (cf : Continuous f) (s : f 0 = x) (t : f 1 = y) :
    ∃ q : PathClass x y, RepresentsPath f q :=
  ⟨_, mk ⟨⟨f, cf⟩, s, t⟩⟩

lemma refl (x : X) : RepresentsPath (fun _ => x) (.refl x) := mk (.refl x)

lemma start (h : RepresentsPath f q) : f 0 = x := by obtain ⟨p, _, rfl⟩ := h; exact p.source

lemma stop (h : RepresentsPath f q) : f 1 = y := by obtain ⟨p, _, rfl⟩ := h; exact p.target

lemma uniq {q' : PathClass x y} (h : RepresentsPath f q) (k : RepresentsPath f q') : q = q' := by
  obtain ⟨p, rfl, rfl⟩ := h
  obtain ⟨p', rfl, e⟩ := k
  rw [Path.ext e]

lemma symm (h : RepresentsPath f q) : RepresentsPath (fun t => f (unitInterval.symm t)) q.symm := by
  obtain ⟨p, rfl, rfl⟩ := h
  exact mk p.symm

lemma map (h : RepresentsPath f q) (u : C(X, Y)) : RepresentsPath (u ∘ f) (q.map u) := by
  obtain ⟨p, rfl, rfl⟩ := h
  exact mk (p.map u.continuous)

lemma basedLoopClass {y : X} {q : PathClass x x} {q' : PathClass y y} (h : RepresentsPath f q)
    (k : RepresentsPath f q') :
    (⟨x, q⟩ : BasedLoopClass X) = ⟨y, q'⟩ := by
  obtain rfl := h.start.symm.trans k.start
  rw [h.uniq k]

lemma as_circleLoop {φ : Circle → X} (c : Continuous φ) {q : PathClass x x}
    (h : RepresentsPath (φ ∘ circleLoop) q) :
    circleLoopBasedLoopClass φ c = ⟨x, q⟩ :=
  (mk (circleLoop.map c)).basedLoopClass h

end RepresentsPath

/-- Trail lifted across u with endpoints a,b, even for loops. -/
def MapsPathClass (u : C(Y, X)) (a b : Y) (q : PathClass x y) :=
  ∃ p : Path a b, RepresentsPath (u ∘ p) q

namespace MapsPathClass
variable {u : C(Y, X)} {a b c : Y} {q : PathClass x y}

lemma via {f : I → Y} (cf : Continuous f) (s : f 0 = a) (t : f 1 = b)
    (h : RepresentsPath (u ∘ f) q) : MapsPathClass u a b q :=
  ⟨⟨⟨f, cf⟩, s, t⟩, h⟩

lemma start (h : MapsPathClass u a b q) : u a = x :=
  let ⟨p, hp⟩ := h
  p.source ▸ hp.start

lemma stop (h : MapsPathClass u a b q) : u b = y :=
  let ⟨p, hp⟩ := h
  p.target ▸ hp.stop

lemma trans {r : PathClass y z} (h : MapsPathClass u a b q) (k : MapsPathClass u b c r) :
    MapsPathClass u a c (q.trans r) := by
  obtain rfl := h.start.symm
  obtain rfl := h.stop.symm
  obtain rfl := k.stop.symm
  obtain ⟨p, s⟩ := h
  obtain ⟨p', s'⟩ := k
  refine ⟨p.trans p', ?_⟩
  convert (RepresentsPath.mk (p.trans p')).map u using 1
  rw [s.uniq ((RepresentsPath.mk p).map u), s'.uniq ((RepresentsPath.mk p').map u)]
  exact (Conjugate.map_trans _ _ _).symm

lemma symm (h : MapsPathClass u a b q) : MapsPathClass u b a q.symm :=
  let ⟨p, hp⟩ := h
  ⟨p.symm, hp.symm⟩

lemma uniq [SimplyConnectedSpace Y] {r : PathClass x y}
    (h : MapsPathClass u a b q) (k : MapsPathClass u a b r) : q = r := by
  obtain rfl := h.start.symm
  obtain rfl := h.stop.symm
  obtain ⟨p, s⟩ := h
  obtain ⟨p', s'⟩ := k
  rw [s.uniq ((RepresentsPath.mk p).map u), s'.uniq ((RepresentsPath.mk p').map u)]
  exact congrArg (fun z : PathClass a b => z.map u) (Subsingleton.elim _ _)

lemma representsPath [SimplyConnectedSpace Y] {f : I → Y}
    (h : MapsPathClass u a b q) (cf : Continuous f) (s : f 0 = a) (t : f 1 = b) :
    RepresentsPath (u ∘ f) q := by
  obtain ⟨r, k⟩ := RepresentsPath.exists_class (u.continuous.comp cf)
    (show _ = x from (congrArg u s).trans h.start)
    (show _ = y from (congrArg u t).trans h.stop)
  rwa [h.uniq (via cf s t k)]

end MapsPathClass

private local instance : ContractibleSpace I :=
  (convex_Icc (𝕜 := ℝ) 0 1).contractibleSpace (Set.nonempty_Icc.mpr zero_le_one)

namespace RepresentsPath

lemma square {g : I × I → X} {z' : X}
    {f : PathClass x y} {a : PathClass x z} {b : PathClass y z'} {f' : PathClass z z'}
    (cg : Continuous g)
    (s : RepresentsPath (fun t => g (0, t)) f)
    (u : RepresentsPath (fun t => g (t, 1)) b)
    (v : RepresentsPath (fun t => g (t, 0)) a)
    (w : RepresentsPath (fun t => g (1, t)) f') :
    f.trans b = a.trans f' :=
  have p : MapsPathClass ⟨g, cg⟩ (0, 0) (0, 1) f :=
    MapsPathClass.via (continuous_const.prodMk continuous_id) rfl rfl s
  have p' : MapsPathClass ⟨g, cg⟩ (0, 0) (1, 0) a :=
    MapsPathClass.via (continuous_id.prodMk continuous_const) rfl rfl v
  (p.trans (MapsPathClass.via (continuous_id.prodMk continuous_const) rfl rfl u)).uniq
    (p'.trans (MapsPathClass.via (continuous_const.prodMk continuous_id) rfl rfl w))

open Path.Homotopic.Quotient in
lemma homotopy {g : I × I → X} {f : PathClass x y}
    (cg : Continuous g) (i : RepresentsPath (fun t => g (0, t)) f)
    (s : ∀ t, g (t, 0) = x) (e : ∀ t, g (t, 1) = y) :
    RepresentsPath (fun t => g (1, t)) f := by
  obtain ⟨q, k⟩ := exists_class (cg.comp (continuous_const.prodMk continuous_id)) (s 1) (e 1)
  have hv := square cg i (b := .refl y) (a := .refl x)
    (by rw [funext e]; exact .refl y) (by rw [funext s]; exact .refl x) k
  rw [trans_refl, refl_trans] at hv
  exact hv.symm ▸ k

end RepresentsPath

def interpolate (a b : ℝ) (t : I) := a + t.val * (b - a)

lemma interpolate_ct (a b) : Continuous (interpolate a b) := by unfold interpolate; fun_prop

lemma interpolate_start (a b) : interpolate a b 0 = a := by simp [interpolate]

lemma interpolate_stop (a b) : interpolate a b 1 = b := by simp [interpolate]

lemma interpolate_mem {a b : ℝ} (h : a ≤ b) (t) : interpolate a b t ∈ Icc a b := by
  unfold interpolate
  constructor <;> nlinarith [t.2.1, t.2.2]

lemma interpolate_shift (a b c : ℝ) (t) : interpolate (a+c) (b+c) t = interpolate a b t + c := by
  unfold interpolate
  ring

lemma RepresentsPath.chain {a b c : ℝ} {f : ℝ → X} {q : PathClass x y} {r : PathClass y z}
    (ab : a ≤ b) (bc : b ≤ c)
    (cf : ContinuousOn f (Icc a c))
    (h : RepresentsPath (f ∘ interpolate a b) q) (k : RepresentsPath (f ∘ interpolate b c) r) :
    RepresentsPath (f ∘ interpolate a c) (q.trans r) := by
  have := (convex_Icc (𝕜 := ℝ) a c).contractibleSpace (Set.nonempty_Icc.mpr (ab.trans bc))
  let u : C(Icc a c, X) := ⟨fun t => f t, continuousOn_iff_continuous_domRestrict.mp cf⟩
  let i : Icc a c := ⟨a, le_rfl, ab.trans bc⟩
  let j : Icc a c := ⟨b, ab, bc⟩
  let t : Icc a c := ⟨c, ab.trans bc, le_rfl⟩
  have p : MapsPathClass u i j q := MapsPathClass.via
    ((interpolate_ct a b).subtype_mk (fun s => Icc_subset_Icc le_rfl bc (interpolate_mem ab s)))
    (Subtype.ext (interpolate_start ..)) (Subtype.ext (interpolate_stop ..)) h
  have p' : MapsPathClass u j t r := MapsPathClass.via
    ((interpolate_ct b c).subtype_mk (fun s => Icc_subset_Icc ab le_rfl (interpolate_mem bc s)))
    (Subtype.ext (interpolate_start ..)) (Subtype.ext (interpolate_stop ..)) k
  exact (p.trans p').representsPath ((interpolate_ct a c).subtype_mk
      (interpolate_mem (ab.trans bc)))
    (Subtype.ext (interpolate_start ..)) (Subtype.ext (interpolate_stop ..))

end

end OAI.Geometry.FramedLink

/-! Conjugacy <=> homotopy. -/

namespace OAI.Geometry.FramedLink

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology Skein.FramedFamily Skein.FramedCurve
  Skein.TangleCategory
open scoped ContDiff
open Manifold.Surface (smoothCircle)

open scoped unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma circleLoop_surjective : Surjective circleLoop := by
  intro z
  obtain ⟨t, ht, rfl⟩ := spin_bij.surjOn (mem_univ z)
  exact ⟨⟨t, Ioc_subset_Icc_self ht⟩, rfl⟩

lemma circleLoop_quot : IsQuotientMap circleLoop :=
  circleLoop.continuous.isClosedMap.isQuotientMap circleLoop.continuous circleLoop_surjective

variable {x : X}

private lemma circleLoop_factors (p : Path x x) : FactorsThrough p circleLoop := by
  have h (t : I) : ∃ u : I, 0 < u.val ∧ p u = p t ∧ circleLoop u = circleLoop t := by
    rcases t.2.1.eq_or_lt with e|e
    · have : t = 0 := Subtype.ext e.symm
      exact ⟨1, zero_lt_one, by simp [this], by simp [this]⟩
    exact ⟨t, e, rfl, rfl⟩
  intro s t e
  obtain ⟨u, hu, e₁, e₂⟩ := h s
  obtain ⟨v, hv, e₃, e₄⟩ := h t
  rw [← e₁, ← e₃]
  exact congrArg p (Subtype.ext (spin_bij.injOn ⟨hu, u.2.2⟩ ⟨hv, v.2.2⟩
    (e₂.trans (e.trans e₄.symm))))

def descendToCircle (p : Path x x) : C(Circle, X) :=
  IsQuotientMap.lift (f := circleLoop.toContinuousMap)
    circleLoop_quot p.toContinuousMap (circleLoop_factors p)

lemma wind_spin (p : Path x x) (t : I) : descendToCircle p (circleLoop t) = p t :=
  DFunLike.congr_fun (IsQuotientMap.lift_comp (f := circleLoop.toContinuousMap)
    circleLoop_quot p.toContinuousMap (circleLoop_factors p)) t

lemma representsPath_wind (p : Path x x) :
    RepresentsPath (descendToCircle p ∘ circleLoop) (.mk p) :=
  ⟨p, rfl, (funext (wind_spin p)).symm⟩

lemma homotopic_wind {x : I → X} (p : ∀ t, Path (x t) (x t)) (cp : Continuous ↿p) :
    (descendToCircle (p 0)).Homotopic (descendToCircle (p 1)) := by
  refine ⟨⟨⟨fun z => descendToCircle (p z.1) z.2, ?_⟩, fun _ => rfl, fun _ => rfl⟩⟩
  have c := (continuous_id (X := I)).prodMap circleLoop.continuous
  have q := c.isClosedMap.isQuotientMap c (surjective_id.prodMap circleLoop_surjective)
  apply q.continuous_iff.mpr
  exact cp.congr (fun z => (wind_spin _ _).symm)

variable {f g : C(Circle, X)}

lemma wind_eq {p : Path x x} (e : ⇑p = f ∘ circleLoop) : descendToCircle p = f := by
  ext z
  obtain ⟨t, rfl⟩ := circleLoop_surjective z
  exact (wind_spin p t).trans (congrFun e t)

lemma RepresentsPath.homotopic {q : PathClass x x}
    (h : RepresentsPath (f ∘ circleLoop) q) (k : RepresentsPath (g ∘ circleLoop) q) :
    f.Homotopic g := by
  obtain ⟨p, rfl, e⟩ := h
  obtain ⟨v, d, e'⟩ := k
  obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.mp d.symm
  have := homotopic_wind H.eval H.continuous
  rwa [H.eval_zero, H.eval_one, wind_eq e, wind_eq e'] at this

lemma wind_cast (p : Path x x) {y} (h : y = x) :
    descendToCircle (p.cast h h) = descendToCircle p := by subst y; rfl

private def initialSegment {y} (p : Path x y) (t : I) : Path x (p t) :=
  (p.subpath 0 t).cast p.source.symm rfl

private lemma roll {y} (p : Path x y) (a : Path x x) :
    (descendToCircle (((Path.refl x).trans a).trans (.refl x))).Homotopic
      (descendToCircle ((p.symm.trans a).trans p)) := by
  let r := fun t => ((initialSegment p t).symm.trans a).trans (initialSegment p t)
  have w := homotopic_wind r (by
    have c : Continuous ↿(initialSegment p) :=
      p.subpath_continuous_family.comp ((continuous_const (y := (0 : I))).prodMk continuous_id)
    exact Path.trans_continuous_family _ (Path.trans_continuous_family _
      (Path.symm_continuous_family _ c) _ (a.continuous.comp continuous_snd)) _ c)
  rw [← wind_cast (r 0) p.source.symm, ← wind_cast (r 1) p.target.symm] at w
  have z : (initialSegment p 0).cast rfl p.source.symm = Path.refl x := by
    simp only [initialSegment, p.subpath_self]; exact Path.ext (funext fun _ => p.source)
  have o : (initialSegment p 1).cast rfl p.target.symm = p := by
    simp only [initialSegment, p.subpath_zero_one]; rfl
  dsimp only [r] at w
  simpa only [Path.cast_trans _ _ _ rfl, Path.cast_symm, z, o, Path.refl_symm,
    Path.cast_rfl_rfl] using w

open Path.Homotopic.Quotient in
lemma RepresentsPath.homotopic_of_conjugate {y} {q : PathClass x x} {r : PathClass y y}
    (h : RepresentsPath (f ∘ circleLoop) q) (k : RepresentsPath (g ∘ circleLoop) r)
    (e : Conjugate ⟨x, q⟩ ⟨y, r⟩) :
    f.Homotopic g := by
  obtain ⟨p, d⟩ := e
  change PathClass x y at p
  change q.trans p = p.trans r at d
  induction p using Path.Homotopic.Quotient.ind with
  | _ p =>
    obtain ⟨a, rfl, E⟩ := h
    refine ContinuousMap.Homotopic.trans ?_ ((roll p a).trans ?_)
    · apply homotopic _ (representsPath_wind _)
      change RepresentsPath _ (((Path.Homotopic.Quotient.refl x).trans (.mk a)).trans (.refl x))
      rw [refl_trans, trans_refl]
      exact ⟨a, rfl, E⟩
    · apply homotopic (representsPath_wind _)
      change RepresentsPath _ ((((Path.Homotopic.Quotient.mk p).symm).trans (.mk a)).trans (.mk p))
      rwa [trans_assoc, d, ← trans_assoc, symm_trans, refl_trans]

lemma RepresentsPath.follow {H : I × Circle → X} {y} {q : PathClass x x} {r : PathClass y y}
    (c : Continuous H)
    (h : RepresentsPath (fun t => H (0, circleLoop t)) q)
    (k : RepresentsPath (fun t => H (1, circleLoop t)) r)
    {p : PathClass x y} (j : RepresentsPath (fun t => H (t, spin 0)) p) :
    q.trans p = p.trans r :=
  RepresentsPath.square (c.comp (continuous_id.prodMap circleLoop.continuous))
    h (by simpa [Function.comp_def]) j k

lemma RepresentsPath.independentOn {H : I × Circle → X} {y} {q : PathClass x x} {r : PathClass y y}
    (c : Continuous H)
    (h : RepresentsPath (fun t => H (0, circleLoop t)) q)
    (k : RepresentsPath (fun t => H (1, circleLoop t)) r) :
    Conjugate ⟨x, q⟩ ⟨y, r⟩ := by
  obtain ⟨p, j⟩ := RepresentsPath.exists_class (c.comp (continuous_id.prodMk continuous_const))
    h.start k.start
  exact ⟨p, RepresentsPath.follow c h k j⟩

lemma circleLoop_conjugate_iff :
    Conjugate (circleLoopBasedLoopClass f f.continuous) (circleLoopBasedLoopClass g g.continuous) ↔
      f.Homotopic g := by
  have s := RepresentsPath.mk (circleLoop.map f.continuous)
  have t := RepresentsPath.mk (circleLoop.map g.continuous)
  refine ⟨RepresentsPath.homotopic_of_conjugate s t, ?_⟩
  rintro ⟨H⟩
  exact RepresentsPath.independentOn H.continuous
    (by simpa only [H.apply_zero]) (by simpa only [H.apply_one])

end

end OAI.Geometry.FramedLink
