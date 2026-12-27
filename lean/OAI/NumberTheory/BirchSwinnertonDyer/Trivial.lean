module
public import OAI.NumberTheory.BirchSwinnertonDyer.Bundles
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
Homotopy invariance of bundles (pullback invariant up to isomorphism);
triviality on contractible bases; composition.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.Topology Topology Function Filter unitInterval TopologicalSpace
namespace BSD.Plate

variable {A X Y Z : Type} [TopologicalSpace A] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z] {p : X → Y}

namespace Dold

/-- Iterate local repairs. Goals indexed by a locally finite family;
any goal can be achieved without breaking previous goals, by a repair
supported in the corresponding set. Then all goals can be achieved. -/
private theorem repair {ι B : Type} {support : ι → Set A} (hf : LocallyFinite support)
    (good : (A → B) → Prop) (start : ∃ s, good s)
    (loc : ∀ s, (∀ a, ∃ t, good t ∧ s =ᶠ[𝓝 a] t) → good s)
    (goal : ι → A → B → Prop)
    (step : ∀ s, good s → ∀ i, ∃ t, good t ∧ (∀ a, goal i a (t a)) ∧
      (∀ j a, goal j a (s a) → goal j a (t a)) ∧ (∀ a ∉ support i, s a = t a)) :
    ∃ s, good s ∧ ∀ i a, goal i a (s a) := by
  classical
  let E := {s // good s}
  let ok (s : E) := {i | ∀ a, goal i a (s.val a)}
  let R (s t : E) := ok s ⊆ ok t ∧ ∀ a,
    (∀ i, a ∈ support i → i ∈ ok t → i ∈ ok s) → s.val a = t.val a
  have : Std.Refl R := ⟨fun _ ↦ ⟨Subset.rfl, fun _ _ ↦ rfl⟩⟩
  have tr {s t u} (h : R s t) (g : R t u) : R s u :=
    ⟨h.1.trans g.1, fun a w ↦
      (h.2 a fun i m p ↦ w i m (g.1 p)).trans
      (g.2 a fun i m p ↦ h.1 (w i m p))⟩
  suffices bound : ∀ c, IsChain R c → ∃ u, ∀ s ∈ c, R s u by
    obtain ⟨s,max⟩ := exists_maximal_of_chains_bounded bound tr
    refine ⟨s.val, s.prop, fun i ↦ ?_⟩
    by_contra hi
    obtain ⟨t,ht,hit,h,g⟩ := step _ s.prop i
    have hr : R s ⟨t, ht⟩ :=
      ⟨fun j p a ↦ h j a (p a), fun a w ↦ g a fun m ↦ hi (w i m hit)⟩
    exact hi (@(max _ hr).1 i hit)
  intro c hc
  rcases c.eq_empty_or_nonempty with rfl | ne
  · exact ⟨⟨_,start.choose_spec⟩, by simp⟩
  have stable (a : A) : ∃ s ∈ c, ∀ᶠ b in 𝓝 a, ∀ t ∈ c, R s t → s.val b = t.val b := by
    obtain ⟨v,hv,f⟩ := hf a
    let r s := ok s ∩ {i | (support i ∩ v).Nonempty}
    have : (r '' c).Finite :=
      f.powerset.subset (by rintro _ ⟨s,_,rfl⟩; exact inter_subset_right)
    obtain ⟨_,⟨s,hs,rfl⟩,h⟩ := this.exists_maximal (ne.image r)
    exact ⟨s,hs,eventually_mem_set.mpr hv |>.mono fun b hb t ht p ↦
      p.2 b fun i m o ↦
        (h ⟨t,ht,rfl⟩ (inter_subset_inter_left _ p.1) (show i ∈ r t from ⟨o,b,m,hb⟩)).1⟩
  choose s hs e using stable
  let u : E := ⟨fun a ↦ (s a).val a, loc _ fun a ↦ ⟨_,(s a).prop,(e a).mono fun b h ↦
    let ⟨t,ht,p,q⟩ := hc.directedOn _ (hs a) _ (hs b)
    ((e b).self_of_nhds t ht q).trans (h t ht p).symm⟩⟩
  have sub t (ht : t ∈ c) : ok t ⊆ ok u := by
    intro i hi a
    obtain ⟨z,hz,p,q⟩ := hc.directedOn _ (hs a) _ ht
    exact (show u.val a = _ from (e a).self_of_nhds z hz p) ▸ q.1 hi a
  refine ⟨u, fun t ht ↦ ⟨sub t ht, fun a w ↦ ?_⟩⟩
  obtain ⟨z,hz,p,q⟩ := hc.directedOn _ (hs a) _ ht
  exact (q.2 a fun i m o ↦ w i m (sub z hz o)).trans ((e a).self_of_nhds z hz p).symm

variable {f g k : A → Y} {m n : A → X → X}

/-- A fiberwise transport map, recorded as a bare function; locality
and composition are easy with the plot formulation of continuity. -/
private structure Move (p : X → Y) (f g : A → Y) (m : A → X → X) : Prop where
  bij (a) : BijOn (m a) (p ⁻¹' {f a}) (p ⁻¹' {g a})
  cont {T : Type} [TopologicalSpace T] {a : T → A} {x : T → X}
    (ha : Continuous a) (hx : ∀ t, p (x t) = f (a t)) :
    Continuous (fun t ↦ m (a t) (x t)) ↔ Continuous x

section
omit [TopologicalSpace Y]
private theorem Move.refl (p : X → Y) (f : A → Y) : Move p f f (fun _ ↦ id) :=
  ⟨fun _ ↦ bijOn_id _, fun _ _ ↦ Iff.rfl⟩

private theorem Move.trans (hm : Move p f g m) (hn : Move p g k n) :
    Move p f k (fun a ↦ n a ∘ m a) where
  bij a := (hn.bij a).comp (hm.bij a)
  cont ha hx := (hn.cont ha (fun t ↦ (hm.bij _).mapsTo (hx t))).trans (hm.cont ha hx)

private theorem cont_local {T : Type} [TopologicalSpace T] {x y : T → X}
    (h : ∀ t, ∃ s ∈ 𝓝 t, Continuous (s.domRestrict x) ↔ Continuous (s.domRestrict y)) :
    Continuous x ↔ Continuous y := by
  constructor
  · intro hx
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    obtain ⟨_,hs,e⟩ := h t
    exact (_root_.continuousOn_iff_continuous_domRestrict.mpr (e.mp (hx.comp continuous_subtype_val))).continuousAt hs
  · intro hy
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    obtain ⟨_,hs,e⟩ := h t
    exact (_root_.continuousOn_iff_continuous_domRestrict.mpr (e.mpr (hy.comp continuous_subtype_val))).continuousAt hs

private theorem Move.local
    (h : ∀ a, ∃ g' m', Move p f g' m' ∧ g =ᶠ[𝓝 a] g' ∧ m =ᶠ[𝓝 a] m') :
    Move p f g m where
  bij a := by
    obtain ⟨_,_,hm,e,r⟩ := h a
    rw [r.self_of_nhds, e.self_of_nhds]
    exact hm.bij a
  cont {T _ a x} ha hx := cont_local fun t ↦ by
    obtain ⟨_,m',hm,_,r⟩ := h (a t)
    let s := {i | m (a i) = m' (a i)}
    refine ⟨s, ha.continuousAt.eventually r, ?_⟩
    rw [show s.domRestrict (fun t ↦ m (a t) (x t)) = fun t : s ↦ m' (a t) (x t)
          from funext fun t ↦ congrFun t.prop _]
    exact hm.cont (ha.comp continuous_subtype_val) (fun t ↦ hx t)

end

private theorem chartCoord (hp : Continuous p) {s : Set Y} (h : IsProduct (s.restrictPreimage p)) :
    ∃ (F : Type) (_ : TopologicalSpace F) (t : Set F) (q : X → F),
      (∀ y ∈ s, BijOn q (p ⁻¹' {y}) t) ∧
      ∀ ⦃T : Type⦄ [TopologicalSpace T] (x : T → X), (∀ i, p (x i) ∈ s) →
        Continuous (p ∘ x) → (Continuous x ↔ Continuous (q ∘ x)) := by
  classical
  obtain ⟨F,_,q,h⟩ := h.exists_topPB
  let f (x : X) : F ⊕ Unit := if e : p x ∈ s then .inl (q ⟨x,e⟩) else .inr ()
  have w (x : p ⁻¹' s) : f x = Sum.inl (q x) := _root_.dite_eq_left x.prop
  refine ⟨F ⊕ Unit,inferInstance,range Sum.inl,f,?_,?_⟩
  · intro y hy
    let z : s := ⟨y,hy⟩
    have hb := (TopPB.restrictPreimage hp s).bijOn z
    refine hb.image_eq ▸ (bijOn_comp_iff hb.injOn).mp ?_
    rw [show f ∘ Subtype.val = Sum.inl ∘ q from funext w]
    exact BijOn.comp
      ⟨fun _ _ ↦ mem_range_self _, Sum.inl_injective.injOn, by
        rintro _ ⟨u,rfl⟩; exact ⟨u,rfl,rfl⟩⟩ (h.flip.bijOn z)
  · intro T _ x hx hx'
    let x' i : p ⁻¹' s := ⟨x i,hx i⟩
    have : Continuous (s.restrictPreimage p ∘ x') :=
      continuous_induced_rng.mpr hx'
    rw [show f ∘ x = Sum.inl ∘ (q ∘ x') from funext fun i ↦ w (x' i),
      ← IsEmbedding.inl.continuous_iff]
    change Continuous (Subtype.val ∘ x') ↔ _
    rw [← IsEmbedding.subtypeVal.continuous_iff, h.continuous_iff, and_iff_right this]

private theorem chartMove (hp : Continuous p) {s : Set Y}
    (h : IsProduct (s.restrictPreimage p)) (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ a, (f =ᶠ[𝓝 a] g) ∨ (∀ᶠ b in 𝓝 a, f b ∈ s ∧ g b ∈ s)) :
    ∃ m, Move p f g m ∧ ∀ a, f a = g a → m a = id := by
  obtain ⟨F,_,t,q,bj,c⟩ := chartCoord hp h
  have step (a : A) : ∃ m, BijOn m (p ⁻¹' {f a}) (p ⁻¹' {g a}) ∧
      (f a = g a → m = id) ∧ (∀ x, p x = f a → q (m x) = q x) := by
    cases isEmpty_or_nonempty X
    · exact ⟨id, by simp only [eq_empty_of_isEmpty (α := X)]; exact bijOn_id _,
        fun _ ↦ rfl, fun _ _ ↦ rfl⟩
    by_cases e : f a = g a
    · rw [e]
      exact ⟨id, bijOn_id _, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
    have w := ((hfg a).resolve_left (fun h ↦ e h.self_of_nhds)).self_of_nhds
    have u := bj _ w.1
    have v := bj _ w.2
    exact ⟨_, (v.invOn_invFunOn.symm.bijOn v.surjOn.mapsTo_invFunOn v.mapsTo).comp u,
      fun h ↦ (e h).elim, fun _ hx ↦ v.invOn_invFunOn.2 (u.mapsTo hx)⟩
  choose m hm i w using step
  refine ⟨m,⟨hm,?_⟩,i⟩
  intro T _ a x ha hx
  let y t := m (a t) (x t)
  have hy t : p (y t) = g (a t) := (hm _).mapsTo (hx t)
  change Continuous y ↔ _
  apply cont_local
  intro t
  rcases hfg (a t) with e | e
  · refine ⟨_, ha.continuousAt.eventually e, ?_⟩
    exact iff_of_eq (congrArg Continuous (funext fun k ↦ congrFun (i _ k.prop) _))
  · let u := {k | f (a k) ∈ s ∧ g (a k) ∈ s}
    refine ⟨u, ha.continuousAt.eventually e, ?_⟩
    rw [c (u.domRestrict y) (fun k ↦ (hy k).symm ▸ k.prop.2)
          (((hg.comp ha).comp continuous_subtype_val).congr fun k ↦ (hy k).symm),
        c (u.domRestrict x) (fun k ↦ (hx k).symm ▸ k.prop.1)
          (((hf.comp ha).comp continuous_subtype_val).congr fun k ↦ (hx k).symm)]
    exact iff_of_eq (congrArg Continuous (funext fun k ↦ w _ _ (hx k)))

private def slice (h : I × A → Y) (u : A → I) (a : A) := h (u a,a)

private def Can (p : X → Y) (h : I × A → Y) (s : Set A) (l r : I) :=
  ∀ (u v : A → I), Continuous u → Continuous v → u ≤ v →
    closure {a | u a ≠ v a} ⊆ s →
    (∀ a, u a ≠ v a → l ≤ u a ∧ v a ≤ r) →
    ∃ m, Move p (slice h u) (slice h v) m ∧ ∀ a, u a = v a → m a = id

variable {h : I × A → Y} {s t : Set A} {l r : I}

omit [TopologicalSpace Y] in
private theorem Can.trans {c : I} (hs : Can p h s l c) (ht : Can p h t c r) :
    Can p h (s ∩ t) l r := by
  intro u v hu hv le sub b
  let w a := max (u a) (min c (v a))
  have hw : Continuous w := hu.max (continuous_const.min hv)
  have uw : u ≤ w := fun _ ↦ le_max_left ..
  have wv : w ≤ v := fun a ↦ max_le (le a) (min_le_right ..)
  have e₁ a (e : u a = v a) := (uw a).antisymm ((wv a).trans_eq e.symm)
  have e₂ a (e : u a = v a) := (e₁ a e).symm.trans e
  obtain ⟨m,hm,im⟩ := hs u w hu hw uw ((closure_mono
    (fun {a} h ↦ mt (e₁ a) h)).trans (sub.trans inter_subset_left)) (by
      intro a n
      exact ⟨(b a (mt (e₁ a) n)).1, by unfold w at *; order⟩)
  obtain ⟨n,hn,ni⟩ := ht w v hw hv wv ((closure_mono
    (fun {a} h ↦ mt (e₂ a) h)).trans (sub.trans inter_subset_right)) (by
      intro a n
      exact ⟨by have := wv a; unfold w at *; order, (b a (mt (e₂ a) n)).2⟩)
  exact ⟨_, hm.trans hn, fun a e ↦ by rw [im _ (e₁ _ e), ni _ (e₂ _ e)]; rfl⟩

private theorem chartCan (hp : Continuous p) (hh : Continuous h)
    {U : Set Y} (o : IsOpen U) (P : IsProduct (U.restrictPreimage p))
    (hU : MapsTo h (Icc l r ×ˢ s) U) : Can p h s l r := by
  intro u v hu hv le sub b
  have hf : Continuous (slice h u) := hh.comp (hu.prodMk continuous_id)
  have hg : Continuous (slice h v) := hh.comp (hv.prodMk continuous_id)
  obtain ⟨m,hm,i⟩ := chartMove hp P hf hg (by
    intro a
    by_cases ha : a ∈ closure {a | u a ≠ v a}
    · right
      have cl : IsClosed ({x | l ≤ u x} ∩ {x | v x ≤ r}) :=
        (isClosed_le continuous_const hu).inter (isClosed_le hv continuous_const)
      obtain ⟨lb,rb⟩ := closure_minimal (fun {a} ↦ b a) cl ha
      exact (hf.continuousAt.eventually (o.eventually_mem
        (hU ⟨⟨lb,(le a).trans rb⟩,sub ha⟩))).and
        (hg.continuousAt.eventually (o.eventually_mem
          (hU ⟨⟨lb.trans (le a),rb⟩,sub ha⟩)))
    · left
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds ha] with x hx
      have : u x = v x := not_ne_iff.mp (fun h ↦ hx (subset_closure h))
      unfold slice; rw [this])
  exact ⟨_,hm,fun _ e ↦ i _ (by unfold slice; rw [e])⟩

private theorem localCan (hp : IsBundle p) (hh : Continuous h) (a : A) :
    ∃ s, IsOpen s ∧ a ∈ s ∧ Can p h s 0 1 := by
  have (i : I) : ∃ u s, IsOpen u ∧ IsOpen s ∧ i ∈ u ∧ a ∈ s ∧
      ∀ l r, Icc l r ⊆ u → Can p h s l r := by
    obtain ⟨_,hx,o,P⟩ := hp.locally_open (h (i,a))
    obtain ⟨_,_,ou,os,hi,ha,sub⟩ := isOpen_prod_iff.mp (o.preimage hh) _ _ hx
    exact ⟨_,_,ou,os,hi,ha,fun _ _ h ↦
      chartCan hp.continuous hh o P ((prod_mono h Subset.rfl).trans sub)⟩
  choose u s ou os hi ha pc using this
  obtain ⟨t,t0,_,⟨n,tn⟩,w⟩ := exists_monotone_Icc_subset_open_cover_unitInterval ou
    (fun i _ ↦ mem_iUnion.mpr ⟨i,hi i⟩)
  rw [← tn n le_rfl, ← t0]
  clear tn
  induction n with
  | zero =>
    exact ⟨_,os _,ha _,pc (t 0) _ _ (by simp [hi])⟩
  | succ n ih =>
    obtain ⟨_,o,hx,p⟩ := ih
    obtain ⟨i,g⟩ := w n
    exact ⟨_,o.inter (os i),⟨hx,ha i⟩,p.trans (pc i _ _ g)⟩

private theorem existsMove [NormalSpace A] [ParacompactSpace A]
    (hp : IsBundle p) (hh : Continuous h) :
    ∃ m, Move p (slice h (fun _ ↦ 0)) (slice h (fun _ ↦ 1)) m := by
  choose s os hx pc using localCan hp hh
  obtain ⟨b,bsub⟩ := BumpCovering.exists_isSubordinate isClosed_univ s os
    (fun i _ ↦ mem_iUnion.mpr ⟨i,hx i⟩)
  let B := I × (X → X)
  let good (u : A → B) :=
    Continuous (Prod.fst ∘ u) ∧ Move p (slice h (fun _ ↦ 0)) (slice h (Prod.fst ∘ u)) (Prod.snd ∘ u)
  have loc u (H : ∀ a, ∃ v, good v ∧ u =ᶠ[𝓝 a] v) : good u :=
    ⟨continuous_iff_continuousAt.mpr fun a ↦
      let ⟨v,g,e⟩ := H a
      g.1.continuousAt.congr (e.symm.fun_comp _),
     .local fun a ↦
       let ⟨v,g,e⟩ := H a
       ⟨_,_,g.2,e.mono (fun _ h ↦ by unfold slice; simp [h]),e.fun_comp _⟩⟩
  let c i a : I := ⟨b i a, b.nonneg i a,b.le_one i a⟩
  have start : ∃ u, good u := ⟨fun _ ↦ (0,id), continuous_const, .refl ..⟩
  obtain ⟨u,hu,end_⟩ := repair b.locallyFinite good start loc (fun i a v ↦ c i a ≤ v.1) (by
    intro u g i
    let t := Prod.fst ∘ u
    let v a := max (t a) (c i a)
    have hv : Continuous v := g.1.max ((b i).continuous.subtype_mk _)
    have eq a (ha : a ∉ support (b i)) : t a = v a :=
      (max_eq_left (show c i a ≤ t a from (show c i a = 0 from
        Subtype.ext (notMem_support.mp ha)) ▸ bot_le)).symm
    obtain ⟨m,hm,e⟩ := pc i t v g.1 hv (fun _ ↦ le_max_left ..)
      ((closure_mono (show {a | t a ≠ v a} ⊆ support (b i)
        from fun _ n ↦ by_contra fun h ↦ n (eq _ h))).trans (bsub i))
      (fun _ _ ↦ ⟨bot_le,le_top⟩)
    exact ⟨fun a ↦ (v a,m a ∘ (u a).2), ⟨hv,g.2.trans hm⟩, fun _ ↦ le_max_right ..,
      fun _ _ p ↦ p.trans (le_max_left ..),
      fun a h ↦ Prod.ext (eq a h) (by dsimp; rw [e a (eq a h)]; rfl)⟩)
  have : Prod.fst ∘ u = fun _ ↦ 1 :=
    funext fun a ↦
      have : c (b.ind a trivial) a = 1 :=
        Subtype.ext (b.eventuallyEq_one a trivial).self_of_nhds
      le_top.antisymm (this.symm.trans_le (end_ _ a))
  exact ⟨_, this ▸ hu.2⟩

private theorem swap (hp : IsCoveringMap p) (l : A → C(I,X))
    (hl : Continuous (fun z : I × A ↦ p (l z.2 z.1))) :
    Continuous (fun a ↦ l a 1) ↔ Continuous (fun a ↦ l a 0) := by
  have step (r : I → I) (hr : Continuous r)
      (hc : Continuous (fun a ↦ l a (r 0))) : Continuous (fun a ↦ l a (r 1)) :=
    have : Continuous (fun z : I × A ↦ l z.2 (r z.1)) :=
      hp.isLocalHomeomorph.continuous_lift hp.isSeparatedMap
        ⟨_, hl.comp ((hr.comp continuous_fst).prodMk continuous_snd)⟩
        rfl hc (fun _ ↦ (l _).continuous.comp hr)
    this.comp (continuous_const.prodMk continuous_id)
  exact ⟨by simpa using step _ continuous_symm, step id continuous_id⟩

private theorem coverMove (hp : IsCoveringMap p) (hh : Continuous h) :
    ∃ m, Move p (slice h (fun _ ↦ 0)) (slice h (fun _ ↦ 1)) m := by
  classical
  let γ a : Path (h (0,a)) (h (1,a)) :=
    ⟨⟨_,hh.comp (continuous_id.prodMk continuous_const)⟩,rfl,rfl⟩
  let T a := hp.monodromy (.mk (γ a))
  let m (a : A) (x : X) : X :=
    if e : p x = h (0,a) then T a ⟨x,e⟩ else x
  have w (a x) (e) : m a x = (T a ⟨x,e⟩ : X) := _root_.dite_eq_left e
  refine ⟨m,?_,?_⟩
  · intro a
    have tb : Bijective (T a) := hp.monodromy_bijective _
    refine ⟨fun x hx ↦ ?_, fun x hx y hy e ↦ ?_, fun y hy ↦ ?_⟩
    · rw [w _ _ hx]
      exact Subtype.prop _
    · rw [w _ _ hx, w _ _ hy] at e
      exact congrArg Subtype.val (tb.injective (Subtype.ext e))
    · obtain ⟨x,hx⟩ := tb.surjective ⟨y,hy⟩
      exact ⟨x,x.prop,(w _ _ x.prop).trans (congrArg Subtype.val hx)⟩
  · intro S _ a x ha hx
    let l t := hp.liftPath (γ (a t)) (x t) (hx t).symm
    have hl : Continuous (fun z : I × S ↦ p (l z.2 z.1)) :=
      (hh.comp (continuous_fst.prodMk (ha.comp continuous_snd))).congr
        fun z ↦ (congrFun (hp.liftPath_lifts (γ (a z.2)) _ (hx z.2).symm) z.1).symm
    have hz : (fun t ↦ l t 0) = x := funext fun t ↦ hp.liftPath_zero ..
    rw [show (fun t ↦ m (a t) (x t)) = (fun t ↦ l t 1) from funext fun t ↦ w _ _ (hx t),
      swap hp l hl, hz]

end Dold

/-- Invariance of pullback along homotopies from `A`. -/
@[expose] public def HomotopyStable (p : X → Y) (A : Type) [TopologicalSpace A] : Prop :=
  ∀ ⦃h : I × A → Y⦄, Continuous h → ∀ ⦃P : Type⦄ [TopologicalSpace P]
    ⦃a : P → X⦄ ⦃b : P → A⦄, TopPB a b p (fun z ↦ h (0,z)) →
      ∃ a', TopPB a' b p (fun z ↦ h (1,z))

open Dold in
private theorem stable_of_move
    (hyp : ∀ h : I × A → Y, Continuous h →
      ∃ m, Move p (fun z ↦ h (0,z)) (fun z ↦ h (1,z)) m) :
    HomotopyStable p A := by
  intro h hh P _ a b H
  obtain ⟨m,hm⟩ := hyp h hh
  refine ⟨fun u ↦ m (b u) (a u),
    (hm.cont H.continuous_snd H.w).mpr H.continuous_fst,
    H.continuous_snd,H.continuous_right,hh.comp (continuous_const.prodMk continuous_id),
    fun u ↦ (hm.bij _).mapsTo (H.w u),?_,?_,?_⟩
  · intro x y e
    obtain ⟨x,hx,rfl⟩ := (hm.bij y).surjOn e
    obtain ⟨u,rfl,rfl⟩ := H.exists_lift x y hx
    exact ⟨u,rfl,rfl⟩
  · intro u v e w
    exact H.ext ((hm.bij _).injOn (H.w u) (by rw [w]; exact H.w v) (by
      simpa [w] using e)) w
  · intro _ _ g e t
    exact H.continuous ((hm.cont t (fun x ↦ H.w (g x))).mp e) t

public theorem IsBundle.homotopyStable [MetrizableSpace A]
    (hp : IsBundle p) : HomotopyStable p A := by
  let := metrizableSpaceMetric A
  exact stable_of_move fun _ ↦ Dold.existsMove hp

public theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.IsCoveringMap.homotopyStable (hp : IsCoveringMap p) :
    HomotopyStable p A :=
  stable_of_move fun _ ↦ Dold.coverMove hp

public theorem HomotopyStable.isProduct_comp [ContractibleSpace Z]
    (hs : HomotopyStable p A) {q : A → Z} (hq : IsProduct q)
    {P : Type} [TopologicalSpace P] {a : P → X} {b : P → A} {f : A → Y}
    (h : TopPB a b p f) : IsProduct (q ∘ b) := by
  obtain ⟨F,_,u,Q⟩ := hq.exists_topPB
  obtain ⟨z,⟨c⟩⟩ := id_nullhomotopic Z
  let i v := Q.lift z v rfl
  have hi : Continuous i := Q.continuous_lift continuous_const continuous_id _
  let H (x : I × A) := Q.lift (c (x.1,q x.2)) (u x.2) rfl
  have hH : Continuous H := Q.continuous_lift
    (c.continuous.comp (continuous_fst.prodMk (Q.continuous_fst.comp continuous_snd)))
    (Q.continuous_snd.comp continuous_snd) _
  have hp0 x : H (0,x) = x := by
    unfold H
    apply Q.ext
    · rw [Q.lift_fst]; simp
    · rw [Q.lift_snd]
  have hp1 x : H (1,x) = i (u x) := by simp [H,i]
  have start : TopPB a b p (fun x ↦ (f ∘ H) (0,x)) := by simpa [hp0]
  obtain ⟨a',h'⟩ := hs (h.continuous_bottom.comp hH) start
  obtain ⟨_,pb,_⟩ := h'.factor
    (TopPB.obj h.continuous_right (h.continuous_bottom.comp hi)) Q.continuous_snd
    (fun x ↦ congrArg f (hp1 x))
  exact .of_topPB (pb.paste_vert Q.flip).flip

public theorem HomotopyStable.isProduct [ContractibleSpace Y]
    (hs : HomotopyStable p Y) (hp : Continuous p) : IsProduct p :=
  hs.isProduct_comp .id (.refl hp)

public theorem IsBundle.isProduct [ContractibleSpace Y] [MetrizableSpace Y]
    (hp : IsBundle p) : IsProduct p :=
  hp.homotopyStable.isProduct hp.continuous

public theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.IsCoveringMap.isProduct [ContractibleSpace Y]
    (hp : IsCoveringMap p) : IsProduct p :=
  hp.homotopyStable.isProduct hp.continuous

variable {q : Y → Z}

private theorem comp [OpenLC Z] (hq : IsBundle q) (hp : Continuous p)
    (hs : ∀ t : Set Y, HomotopyStable p t) : IsBundle (q ∘ p) where
  continuous := hq.continuous.comp hp
  locally z := by
    obtain ⟨u,hu,e⟩ := hq.locally z
    obtain ⟨s,⟨hz,o,c⟩,sub⟩ := (OpenLC.basis z).mem_iff.mp hu
    change s ⊆ u at sub
    exact ⟨s,o.mem_nhds hz,(hs _).isProduct_comp (e.mono hq.continuous sub)
      (.restrictPreimage hp (q ⁻¹' s))⟩

public theorem IsBundle.comp [OpenLC Z] [MetrizableSpace Y]
    (hq : IsBundle q) (hp : IsBundle p) : IsBundle (q ∘ p) :=
  BSD.Plate.comp hq hp.continuous fun _ ↦ hp.homotopyStable

public theorem IsBundle.comp_cover [OpenLC Z]
    (hq : IsBundle q) (hp : IsCoveringMap p) : IsBundle (q ∘ p) :=
  BSD.Plate.comp hq hp.continuous fun _ ↦ hp.homotopyStable

public theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.IsCoveringMap.comp_openLC [OpenLC Z]
    (hq : IsCoveringMap q) (hp : IsCoveringMap p) : IsCoveringMap (q ∘ p) :=
  (hq.isBundle.comp_cover hp).isCoveringMap fun z ↦
    have d : IsDiscrete (q ⁻¹' {z}) := ⟨(hq z).1⟩
    (d.preimage' hp.continuous.continuousOn (fun y ↦ ⟨(hp y).1⟩)).to_subtype

public theorem IsFiniteCover.comp [OpenLC Z]
    (hq : IsFiniteCover q) (hp : IsFiniteCover p) : IsFiniteCover (q ∘ p) :=
  ⟨hq.isCoveringMap.comp_openLC hp.isCoveringMap, fun z ↦
    (hq.finite z).preimage' (fun _ _ ↦ hp.finite _)⟩

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
