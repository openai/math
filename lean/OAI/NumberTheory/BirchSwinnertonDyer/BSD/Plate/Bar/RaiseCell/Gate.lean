module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.Deformation.Deformation

/-!
Smoothness for iterated face suspension.

Suspend the graph of z : B → X. If z is smooth over a, then
the map (X coordinate, time) on the suspension is smooth over
this locus too. Tangent argument over stalk rings, in the spirit
of Family.smooth.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell
open CategoryTheory Common AlgebraicGeometry
open Resolve Resolve.Deformation QP

variable {k : Type} [Field k] {X B D : QP k}
  {R S : Type} [CommRing R] [CommRing S] {f : k →+* R}
  {a : QP.trivial k ⟶ X} {z : B ⟶ X}

/-- Smooth above a. -/
def Gate (a : QP.trivial k ⟶ X) (z : B ⟶ X) : Prop :=
  ∀ q, im z.hom q ∈ Set.range (im a.hom) → q ∈ z.hom.scheme.left.smoothLocus

lemma locus_open (z : B ⟶ X) :
    ∃ (U : Sch k) (j : U ⟶ B.space), Op j ∧
      Set.range (im j) = z.hom.scheme.left.smoothLocus ∧
      Smooth (j ≫ z.hom).scheme.left := by
  obtain ⟨U,j,h,e⟩ := exists_op z.hom.scheme.left.smoothLocus.isOpen
  refine ⟨_, _, h, e, ?_⟩
  rw [Sch.scheme_comp, Over.comp_left, ← Scheme.Hom.smoothLocus_eq_top_iff,
    ← Scheme.Hom.preimage_smoothLocus_eq]
  exact top_unique (fun x _ => e.subset (Set.mem_range_self x))

lemma Gate.tangent (h : Gate a z) [IsLocalRing R]
    (b : B.space.pt f) (ha : X.space.support (z.hom.app f b) ∈ Set.range (im a.hom)) :
    Function.Surjective (z.hom.tangent b) := by
  rw [Sch.support_app] at ha
  obtain ⟨U,j,_,e,_⟩ := locus_open z
  have : (Sch.OpenSub.ofHom j).contains b := by
    rw [Sch.OpenSub.contains_local, Sch.OpenSub.opens_ofHom]
    exact e.symm.subset (h _ ha)
  obtain ⟨b,rfl⟩ := this
  exact Function.Surjective.of_comp (g := j.tangent b) (GeoOps.surjective_tangent (j ≫ z.hom) b)

abbrev wall (z : B ⟶ X) := prodLift (𝟙 B) z

variable {I : Idl (B.prod X).space}

lemma through (d : Defines I (wall z).hom)
    (b : B.space.pt f) (x : X.space.pt f)
    (r : R →+* S) {g : k →+* S} (e : r.comp f = g) :
    I.val (f := f) (b,x) ≤ RingHom.ker r ↔
      z.hom.app g (B.space.map r e b) = X.space.map r e x := by
  rw [← Ideal.map_eq_bot_iff_le_ker, I.nat _ r e, ← d.range]
  change ((_,_) ∈ Set.range _) ↔ _
  constructor
  · rintro ⟨y,hy⟩
    rw [← show y = B.space.map r e b from congrArg Prod.fst hy]
    exact congrArg Prod.snd hy
  · exact fun h => ⟨_,Prod.ext rfl h⟩

open SplitSq

lemma dual_ker (T : R) (r : R →+* S)
    (ker : RingHom.ker r = Ideal.span {T}) :
    RingHom.ker (DualNum.map r) ≤ Ideal.span {incl R R T} := by
  rintro ⟨x,y⟩ h
  have hx : x ∈ RingHom.ker r := congrArg TrivSqZeroExt.fst (RingHom.mem_ker.mp h)
  have hy : y ∈ RingHom.ker r := congrArg TrivSqZeroExt.snd (RingHom.mem_ker.mp h)
  rw [ker,Ideal.mem_span_singleton] at hx hy
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  rw [Ideal.mem_span_singleton]
  exact ⟨⟨x,y⟩, by ext <;> simp [incl_apply]⟩

lemma tangent_lift {X : Sch k} [Smooth X.scheme.hom]
    (r : R →+* S) (hr : Function.Surjective r)
    {x : X.pt f} {y : X.pt (r.comp f)} (e : X.map r rfl x = y) :
    Function.Surjective (X.tangentMap r rfl e) :=
  X.surjective_split_map r rfl e r.toSemilinearMap hr

/-- Prescribe horizontal motion mod a graph equation. -/
lemma slide (h : Gate a z) (d : Defines I (wall z).hom)
    [IsLocalRing R] (b : B.space.pt f) (x : X.space.pt f)
    (T : R) (le : I.val (f := f) (b,x) ≤ Ideal.span {T})
    (ha : X.space.support x ∈ Set.range (im a.hom))
    (v : X.space.Tangent x) :
    ∃ w : B.space.Tangent b,
      I.val (f := (incl R R).comp f) (w.val,v.val) ≤ Ideal.span {incl R R T} := by
  by_cases e : IsUnit T
  · refine ⟨0, ?_⟩
    rw [Ideal.span_singleton_eq_top.mpr (e.map _)]
    exact le_top
  let r := Ideal.Quotient.mk (Ideal.span {T})
  let g := r.comp f
  have : Nontrivial (R ⧸ Ideal.span {T}) :=
    Ideal.Quotient.nontrivial_iff.mpr (mt Ideal.span_singleton_eq_top.mp e)
  have := IsLocalHom.of_surjective r Ideal.Quotient.mk_surjective
  have := IsLocalRing.of_surjective r Ideal.Quotient.mk_surjective
  have he : z.hom.app g (B.space.map r rfl b) = X.space.map r rfl x :=
    (through d b x r rfl).mp (le.trans_eq Ideal.mk_ker.symm)
  obtain ⟨u,hu⟩ := h.tangent (B.space.map r rfl b) (by rw [he,Sch.support_map]; exact ha)
    (X.space.tangentMap r rfl he.symm v)
  obtain ⟨w,rfl⟩ := tangent_lift r Ideal.Quotient.mk_surjective rfl u
  refine ⟨w, le_trans ?_ (dual_ker T r Ideal.mk_ker)⟩
  exact (through d _ _ _ (map_comp rfl r.toSemilinearMap)).mpr
    (congrArg Sch.Split.val hu)

variable {c : D ⟶ B} {y : D ⟶ X} {t : D ⟶ ga k}

lemma vertical (h : Gate a z) (d : Defines I (wall z).hom)
    (H : Family I (prodLift c y) t)
    [IsLocalRing R] (s : D.space.pt f)
    (le : I.val ((prodLift c y).hom.app f s) ≤ Ideal.span {(t.hom.app f s : R)})
    (reg : IsRegular (t.hom.app f s : R))
    (ha : X.space.support (y.hom.app f s) ∈ Set.range (im a.hom))
    (v : X.space.Tangent (y.hom.app f s)) :
    ∃ w : D.space.Tangent s, y.hom.tangent s w = v ∧ t.hom.tangent s w = 0 := by
  obtain ⟨w,hw⟩ := slide h d (c.hom.app f s) _ _ le ha v
  obtain ⟨u,⟨e,g⟩,-⟩ := H.point _ _ hw (LocalBlow.dual_regular _ reg)
  have : D.space.map (g := f) (proj R R) rfl u = s := by
    apply (H.point _ _ le reg).unique _ ⟨rfl,rfl⟩
    constructor
    · rw [Sch.NatHom.naturality, e]
      exact Prod.ext w.reduce v.reduce
    · rw [Sch.NatHom.naturality, g]
      rfl
  exact ⟨⟨u,this⟩, Sch.Split.ext (congrArg Prod.snd e), Sch.Split.ext g⟩

/-- Surjectivity of tangent onto the two coordinates. -/
lemma along (h : Gate a z) (d : Defines I (wall z).hom)
    (H : Family I (prodLift c y) t)
    (q : D.space.scheme.left) (ha : im y.hom q ∈ Set.range (im a.hom)) :
    Function.Surjective ((prodLift y t).hom.tangent (D.space.localPt q)) := by
  let s := D.space.localPt q
  let x := (prodLift y t).hom.app _ s
  let T : D.space.stalk q := x.2
  have e : ((time k).pull t.hom).st q = Ideal.span {T} := time_val _
  have := H.smooth (d.smooth.mp B.smooth)
  intro v
  let v₁ := (prodFst _ _).hom.tangent x v
  let v₂ := (prodSnd _ _).hom.tangent x v
  obtain ⟨u,hu⟩ := GeoOps.surjective_tangent t.hom s v₂
  obtain ⟨w,wy,wt⟩ := vertical h d H s ((H.le q).trans_eq e)
    ((H.cart q).reg e.le)
    (by unfold s; rw [Sch.support_app, Sch.support_localPt]; exact ha)
    (v₁ - y.hom.tangent s u)
  have h₁ : y.hom.tangent s (w+u) = v₁ := by rw [map_add,wy,sub_add_cancel]
  have h₂ : t.hom.tangent s (w+u) = v₂ := by rw [map_add,wt,zero_add,hu]
  exact ⟨w+u, Sch.Split.ext (Prod.ext (congrArg Sch.Split.val h₁) (congrArg Sch.Split.val h₂))⟩

open IsLocalRing in
lemma by_stalk (z : B ⟶ X) (q : B.space.scheme.left)
    (h : Function.Surjective (z.hom.tangent (B.space.localPt q))) :
    q ∈ z.hom.scheme.left.smoothLocus := by
  let r := residue (B.space.stalk q)
  let b := B.space.localPt q
  have eq : B.space.support (B.space.map r rfl b) = q :=
    (Sch.support_map ..).trans (B.space.support_localPt q)
  have : B.space.support (B.space.map r rfl b) ∈ z.hom.scheme.left.smoothLocus := by
    apply z.hom.mem_smoothLocus
    intro v
    obtain ⟨v,rfl⟩ := tangent_lift r residue_surjective (z.hom.naturality r rfl b).symm v
    obtain ⟨w,rfl⟩ := h v
    exact ⟨B.space.tangentMap r rfl rfl w, z.hom.tangentTo_map ..⟩
  exact eq ▸ this

lemma gate_step (h : Gate a z) (d : Defines I (wall z).hom)
    (H : Family I (prodLift c y) t) :
    Gate a y := by
  intro q hq
  apply by_stalk
  exact (GeoOps.surjective_tangent (prodFst X (ga k)).hom _).comp (along h d H q hq)

lemma pb_smooth (z : B ⟶ X) {W V : Sch k}
    {p : W ⟶ B.space} {q : W ⟶ V} {r : V ⟶ X.space}
    (pb : Sch.PtPullback p q z.hom r)
    (h : ∀ u, im p u ∈ z.hom.scheme.left.smoothLocus) :
    Smooth q.scheme.left := by
  obtain ⟨U,j,_,e,_⟩ := locus_open z
  obtain ⟨p,rfl⟩ := lift_op j (fun u => e.symm.subset (h u))
  have : Sch.PtPullback p q (j ≫ z.hom) r := by
    refine ⟨by rw [← Category.assoc,pb.w], fun f g => pb.ext (congrArg (j.app _) f) g,
      fun b v w => ?_⟩
    obtain ⟨x,f,g⟩ := pb.lift (j.app _ b) v w
    exact ⟨x,Sch.mono_iff_app j |>.mp ((Sch.mono_scheme_iff j).mp inferInstance) _ f,g⟩
  exact MorphismProperty.of_isPullback (P := @Smooth) this.scheme ‹_›

lemma above {W : Sch k} {p : W ⟶ B.space} {q : W ⟶ (QP.trivial k).space}
    (pb : Sch.PtPullback p q z.hom a.hom) (u) :
    im z.hom (im p u) ∈ Set.range (im a.hom) := by
  rw [← im_comp, pb.w, im_comp]
  exact Set.mem_range_self _

lemma Gate.fiber (h : Gate a z) : FiberSmooth z a := by
  have pb := Sch.fiberSquare z.hom a.hom
  have := pb_smooth z pb (fun u => h _ (above pb u))
  unfold FiberSmooth
  rw [← Over.w (Sch.fiberSnd z.hom a.hom).scheme]
  infer_instance

lemma fiber_time (h : Gate a z) (d : Defines I (wall z).hom)
    (H : Family I (prodLift c y) t)
    {W : QP k} {p : W ⟶ D} (pb : PB p W.toTrivial y a) :
    Smooth (p ≫ t).hom.scheme.left := by
  let r := prodLift ((ga k).toTrivial ≫ a) (𝟙 _)
  have sq : PB p (p ≫ t) (prodLift y t) r := by
    refine ⟨congrArg Hom.hom (prod_ext (show p ≫ y = W.toTrivial ≫ a from PB.comm pb) rfl),
      fun e _ => pb.ext e rfl, fun s v e => ?_⟩
    obtain ⟨w,rfl,-⟩ := pb.lift s () (congrArg Prod.fst e)
    exact ⟨w,rfl,congrArg Prod.snd e⟩
  exact pb_smooth _ sq (fun u => by_stalk _ _ (along h d H _ (above pb u)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell
