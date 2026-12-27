module
import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Edge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Normalize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Statements
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.CompactPrincipal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Excision
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Atlas.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Low

/-!
# Low rows, Laurent cochains

Moving between actual pencils and arrows from constants into
terms in degree zero in the pro-complexes. Reading the differential on all
roads. Criterion for a Laurent edge cochain to be meromorphic by
tests on these roads.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P4 Raw _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

/-! ## Criterion -/

open Stars.FaceLimit in
private theorem edge_lift
    {ι G : Type} [Group G] [LinearOrder ι] {p : Aster ι G → Prop}
    {D : Type*} [Category* D] [Preadditive D] [HasFiniteBiproducts D]
    {X Y : Subtype p ⥤ D} (F : FaceLimit X) (H : FaceLimit Y)
    {J : Finset ι} {U : D} (f : F.low J ⟶ H.low J)
    (η : ∀ a, X.obj a ⟶ Y.obj a)
    (natural : ∀ {a b} (g : a ⟶ b), X.map g ≫ η b = η a ≫ Y.map g)
    (mono : ∀ a, Mono (η a))
    (pres : ∀ a, F.Preserves H a a f (η a))
    (x : U ⟶ (H.low J).X 1)
    (test : ∀ i j : J, i ≠ j → ∀ (a : Subtype p),
      a.val.face = {i.val,j.val} → a.val.root = i.val →
        ∀ hi hj, ∃ y, y ≫ η a = x ≫ H.side a j i hj hi) :
    ∃ y, y ≫ f.f 1 = x := by
  have lift (s : Faces J) (c : (s.val.card : ℤ) + -1 = 1) :
      ∃ y : U ⟶ F.diagram.obj s.val, ∀ (a : Subtype p) (ha : a.val.face = s.val),
        (y ≫ F.proj a ha.ge) ≫ η a = x ≫ H.leg 1 s a ha.ge := by
    have localLift (a : Subtype p) (ha : a.val.face = s.val) :
        ∃ z, z ≫ η a = x ≫ H.leg 1 s a ha.ge := by
      obtain ⟨i,j,h,rfl⟩ := pair_surj s (by omega)
      change a.val.face = {i.val,j.val} at ha
      have hi : i.val ∈ a.val.face := by simp [ha]
      have hj : j.val ∈ a.val.face := by simp [ha]
      rw [← H.side_of_gt a h hi hj]
      have root := a.val.root_mem
      rw [ha, Finset.mem_insert, Finset.mem_singleton] at root
      rcases root with r | r
      · obtain ⟨z,hz⟩ := test i j h.ne' a ha r hi hj
        exact ⟨-z,by rw [Preadditive.neg_comp,hz,H.side_swap a i j,Preadditive.comp_neg]⟩
      · exact test j i h.ne a (ha.trans (Finset.pair_comm ..)) r hj hi
    choose z hz using localLift
    obtain ⟨y,hy⟩ := F.liftExists z (by
      intro a b g ha hb
      rw [← cancel_mono (η b), Category.assoc,natural,hz, ← Category.assoc,hz,
        Category.assoc,H.leg_map])
    exact ⟨y, fun a ha => by rw [hy a ha,hz]⟩
  choose y hy using lift
  refine ⟨faceCochain.lift _ _ _ _ y, faceCochain.π_ext _ _ _ (fun s c =>
    H.hom_ext fun a ha => ?_)⟩
  rw [Category.assoc, ← leg, Category.assoc, pres a _ s ha.ge, ← Category.assoc, leg,
    ← Category.assoc, faceCochain.lift_π _ _ _ _ _ _ c, hy s c a ha,Category.assoc,leg]

variable {C : Context} {U V : Actual C}

/-- Constant embedding. -/
abbrev K : Actual C ⥤ Book C := Pro.const

section Pack

variable {I : Type} {X : I → Actual C} {Z : Book C}
variable (p : Parts (fun i => K.obj (X i)) Z)

/-- Package a tuple. -/
def pack (x : ∀ i, U ⟶ X i) : K.obj U ⟶ Z :=
  p.lift (fun i => K.map (x i))

@[reassoc] lemma pack_π (x : ∀ i, U ⟶ X i) (i) :
    pack p x ≫ p.π i = K.map (x i) := p.lift_π _ i

lemma pack_injective : Function.Injective (pack p (U := U)) := by
  intro x y h
  funext i
  apply K.map_injective
  rw [← pack_π p x,← pack_π p y,h]

lemma pack_surjective : Function.Surjective (pack p (U := U)) := by
  intro z
  exact ⟨fun i => K.preimage (z ≫ p.π i),
    p.π_ext (fun i => by rw [pack_π,K.map_preimage])⟩

lemma pack_pre (x : ∀ i, U ⟶ X i) (g : V ⟶ U) :
    K.map g ≫ pack p x = pack p (fun i => g ≫ x i) :=
  p.π_ext fun i => by rw [Category.assoc,pack_π,pack_π,K.map_comp]

lemma pack_sub (x y : ∀ i, U ⟶ X i) :
    pack p (x - y) = pack p x - pack p y :=
  p.π_ext fun i => by rw [Preadditive.sub_comp,pack_π,pack_π,pack_π,Pi.sub_apply,K.map_sub]

end Pack

namespace Trial
variable (T : Trial C) (M : T.Rep) (v : Place ℚ)

abbrev J := T.B.J

abbrev Mer := T.atlas.mero T.D T.J M

abbrev Row := T.atlas.laurent T.D T.J M v

abbrev jump : T.Mer M ⟶ T.Row M v :=
  T.atlas.locAt T.D T.J M v

abbrev grid := (T.atlas.M M).limit T.D

abbrev strip := (((T.atlas.L M v).fold T.D).narrowTo (Node.toLaur T.S v)).limit

lemma jump_respects (a : T.Arc) :
    (T.grid M).Preserves (T.strip M v) a a (T.jump M v) (K.map (T.loc M a v)) := by
  refine (T.grid M).preserves_map (T.strip M v) a a
    ((T.atlas.locRoute M v).faceMap T.D) _ ?_
  rw [← T.loc_route]
  exact fun s h _ => (T.atlas.locRoute M v).faceMap_proj T.D s a h

abbrev gridParts : Parts (fun i => K.obj (T.G M (T.pt i))) ((T.Mer M).X 0) :=
  (T.grid M).vertParts T.J (fun i => (T.pt i).property)

abbrev rowParts : Parts (fun i => K.obj (T.L M (T.pt i) v)) ((T.Row M v).X 0) :=
  (T.strip M v).vertParts T.J (fun i => (T.pt i).property)

abbrev drawG (x : T.Note M U) := pack (T.gridParts M) x
abbrev draw (x : T.Pencil M v U) := pack (T.rowParts M v) x

lemma draw_bijective : Function.Bijective (T.draw M v (U := U)) :=
  ⟨pack_injective _,pack_surjective _⟩

lemma drawG_surjective : Function.Surjective (T.drawG M (U := U)) := pack_surjective _

lemma draw_pre (x : T.Pencil M v U) (g : V ⟶ U) :
    K.map g ≫ T.draw M v x = T.draw M v (fun i => g ≫ x i) := pack_pre ..

lemma draw_sub (x y : T.Pencil M v U) :
    T.draw M v (x - y) = T.draw M v x - T.draw M v y := pack_sub ..

lemma draw_zero : T.draw M v (U := U) 0 = 0 := by
  simpa only [sub_self] using T.draw_sub M v (U := U) 0 0

@[reassoc] lemma jump_vert (i : T.I) :
    (T.jump M v).f 0 ≫ (T.rowParts M v).π i =
      (T.gridParts M).π i ≫ K.map (T.loc M (T.pt i) v) :=
  (T.jump_respects M v (T.pt i)).vert i (Finset.mem_singleton_self _)
    (Finset.mem_singleton_self _)

@[reassoc] lemma drawG_jump (x : T.Note M U) :
    T.drawG M x ≫ (T.jump M v).f 0 = T.draw M v (T.writeN M v x) := by
  refine (T.rowParts M v).π_ext fun i => ?_
  rw [Category.assoc,jump_vert,drawG,pack_π_assoc,draw,pack_π,writeN,K.map_comp]

lemma filled_iff (x : T.Pencil M v U) :
    T.Filled M v x ↔ ∃ y, y ≫ (T.jump M v).f 0 = T.draw M v x := by
  constructor
  · rintro ⟨y,rfl⟩; exact ⟨_,T.drawG_jump M v y⟩
  · rintro ⟨y,h⟩
    obtain ⟨z,rfl⟩ := T.drawG_surjective M y
    rw [drawG_jump] at h
    exact ⟨z,(T.draw_bijective M v).1 h⟩

variable {M} {N : T.Rep}

abbrev rowMap (f : M ⟶ N) : T.Row M v ⟶ T.Row N v :=
  (T.atlas.laurentFunctor T.D T.J v).map f

private lemma row_respects (a : T.Arc) (f : M ⟶ N) :
    (T.strip M v).Preserves (T.strip N v) a a (T.rowMap v f) (K.map (T.mapL a v f)) := by
  refine (T.strip M v).preserves_map (T.strip N v) a a
    ((T.atlas.coeffL v f).faceMap T.D) _ ?_
  rw [← T.Lsys_map]
  exact fun s h _ => (T.atlas.coeffL v f).faceMap_proj T.D s (T.chart a v) h

@[reassoc] lemma row_vert (f : M ⟶ N) (i : T.I) :
    (T.rowMap v f).f 0 ≫ (T.rowParts N v).π i =
      (T.rowParts M v).π i ≫ K.map (T.mapL (T.pt i) v f) :=
  (T.row_respects v (T.pt i) f).vert i (Finset.mem_singleton_self _)
    (Finset.mem_singleton_self _)

@[reassoc] lemma draw_map (f : M ⟶ N) (x : T.Pencil M v U) :
    T.draw M v x ≫ (T.rowMap v f).f 0 = T.draw N v (T.pencilMap v f x) := by
  refine (T.rowParts N v).π_ext fun i => ?_
  unfold draw
  rw [Category.assoc,row_vert,pack_π_assoc,pack_π,pencilMap,K.map_comp]

variable (M)

/-! ## Edge cochains -/

abbrev edgeG (e : T.E) : (T.Mer M).X 1 ⟶ K.obj (T.G M e.a) :=
  (T.grid M).side e.a e.lf e.rt e.lf_mem e.rt_mem

abbrev edge (e : T.E) : (T.Row M v).X 1 ⟶ K.obj (T.L M e.a v) :=
  (T.strip M v).side e.a e.lf e.rt e.lf_mem e.rt_mem

@[reassoc] lemma jump_edge (e : T.E) :
    (T.jump M v).f 1 ≫ T.edge M v e =
      T.edgeG M e ≫ K.map (T.loc M e.a v) :=
  (T.jump_respects M v e.a).side _ _ e.lf_mem e.rt_mem e.lf_mem e.rt_mem

variable {M} in
@[reassoc] lemma row_edge (f : M ⟶ N) (e : T.E) :
    (T.rowMap v f).f 1 ≫ T.edge N v e = T.edge M v e ≫ K.map (T.mapL e.a v f) :=
  (T.row_respects v e.a f).side _ _ e.lf_mem e.rt_mem e.lf_mem e.rt_mem

private abbrev edgeV (a : T.Arc) (i : T.I) (hi : i.val ∈ a.val.face) :
    (T.Row M v).X 0 ⟶ K.obj (T.L M a v) :=
  (T.strip M v).vert a i hi

private lemma draw_vertex (x : T.Pencil M v U) (a : T.Arc)
    (i : T.I) (hi : i.val ∈ a.val.face) :
    T.draw M v x ≫ T.edgeV M v a i hi =
      K.map (x i ≫ T.moveL M v (single_le hi)) := by
  rw [edgeV,FaceLimit.vert_eq _ _ _ _ (T.pt i).property,K.map_comp]
  exact (Category.assoc ..).symm.trans
    (congrArg (· ≫ _) (pack_π (T.rowParts M v) x i))

lemma draw_edge (x : T.Pencil M v U) (e : T.E) :
    T.draw M v x ≫ (T.Row M v).d 0 1 ≫ T.edge M v e = K.map (T.diff M v x e) := by
  have d : (T.Row M v).d 0 1 ≫ T.edge M v e =
      T.edgeV M v e.a _ e.rt_mem - T.edgeV M v e.a _ e.lf_mem :=
    (T.strip M v).d_side _ _ _ _ _
  rw [d,Preadditive.comp_sub,draw_vertex,draw_vertex,diff,K.map_sub]

lemma diff_lifts (x : T.Pencil M v U)
    (h : ∀ e, ∃ y, y ≫ T.loc M e.a v = T.diff M v x e) :
    ∃ z, z ≫ (T.jump M v).f 1 = T.draw M v x ≫ (T.Row M v).d 0 1 := by
  refine edge_lift (T.grid M) (T.strip M v) _ (fun a => K.map (T.loc M a v))
    ?_ (fun a => inferInstanceAs (Mono (K.map (T.loc M a v))))
    (T.jump_respects M v) _ ?_
  · intro a b g
    have le : a ≤ b := leOfHom g
    change K.map (T.moveG M le) ≫ _ = _ ≫ K.map (T.moveL M v le)
    rw [← K.map_comp, ← K.map_comp,T.move_loc]
  · intro i j ne a ha rt hi hj
    let e := Road.ofPair i j ne a ha rt
    obtain ⟨y,hy⟩ := h e
    refine ⟨K.map y,?_⟩
    change K.map y ≫ K.map (T.loc M e.a v) = _ ≫ T.edge M v e
    rw [← K.map_comp,hy,Category.assoc,draw_edge]

/-! ## Simultaneous columns -/

abbrev Region := ↥T.region
abbrev high : T.Region := ⟨_,T.arch_mem⟩

abbrev Array := T.atlas.places T.D T.J M
abbrev spread : T.Mer M ⟶ T.Array M := T.atlas.loc T.D T.J M
abbrev tiles : Parts (fun w : T.Region => T.Row M w) (T.Array M) :=
  T.atlas.placesParts T.D T.J M

@[reassoc] lemma spread_tile (w) : T.spread M ≫ (T.tiles M).π w = T.jump M w :=
  T.atlas.loc_π ..

lemma spread_tile_f (w) (k) :
    (T.spread M).f k ≫ ((T.tiles M).π w).f k = (T.jump M w).f k :=
  congrArg (fun a => a.f k) (T.spread_tile M w)

def Records (z : K.obj U ⟶ (T.Array M).X 0) (x : T.Tuple M U) : Prop :=
  ∀ w : T.Region, z ≫ ((T.tiles M).π w).f 0 = T.draw M w (x w)

lemma records (z : K.obj U ⟶ (T.Array M).X 0) : ∃ x, T.Records M z x := by
  choose x hx using fun w : T.Region => (T.draw_bijective M w).2 (z ≫ ((T.tiles M).π w).f 0)
  exact ⟨x,fun w => (hx w).symm⟩

lemma trim (z : K.obj U ⟶ (T.Array M).X 0) :
    ∃ y x, T.Records M (z - y ≫ (T.spread M).f 0) x ∧ ∀ w : T.Region, T.Near M w (x w) := by
  obtain ⟨x,h⟩ := T.records M z
  obtain ⟨y,n⟩ := T.normalize M x
  refine ⟨T.drawG M y,x - T.tuple M y,?_,n⟩
  intro w
  rw [Preadditive.sub_comp,h,Category.assoc,spread_tile_f,drawG_jump,Pi.sub_apply,draw_sub]

lemma mono_jump (v : Place ℚ) : Mono (T.jump M v) :=
  Route.mono_complexMap (Route.mono_faceMap (rational.mono_locRoute ..)) _

abbrev Top := cokernel (T.jump M arch)
abbrev classOf : T.Row M arch ⟶ T.Top M := cokernel.π _

lemma ses_class : IsSES (T.jump M arch) (T.classOf M) :=
  letI := T.mono_jump M arch
  .cokernel _


/-! ## Pencil class -/

variable {M}

abbrev signal (x : T.Pencil M arch U) : K.obj U ⟶ (T.Top M).X 0 :=
  T.draw M arch x ≫ (T.classOf M).f 0

lemma signal_zero (x : T.Pencil M arch U) :
    T.signal x = 0 ↔ T.Filled M arch x := by
  rw [filled_iff]
  have e := (T.ses_class M).f 0
  refine ⟨fun h => ⟨_, e.lift_f _ h⟩,?_⟩
  rintro ⟨_,h⟩
  rw [signal, ← h,Category.assoc,e.zero,comp_zero]

lemma signal_pre (x : T.Pencil M arch U) (g : V ⟶ U) :
    K.map g ≫ T.signal x = T.signal (fun i => g ≫ x i) := by
  rw [signal, ← Category.assoc,draw_pre]


open _root_.CochainComplex CochainComplex

abbrev ArchGroup (T : Trial C) (M : T.Rep) :=
  (mappingFiber (T.jump M arch)).homology 1

lemma ge_top : (T.Top M).IsStrictlyGE 0 := by
  rw [isStrictlyGE_iff]
  intro i hi
  have := ((T.ses_class M).f i).epi
  refine IsZero.of_epi ((T.classOf M).f i) ?_
  rw [IsZero.iff_id_eq_zero]
  refine faceCochain.π_ext _ _ _ (fun s h => ?_)
  have := Finset.card_pos.mpr s.prop.2
  omega

/-- If all meromorphic lifting tests pass, the tuple gives a
class in $H^0(Q)$. Returned here as a map $s$ in actuals; its
kernel gives meromorphic vertices. -/
lemma metered (hp : FinLen (T.ArchGroup M)) (x : T.Pencil M arch U)
    (h : ∀ e, ∃ y, y ≫ T.loc M e.a arch = T.diff M arch x e) :
    ∃ (H : Actual C) (s : U ⟶ H),
      elen H = plen (T.ArchGroup M) ∧ T.Filled M arch (fun i => kernel.ι s ≫ x i) := by
  have cycle : T.signal x ≫ (T.Top M).d 0 1 = 0 := by
    obtain ⟨_,hy⟩ := T.diff_lifts _ _ x h
    rw [signal,Category.assoc,(T.classOf M).comm, ← Category.assoc, ← hy,
      Category.assoc,((T.ses_class M).f 1).zero,comp_zero]
  have := T.ge_top (M := M)
  let c := (T.Top M).classOf 0 (T.signal x) cycle
  let i := asIso (principalArrow (T.ses_class M) 0 1 rfl)
  obtain ⟨H,⟨e⟩⟩ := hp.admitsLen
  obtain ⟨s,hs⟩ := K.map_surjective (c ≫ i.inv ≫ e.inv)
  refine ⟨H,s,(plen_const _).symm.trans (plen_iso e),?_⟩
  have hc : K.map (kernel.ι s) ≫ c = 0 := by
    rw [← cancel_mono (i.inv ≫ e.inv),Category.assoc,← hs,
      ← K.map_comp,kernel.condition,K.map_zero,zero_comp]
  rw [← signal_zero, ← signal_pre, ← (T.Top M).classOf_lowerι 0 _ cycle,
    ← Category.assoc,hc,zero_comp]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial
