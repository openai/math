module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Coordinates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BasicOpen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.TangentEtale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DoubleGeo

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.PoGeo

open Common CategoryTheory AlgebraicGeometry

variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}
variable {X Y : Sch R}
variable {k : Type} [Field k] {a : R →+* k}

/-- There exists an open neighborhood smooth of relative dimension d. -/
def Fresh (d : ℕ) {X : Sch R} (x : X.pt a) : Prop :=
  ∃ (U : Sch R) (j : U ⟶ X), IsOpenImmersion j.scheme.left ∧
    SmoothOfRelativeDimension d U.scheme.hom ∧ x ∈ Set.range (j.app a)

theorem smooth_of_fresh (h : ∀ {k : Type} [Field k] {a : R →+* k}
    (x : X.pt a), Fresh d x) : SmoothOfRelativeDimension d X.scheme.hom := by
  apply Sch.prop_of_charts (@SmoothOfRelativeDimension d)
  intro k _ a x
  obtain ⟨U,j,hj,hU,y,rfl⟩ := h x
  obtain ⟨c,hc⟩ := U.exists_affChart_contains y
  refine ⟨⟨_,c.a,j.app _ c.pt,by rw [Sch.probe_app]; infer_instance⟩,?_,?_⟩
  · rw [Sch.AffChart.contains_iff, Sch.support_app]
    obtain ⟨p,hp⟩ := (c.contains_iff _).mp hc
    exact ⟨p,by change X.probe (j.app _ c.pt) _ = _; rw [Sch.probe_app,Scheme.Hom.comp_apply,hp]⟩
  · change SmoothOfRelativeDimension d (X.probe (j.app _ c.pt) ≫ _)
    rw [Sch.probe_app,Category.assoc,Over.w]
    exact IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension d) hU _

theorem Fresh.push {x : X.pt a} (hx : Fresh d x) (i : X ⟶ Y)
    [IsOpenImmersion i.scheme.left] : Fresh d (i.app a x) := by
  obtain ⟨U,j,hj,hU,u,rfl⟩ := hx
  exact ⟨U,j ≫ i,by rw [Sch.scheme_comp,Over.comp_left]; infer_instance,hU,u,rfl⟩

theorem Fresh.pull {x : X.pt a} (i : X ⟶ Y) [IsOpenImmersion i.scheme.left]
    (hx : Fresh d (i.app a x)) : Fresh d x := by
  obtain ⟨U,j,hj,hU,u,hu⟩ := hx
  have hb := (Sch.fiberSquare i j).scheme
  refine ⟨_,Sch.fiberFst i j,MorphismProperty.of_isPullback hb.flip hj,?_,⟨(x,u),hu.symm⟩,rfl⟩
  have : IsOpenImmersion (Sch.fiberSnd i j).scheme.left :=
    MorphismProperty.of_isPullback hb (inferInstanceAs (IsOpenImmersion i.scheme.left))
  rw [← Over.w (Sch.fiberSnd i j).scheme]
  exact IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension d) hU _

namespace Wall

open MvPolynomial

theorem evaluate {T ι : Type} [CommRing T] {a : R →+* S} {b : R →+* T}
    (p : MvPolynomial ι R) (x : ι → S) (f : S →+* T) (h : f.comp a = b) :
    f (eval₂ a x p) = eval₂ b (fun i => f (x i)) p := by
  subst b
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add p q hp hq => rw [eval₂_add,eval₂_add,map_add,hp,hq]
  | mul_X p i hp => simp [hp]

theorem dual {ι : Type} [Fintype ι] {a : R →+* S}
    (p : MvPolynomial ι R) (x : ι → S) (v : ι → TrivSqZeroExt S S)
    (h : ∀ i, (v i).fst = x i) :
    eval₂ ((SplitSq.incl S S).comp a) v p =
      ⟨eval₂ a x p, ∑ i, eval₂ a x (pderiv i p) * (v i).snd⟩ := by
  classical
  induction p using MvPolynomial.induction_on with
  | C => simp [SplitSq.incl_apply]
  | add p q hp hq => rw [eval₂_add,hp,hq]; ext <;> simp [add_mul,Finset.sum_add_distrib]
  | mul_X p j hp =>
      rw [eval₂_mul,hp,eval₂_X]
      ext
      · simp [h]
      · simp [h,add_mul,Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [hij.symm]
          · simp
        · rw [mul_comm, Finset.mul_sum]
          simp only [mul_assoc]

/-- Affine ambient. Index by `Fin` to give concrete partial directions. -/
abbrev box (R : Type) [CommRing R] (n : ℕ) := Sch.affineSpace R (Fin n)

theorem box_dim : SmoothOfRelativeDimension d (box R d).scheme.hom := by
  have : SmoothOfRelativeDimension (Nat.card (Fin d)) (box R d).scheme.hom := inferInstance
  rwa [Nat.card_fin] at this

variable (p : MvPolynomial (Fin (d+1)) R) (i : Fin (d+1))

/-- Change coordinates replacing the i-th by the polynomial. -/
def update : box R (d+1) ⟶ box R (d+1) where
  app a x := Function.update x i (eval₂ a x p)
  naturality {S T} _ _ {a b} f h x := by
    change Function.update (fun j => f (x j)) i (eval₂ b (fun j => f (x j)) p) =
      (fun j => f (Function.update x i (eval₂ a x p) j))
    rw [← evaluate p x f h]
    funext j
    by_cases hj : j = i <;> simp [hj]

theorem update_etale (x : (box R (d+1)).pt a) (h : eval₂ a x (pderiv i p) ≠ 0) :
    ∃ U : (box R (d+1)).OpenSub, U.contains x ∧ Etale (U.ι ≫ update p i).scheme.left := by
  have := box_dim (R := R) (d := d+1)
  rw [← (update p i).injective_tangent_iff (d+1)]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply (Sch.AffineSpace.tangentEquiv x).injective
  replace hv := congrArg (Sch.AffineSpace.tangentEquiv _) hv
  rw [map_zero] at hv ⊢
  have e (j) : (Function.update v.val i (eval₂ ((SplitSq.incl k k).comp a) v.val p) j).snd = 0 :=
    congrFun hv j
  have e' (j) (hj : j ≠ i) : (v.val j).snd = 0 := by simpa [hj] using e j
  funext j
  by_cases hj : j = i
  · subst j
    have hsum : ∑ j, eval₂ a x (pderiv j p) * (v.val j).snd = 0 := by
      specialize e i
      rw [Function.update_self, dual p x v.val (fun j => congrFun v.reduce j)] at e
      exact e
    rw [Finset.sum_eq_single i (by intros; rw [e' _ ‹_›,mul_zero]) (by simp)] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left h
  exact e' _ hj

def drop (R : Type) [CommRing R] (i : Fin (d+1)) : box R (d+1) ⟶ box R d where
  app _ x j := x (i.succAbove j)
  naturality _ _ _ := rfl

def restore (R : Type) [CommRing R] (i : Fin (d+1)) : box R d ⟶ box R (d+1) where
  app _ x := i.insertNth 0 x
  naturality {S T} _ _ _ _ f _ x := by
    change i.insertNth (α := fun _ => T) 0 (fun j => f (x j)) =
      fun j => f (i.insertNth (α := fun _ => S) 0 x j)
    funext j; induction j using Fin.succAboveCases i <;> simp

/-- Certificate that a map presents a hypersurface. -/
structure Exhibits (c : X ⟶ box R (d+1)) : Prop where
  inj {S : Type} [CommRing S] (a : R →+* S) : Function.Injective (c.app a)
  range {S : Type} [CommRing S] {a : R →+* S} {x : (box R (d+1)).pt a} :
    x ∈ Set.range (c.app a) ↔ eval₂ a x p = 0

theorem update_eq_restore {a : R →+* S} (x : (box R (d+1)).pt a) (y : (box R d).pt a) :
    (update p i).app a x = (restore R i).app a y ↔
      eval₂ a x p = 0 ∧ (drop R i).app a x = y := by
  change Function.update x i (eval₂ a x p) = i.insertNth 0 y ↔
      _ ∧ (fun j => x (i.succAbove j)) = y
  constructor
  · intro e
    exact ⟨by simpa using congrFun e i, funext fun j => by simpa using congrFun e (i.succAbove j)⟩
  · rintro ⟨h,rfl⟩
    funext j
    induction j using Fin.succAboveCases i <;> simp [h]

variable {p i} {c : X ⟶ box R (d+1)}

theorem Exhibits.pb (hc : Exhibits p c)
    (U : (box R (d+1)).OpenSub) (i : Fin (d+1)) :
    Sch.PtPullback (U.lift ((U.pull c).ι ≫ c) (fun x => x.2))
      (((U.pull c).ι ≫ c) ≫ drop R i) (U.ι ≫ update p i) (restore R i) where
  w := by
    ext S _ a x : 2
    exact (update_eq_restore p i (c.app a x.1) _).mpr ⟨hc.range.mp ⟨_,rfl⟩,rfl⟩
  ext h _ := Subtype.ext (hc.inj _ (congrArg Subtype.val h))
  lift x y e := by
    obtain ⟨zero,hy⟩ := (update_eq_restore p i x.1 y).mp e
    obtain ⟨z,hz⟩ := hc.range.mpr zero
    exact ⟨⟨z,show U.contains (c.app _ z) from hz.symm ▸ x.2⟩, Subtype.ext hz,
      (congrArg ((drop R i).app _) hz).trans hy⟩

theorem Exhibits.etale (hc : Exhibits p c) (x : X.pt a)
    (h : eval₂ a (c.app a x) (pderiv i p) ≠ 0) :
    ∃ V : X.OpenSub, V.contains x ∧ Etale ((V.ι ≫ c) ≫ drop R i).scheme.left := by
  obtain ⟨U,hx,e⟩ := update_etale p i _ h
  exact ⟨U.pull c,hx,MorphismProperty.of_isPullback (hc.pb U i).scheme e⟩

theorem Exhibits.fresh (hc : Exhibits p c) (x : X.pt a)
    (h : eval₂ a (c.app a x) (pderiv i p) ≠ 0) : Fresh d x := by
  obtain ⟨V,hx,e⟩ := hc.etale x h
  refine ⟨_,V.ι,inferInstance,?_,⟨x,hx⟩,rfl⟩
  rw [← Nat.zero_add d, ← Over.w ((V.ι ≫ c) ≫ drop R i).scheme]
  have := box_dim (R := R) (d := d)
  infer_instance

theorem Exhibits.pb_full (hc : Exhibits p c) (i : Fin (d+1)) :
    Sch.PtPullback c (c ≫ drop R i) (update p i) (restore R i) where
  w := by
    ext S _ a x : 2
    exact (update_eq_restore p i (c.app a x) _).mpr ⟨hc.range.mp ⟨_,rfl⟩,rfl⟩
  ext h _ := hc.inj _ h
  lift x y e := by
    obtain ⟨zero,hy⟩ := (update_eq_restore p i x y).mp e
    obtain ⟨z,rfl⟩ := hc.range.mpr zero
    exact ⟨_,rfl,hy⟩

theorem restore_closed (i : Fin (d+1)) :
    IsClosedImmersion (restore R i).scheme.left := by
  have e : restore R i ≫ drop R i = 𝟙 _ := by
    ext S _ a x : 2
    exact funext fun j => Fin.insertNth_apply_succAbove (α := fun _ => S) i 0 x j
  have : IsClosedImmersion ((restore R i).scheme.left ≫ (drop R i).scheme.left) := by
    rw [← Over.comp_left, ← Sch.scheme_comp, e, Sch.scheme_id, Over.id_left]; infer_instance
  have h : IsSeparated ((drop R i).scheme.left ≫ (box R d).scheme.hom) := by
    rw [Over.w]
    exact (Plate.QProj.affine ..).separated
  have := IsSeparated.of_comp (drop R i).scheme.left (box R d).scheme.hom
  exact IsClosedImmersion.of_comp _ (drop R i).scheme.left

theorem Exhibits.closed (hc : Exhibits p c) : IsClosedImmersion c.scheme.left :=
  MorphismProperty.of_isPullback (hc.pb_full 0).scheme.flip (restore_closed _)

theorem Exhibits.affine (hc : Exhibits p c) : IsAffine X.scheme.left := by
  have := hc.closed
  have := Plate.GeoOps.affineSpace_isAffine R (Fin (d+1))
  exact isAffine_of_isAffineHom c.scheme.left

end Wall
end BSD.P6.PoGeo


namespace BSD.P6.PoGeo

open Common CategoryTheory AlgebraicGeometry

variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}

section VeryAmple

variable {X : Sch R} {L : LineBundle X}

open LineBundle

/-- Very ampleness gives a projective embedding making any designated section into
a coordinate (just prepend to a separating tuple). -/
theorem embedding_coordinate (h : L.IsVeryAmpleClosed) (s : L.Section) :
    ∃ (I : Type) (_ : Finite I) (f : X ⟶ PS R I) (i : I),
      IsClosedImmersion f.scheme.left ∧
      ∀ {S : Type} [CommRing S] {a : R →+* S} (x : X.pt a),
        PS.Point.InChart (f.app a x) i ↔ s.SpansAt x := by
  have := h.isProper
  obtain ⟨n,t,ht⟩ := h.exists_separates
  let u : Option (Fin n) → L.Section := fun k => Option.elim k s t
  have h' := ht.of_subset u (fun j => ⟨some j,rfl⟩)
  exact ⟨_,inferInstance,Generated.toPS h'.generated,none,h'.closed,
    fun x => Generated.inChart_iff h'.generated x none⟩

/-- Pulling back the bundle to the double cover, adjoining the square root as
one more coordinate, separates points. -/
theorem double_veryAmple (h : L.IsVeryAmpleClosed) (s : (L*L).Section) :
    (L.pull (L.doubleProj s)).IsVeryAmpleClosed := by
  have := h.isProper
  have : IsProper (L.double s).scheme.hom := by
    rw [← Over.w (L.doubleProj s).scheme]
    infer_instance
  obtain ⟨n,t,ht⟩ := h.exists_separates
  let u : Option (Fin n) → (L.pull (L.doubleProj s)).Section :=
    fun k => Option.elim k (L.doubleSection s) (fun i => (t i).pull _)
  suffices Separates u from this.isVeryAmpleClosed
  refine ⟨Generated.of_subset (Generated.pull ht.generated (L.doubleProj s)) u (fun i => ⟨some i,rfl⟩),?_⟩
  rintro S _ _ a ⟨⟨x,w⟩,e⟩ ⟨⟨y,v⟩,g⟩ c
  have k : (⟨x,e⟩ : L.Total a) = ⟨y,g⟩ :=
    ht.ext _ _ fun i => c (some i)
  cases k
  exact congrArg (LineMod.Double.mk x) (LineMod.Root.ext (e.coord.injective (c none)))

end VeryAmple

namespace Specimen

variable (p : Specimen d R)

/-- The O(d+1) bundle upstairs. -/
def roof : LineBundle p.Y := (canopy d R).pull p.proj

theorem roof_veryAmple : p.roof.IsVeryAmpleClosed :=
  double_veryAmple ((PS.isVeryAmpleClosed ..).pow (d+1) (Nat.succ_pos _)) p.branch

theorem proper_impl : IsProper p.Y.scheme.hom := p.roof_veryAmple.isProper

theorem qproj_impl : Plate.QProj p.Y := by
  obtain ⟨I,hI,f,_,hf,_⟩ := embedding_coordinate p.roof_veryAmple 0
  exact ⟨I,hI,f,inferInstance⟩

/-- The tautological root w. -/
def wSection : p.roof.Section := (canopy d R).doubleSection p.branch

/-- Section G from an auxiliary leaf. -/
def gSection (b : BaseLeaf d R) : p.roof.Section :=
  (PolyLaw.strictSection (fun f => (b.bc f).G)
    (fun _ => BaseLeaf.homog _) (fun f => b.bc_G f)).pull p.proj

def window (b : BaseLeaf d R) : (p.roof*p.roof).Section := p.wSection.mul (p.gSection b)

variable {p} {a : R →+* S} {z : p.Y.pt a} {x : Fin (d+1) → S} {w : S}

theorem window_spans (h : z.Coords x w) (b : BaseLeaf d R) :
    (p.window b).SpansAt z ↔ IsUnit w ∧ IsUnit (MvPolynomial.eval x (b.bc a).G) := by
  obtain ⟨e,he,rfl⟩ := h
  let v : (p.roof.fiber z).Frame := e.pow (d+1)
  have c : v.coord ((p.gSection b).app z) = MvPolynomial.eval x (b.bc a).G := by
    rw [← funext he]
    exact PolyLaw.read_strict (fun f => (b.bc f).G)
      (fun _ => BaseLeaf.homog _) (fun f => b.bc_G f) (f := a) ⟨z.base,e⟩
  rw [LineBundle.Section.SpansAt]
  change LineMod.Generates (LineMod.tmul (p.wSection.app z) ((p.gSection b).app z)) ↔ _
  rw [LineMod.Generates.iff_coord (v.mul v), LineMod.Frame.coord_mul,c,IsUnit.mul_iff]
  rfl

/-- Patch used to customize a Kähler metric. Over affine chart, w and g units. -/
def YPoint.Window (b : BaseLeaf d R) (z : p.YPoint) : Prop :=
  ∃ h : z.InChart 0, IsUnit h.W ∧ IsUnit (b.g.eval h.X)

theorem YPoint.window_turn {b : BaseLeaf d R} {z : p.YPoint} (h : z.Window b) :
    z.turn.Window b := by
  obtain ⟨h,w,g⟩ := h
  exact ⟨h.turn,by rw [h.turn_W]; exact w.neg,g⟩

theorem window_spans_chart (h : z.InChart 0) (b : BaseLeaf d R) :
    (p.window b).SpansAt z ↔ IsUnit h.W ∧ IsUnit ((b.bc a).g.eval h.X) := by
  rw [window_spans h.coords,Fin.insertNth_zero]
  -- tuple definitional
  change _ ∧ IsUnit (MvPolynomial.eval (Fin.cons 1 h.X) _) ↔ _
  rw [BaseLeaf.eval_G_cons]
  rfl

theorem window_spans_iff [IsLocalRing S] (b : BaseLeaf d R) :
    (p.window b).SpansAt z ↔ z.Window (b.bc a) := by
  constructor
  · intro H
    obtain ⟨x,w,h⟩ := z.has_coords
    have hg := ((window_spans h b).mp H).2
    rw [BaseLeaf.G_factor,map_mul,MvPolynomial.eval_X,IsUnit.mul_iff] at hg
    have hz := (h.inChart _).mpr hg.2
    exact ⟨hz,(window_spans_chart hz b).mp H⟩
  · rintro ⟨hz,h⟩
    exact (window_spans_chart hz b).mpr h

/-- One projective coordinate cuts out the complement of Window, in a suitable
embedding. -/
theorem window_embed (p : Specimen d R) (b : BaseLeaf d R) :
    ∃ (I : Type) (_ : Finite I) (f : p.Y ⟶ PS R I) (i : I),
      IsClosedImmersion f.scheme.left ∧
      ∀ {S : Type} [CommRing S] [IsLocalRing S] {a : R →+* S} (z : p.Y.pt a),
        PS.Point.InChart (f.app a z) i ↔ z.Window (b.bc a) := by
  obtain ⟨I,hI,f,i,hf,h⟩ :=
    embedding_coordinate (p.roof_veryAmple.mul p.roof_veryAmple) (p.window b)
  exact ⟨I,hI,f,i,hf,fun z => (h z).trans (window_spans_iff b)⟩

/-- Standard coordinate open. -/
@[instance_reducible]
def patch (p : Specimen d R) (i : Fin (d+1)) : p.Y.OpenSub where
  contains z := z.InChart i
  definesOpen := ((PS.coord R i).basicOpen.pull p.proj).definesOpen

open Wall MvPolynomial

/-- Tuple (w,x). -/
def dataMap (p : Specimen d R) (i : Fin (d+1)) : (p.patch i).obj ⟶ box R (d+1) where
  app _ z := Fin.cons z.2.W z.2.X
  naturality {S T} _ _ {a b} f h z := by
    let H : (p.bc a).bc f = p.bc b := by rw [bc_bc,h]
    change Fin.cons (α :=
      fun _ => T) (z.2.map f H).W (z.2.map f H).X = fun j => f (Fin.cons (α := fun _ => S) z.2.W z.2.X j)
    rw [z.2.map_W,z.2.map_X]
    funext j; cases j using Fin.cases <;> simp

theorem dataMap_app {i : Fin (d+1)} (z : (p.patch i).obj.pt a) :
    (p.dataMap i).app a z = Fin.cons z.2.W z.2.X := rfl

def eqn (p : Specimen d R) (i : Fin (d+1)) : MvPolynomial (Fin (d+1)) R :=
  X 0 ^ 2 - rename Fin.succ (p.chart i)

theorem eval_eqn (p : Specimen d R) (i : Fin (d+1)) (a : R →+* S)
    (w : S) (x : Fin d → S) :
    eval₂ a (Fin.cons w x) (p.eqn i) = w ^ 2 - eval x ((p.bc a).chart i) := by
  rw [eqn, eval₂_sub, eval₂_pow, eval₂_X, eval₂_rename, bc_chart, eval_map]
  simp [Function.comp_def]

theorem data_exhibits (p : Specimen d R) (i : Fin (d+1)) :
    Exhibits (p.eqn i) (p.dataMap i) where
  inj a z t e := by
    rw [dataMap_app,dataMap_app,Fin.cons_inj] at e
    exact Subtype.ext (z.2.ext t.2 e.2 e.1)
  range {S} _ {a t} := by
    constructor
    · rintro ⟨z,rfl⟩
      rw [dataMap_app,eval_eqn,z.2.sq,sub_self]
    · obtain ⟨w,x,rfl⟩ : ∃ w x, Fin.cons w x = t := ⟨_,_,Fin.cons_self_tail t⟩
      rw [eval_eqn,sub_eq_zero]
      intro h
      refine ⟨⟨_, (p.bc a).inChart_place i x w h⟩, ?_⟩
      rw [dataMap_app,Fin.cons_inj]
      exact ⟨(p.bc a).place_W i x w h, (p.bc a).place_X i x w h⟩

theorem data_closed (p : Specimen d R) (i : Fin (d+1)) :
    IsClosedImmersion (p.dataMap i).scheme.left := (p.data_exhibits i).closed

variable {i : Fin (d+1)}

theorem partial_zero (t : (p.patch i).obj.pt a) :
    eval₂ a ((p.dataMap i).app a t) (pderiv 0 (p.eqn i)) = 2 * t.2.W := by
  have h : pderiv 0 (rename Fin.succ (p.chart i)) = 0 :=
    pderiv_eq_zero_of_notMem_vars fun h => by simpa using vars_rename _ _ h
  simp [eqn,dataMap_app,h,pow_two,two_mul]

theorem partial_succ (t : (p.patch i).obj.pt a) (j : Fin d) :
    eval₂ a ((p.dataMap i).app a t) (pderiv j.succ (p.eqn i)) =
      -eval t.2.X (pderiv j ((p.bc a).chart i)) := by
  simp [eqn,pow_two,pderiv_rename (Fin.succ_injective d),eval₂_rename,
    bc_chart,pderiv_map,eval_map,dataMap_app,Function.comp_def]

theorem pderiv_lower (i : Fin (d+1)) (q : MvPolynomial (Fin (d+1)) R) (j : Fin d) :
    pderiv j (lower i q) = lower i (pderiv (i.succAbove j) q) := by
  induction q using MvPolynomial.induction_on with
  | C => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X q l h =>
    induction l using Fin.succAboveCases i
    · simp [h,(i.succAbove_ne j).symm]
    · simp [h,Pi.single_apply,apply_ite (lower i)]

theorem eval_euler (p : Specimen d R) (x : Fin (d+1) → R) :
    ∑ j, x j * eval x (pderiv j p.Q) = branchDegree d * eval x p.Q := by
  simpa using congrArg (eval x) p.homog.sum_X_mul_pderiv

variable {k : Type} [Field k] {a : R →+* k}

theorem Good.chart_grad {q : Specimen d k} (h : q.Good) (x : Fin d → k)
    (hx : eval x (q.chart i) = 0) :
    ∃ j, eval x (pderiv j (q.chart i)) ≠ 0 := by
  by_contra! hk
  rw [eval_chart] at hx
  simp only [chart,pderiv_lower,eval_lower] at hk
  have e := q.eval_euler (i.insertNth 1 x)
  rw [Fin.sum_univ_succAbove _ i] at e
  simp [hk,hx] at e
  have hg : i.insertNth 1 x = (0 : Fin (d+1) → k) := h.grad (.id k) _ (by
    intro j; induction j using Fin.succAboveCases i
    · exact e
    · exact hk _)
  simpa using congrFun hg i

theorem fresh_away [CharZero k] {z : p.Y.pt a} (hz : z.InChart i) (hw : hz.W ≠ 0) :
    Fresh d z := by
  have h := (p.data_exhibits i).fresh (i := 0) (a := a) ⟨z,hz⟩ (by
    rw [partial_zero]; exact mul_ne_zero two_ne_zero hw)
  exact h.push (p.patch i).ι

theorem fresh_good (h : (p.bc a).Good) (z : p.Y.pt a) : Fresh d z := by
  have := h.charZero (.id k)
  obtain ⟨i,hz⟩ := z.exists_chart
  by_cases hw : hz.W = 0
  · obtain ⟨j,hj⟩ := h.chart_grad hz.X (i := i) (by rw [← hz.sq,hw]; simp)
    have e := (p.data_exhibits i).fresh (i := j.succ) (a := a) ⟨z,hz⟩ (by
      rw [partial_succ]; exact neg_ne_zero.mpr hj)
    exact e.push (p.patch i).ι
  exact fresh_away hz hw

theorem Good.smooth_dim_impl (h : p.Good) :
    SmoothOfRelativeDimension d p.Y.scheme.hom :=
  smooth_of_fresh (fun z => fresh_good (h.bc _) z)

end Specimen
end BSD.P6.PoGeo

end OAI.NumberTheory.BirchSwinnertonDyer
