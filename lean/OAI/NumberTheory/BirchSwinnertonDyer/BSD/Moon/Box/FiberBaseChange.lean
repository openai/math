module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedBaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.RulerCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.BoxPrimary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Slice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Coord
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.RightImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.OnFiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Bound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Factor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Noeth.Embed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ThinBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TInjective
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TensorExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Inj

/-!
Derived direct image along the ruler commutes with base change.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

/-!
Base change criterion by terms of a bounded-below complex.
-/

section

open Plate CategoryTheory

variable {X Y V W : Land} {a : W ⟶ Y} {b : V ⟶ X} {f : Y ⟶ X} {g : W ⟶ V}
  {h : a ≫ f = g ≫ b}
  {A : Box Y} {i : ℤ}

theorem bc_slice_quot (k : ∀ j, j < i → BC h (A.slice j)) (j) (e : j < i) :
    BC h ((A.tail i).quot.slice j) := by
  let S := A.tail i
  have m := S.ses.slice j
  have iso : (sliceMap j j S.π).Bij := by
    intro x
    refine ⟨(injective_iff_map_eq_zero _).mpr (fun t ht => ?_), m.epic x⟩
    obtain ⟨s,rfl⟩ := (m.exact x t).mp ht
    rw [show s = 0 from Subtype.ext (A.rawGE_tail i x e s.prop), map_zero]
  have := (m.right.qi_of_bij iso).iso
  exact (k j e).of_iso (dcl (sliceMap j j S.π))

theorem bc_tail_top (e : A.RawLE i) (k : BC h (A.slice i)) :
    BC h (A.tail i).sub := by
  let S := A.tail i
  have s : S.sub.RawSingle i := rawSingle_iff.mpr ⟨A.rawGE_tail i, e.sub S⟩
  let u := (A.sliceProj i).comp S.ι
  have m (x t) : (u x t).val = t.val := by
    exact (S.closed_ι.hom x).deg₀ (s x t)
  have bij : u.Bij := by
    intro x
    constructor
    · intro t t' eq
      exact Subtype.ext (by rw [← m, ← m, eq])
    · intro t
      exact ⟨⟨t.val, DG.Deg.mem_tail t.prop le_rfl⟩,Subtype.ext (m x _)⟩
  have := ((s.closed_raw (A.rawSingle_slice i) u).qi_of_bij bij).iso
  exact (bc_iso_iff (dcl u)).mpr k

theorem bc_slice_bdd {n : ℕ} {r : ℤ}
    (k : ∀ j, j ≤ i → BC h (A.slice j))
    (l : A.RawGE r) (e : A.RawLE i) (d : i < r+n) : BC h A := by
  induction n generalizing A i with
  | zero => exact bc_of_isZero (l.derived.isZero e.derived (by omega))
  | succ n ih =>
    refine (A.tail i).ses.triangle.bc_middle (bc_tail_top e (k i le_rfl))
      (ih ?_ (l.quot _) (A.rawLE_tail_quot i) (by omega))
    exact fun j hj => bc_slice_quot (fun j' hj' => k j' hj'.le) j (by omega)

theorem bij_low {U V W : Box X}
    {u : U ⟶ V} {v : V ⟶ W} {w : W ⟶ U} (t : Triangle u v w)
    (l : U.GE (i+2)) (x : X.Pt) : Function.Bijective ((t.dg.hAt x).slice i) :=
  (t.hAt x).rotate.bijective_sliceMap i i (add_zero i)
    (l x (by omega)) (l x (by omega))

public theorem bc_termwise (k : ∀ i, BC h (A.slice i)) : BC h A := by
  apply (deg_bcMap h A).iso_of_Hmap
  intro x
  apply ((deg_bcMap h A).hAt x).bijective_iff_slice.mpr
  intro i
  -- Compare low degrees to the bounded case.
  let S := A.tail (i+2)
  have l : S.sub.GE (i+2) := (A.rawGE_tail _).derived
  obtain ⟨r,d⟩ := S.quot.bdd
  have q : BC h S.quot := bc_slice_bdd (n := (i+2-r).toNat)
    (fun j hj => bc_slice_quot (fun j' _ => k j') j (by omega))
    d (A.rawLE_tail_quot _) (by omega)
  have t := (S.ses.triangle.rm f).pb b
  have t' := (S.ses.triangle.pb a).rm g
  have e :
      ((t'.dg.hAt x).slice i) ∘ (((deg_bcMap h A).hAt x).slice i) =
      (((deg_bcMap h S.quot).hAt x).slice i) ∘ ((t.dg.hAt x).slice i) := by
    funext z
    apply Subtype.ext
    exact ((Hmap_comp_apply _ _ _ _).symm.trans (by rw [← bcMap_nat]; exact Hmap_comp_apply ..))
  have := q.isIso
  apply ((bij_low t' ((l.pull a).R g) x).of_comp_iff' _).mp
  rw [e]
  exact (DG.Hom.bijective_iff_slice _ |>.mp ((deg_bcMap h S.quot).bij_hAt x) i).comp
    (bij_low t ((l.R f).pull b) x)

end

/-!
Reachable fiber classes.
-/

section

open CategoryTheory Limits

variable {X Y F V : Land} {f : X ⟶ Y} {g : F ⟶ V} {x : V ⟶ Y} {i : F ⟶ X}
  {A : Box X} {B : Box Y}

/-- A cohomology class in the image of base change. -/
def Reaches (w : i ≫ f = g ≫ x) (z : constant F ℤ ⟶ pull i A) : Prop :=
  ∀ ⦃D : Box Y⦄ (e : pull f D ⟶ A), Cart f e →
  ∃ u : constant V ℤ ⟶ pull x D, pb g u ≫ shiftCart w e = z

namespace Reaches

variable {w : i ≫ f = g ≫ x} {z z' : constant F ℤ ⟶ pull i A}

theorem zero : Reaches (A := A) w 0 :=
  fun _ _ _ => ⟨0, by simp⟩

theorem add (k : Reaches w z) (l : Reaches w z') : Reaches w (z+z') := by
  intro D e c
  obtain ⟨u,rfl⟩ := k e c
  obtain ⟨v,rfl⟩ := l e c
  exact ⟨u+v, by rw [map_add, Preadditive.add_comp]⟩

theorem shift (e : pull f B ⟶ A) (u : constant V ℤ ⟶ pull x B) :
    Reaches w (pb g u ≫ shiftCart w e) := by
  intro D d c
  exact ⟨u ≫ pb x (c.lift e), by rw [pb_comp, Category.assoc, ← shiftCart_pb, c.lift_fac]⟩

theorem post {A' : Box X} (k : Reaches w z) (v : A ⟶ A') :
    Reaches w (z ≫ pb i v) := by
  obtain ⟨u,rfl⟩ := k _ (cartR f A)
  rw [Category.assoc, ← shiftCart_comp]
  exact shift _ _

theorem from_above {X' F' : Land} {j : F' ⟶ X'} {r : F' ⟶ F} {a : X' ⟶ X}
    {A' : Box X'} {e : pull a A ⟶ A'}
    (w' : j ≫ a = r ≫ i) (c : Cart a e) (c' : Cart r (shiftCart w' e))
    (k : Reaches (square_vert w' w) (pb r z ≫ shiftCart w' e)) : Reaches w z := by
  intro D d cd
  obtain ⟨u,h⟩ := k _ (cd.comp c)
  refine ⟨u,c'.ext ?_⟩
  erw [← h,pb_comp,shiftCart_vert w' w,comp_pb,Category.assoc]

theorem int_reindex {j : F ⟶ X} (e : i = j) :
    reindex e (constant X ℤ) = 𝟙 (constant F ℤ) := by
  cases e
  exact reindex_refl ..

theorem from_neighborhood {X₁ Y₁ : Land} {a : X₁ ⟶ X} {b : Y₁ ⟶ Y} {f₁ : X₁ ⟶ Y₁}
    (sq : PB a f₁ f b) (hb : Et b)
    {r : F ⟶ X₁} {d : V ⟶ Y₁} (e : r ≫ f₁ = g ≫ d)
    (z₁ : constant X₁ ℤ ⟶ pull a A) :
    Reaches (square_horiz e sq.w) (pb r z₁) := by
  intro D q c
  obtain ⟨u,rfl⟩ := ((c.bc_et sq hb).bij (constant _ ℤ)).2 z₁
  refine ⟨pb d u, ?_⟩
  rw [shiftCart_horiz e sq.w, shiftCart_apply e]
  erw [pb_pb g d u, pb_reindex_comm_assoc e.symm u, int_reindex,
    Category.id_comp, comp_pb r f₁ u]
  exact (pb_comp r (pb f₁ u) (shiftCart sq.w q)).symm

end Reaches

section

open Plate

variable {k : Type} [Field k] [Countable k] [IsAlgClosed k]
  {x : spec k ⟶ Y} {g : F ⟶ spec k}

theorem injectivity (hc : UC f) (sq : PB i g f x)
    {e : (pull f B).raw A} (c : RawCart f e) (s : RawZeroD A)
    (u : constant (spec k) ℤ ⟶ pull x B)
    (h : pb g u ≫ shiftCart sq.w (dcl e) = 0) : u = 0 := by
  have k' (v : (spec k).Pt) : globalAt v u = 0 := by
    obtain ⟨t,ht,eq⟩ := DG.exists_cl _ (globalAt v u)
    suffices t = 0 by rw [← eq]; subst t; simp
    apply c.uc_zero hc (x v) t
    intro y p
    obtain ⟨w,rfl,rfl⟩ := sq.exists_pt y v p
    rw [← c.closed.coord_shift sq.w w rfl p t, RawMap.Closed.coord_rfl]
    apply (s.bij_classIso (i w)).1
    have z := congrArg (globalAt w) h
    rw [globalAt_comp, globalAt_pb, ← eq,
      shiftCart_dcl _ c.closed.cyc, map_zero] at z
    rw [map_zero]
    exact (Hmap_dcl_cl (x := w) (c.closed.shiftRawCart sq.w).cyc t ht).symm.trans z
  obtain ⟨v,-⟩ := (spec k).top_surjective (IsLocalRing.closedPoint k)
  exact ((pull x B).ac_globalAt v).1 ((k' v).trans (map_zero _).symm)

theorem bc_of_reaches (hc : UC f) (sq : PB i g f x)
    (a : Inj A) (s : RawZeroD A)
    (h : ∀ (n : ℤ) (z : constant F ℤ ⟶ pull i A), Deg n z → Reaches sq.w z) :
    BC sq.w A := by
  have c := (cartPush f A).cart a
  rw [c.bc_iff, ac_cart_iff (c.deg.shiftCart sq.w)]
  constructor
  · exact (injective_iff_map_eq_zero (cartMap g _)).mpr
      (injectivity hc sq (cartPush f A) s)
  · intro z
    have hz : Reaches sq.w z := by
      induction z using DG.induction (A := D _ _) with
      | deg _ _ d => exact h _ _ d
      | add _ _ hz hz' => exact hz.add hz'
    exact hz _ c

end

end

/-!
Reachability in degree zero.
-/

section

open CategoryTheory

variable {X : Land} {T : Type} [AddCommGroup T]

theorem clopen_eq (s : (constant X T).sec) (t : T) :
    ∃ U : Set X.scm, IsClopen U ∧ ∀ x : X.Pt, x.top ∈ U ↔ s x = t := by
  let l (a : T) := openLocus (fun x => s x = a)
  have e (x) (a : T) : x.top ∈ l a ↔ s x = a :=
    s.gl.eq_locus (constant.gl _ a) x
  refine ⟨l t, ⟨?_,(l t).isOpen⟩, fun x => e x t⟩
  · rw [← isOpen_compl_iff]
    apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    obtain ⟨x,rfl⟩ := X.top_surjective y
    refine ⟨l (s x), ?_, (l _).isOpen, (e x _).mpr rfl⟩
    intro z hz h
    obtain ⟨w,rfl⟩ := X.top_surjective z
    exact hy ((e x t).mpr (((e w _).mp hz).symm.trans ((e w t).mp h)))

theorem sec_indicator (U : Set X.scm) (c : IsClopen U) (t : T) :
    ∃ s : (constant X T).sec, (∀ x : X.Pt, x.top ∈ U → s x = t) ∧
      (∀ x : X.Pt, x.top ∉ U → s x = 0) := by
  classical
  refine ⟨⟨(fun x => if x.top ∈ U then t else 0), ?_⟩, fun _ h => _root_.ite_eq_left h, fun _ h => _root_.ite_eq_right h⟩
  refine gl_of_cover (fun x => ?_)
  have e (V : X.scm.Opens) (y) : y ∈ Set.range (X.ι V) ↔ y.top ∈ V := by
    rw [X.range_ι]; rfl
  by_cases hx : x.top ∈ U
  · refine ⟨_,_,(X.op_ι ⟨U,c.isOpen⟩).et,(constant.gl _ t).congr (fun y => ?_), (e _ _).mpr hx⟩
    exact (_root_.ite_eq_left ((e ⟨U,c.isOpen⟩ _).mp ⟨y,rfl⟩)).symm
  · refine ⟨_,_,(X.op_ι ⟨Uᶜ,c.compl.isOpen⟩).et,(constant.gl _ 0).congr (fun y => ?_), (e _ _).mpr hx⟩
    exact (_root_.ite_eq_right ((e ⟨Uᶜ,c.compl.isOpen⟩ _).mp ⟨y,rfl⟩)).symm

variable {Y F : Land} {k : Type} [Field k] [Countable k] [IsAlgClosed k]
  {f : X ⟶ Y} {g : F ⟶ spec k} {i : F ⟶ X} {x : spec k ⟶ Y}

theorem cyc (s : (constant X T).sec) :
    ((constant X ℤ).raw (constant X T)).Cycle (fromInt s) :=
  (constant_rawSingle X ℤ).zeroD.cycle_raw (constant_rawSingle X T).zeroD _

theorem piece (hf : Ribbon f) (sq : PB i g f x)
    (U : Set F.scm) (c : IsClopen U) (t : T) :
    ∃ s : (constant F T).sec,
      Reaches (A := constant X T) sq.w (dcl (fromInt s)) ∧
      (∀ y : F.Pt, y.top ∈ U → s y = t) ∧ (∀ y : F.Pt, y.top ∉ U → s y = 0) := by
  obtain ⟨_,_,_,_,_,_,r,hb,p,q,rfl,rfl,V,c',rfl⟩ := hf.clopen sq U c
  obtain ⟨s,a,b⟩ := sec_indicator V c' t
  have h (y : F.Pt) : (r y).top ∈ V ↔ y.top ∈ r.scm ⁻¹' V := by rw [Land.apply_top]; rfl
  refine ⟨(constant _ T).res r s, ?_, fun y m => a _ ((h y).mpr m), fun y m => b _ (mt (h y).mp m)⟩
  have v := Reaches.from_neighborhood (A := constant X T) p hb q.w (dcl (fromInt s))
  have e : rp r (fromInt s) = fromInt ((constant _ T).res r s) :=
    bijective_atOne.1 (by rw [atOne_rp,atOne_fromInt,atOne_fromInt])
  erw [pb_dcl _ (cyc s), e] at v
  exact v

theorem sections (hf : Ribbon f) (sq : PB i g f x)
    (s : (constant F T).sec) :
    Reaches (A := constant X T) sq.w (dcl (fromInt s)) := by
  let L (s : (constant F T).sec) := openLocus (fun y => s y = 0)
  induction s using (InvImage.wf L wellFounded_gt).induction with
  | h s ih =>
    by_cases z : ∀ y, s y = 0
    · rw [show s = 0 from sec.ext z, map_zero, dcl_zero]
      exact Reaches.zero
    obtain ⟨y,n⟩ := not_forall.mp z
    obtain ⟨U,c,m⟩ := clopen_eq s (s y)
    obtain ⟨t,r,a,b⟩ := piece hf sq U c (s y)
    have e (x : F.Pt) (u : x.top ∈ U) : (s-t) x = 0 :=
      sub_eq_zero.mpr (((m x).mp u).trans (a x u).symm)
    erw [← sub_add_cancel s t, map_add, dcl_add (cyc _) (cyc _)]
    apply Reaches.add (ih (s-t) _) r
    apply lt_of_le_not_ge
    · refine openLocus.mono (fun x z => ?_)
      by_cases h : x.top ∈ U
      · exact e x h
      · exact sub_eq_zero.mpr (z.trans (b x h).symm)
    · exact fun le => n (openLocus.of_mem (le (((s-t).gl.locus y).mpr (e y ((m y).mpr rfl)))))

/-- Any section of a constant sheaf on the fiber is reachable:
lift its individual clopen pieces. -/
theorem reaches_constant_zero (hf : Ribbon f) (sq : PB i g f x)
    {z : constant F ℤ ⟶ constant F T} (dz : Deg 0 z) :
    Reaches (A := constant X T) sq.w z := by
  obtain ⟨u,_,rfl⟩ :=
    dz.exists_dcl (constant_rawSingle _ _).le (constant_rawSingle _ _).ge le_rfl
  rw [← fromInt_atOne u]
  exact sections hf sq _

end

/-! Base change for the ruler. -/

open CategoryTheory Limits

variable {X Y F X' F' : Land} {k : Type} [Field k] [Countable k]
  {f : X ⟶ Y} {g : F ⟶ spec k} {x : spec k ⟶ Y} {i : F ⟶ X}
  {A C : Box X} {j : F' ⟶ X'} {r : F' ⟶ F} {a : X' ⟶ X}

namespace RulerBC

variable {w : i ≫ f = g ≫ x} {z : constant F ℤ ⟶ pull i A}

/-- For A a sheaf (degree zero), the class becomes reachable
through some embedding of A into another sheaf (all raw maps
here are closed of degree zero automatically). -/
def Improves (w : i ≫ f = g ≫ x) (z : constant F ℤ ⟶ pull i A) : Prop :=
  ∃ (C : Box X) (u : A.raw C), RawSingle C 0 ∧ u.Monic ∧
    Reaches w (z ≫ pb i (dcl u))

theorem good (s : RawSingle A 0) (h : Reaches w z) : Improves w z :=
  ⟨A,rid A,s,(fun _ => Function.injective_id),h.post _⟩

theorem pre (s : RawSingle A 0) (t : RawSingle C 0)
    {u : A.raw C} (m : u.Monic)
    (h : Improves w (z ≫ pb i (dcl u))) : Improves w z := by
  obtain ⟨_,v,d,n,p⟩ := h
  exact ⟨_,_,d,n.comp m, by
    rw [(t.closed_raw d v).dcl_comp (s.closed_raw t u),pb_comp,← Category.assoc]; exact p⟩

/-- If the class dies after finite surjective cover, improve
using the embedding into push-pull. -/
theorem killed (s : RawSingle A 0) (ha : FinMap a)
    (sur : Function.Surjective a) (sq : PB j r a i)
    (hz : pb r z = 0) : Improves w z := by
  refine ⟨_, pushUnit a A, (s.pull a).push a, ?_, ?_⟩
  · intro y
    obtain ⟨y,rfl⟩ := sur y
    apply Function.LeftInverse.injective (g := revPush a (pull a A) y)
    exact DFunLike.congr_fun (DFunLike.congr_fun (rev_pushUnit a A) y)
  · have c := cart_revPush ha.thin (pull a A)
    apply Reaches.from_above sq.w c (c.bc_thin sq ha.thin)
    rw [pb_comp, hz, zero_comp, zero_comp]
    exact Reaches.zero

/-- Reduce a finite pushforward to the class upstairs. -/
theorem finite {B : Box X'} {z : constant F ℤ ⟶ pull i (push a B)}
    (s : RawSingle B 0) (ha : FinMap a) (sq : PB j r a i)
    (h : Improves (square_vert sq.w w)
      (pb r z ≫ shiftCart sq.w (dcl (revPush a B)))) :
    Improves w z := by
  obtain ⟨D,u,t,m,k⟩ := h
  have c := cart_revPush ha.thin D
  refine ⟨_,_,t.push a,m.pushMap a,
    Reaches.from_above sq.w c (c.bc_thin sq ha.thin) ?_⟩
  have cu := s.closed_raw t u
  have e : pb a (dcl (pushMap a u)) ≫ dcl (revPush a D) =
      dcl (revPush a B) ≫ dcl u := by
    rw [pb_dcl _ (cu.pushMap a).cyc,
      ← (closed_revPush ..).dcl_comp ((cu.pushMap a).rp a), rev_pushMap,
      cu.dcl_comp (closed_revPush ..)]
  rw [pb_comp, Category.assoc, square_shiftCart sq.w e, ← Category.assoc]
  exact k

/-- Passing to an injective turns improvement into actual reachability. -/
theorem injective {u : A.raw C}
    (s : RawSingle A 0) (t : RawSingle C 0) (h : Inj C)
    (k : Improves w z) : Reaches w (z ≫ pb i (dcl u)) := by
  obtain ⟨_,v,d,m,l⟩ := k
  obtain ⟨p,rfl⟩ := h.extend (s.closed_raw d v).deg m u
  rw [(d.closed_raw t p).dcl_comp (s.closed_raw d v), pb_comp, ← Category.assoc]
  exact l.post _

variable [IsAlgClosed k] {p : Nat.Primes}

/-- Cyclic coefficients: the main geometric inputs. -/
theorem cyclic (v : Y.Inv p) (hf : Ribbon f) (sq : PB i g f x) (n : ℕ)
    {z : constant F ℤ ⟶ constant F (ZMod (p.val ^ n))}
    {d : ℤ} (dz : Deg d z) (lo : 0 ≤ d) (hi : d ≤ 2) :
    Improves (A := constant X (ZMod (p.val ^ n))) sq.w z := by
  have s := constant_rawSingle X (ZMod (p.val ^ n))
  rcases show d = 0 ∨ d = 1 ∨ d = 2 by omega with rfl | rfl | rfl
  · exact good s (reaches_constant_zero hf sq dz)
  · obtain ⟨_,_,_,b,rfl,_,_,_,q,_,rfl,e,t,_,rfl⟩ := fiber_one v hf sq n z dz
    exact good s (Reaches.from_neighborhood (A := constant X (ZMod (p.val ^ n))) q b e t)
  · obtain ⟨_,_,f,sur,_,_,_,q,u,c,m,e⟩ := fiber_two v hf sq n z dz
    apply pre s (rawSingle_U p X) m
    apply killed (rawSingle_U p X) f sur q
    rw [pb_comp,pb_pb,pb_dcl _ c.cyc]
    exact e

/-- Improvement for small coefficients by embedding. -/
theorem small (v : Y.Inv p) (hf : IsP f) (sq : PB i g f x)
    (hp : RawPrimary p A) (s : RawSingle A 0) (n : Noeth A)
    {d : ℤ} (dz : Deg d z) (lo : 0 ≤ d) (hi : d ≤ 2) : Improves sq.w z := by
  obtain ⟨_,a,ha,l,_,u,c,m⟩ := n.embed hp s
  obtain ⟨_,_,_,q⟩ := ha.ft.pb i
  apply pre s ((constant_rawSingle _ _).push a) m
  apply finite (constant_rawSingle _ _) ha q
  exact cyclic v ⟨_,_,_,ha,hf,rfl⟩ (q.paste_vert sq) l
    (((dz.compR (c.deg_dcl.pb i)).pb _).compR
      ((closed_revPush ..).deg_dcl.shiftCart q.w)) lo hi

theorem sheaf (v : Y.Inv p) (hf : IsP f) (sq : PB i g f x)
    (hp : RawPrimary p A) (s : RawSingle A 0) (h : Inj A) : BC sq.w A := by
  apply bc_of_reaches hf.proper.uc sq h s.zeroD
  intro d z dz
  by_cases lo : d < 0
  · rw [dz.zero_of_bounds (constant_rawSingle _ _).le.derived
      (s.pull i).ge.derived (by omega)]
    exact Reaches.zero
  by_cases hi : 2 < d
  · rw [cd_ruler (v.pull x) (hf.bc sq) (hp.pull i).primary
      (s.pull i).le.derived (by omega) dz]
    exact Reaches.zero
  obtain ⟨S,n,t,dt,rfl⟩ := (DNoeth.constant F ℤ).factor i dz
  exact injective (s.sub S) s h (small v hf sq (hp.sub S) (s.sub S) n dt
    (by omega) (by omega))

end RulerBC

public theorem bc_ruler_ac [IsAlgClosed k] {p : Nat.Primes} (v : Y.Inv p) (hf : IsP f)
    (sq : PB i g f x) (hp : Primary p A) : BC sq.w A := by
  obtain ⟨_,u,h,s,_,iso⟩ := hp.inj_rep
  exact (bc_iso_iff u).mpr (bc_termwise fun j =>
    RulerBC.sheaf v hf sq (s.slice j) (rawSingle_slice _ _) (h.slice _))

public theorem bc_on_points {V : Land} {x : V ⟶ Y} {g : F ⟶ V}
    (sq : PB i g f x) (hf : Ft g)
    (k : ∀ (v : V.Pt) {T : Land} {r : T ⟶ F} {s : T ⟶ _}
      (p : PB r s g v.asArrow), BC p.w (pull i A) ∧ BC (p.paste_horiz sq).w A) :
    BC sq.w A := by
  apply (deg_bcMap sq.w A).iso_of_Hmap
  intro v
  obtain ⟨_,_,_,p⟩ := hf.pb v.asArrow
  have := (k v p).1.isIso
  have h := (k v p).2.isIso
  rw [bcMap_horiz p.w sq.w, isIso_comp_right_iff] at h
  have m := bij_Hmap (pb v.asArrow (bcMap sq.w A)) (center v.color)
  rw [Hmap_pb] at m
  exact m

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
