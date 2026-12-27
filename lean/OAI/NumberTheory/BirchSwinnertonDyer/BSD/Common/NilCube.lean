module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SeeSaw

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

set_option autoImplicit false
open CategoryTheory TensorProduct

/-! ## Infinitesimal cube lemma

Consider line bundles on X base-changed to a ring with nilpotent ideal,
trivial after reducing. With OnlyScalars and a SingleCover, measure
deviation from triviality by a **canonical** error term, given a choice
of first-order gauge fixing of transition functions. It lives in a
(possibly infinite-dimensional) linear space in a base-change-compatible
way. Thus, for a family over a base with OnlyScalars, error is constant.
-/

variable {R K : Type} [CommRing R] [Field K]

lemma ideal_map_nil {I : Ideal R} (h : IsNilpotent I)
    {S : Type} [CommRing S] (f : R →+* S) : IsNilpotent (I.map f) := by
  obtain ⟨n,e⟩ := h
  exact ⟨n,by simp [← Ideal.map_pow,e]⟩

namespace LineMod.Trans

variable {S : Type} [CommRing S] {i : R →+* S} {M : LineMod R} {N : LineMod S}

lemma surj_of_surj (t : Trans i M N) (hi : Function.Surjective i) :
    Function.Surjective t := by
  intro y
  refine t.ind (P := fun y => ∃ x, t x = y) y (fun x => ⟨_,rfl⟩) ⟨0,map_zero t⟩ ?_ ?_
  · rintro _ _ ⟨x,rfl⟩ ⟨z,rfl⟩
    exact ⟨_,map_add t x z⟩
  · rintro s _ ⟨x,rfl⟩
    obtain ⟨r,rfl⟩ := hi s
    exact ⟨_,t.map_smul r x⟩

lemma frame_surj_of_nil (t : Trans i M N) (hi : Function.Surjective i)
    (h : IsNilpotent (RingHom.ker i)) : Function.Surjective t.frame := by
  rintro ⟨v,hv⟩
  obtain ⟨x,rfl⟩ := t.surj_of_surj hi v
  refine ⟨⟨x,?_⟩,rfl⟩
  change M.IsFrame x
  change N.IsFrame (t x) at hv
  rw [isFrame_iff_coeff] at *
  rw [coeff,Ideal.eq_top_iff_one,Ideal.mem_map_iff_of_surjective i hi] at hv
  obtain ⟨a,ha,e⟩ := hv
  have m : 1-a ∈ RingHom.ker i := RingHom.mem_ker.mpr (by simp [e])
  have n : IsNilpotent (1-a) := by
    obtain ⟨k,e⟩ := h
    exact ⟨k,by simpa [e] using Ideal.pow_mem_pow m k⟩
  exact Ideal.eq_top_of_isUnit_mem _ ha (by simpa using n.isUnit_one_sub)

end LineMod.Trans

namespace Sch.SingleCover

variable {X : Sch R} (H : X.SingleCover) {M : LineBundle X}

/-- The amount by which a frame over the cover fails to descend. -/
def defect (e : (M.modAt H.p).Frame) : H.q :=
  ((M.transport H.i).frame e).coord (M.transport H.j e.val) - 1

lemma defect_iff (e : (M.modAt H.p).Frame) (D : H.q) :
    D = H.defect e ↔ (1+D) • M.transport H.i e.val = M.transport H.j e.val := by
  rw [defect,eq_sub_iff_add_eq,add_comm,LineMod.Frame.eq_coord_iff]
  rfl

lemma defect_zero :
    (∃ e : (M.modAt H.p).Frame, 0 = H.defect e) ↔ M.cl = 0 := by
  simp only [defect_iff,add_zero,one_smul]
  constructor
  · rintro ⟨e,h⟩
    exact H.trivial (v := e) (LineMod.Frame.ext h)
  · intro h
    obtain ⟨f⟩ := M.cl_eq_zero.mp h
    exact ⟨⟨_,f.frameSection_isFrame.app H.p.x⟩,
      (f.frameSection.transport H.i).trans (f.frameSection.transport H.j).symm⟩

lemma defect_smul (e : (M.modAt H.p).Frame) (u : H.pˣ) (E : H.q) :
    E = H.defect (u • e) ↔
    H.i.φ u * (1+E) = H.j.φ u * (1+H.defect e) := by
  have h := (H.defect_iff e _).mp rfl
  have inj : Function.Injective (fun a : H.q => a • M.transport H.i e.val) :=
    ((M.transport H.i).frame e).coord.symm.injective
  rw [defect_iff,LineMod.Frame.val_smul,LineMod.Trans.map_smul,LineMod.Trans.map_smul,
    ← h,smul_smul,smul_smul,mul_comm (1+E)]
  exact inj.eq_iff

lemma scalars (hs : X.OnlyScalars) (x : H.p) (e : H.i.φ x = H.j.φ x) :
    ∃ c, H.p.ι c = x := by
  obtain ⟨f,rfl⟩ := H.func_desc e
  obtain ⟨c,rfl⟩ := hs f
  exact ⟨c,(eval_algebraMap ..).symm⟩

end Sch.SingleCover

attribute [local instance] Test.algebra

namespace Sch

variable {X : Sch K} {S : Test K}

namespace Arg

abbrev bcUnder (p : X.Arg) (T : Test S) : ((X.bc S.ι).bc T.ι).Arg :=
  p.bc (S.under T)

def bcArrow (p : X.Arg) (T : Test S) :
    p.bc S ⟶ (p.bcUnder T).unbc T.ι :=
  ⟨⟨Test.tensorMap p (S.to T),Test.tensorMap_over p (S.to T)⟩,
    (factor (p.includeRight S) (p.includeRight (S.under T))
      (Test.tensorMap p (S.to T)) (RingHom.ext fun y => by
        change Test.tensorMap p (S.to T) (1 ⊗ₜ[K] y) = 1 ⊗ₜ[K] y
        rw [Test.tensorMap_tmul,map_one])).comm⟩

abbrev Hom.bcUnder {p q : X.Arg} (i : p ⟶ q) (T : Test S) :
    p.bcUnder T ⟶ q.bcUnder T := i.bc (S.under T)

lemma bcSquare {p q : X.Arg} (i : p ⟶ q) (T : Test S) :
    i.bc S ≫ q.bcArrow T = p.bcArrow T ≫ (i.bcUnder T).unbc := by
  refine hom_ext (RingHom.ext fun x => ?_)
  induction x using _root_.TensorProduct.inductionOn with
  | add => simp only [map_add, *]
  | tmul r a =>
    change Test.tensorMap q (S.to T) ((i.bc S).φ (r ⊗ₜ[K] a)) = (i.bc (S.under T)).φ (Test.tensorMap p (S.to T) (r ⊗ₜ[K] a))
    rw [bc_tmul,Test.tensorMap_tmul,Test.tensorMap_tmul,bc_tmul]

end Arg

namespace SingleCover

variable (H : X.SingleCover)

def gauge : GaugeFix K H.p H.q :=
  let h := GaugeFix.exists_split H.i.base.alg H.j.base.alg
  ⟨_,_,h.choose,h.choose_spec⟩

lemma gauge_i (x : S ⊗[K] H.p) :
    (H.gauge.bc S).i x = (H.bc S).i.φ x := by
  induction x using _root_.TensorProduct.inductionOn with
  | add => simp only [map_add, *]
  | tmul r a => exact (H.gauge.bc_i r a).trans (Arg.bc_tmul H.i r a).symm

lemma gauge_j (x : S ⊗[K] H.p) :
    (H.gauge.bc S).j x = (H.bc S).j.φ x := by
  induction x using _root_.TensorProduct.inductionOn with
  | add => simp only [map_add, *]
  | tmul r a => exact (H.gauge.bc_j r a).trans (Arg.bc_tmul H.j r a).symm

variable {M : LineBundle (X.bc S.ι)}

/-- Normalized deviation from triviality around the locus given by I. -/
def Error (M : LineBundle (X.bc S.ι)) (I : Ideal S) (D : S ⊗[K] H.q) : Prop :=
  GaugeFix.near I D ∧ (H.gauge.bc S).p D = 0 ∧
  ∃ e : (M.modAt (H.bc S).p).Frame, D = (H.bc S).defect e

variable {I : Ideal S}

lemma error_zero : H.Error M I 0 ↔ M.cl = 0 := by
  rw [Error, map_zero, defect_zero, and_iff_right (zero_mem _), and_iff_right rfl]

lemma adj_iff (e : (M.modAt (H.bc S).p).Frame) (u : (H.bc S).pˣ)
    (E : S ⊗[K] H.q) :
    (H.gauge.bc S).Adj u ((H.bc S).defect e) E ↔ E = (H.bc S).defect (u • e) := by
  rw [GaugeFix.Adj, gauge_i, gauge_j]
  exact ((H.bc S).defect_smul ..).symm

lemma error_unique (hs : X.OnlyScalars) (hI : IsNilpotent I)
    {D E} (hD : H.Error M I D) (hE : H.Error M I E) : D = E := by
  obtain ⟨d,d',e,rfl⟩ := hD
  obtain ⟨f,f',z,rfl⟩ := hE
  exact (H.gauge.bc S).unique
    (fun x => by rw [gauge_i,gauge_j]; exact (H.bc S).scalars (hs.bc _) _)
    hI d f d' f' (z.ratio e).isUnit ((H.adj_iff _ _ _).mpr (by simp))

lemma error_normalize (hI : IsNilpotent I) (e : (M.modAt (H.bc S).p).Frame)
    (he : GaugeFix.near I (show S ⊗[K] H.q from (H.bc S).defect e)) :
    ∃ D, H.Error M I D := by
  obtain ⟨_,D,⟨u,rfl⟩,h,d,d'⟩ := (H.gauge.bc S).normalize hI he
  exact ⟨D,d,d',_,(H.adj_iff e u D).mp h⟩

abbrev bcMore (M : LineBundle (X.bc S.ι)) (T : Test S) :
    LineBundle (X.bc (S.under T).ι) := M.bc T.ι

abbrev transMore (M : LineBundle (X.bc S.ι)) (p : X.Arg) (T : Test S) :
    LineMod.Trans (Test.tensorMap p (S.to T)) (M.modAt (p.bc S))
      ((bcMore M T).modAt (p.bc (S.under T))) := M.transport (p.bcArrow T)

lemma transSquare {p q : X.Arg} (i : p ⟶ q) (T : Test S)
    (v : M.modAt (p.bc S)) :
    transMore M q T (M.transport (i.bc S) v) =
    (bcMore M T).transport (i.bc (S.under T)) (transMore M p T v) := by
  have h := M.transport_transport (i.bc S) (q.bcArrow T) v
  rw [Arg.bcSquare,← M.transport_transport] at h
  exact h

lemma defect_map (T : Test S) (e : (M.modAt (H.bc S).p).Frame) :
    Test.tensorMap H.q (S.to T) ((H.bc S).defect e) =
    (H.bc (S.under T)).defect ((transMore M H.p T).frame e) := by
  apply ((H.bc (S.under T)).defect_iff ..).mpr
  have h := congrArg (transMore M H.q T) (((H.bc S).defect_iff e _).mp rfl)
  rw [LineMod.Trans.map_smul,map_add,map_one] at h
  have hi := transSquare (M := M) H.i T e.val
  have hj := transSquare (M := M) H.j T e.val
  exact (congrArg (_ • ·) hi.symm).trans (h.trans hj)

lemma error_map (T : Test S) (J : Ideal T) (h : I.map T.ι ≤ J) {D}
    (e : H.Error M I D) :
    H.Error (bcMore M T) J (Test.tensorMap H.q (S.to T) D) := by
  obtain ⟨n,p,v,rfl⟩ := e
  exact ⟨Test.tensorMap_near _ (S.to T) h n, (H.gauge.bc_p_map ..).trans (by rw [p,map_zero]),
    _, H.defect_map T v⟩

lemma error_exists (hI : IsNilpotent I)
    (h : (M.bc (Ideal.Quotient.mk I)).cl = 0) :
    ∃ D, H.Error M I D := by
  let T := Test.of (Ideal.Quotient.mk I)
  have hs : Function.Surjective (S.to T).φ := Ideal.Quotient.mk_surjective
  have k (p : X.Arg) :
      RingHom.ker (Test.tensorMap p (S.to T)) = I.map (algebraMap S (S ⊗[K] p)) := by
    rw [Test.tensorMap_ker _ hs, show RingHom.ker (S.to T).φ = I from Ideal.mk_ker]
  obtain ⟨e,he⟩ := (H.bc (S.under T)).defect_zero (M := bcMore M T) |>.mpr h
  obtain ⟨v,rfl⟩ := (transMore M H.p T).frame_surj_of_nil (Test.tensorMap_surjective _ hs)
    (by rw [k]; exact ideal_map_nil hI _) e
  refine H.error_normalize hI v ?_
  rw [GaugeFix.near,← k]
  exact RingHom.mem_ker.mpr ((H.defect_map T v).trans he.symm)

end SingleCover

lemma OnlyScalars.constant {Y : Sch R} (h : Y.OnlyScalars)
    (v : ∀ T : Test R, (Y.bc T.ι).Const → T)
    (hv : ∀ (T : Test R) (y : (Y.bc T.ι).Const) (U : Test T),
      v (T.under U) (y.bc U.ι) = U.ι (v T y))
    (T : Test R) (y z : (Y.bc T.ι).Const) : v T y = v T z := by
  obtain ⟨a,e⟩ := Y.exists_func (fun {_} _ {f} x => v (.of f) (.ofPoint x)) (by
    rintro _ _ _ _ f _ i rfl x
    rw [← Const.ofPoint_bc]
    exact hv (.of f) _ (.of i))
  obtain ⟨b,rfl⟩ := h a
  obtain ⟨y',rfl⟩ := Const.ofPoint_surjective _ _ y
  obtain ⟨z',rfl⟩ := Const.ofPoint_surjective _ _ z
  exact (e y').symm.trans (by rw [eval_algebraMap,← eval_algebraMap z']; exact e z')

variable {Y : Sch S}

lemma OnlyScalars.constant_tensor (h : Y.OnlyScalars)
    {A : Type} [CommRing A] [Algebra K A]
    (v : ∀ T : Test S, (Y.bc T.ι).Const → (S.under T) ⊗[K] A)
    (hv : ∀ (T : Test S) (y : (Y.bc T.ι).Const) (U : Test T),
      v (T.under U) (y.bc U.ι) = Test.tensorMap A ((S.under T).to U) (v T y))
    (T : Test S) (y z : (Y.bc T.ι).Const) : v T y = v T z := by
  let b := Module.Free.chooseBasis K A
  apply (b.baseChange (S.under T)).repr.injective
  ext k
  refine h.constant (fun V w => (b.baseChange (S.under V)).repr (v V w) k) ?_ T y z
  intro V w U
  rw [hv]
  exact Test.tensorMap_repr b ((S.under V).to U) _ k

lemma bc_zero_of_kernel {Z : Sch R} {p : Z.Pics} {I : Ideal R}
    (h : Z.bcCls (Ideal.Quotient.mk I) p = 0)
    {T : Type} [CommRing T] {f : R →+* T} (e : I ≤ RingHom.ker f) :
    Z.bcCls f p = 0 := by
  let i := Ideal.Quotient.lift I f e
  have w : i.comp (Ideal.Quotient.mk I) = f := by ext; simp [i]
  rw [← w,← bcCls_bcCls,h,map_zero]

theorem nilFamily (H : X.SingleCover) (hx : X.OnlyScalars) (hy : Y.OnlyScalars)
    {I : Ideal S} (hI : IsNilpotent I) {p : ((X.bc S.ι).prod Y).Pics}
    (h : ((X.bc S.ι).prod Y).bcCls (Ideal.Quotient.mk I) p = 0)
    {o : Y.Const} (ho : (o.right (X.bc S.ι)).pullCls p = 0)
    (y : Y.Const) : (y.right (X.bc S.ι)).pullCls p = 0 := by
  induction p using Pics.induction with
  | _ M =>
  have ex (T : Test S) (z : (Y.bc T.ι).Const) :
      ∃ D, H.Error (S := S.under T) (M.sliceConst z) (I.map T.ι) D := by
    refine H.error_exists (ideal_map_nil hI _) ?_
    let q := Ideal.Quotient.mk (I.map T.ι)
    have e : I ≤ RingHom.ker (q.comp T.ι) := fun a ha =>
      RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))
    change ((z.bc q).right ((X.bc S.ι).bc (q.comp T.ι))).pullCls
        (((X.bc S.ι).prod Y).bcCls (q.comp T.ι) M.cl) = 0
    rw [bc_zero_of_kernel h e, map_zero]
  choose v hv using ex

  have const : v (.self S) y = v (.self S) o := by
    refine hy.constant_tensor v ?_ _ _ _
    intro T z U
    exact H.error_unique hx (ideal_map_nil hI _) (hv (T.under U) (z.bc U.ι))
      (H.error_map (S := S.under T) (M := M.sliceConst z) (I := I.map T.ι)
        U (I.map (U.ι.comp T.ι)) (by rw [Ideal.map_map]) (hv T z))
  have zero : v (.self S) y = 0 :=
    const.trans (H.error_unique hx (ideal_map_nil hI _) (hv (.self S) o) (H.error_zero.mpr ho))
  have k := hv (.self S) y
  rw [zero] at k
  exact H.error_zero.mp k

end Sch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
