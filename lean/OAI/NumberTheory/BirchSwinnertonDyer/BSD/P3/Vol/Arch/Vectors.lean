module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Arch.SnapTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.SeqDetect

/-!
# Vectors and snaps

Vector calculus for Arch precision categories, and passage from
virtual projectives. In particular, reindexing, external products
and realization functors are pointed; the comparison isomorphisms
respect vectors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Arch

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound CategoryTheory Log

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] {W : C}

section
variable {I : Type*} (A : Arch W I)

instance : Control.SeqDetect (no_index A.ctrl) := by
  refine Control.SeqDetect.of_test (fun k i x =>
    (A.strict = true → x = 0) ∧ ∀ t, 1 ≤ t →
      ocost (End.asHom x) (-A.prec i + scale (A.T i) * ((2 + Growth.id)^k) (|A.u i|+t)) ≤
        ENNReal.ofReal (Real.exp (-(scale (A.T i)*t)))) ?_ ?_
  · rintro m n a ha ⟨k,h⟩
    exact ⟨ha, ⟨_, fun i => (h _ _ _).2⟩, fun str =>
      MF.ext fun i => Matrix.ext fun y x => (h i y x).1 str⟩
  · rintro m b ⟨-,⟨P,hP⟩,hz⟩
    obtain ⟨N,hN⟩ := P.power
    refine ⟨N,fun k hk i y => ⟨by intro s; rw [hz s]; rfl, fun t ht => ?_⟩⟩
    refine (ocost_mono _ ?_).trans (hP ⟨i,y,()⟩ t ht)
    dsimp
    gcongr
    have hx : 0 ≤ |A.u i| + t := add_nonneg (abs_nonneg _) (zero_le_one.trans ht)
    simp [hx]
    exact (hN _ hx).trans (pow_le_pow_right₀ (by linarith) hk)

end

/-! ## Snaps -/

variable {I J : Type} {A : Arch W I} {B : Arch W J}

/-- On vectors, build through exact (use `Vec.pushComp` explicitly
if a pointed functor structure is needed). -/
abbrev vecBuild (A : Arch W I) {X : A.Virtual} (v : Vec X) :
    Vec (A.build.obj X) :=
  Vec.push A.toPrec (Vec.push A.realize v)

/-- Strict correspondence at the vector unit. -/
def snapUnit (A : Arch W I) : A.Snap (vunit _) (vunit _) :=
  ⟨Iso.refl _⟩

section

variable {X Y : A.Virtual} {P Q : A.exact.Cat}

namespace Snap

variable (x : A.Snap X P) (y : A.Snap Y Q)

def sendVec (v : Vec X) : Vec P :=
  Vec.mk (A.snapUnit.send x v.hom)

def repVec (v : Vec X) : Vec (A.toPrec.obj P) :=
  Vec.mk (A.snapUnit.rep x v.hom)

theorem repVec_eq_push (v : Vec X) :
    x.repVec v = Vec.push A.toPrec (x.sendVec v) := rfl

theorem sendVec_bijective : Function.Bijective x.sendVec :=
  A.snapUnit.send_bijective x

theorem repVec_surjective : Function.Surjective x.repVec :=
  A.snapUnit.rep_surjective x

theorem sendVec_ap (f : X ⟶ Y) (v : Vec X) :
    y.sendVec (v.ap f) = (x.sendVec v).ap (x.send y f) :=
  Vec.ext (A.snapUnit.send_comp x y _ _)

theorem repVec_ap (f : X ⟶ Y) (v : Vec X) :
    y.repVec (v.ap f) = (x.repVec v).ap (x.rep y f) :=
  Vec.ext (A.snapUnit.rep_comp x y _ _)

theorem forget_sendVec (v : Vec X) :
    Vec.push A.forget (x.sendVec v) = v.ap x.iso.hom := by
  apply Vec.ext
  change A.forget.map (A.snapUnit.send x v.hom) = _
  rw [map_send]
  exact Category.id_comp _

theorem sendVec_stable (z : A.Snap X Q) (v : Vec X) :
    (x.sendVec v).ap (x.cmp z).hom = z.sendVec v := by
  rw [cmp_hom, ← sendVec_ap, Vec.ap_id]

theorem repVec_stable (z : A.Snap X Q) (v : Vec X) :
    (x.repVec v).ap (x.cmpP z).hom = z.repVec v := by
  rw [cmpP_hom, ← repVec_ap, Vec.ap_id]

theorem snap_sendVec (v : Vec X) :
    (A.snap X).sendVec v = Vec.push A.realize v := by
  apply Vec.push_injective A.forget
  rw [forget_sendVec]
  exact (A.trivialization.vec_realize_unit v).symm

theorem snap_repVec (v : Vec X) :
    (A.snap X).repVec v = A.vecBuild v := by
  rw [repVec_eq_push, snap_sendVec]

theorem span_sendVec {s : Set (Vec X)} (hs : Vec.Span s) :
    Vec.Span (x.sendVec '' s) :=
  ((hs.push A.realize).iso ((A.snap X).cmp x)).mono (by
    rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v,hv,by rw [← snap_sendVec, sendVec_stable]⟩)

theorem span_repVec {s : Set (Vec X)} (hs : Vec.Span s) :
    Vec.Span (x.repVec '' s) :=
  ((x.span_sendVec hs).push A.toPrec).mono (by
    rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v,hv,rfl⟩)

end Snap

variable {r : J → I} (h : A.Pass r B)

theorem Pass.vec_toPrec (v : Vec P) :
    Vec.push h.p (Vec.push A.toPrec v) =
      Vec.push B.toPrec (Vec.push h.e v) :=
  Vec.ext (h.p_toPrec_map v.hom)

theorem Snap.pull_sendVec (x : A.Snap X P) (v : Vec X) :
    Vec.push h.e (x.sendVec v) = (x.pull h).sendVec (Vec.push h.v v) :=
  Vec.ext (A.snapUnit.pull_send h x v.hom)

theorem Snap.pull_repVec (x : A.Snap X P) (v : Vec X) :
    Vec.push h.p (x.repVec v) = (x.pull h).repVec (Vec.push h.v v) :=
  Vec.ext (A.snapUnit.pull_rep h x v.hom)

theorem Pass.realizeIso_vec (v : Vec X) :
    (Vec.push h.e (Vec.push A.realize v)).ap (h.realizeIso.hom.app X) =
      Vec.push B.realize (Vec.push h.v v) := by
  rw [← Snap.snap_sendVec, Snap.pull_sendVec, ← Snap.snap_sendVec]
  exact Snap.sendVec_stable ..

theorem Pass.buildIso_vec (v : Vec X) :
    (Vec.push h.p (A.vecBuild v)).ap (h.buildIso.hom.app X) =
      B.vecBuild (Vec.push h.v v) := by
  erw [← Snap.snap_repVec, Snap.pull_repVec h, ← Snap.snap_repVec]
  exact Snap.repVec_stable ..

end

/-! ## Products -/

variable {s t : I → Subring (End W)} (h : A.Pair s t)
variable {X : (A.withS s).Virtual} {Y : (A.withS t).Virtual}
  {P : (A.withS s).exact.Cat} {Q : (A.withS t).exact.Cat}

theorem Pair.vec_toPrec (v : Vec P) (w : Vec Q) :
    Vec.push A.toPrec (Vec.prod h.e v w) =
      Vec.prod h.p (Vec.push (A.withS s).toPrec v) (Vec.push (A.withS t).toPrec w) :=
  h.exact.kron.vec_reindex h.kron (A.withS s).fromExact (A.withS t).fromExact A.fromExact v w

theorem Pair.forgetIso_vec (v : Vec P) (w : Vec Q) :
    (Vec.prod h.v (Vec.push (A.withS s).forget v) (Vec.push (A.withS t).forget w)).ap
      (h.forgetIso P Q).hom =
    Vec.push A.forget (Vec.prod h.e v w) := by
  apply Vec.ext
  refine VP.Hom.ext fun i => Proj.Hom.ext_matrix ?_
  rw [Vec.hom_ap, VP.Hom.raw_comp, h.forgetIso_hom_raw]
  erw [Category.comp_id]
  exact Matrix.ext fun z _ => (h.exact.kron.vec_prod v w i z.1 z.2).symm

variable (x : (A.withS s).Snap X P) (y : (A.withS t).Snap Y Q)
  (v : Vec X) (w : Vec Y)

theorem Snap.tensor_sendVec :
    Vec.prod h.e (x.sendVec v) (y.sendVec w) =
      (x.tensor h y).sendVec (Vec.prod h.v v w) := by
  apply Vec.push_injective A.forget
  rw [← h.forgetIso_vec, forget_sendVec, forget_sendVec, forget_sendVec,
    tensor_hom, Vec.ap_comp, Vec.prod_ap]

theorem Snap.tensor_repVec :
    Vec.prod h.p (x.repVec v) (y.repVec w) =
      (x.tensor h y).repVec (Vec.prod h.v v w) := by
  rw [repVec_eq_push, repVec_eq_push, repVec_eq_push, ← h.vec_toPrec, tensor_sendVec]

theorem Pair.realizeCompare_vec :
    (Vec.prod h.e (Vec.push (A.withS s).realize v) (Vec.push (A.withS t).realize w)).ap
      (h.realizeCompare.app X Y).hom =
    Vec.push A.realize (Vec.prod h.v v w) := by
  erw [← Snap.snap_sendVec, ← Snap.snap_sendVec, Snap.tensor_sendVec h,
    ← Snap.snap_sendVec]
  exact Snap.sendVec_stable ..

theorem Pair.buildCompare_vec :
    (Vec.prod h.p ((A.withS s).vecBuild v) ((A.withS t).vecBuild w)).ap
      (h.buildCompare.app X Y).hom =
    A.vecBuild (Vec.prod h.v v w) := by
  erw [← Snap.snap_repVec, ← Snap.snap_repVec, Snap.tensor_repVec h,
    ← Snap.snap_repVec]
  exact Snap.repVec_stable ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Arch
