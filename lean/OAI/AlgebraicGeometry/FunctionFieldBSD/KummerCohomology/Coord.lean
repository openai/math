module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Chern
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.ExpU

/-!
# Coordinates via Kummer roots
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

variable {X Y : Scheme.{0}} {i : ℤ}

open OAI.NumberTheory.Transcendence.PeriodRelations.Picard

lemma pull_switch {R : Type} [Ring R] (f : X ⟶ Y) (x : (AbSh.const (EtSite Y) R).H i) :
    Et.pullH R f i (switch Y R i x) =
      switch X R i ((AbSh.Arrow.const (EtSite.map f) (.id R)).H i x) := by
  rw [switch, switch, Constant.switch_arrow, Cx.single.map_id]
  rfl

lemma post_switch {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (x : (AbSh.const (EtSite X) A).H i) :
    (Et.post X f).H i (switch X A i x) =
      switch X B i ((AbSh.Hom.const _ f).H i x) := by
  rw [Et.post, ← CxSh.Hom.rg_arrow, ← AbSh.Hom.arrow_H]
  exact (Constant.switch_arrow (.id _) f i x).symm

variable {m n : ℕ}

open KummerRoot (On Const constArrow)

def expMu (z : On n X) : (Const n X).Hom (mu n X) where
  app x := (z.expSh.app x).codRestrict _ (fun _ => (z.expSh_exact x _).mpr ⟨_,rfl⟩)
  map := z.expSh.map

lemma incl_expMu (z : On n X) : (incl n X).comp (expMu z) = z.expSh := rfl

lemma expMu_app (z : On n X) (x : X.GeomPt) (a : ZMod n) :
    (expMu z).app x a = rootAt (z.map x.germ) a :=
  Subtype.ext (z.expSh_app x a)

lemma expMu_bijective (z : On n X) (x : X.GeomPt) :
    Bijective ((expMu z).app x) := by
  rw [funext (expMu_app z x)]
  exact bijective_rootAt _

lemma muMap_expMu (z : On n Y) (f : X ⟶ Y) :
    (muMap n f).comp (expMu z).arrow =
    (expMu (z.pull f)).arrow.comp (constArrow n f) := by
  apply incl_arrow_ext
  rw [← AbSh.Arrow.comp_assoc, incl_muMap, AbSh.Arrow.comp_assoc,
    ← AbSh.Arrow.comp_assoc _ _ (constArrow n f), ← AbSh.Hom.comp_arrow,
    ← AbSh.Hom.comp_arrow, incl_expMu, incl_expMu]
  exact (z.expSh_pull f).symm

lemma lowerMu_expMu (d : m ∣ n) (z : On n X) :
    (lowerMu d X).comp (expMu z) =
    (expMu (z.lower d)).comp
      (AbSh.Hom.const _ (ZMod.castHom d (ZMod m)).toAddMonoidHom) := by
  ext x a
  apply incl_injective
  change (n/m) • KummerRoot.unitD0 (z.exp a) x =
    KummerRoot.unitD0 ((z.lower d).exp (ZMod.castHom d (ZMod m) a)) x
  rw [KummerRoot.exp_lower, KummerRoot.unitD0_pow]
  rfl

lemma relation_expMu (z z' : On n X) (a b : ℕ) (h : z.ζ ^ a = z'.ζ ^ b) :
    a • expMu z = b • expMu z' := by
  ext x c
  apply incl_injective
  have e : z.exp c ^ a = z'.exp c ^ b := by
    ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, KummerRoot.exp_val,
      KummerRoot.exp_val, pow_right_comm, h, pow_right_comm]
  simp only [AbSh.Hom.nsmul_app]
  have hx := congrArg KummerRoot.unitD0 e
  rw [KummerRoot.unitD0_pow, KummerRoot.unitD0_pow] at hx
  exact congrFun hx x

/-- Exponential isomorphism from constant to μ cohomology. -/
def exp (z : On n X) (i : ℤ) : Et.cohom (ZMod n) X i ≃+ H n X i :=
  (switch X _ i).symm.trans
    (AddEquiv.ofBijective _ ((expMu z).bijective_H (expMu_bijective z) i))

lemma exp_switch (z : On n X) (x : (Const n X).H i) :
    exp z i (switch X _ i x) = (expMu z).H i x := by
  rw [exp, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  rfl

lemma pull_exp (z : On n Y) (f : X ⟶ Y) (x : Et.cohom (ZMod n) Y i) :
    pull n i f (exp z i x) = exp (z.pull f) i (Et.pullH (ZMod n) f i x) := by
  obtain ⟨x,rfl⟩ := (switch Y _ i).surjective x
  rw [pull_switch, exp_switch, exp_switch, pull, ← AbSh.Hom.arrow_H,
    ← AddMonoidHom.comp_apply, ← AbSh.Arrow.comp_H, muMap_expMu, AbSh.Arrow.comp_H,
    AbSh.Hom.arrow_H]
  rfl

lemma lower_exp (d : m ∣ n) (z : On n X) (x : Et.cohom (ZMod n) X i) :
    lower d X i (exp z i x) = exp (z.lower d) i
      ((Et.post X (ZMod.castHom d (ZMod m)).toAddMonoidHom).H i x) := by
  obtain ⟨x,rfl⟩ := (switch X _ i).surjective x
  rw [post_switch, exp_switch, exp_switch, lower,
    ← AddMonoidHom.comp_apply, ← AbSh.Hom.comp_H, lowerMu_expMu, AbSh.Hom.comp_H]
  rfl

lemma relation_exp (z z' : On n X) (a b : ℕ) (h : z.ζ ^ a = z'.ζ ^ b)
    (x : Et.cohom (ZMod n) X i) :
    a • exp z i x = b • exp z' i x := by
  obtain ⟨x,rfl⟩ := (switch X _ i).surjective x
  rw [exp_switch, exp_switch]
  have e := congrArg (AbSh.Hom.HAdd i) (relation_expMu z z' a b h)
  rw [map_nsmul, map_nsmul] at e
  exact DFunLike.congr_fun e x

lemma toU_exp (z : On n X) (x : Et.cohom (ZMod n) X i) :
    toU n X i (exp z i x) = expU z i x := by
  change (incl n X).H i ((expMu z).H i ((switch X _ i).symm x)) = _
  rw [← AddMonoidHom.comp_apply, ← AbSh.Hom.comp_H, incl_expMu]
  rfl

lemma toBr_exp (z : On n X) (x : Et.cohom (ZMod n) X 2) :
    toBr n X (exp z 2 x) = expU z 2 x := toU_exp ..

lemma exp_conn (z : On n X) {j : ℤ} (e : i+1 = j) (x : HU X i) :
    exp z j (switch X _ j (z.ses.conn e x)) = conn (.of_root z) e x := by
  rw [exp_switch]
  have t := z.ses.conn_natural (Good.of_root z).shortExact (expMu z)
    (.id _) (.id _) (incl_expMu z) rfl e x
  rw [AbSh.Hom.id_H] at t
  exact t.symm

lemma exp_c1 (z : On n X) (L : X.Line) :
    exp z 2 (z.c1 L) = c1 (.of_root z) (X.pic L) := by
  rw [KummerRoot.c1, map_neg, c1, AddMonoidHom.comp_apply, lineClass_pic, map_neg]
  exact congrArg Neg.neg (exp_conn z (j := 2) rfl (frameEt L))

lemma pullU_expU (z : On n Y) (f : X ⟶ Y) (x : Et.cohom (ZMod n) Y i) :
    pullU i f (expU z i x) = expU (z.pull f) i (Et.pullH (ZMod n) f i x) := by
  rw [← toU_exp, ← toU_pull, pull_exp, toU_exp]

lemma expU_c1 (z : On n X) (L : X.Line) :
    expU z 2 (z.c1 L) = 0 := by
  rw [← toU_exp, exp_c1]
  exact ((les (.of_root z)).left (i := 1) (j := 2) rfl _).mpr ⟨_,rfl⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
