module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.JacPrimitive
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.IsPlus
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.JacIso
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Rigidity
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange

/-! # From a product extending addition to an AV. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

open SFT

scoped instance {S : Scheme.{0}} (V W : SFT S) [Smooth V.π] [Smooth W.π] : Smooth (V.prod W).π :=
  inferInstanceAs (Smooth (Limits.pullback.fst V.π W.π ≫ V.π))

scoped instance {S : Scheme.{0}} (V W : SFT S) [IsProper V.π] [IsProper W.π] : IsProper (V.prod W).π :=
  inferInstanceAs (IsProper (Limits.pullback.fst V.π W.π ≫ V.π))

variable {R S : Type} [CommRing R] [CommRing S] {p : R →+* S}
    {A : AGp (Sp S)} {X : SchFT R} {a : Cart (Sp.map p) A.alg X}
    {m : X.prod X ⟶ X}
    {T : Type} [CommRing T]

structure Law (A : AGp (Sp S)) {X : SchFT R} (a : Cart (Sp.map p) A.alg X)
    (m : X.prod X ⟶ X) : Prop where
  jac : Jac p
  av : A.AbVar
  plus : IsPlus A a m

namespace Law

def op (m : X.prod X ⟶ X) {t : (Sp R).pt T} (x y : X.pt t) : X.pt t :=
  m.pt (pairPt x y)

def red (A : AGp (Sp S)) {X : SchFT R} (a : Cart (Sp.map p) A.alg X)
    (s : (Sp S).pt T) :
    X.pt ((Sp.map p).pt s) ≃ A.pt s :=
  ((A.rawEquiv s).trans (a.ptEquiv s)).symm

variable (L : Law A a m)
include L

lemma add {s : (Sp S).pt T} (x y : A.pt s) :
    (red A a s).symm (x+y) =
      op m ((red A a s).symm x) ((red A a s).symm y) := by
  have := Cart.Comm.pt L.plus (pairPt (A.rawEquiv s x) (A.rawEquiv s y))
  rw [AGp.addHom_pair, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Cart.prod_pt, fst_pairPt, snd_pairPt] at this
  exact this

lemma red_op (s : (Sp S).pt T) (x y : X.pt ((Sp.map p).pt s)) :
    red A a s (op m x y) = red A a s x + red A a s y := by
  apply (red A a s).symm.injective
  rw [L.add]
  simp

variable [Smooth X.π] [IsProper X.π]

lemma shear : IsIso (pair (fst _ _) m) := by
  refine L.jac.isoPt _ fun s => ?_
  let e := (prodPtEquiv X X _).trans ((red A a s).prodCongr (red A a s))
  rw [← Bijective.of_comp_iff' e.bijective]
  convert (Equiv.prodCongrRight (Equiv.addLeft (G := A.pt s))).bijective.comp e.bijective using 1
  funext x
  simp only [comp_apply]
  rw [pair_pt]
  change (red A a s ((fst _ _).pt _), red A a s ((snd _ _).pt _)) =
    (_, red A a s ((fst _ _).pt x) + red A a s ((snd _ _).pt x))
  rw [fst_pairPt, snd_pairPt, ← L.red_op, op, pairPt_fst_snd]
  rfl

variable {t : (Sp R).pt T}

/-- Left translations are bijective in each fiber of the point functor. -/
lemma translation (x : X.pt t) : Bijective (op m x) := by
  let k := pair (fst _ _) m
  have : IsIso k := L.shear
  have hk : Bijective (k.pt (s := t)) := by
    refine ⟨LeftInverse.injective (g := (inv k).pt) ?_,
      RightInverse.surjective (g := (inv k).pt) ?_⟩
    · intro v
      rw [← pt_comp, IsIso.hom_inv_id, pt_id]
    · intro v
      rw [← pt_comp, IsIso.inv_hom_id, pt_id]
  constructor
  · intro y z h
    unfold op at h
    have e : pairPt x y = pairPt x z := hk.1 (by simp [k,h])
    simpa using congrArg (snd _ _).pt e
  · intro y
    obtain ⟨v,e⟩ := hk.2 (pairPt x y)
    rw [pair_pt] at e
    obtain rfl : (fst _ _).pt v = x := by simpa using congrArg (fst _ _).pt e
    exact ⟨(snd _ _).pt v, by simpa [op] using congrArg (snd _ _).pt e⟩

omit L [Smooth X.π] [IsProper X.π] in
lemma red_zero (s : (Sp S).pt T) :
    ((red A a s).symm 0).val = (A.zeroHom.hom ≫ a.hom).pt s := by
  rw [← AGp.run_zeroHom (basePt s), Scheme.pt.pt_comp]
  rfl

lemma compare {V : SchFT R} [IsProper V.π] (b : Bijective V.π.appTop)
    (f g : V ⟶ X)
    (e : ∀ {T : Type} [CommRing T] (s : (Sp S).pt T) (v : V.pt ((Sp.map p).pt s)),
      red A a s (f.pt v) = red A a s (g.pt v)) :
    ∃ c : base _ ⟶ X, ∀ {T : Type} [CommRing T] {t : (Sp R).pt T} (v : V.pt t),
      op m (f.pt v) (c.pt (basePt t)) = g.pt v := by
  let k := pair (fst _ _) m
  have : IsIso k := L.shear
  let r := pair f g ≫ inv k
  let d := r ≫ snd _ _
  have h {T : Type} [CommRing T] {t : (Sp R).pt T} (v : V.pt t) :
      op m (f.pt v) (d.pt v) = g.pt v := by
    have hh : k.pt (r.pt v) = pairPt (f.pt v) (g.pt v) := by
      rw [← pt_comp]; simp [r]
    rw [pair_pt] at hh
    rw [← show (fst _ _).pt (r.pt v) = f.pt v by simpa using congrArg (fst _ _).pt hh,
      pt_comp r, op, pairPt_fst_snd]
    simpa using congrArg (snd _ _).pt hh
  obtain ⟨c,hc⟩ := L.jac.constant b d (A.zeroHom.hom ≫ a.hom) (by
    intro T _ s v
    have hz := e s v
    rw [← h v,L.red_op] at hz
    have hz : red A a s (d.pt v) = 0 := by simpa using hz.symm
    rw [← red_zero, ← hz, Equiv.symm_apply_apply])
  refine ⟨c, fun v => ?_⟩
  rw [← h v, hc, pt_comp, Subsingleton.elim (V.toBase.pt v) (basePt _)]

variable [AGp.RigidTheory] [IsNoetherianRing R]

private lemma exists_e :
    ∃ c : base _ ⟶ X, ∀ {T : Type} [CommRing T] {t : (Sp R).pt T} (x : X.pt t),
      op m x (c.pt (basePt t)) = x := by
  simpa using L.compare (L.jac.primitive L.av a) (𝟙 _) (𝟙 _) (fun _ _ => rfl)

-- Private chosen origin
private def c : base _ ⟶ X := L.exists_e.choose
private def z (t : (Sp R).pt T) : X.pt t := L.c.pt (basePt t)
private lemma op_z (x : X.pt t) : op m x (L.z t) = x := L.exists_e.choose_spec x

lemma agree {V : SchFT R} [IsProper V.π] (b : Bijective V.π.appTop)
    (f g : V ⟶ X)
    (e : ∀ {T : Type} [CommRing T] (s : (Sp S).pt T) (v : V.pt ((Sp.map p).pt s)),
      red A a s (f.pt v) = red A a s (g.pt v))
    (v₀ v : V.pt t) (he : f.pt v₀ = g.pt v₀) : f.pt v = g.pt v := by
  obtain ⟨d,hd⟩ := L.compare b f g e
  have hz : d.pt (basePt t) = L.z t :=
    (L.translation (f.pt v₀)).1 (by rw [hd,L.op_z,he])
  rw [← hd v,hz,L.op_z]

omit L [IsProper X.π] [Smooth X.π] [AGp.RigidTheory] [IsNoetherianRing R] in
private lemma pair_pt_op {V : SchFT R} (f g : V ⟶ X) (v : V.pt t) :
    (pair f g ≫ m).pt v = op m (f.pt v) (g.pt v) := by
  rw [pt_comp,pair_pt,op]

lemma comm (x y : X.pt t) : op m x y = op m y x := by
  have h := L.agree (L.jac.primitive (L.av.prod L.av) (a.prod a))
    (pair (fst _ _) (snd _ _) ≫ m)
    (pair (snd _ _) (fst _ _) ≫ m)
    (by intros; rw [pair_pt_op,pair_pt_op,L.red_op,L.red_op,add_comm])
    (pairPt x x) (pairPt x y)
  simpa only [pair_pt_op, fst_pairPt, snd_pairPt, true_implies] using h

lemma assoc (x y w : X.pt t) : op m (op m x y) w = op m x (op m y w) := by
  let i := fst _ X ≫ fst X X
  let j := fst _ X ≫ snd X X
  let k := snd (X.prod X) X
  have h := L.agree (L.jac.primitive ((L.av.prod L.av).prod L.av) ((a.prod a).prod a))
    (pair (pair i j ≫ m) k ≫ m) (pair i (pair j k ≫ m) ≫ m)
    (by intros; simp only [pair_pt_op,L.red_op,add_assoc])
    (pairPt (pairPt x y) (L.z t)) (pairPt (pairPt x y) w)
  simp only [pair_pt_op] at h
  simpa only [i, j, k, pt_comp, fst_pairPt, snd_pairPt, L.op_z, true_implies] using h

private lemma z_op (x : X.pt t) : op m (L.z t) x = x := by rw [L.comm,L.op_z]

lemma axes : ∃ c : base _ ⟶ X,
    pair (𝟙 X) (X.toBase ≫ c) ≫ m = 𝟙 _ ∧
    pair (X.toBase ≫ c) (𝟙 X) ≫ m = 𝟙 _ ∧
    (Cart.base (Sp.map p)).Comm a A.zeroHom c := by
  refine ⟨L.c,?_,?_,?_⟩
  · refine Hom.ext_pt _ _ fun x => ?_
    rw [pair_pt_op,pt_comp,pt_id,Subsingleton.elim (X.toBase.pt x) (basePt _)]
    exact L.op_z x
  · refine Hom.ext_pt _ _ fun x => ?_
    rw [pair_pt_op,pt_comp,pt_id,Subsingleton.elim (X.toBase.pt x) (basePt _)]
    exact L.z_op x
  · apply Scheme.Hom.ext_pt
    intro T _ s
    let t := (Sp.map p).pt s
    have hz := L.red_op s (L.z t) (L.z t)
    rw [L.op_z] at hz
    have eq : red A a s (L.z t) = 0 := by simpa using hz.symm
    rw [← red_zero, ← eq, Equiv.symm_apply_apply, Scheme.pt.pt_comp]
    rfl

private def gp : AGp (Sp R) where
  alg := X
  grp t :=
    letI : Add (X.pt t) := ⟨op m⟩
    letI : Zero (X.pt t) := ⟨L.z t⟩
    letI : Neg (X.pt t) := ⟨fun x => ((L.translation x).2 (L.z t)).choose⟩
    { add := op m
      add_comm := L.comm
      add_assoc := L.assoc
      zero := L.z t
      add_zero := L.op_z
      zero_add := L.z_op
      neg := fun x => ((L.translation x).2 (L.z t)).choose
      neg_add_cancel := fun x =>
        (L.comm _ x).trans ((L.translation x).2 (L.z t)).choose_spec
      nsmul := nsmulRec
      zsmul := zsmulRec }
  naturality := by
    intro T T' _ _ t t' φ e x y
    subst t'
    change (op m x y).map φ = op m (x.map φ) (y.map φ)
    rw [op, op, ← Hom.pt_map, map_pairPt]

lemma lift [IsProjective X.π] :
    ∃ B : AGp (Sp R), B.AbVar ∧ Nonempty (AGp.Cart (Sp.map p) A B) := by
  refine ⟨L.gp, ⟨⟨inferInstanceAs (Smooth X.π), L.jac.geo (X := X) L.av a⟩,
    inferInstanceAs (IsProjective X.π)⟩, ⟨⟨a, ?_⟩⟩⟩
  intro T _ s t e x y
  subst t
  exact L.add x y

end Law
end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
