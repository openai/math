module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DPower
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Cross

/-!
# Lifting through a projective sub-bundle

Cohomological consequences used on a diagonal blowup-square with P-bundle
exceptional divisor.
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

namespace FCx

variable {K : Type} [Field K] {A B E : FCx K}

lemma incH (f : A.Hom B) {p n} (x) :
    (B.incl p).H n ((f.fil p).H n x) = f.cx.H n ((A.incl p).H n x) := by
  induction x using Cx.induction with
  | cls => rfl

lemma lift (j : B.Hom E) (f : A.Hom B) (h : (j.comp f).Good) {p n}
    (y : (E.fil p).H n) :
    ∃ x, (j.fil p).H n x = y ∧
      ((E.incl p).H n y = 0 → (B.incl p).H n x = 0) := by
  obtain ⟨s,rfl⟩ := (h p n).2 y
  refine ⟨(f.fil p).H n s,?_,?_⟩
  · induction s using Cx.induction with
    | cls => rfl
  · rw [incH,incH]
    intro z
    rw [(h.cx n).1 (z.trans (map_zero _).symm),map_zero]

end FCx

namespace DR

open CategoryTheory NumberTheory.Langlands.AG HTheory Axis FCx

variable {K : Type} [Field K] {d : ℕ} {E B X Y : Over (spec K)}
    (j : E ⟶ B) (g : B ⟶ X)

@[expose] public def Lifts (j : E ⟶ B) : Prop :=
  ∀ p n (y : H (tail p) E n),
    ∃ x, pull _ j n x = y ∧
      (lower (full_tail p) E n y = 0 → lower (full_tail p) B n x = 0)

lemma through (a : (δ K d).Hom (total B)) :
    (move j).comp (evaluate g a).desc = (evaluate (j ≫ g) ((move j).comp a)).desc := by
  rw [evaluate_natural g (j ≫ g) j (𝟙 _) (Category.comp_id _).symm,
    move_id,tensor_id]
  rfl

variable {F : First K}

public lemma First.Proj.lifts [Entree] [QcSepScheme X.left] [QcSepScheme (proj K d).left]
    [IsScheme B.left] [IsScheme E.left]
    (k : F.Proj) (hd : 0 < d) {L : Pic B.left} (hb : IsPB d (j ≫ g) (Pic.pull j.left L)) :
    Lifts j := by
  obtain ⟨a,h⟩ := F.labels L d
  have t : ((move j).comp (evaluate g a).desc).Good := by
    rw [through]
    exact k.pb _ _ hd hb (h.move j)
  intro p n y
  obtain ⟨x,e,w⟩ := FCx.lift _ _ t (liftT y)
  obtain ⟨x,rfl⟩ := (liftT_bij ..).2 x
  rw [lower_liftT,lower_liftT] at w
  exact ⟨x,(liftT_bij ..).1 (by rw [liftT_pull,e]),w⟩

public lemma First.Proj.strict [Entree] [QcSepScheme X.left] [QcSepScheme (proj K d).left]
    [IsScheme B.left]
    (k : F.Proj) (hd : 0 < d) {L : Pic B.left} (hb : IsPB d g L)
    {n p} {x : H full X n} (hx : pull full g n x ∈ Fil B n p) :
    x ∈ Fil X n p := by
  obtain ⟨b,c⟩ := k.bundles g hd hb
  let s : GAlg.PSlot d n := ⟨⟨0,hd⟩,n,rfl⟩
  have h := c b hx s
  have e : b.coord (pull full g n x) = Pi.single s x := by
    apply b.coord.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    symm
    exact (GAlg.expand_single (pullAlg g) _ (fun i : Fin d =>
      (alg B).pow (F.chern B L) i.val) s x).trans ((alg B).cup_one s.eq _)
  rw [e,Pi.single_eq_same] at h
  exact h

/-- Descent including the tail-level statement, needed before taking the image. -/
public structure Restores (j : E ⟶ B) (p : E ⟶ X) (π : B ⟶ Y) : Prop where
  inj (n) : Function.Injective (pull full π n)
  desc (s n) (b : H (tail s) B n) (x : H (tail s) X n) :
    pull _ j n b = pull _ p n x → ∃ y, pull _ π n y = b

public lemma First.Proj.reflects [Entree] [QcSepScheme X.left] [QcSepScheme (proj K d).left]
    [IsScheme E.left]
    (k : F.Proj) (hd : 0 < d) (π : B ⟶ Y) (p : E ⟶ X) (i : X ⟶ Y)
    (w : j ≫ π = p ≫ i)
    {L : Pic E.left} (hb : IsPB d p L) (r : Restores j p π) (t : Lifts j) :
    (theory F.chern).Reflects Fil π := by
  intro n s y hy
  obtain ⟨b,e⟩ := hy
  change lower (full_tail s) B n b = pull full π n y at e
  have m : lower (full_tail s) E n (pull _ j n b) = pull full p n (pull full i n y) := by
    erw [← pull_lower,e,← pull_comp,w,pull_comp]
  obtain ⟨x,h⟩ := k.strict p hd hb ⟨_,m⟩
  obtain ⟨a,q,z⟩ := t s n (pull _ j n b - pull _ p n x)
  have z' := z (by rw [map_sub,m,← pull_lower,h,sub_self])
  obtain ⟨u,v⟩ := r.desc s n (b-a) x (by rw [map_sub,q,sub_sub_cancel])
  exact ⟨u,r.inj n (by rw [pull_lower,v,map_sub,z',sub_zero,e])⟩

end DR
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
