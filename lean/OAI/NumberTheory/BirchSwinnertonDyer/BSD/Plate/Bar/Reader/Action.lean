module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.Bar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory.Pair.EvalPair

/-!
# Bar module structure and a primitive
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar
open CategoryTheory

open ProdCat Ar

universe u v u' v'
variable {C : Type u} {C' : Type u'} [Category.{v} C] [Category.{v'} C']
variable [ProdCat C] [ProdCat C']
variable {B X B' X' B'' X'' J : C} {n m : Ar}
open Dia

namespace Reader

variable (S : Reader B X) {A A' A'' : Theory C}

section Action

variable (P : A.Pair A' A'')

/-- Act from the base of the reader. -/
@[instance_reducible] def drum :
    Drum (A.obj B) (A'.pre S.read) (A''.pre S.read) where
  app n := (P.app _).comp (A.pull (S.p n)) (A'.obj _).id
  natural {n m} f x y := by
    change A''.pull (S.read.map f) (P.app _ (A.pull (S.p m) x) y) =
      P.app _ (A.pull (S.p n) x) _
    rw [P.natural, ← A.pull_comp, S.map_p]
    rfl

lemma drum_app (n : Ar) (x y) :
    (S.drum P).app n x y = P.app _ (A.pull (S.p n) x) y := rfl

lemma Link.drum_sq {S : Reader B X} {T : Reader B' X'} (L : S.Link T) :
    (T.drum P).CommSq (S.drum P) (A.pull L.b) (A'.nat L.nat) (A''.nat L.nat) := by
  intro n x y
  change A''.pull (L.nat.app n) (P.app _ (A.pull (T.p n) x) y) =
    P.app _ (A.pull (S.p n) (A.pull L.b x)) _
  rw [P.natural, ← A.pull_comp, L.nat_p, A.pull_comp]
  rfl

end Action

namespace Reach
variable {S} {T : Reader X X} (h : S.Reach T) (d : ℕ)

/-- Z as a product. -/
def zip : (S.Z d).Iso ((of B).tensor (T.W d)) :=
  ((spans d).D.natIso (asIso h.zipNat)).trans (ofTensor B (T.W d)).symm

variable (P : A.Pair A' A'')

lemma zip_sq :
    ((P.outerDrum B).pre T.read).CommSq ((S.drum P).pre fresh)
      (A.obj B).id (A'.nat h.erase) (A''.nat h.zipNat) := by
  intro n x y
  change A''.pull (fork (S.p n.succ) (h.at_ n))
      (P.outer B (T.read.obj n) x y) =
    P.app _ (A.pull (S.p n.succ) x) (A'.pull (h.at_ n) y)
  rw [P.outer_apply, P.natural, ← A.pull_comp, ← A'.pull_comp, fork_fst, fork_snd]

lemma zip_eval (x y) :
    (h.zip d).hom.eval A'' (P.eval (of B) (T.W d) x y) =
      (S.drum P).eval (spans d).Z x ((h.er d).eval A' y) := by
  rw [P.eval_of_left]
  unfold zip
  simp only [Dia.Iso.hom_trans, Dia.Iso.hom_symm, Hom.eval_post, DG.Hom.composeRight_apply]
  erw [(ofTensor B (T.W d)).eval_inv_hom A'']
  exact (h.zip_sq P).eval (spans d).D x y

lemma zip_ev (x y) :
    (h.zip d).hom.ev A'' (P.ev (of B) (T.W d) x y) =
      (S.drum P).ev (spans d).Z x ((h.er d).ev A' y) := by
  rw [P.ev_of_left]
  unfold zip
  simp only [Dia.Iso.hom_trans, Dia.Iso.hom_symm, Hom.ev_post, DG.Hom.composeRight_apply]
  erw [(ofTensor B (T.W d)).ev_inv_hom A'']
  have he := (h.zip_sq P).ev (spans d).D x y
  erw [DG.Hom.H_id] at he
  exact he

end Reach

/-! ### Primitive -/

variable (d : ℕ) (A)

/-- Cochain lift operator. Applied to a cycle z killed by `g`:
a lift through `j` whose differential is pulled by `i`. -/
@[instance_reducible] def lift : (S.Z d).eval A →+ (S.W (d+1)).eval A :=
  (S.W (d+1)).pull (S.Z d) A (S.k d)

lemma lift_deg : DG.OfDeg ((S.Z d).eval A) ((S.W (d+1)).eval A) (-1) (S.lift A d) :=
  Dia.ofDeg_pull _ _ A (S.kdeg d)

lemma lift_natural (α : A.Hom A') (z) :
    α.eval (S.W (d+1)) (S.lift A d z) = S.lift A' d (α.eval (S.Z d) z) :=
  α.eval_pull₀ ..

lemma lift_spec (z) (hc : ((S.Z d).eval A).Cycle z)
    (hz : (S.g d).eval A z = 0) :
    (S.j d).eval A (S.lift A d z) = z ∧
    ((S.W (d+1)).eval A).d (S.lift A d z) = (S.i d).eval A ((S.f d).eval A z) := by
  unfold lift
  constructor
  · rw [Hom.eval_apply, ← Dia.pull_seq, S.jk, ← Hom.eval_apply]
    simp [hz]
  · rw [Dia.d_pull _ _ A (S.kdeg d), show ((S.Z d).eval A).d z = 0 from hc, map_zero,
      S.δk, sg_neg, sg_one, neg_one_smul, sub_neg_eq_add, sub_add_cancel, ← Hom.eval_apply]
    simp [hz]

lemma Reach.lift_spec {S : Reader B X} {T : Reader X X} (h : S.Reach T) (b : X ⟶ B)
    (hz : S.a = S.z) (x) (hc : ((T.W d).eval A).Cycle x)
    (hv : (h.res.w d).eval A x = 0) :
    let z := (h.total.reach.er d).eval A x
    (T.j d).eval A (T.lift A d z) = z ∧
    ((T.W (d+1)).eval A).d (T.lift A d z) = (T.i d).eval A x := by
  obtain ⟨l, hl⟩ := h.total.reach.g_er_factors h d b hz
  have hz' : (T.g d).eval A ((h.total.reach.er d).eval A x) = 0 := by
    rw [← DG.Hom.composeRight_apply, ← Hom.eval_post, hl]
    simp [hv]
  have hf : (T.f d).eval A ((h.total.reach.er d).eval A x) = x := by
    rw [← DG.Hom.composeRight_apply, ← Hom.eval_post, Reach.f_er_self]
    simp
  simpa only [hf] using
    T.lift_spec A d _ (((h.total.reach.er d).eval A).cycle hc) hz'

end Reader
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar
