module

public import OAI.NumberTheory.Langlands.AG.Op.OverProj
public import OAI.NumberTheory.Langlands.AG.Excess

/-!
# Blowup degeneration defect formula

Consider strict `R` and exceptional `E` meeting along `D`. Two operational
classes agree on `D`. Then modulo a class supported on the exceptional
we can descend the pair to a class on `X`. Moreover the descended class
has a fundamental-cycle formula.

Abstract bivariant input for Paper 4 wall identity, in its simplification
using the special geometry of a smooth center.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory Limits

variable {S : Type 1} [Category.{1} S] [BM S] [Biv S] [HasPullbacks S]
  {X R C D : S} {j : D ⟶ R} {p : D ⟶ C} {f : R ⟶ X} {i : C ⟶ X}

variable {E : S} {h : D ⟶ E} {q : E ⟶ C} {g : E ⟶ X}
  {ZX ZR ZC ZD ZE : S}
  {z : ZX ⟶ X} {zr : ZR ⟶ R} {zc : ZC ⟶ C} {zd : ZD ⟶ D} {ze : ZE ⟶ E}
  {jz : ZD ⟶ ZR} {pz : ZD ⟶ ZC} {fz : ZR ⟶ ZX} {iz : ZC ⟶ ZX}
  {hz : ZD ⟶ ZE} {qz : ZE ⟶ ZC} {gz : ZE ⟶ ZX}

namespace Op

/-- Cut with `J`, apply `δ` and then push forward along the supports. -/
def cutPush (J : Op j) (s : IsPullback jz zd zr j) (δ : Op zd) : Op zr :=
  (J.thenOp δ).post jz s.w

lemma HasDegree.cutPush {J : Op j} {δ : Op zd} {a b : ℤ}
    (dJ : J.HasDegree a) (dδ : δ.HasDegree b) (s : IsPullback jz zd zr j) :
    (cutPush J s δ).HasDegree (a + b) :=
  (dJ.thenAs dδ rfl).post _

lemma cutPush_base (rr : BRep zr) (pj : BProper j) (J : Op j)
    (s : IsPullback jz zd zr j) (δ : Op zd)
    (mj : IsPullback (𝟙 D) (𝟙 D) j j) :
    (cutPush J s δ).base s = capIn (J.base mj) zd δ := by
  have inner : IsPullback (𝟙 ZD) zd zd (𝟙 D) := .id_horiz zd
  have whole : IsPullback (𝟙 ZD) zd (zd ≫ j) j := by
    simpa only [Category.comp_id] using inner.paste_vert mj
  have mono : IsPullback (𝟙 ZD) (𝟙 ZD) jz jz := by
    refine IsPullback.of_bot ?_ rfl s
    rw [s.w, Category.id_comp]
    exact whole
  rw [cutPush, post_base _ (pj.base s.flip) rr s mono (Category.id_comp zd) whole,
    post_id _ (rr.base s), thenOp, thenAs_base J δ pj.rep (rr.base s) mj inner
      (Category.comp_id zd), base_id]
  rfl

lemma cutPush_of_base (rr : BRep zr) (pj : BProper j) (J : Op j)
    (s : IsPullback jz zd zr j) (δ : Op zr) :
    cutPush J s (δ.base s) = capIn (J.post j (Category.comp_id _)) zr δ :=
  (post_thenAs J δ pj (.id _) rr s (Category.comp_id _) (Category.comp_id _) rfl s.w).symm

omit [HasPullbacks S] in
lemma base_base_as (B : Op z)
    (si : IsPullback iz zc z i) (sq : IsPullback qz ze zc q)
    (sg : IsPullback gz ze z g) (eq : q ≫ i = g) (eqz : qz ≫ iz = gz) :
    (B.base si).base sq = B.base sg := by
  subst g gz
  exact base_base B si sq

omit [HasPullbacks S] in
lemma base_sub (A B : Op z) (si : IsPullback iz zc z i) :
    (A - B).base si = A.base si - B.base si :=
  map_sub (baseₗ si) _ _

end Op

/-- Existence part of the blowup defect formula. We assume operational descent
for the square of `f : R → X` and center inclusion `i : C → X`.
`D→C` is written as the composite of a map `h` and an exceptional bundle `q : E → C`.
The supports, carried along in pullback squares, have a `z` in their name.

`J` is the orientation of the divisor `j : D → R`, restricting on `D` to
minus the restriction of the hyperplane class of `E` along `h`. -/
theorem blowup_defect
    (glue : OpGlueSquare j (h ≫ q) f i) (mj : IsPullback (𝟙 D) (𝟙 D) j j)
    (rz : BRep z) (pj : BProper j)
    (sj : IsPullback jz zd zr j) (sh : IsPullback hz zd ze h) (sq : IsPullback qz ze zc q)
    (sf : IsPullback fz zr z f) (si : IsPullback iz zc z i)
    (eqz : jz ≫ fz = (hz ≫ qz) ≫ iz)
    {Q : Op q} {ξ : A E} {m : ℕ} (pos : 0 < m)
    (strong : Q.Strong (1-m)) (proj : Q.ProjLaw ξ m) (dξ : ξ.HasDegree 1)
    {J : Op j} (dJ : J.HasDegree 1) (selfJ : J.base mj = -A.pull h ξ)
    {a : Op zr} {b : Op ze} {k : ℤ} (da : a.HasDegree k) (db : b.HasDegree k)
    (agree : a.base sj = b.base sh) :
    ∃ β : Op z, ∃ κ : Op ze, β.HasDegree k ∧ κ.HasDegree (k-1) ∧
      a = β.base sf + J.cutPush sj (κ.base sh) ∧
      b = β.base (sq.paste_horiz si) - Op.capIn ξ ze κ := by
  have rc := rz.base si
  have re := rc.base sq
  obtain ⟨T, κ, dt, dk, be⟩ := proj.mod_hyperplane pos strong dξ rc sq db
  have cp : (J.cutPush sj (κ.base sh)).HasDegree k := by
    convert dJ.cutPush (dk.base _) sj using 1
    omega
  have da' : (a - J.cutPush sj (κ.base sh)).HasDegree k :=
    (Op.graded zr k).sub_mem da cp
  obtain ⟨β, dβ, ar, tc⟩ := glue rz sj (sh.paste_horiz sq) sf si eqz da' dt (by
    rw [Op.base_sub, agree, Op.cutPush_base (rz.base sf) pj J _ _ mj, selfJ, Op.capIn_neg,
      be, Op.base_sub, Op.capIn_base _ re, sub_neg_eq_add, sub_add_cancel, Op.base_base])
  exact ⟨β, κ, dβ, dk, by rw [ar, sub_add_cancel], by rw [be, ← tc, Op.base_base]⟩

variable {L : S} {x : X ⟶ L} {r : R ⟶ L} {e : E ⟶ L} {d : D ⟶ L} {c : C ⟶ L}

namespace Op

/-- Put in `orR`, apply a class on `R`, and push to `y`. -/
def sweep (orR : Op r) {y : ZX ⟶ L}
    (fz : ZR ⟶ ZX) (eqf : fz ≫ y = zr ≫ r) : Op zr →ₗ[ℚ] Op y :=
  (postₗ fz eqf).comp (thenAsₗ rfl orR)

lemma sweep_apply (orR : Op r) {y : ZX ⟶ L} (eqf : fz ≫ y = zr ≫ r) (a : Op zr) :
    sweep orR fz eqf a = (orR.thenOp a).post fz eqf := rfl

lemma sweep_base (orR : Op r) (β : Op z) (rx : BRep x) (rz : BRep z) (pf : BProper f)
    (ef : f ≫ x = r) (sf : IsPullback fz zr z f)
    (eqf : fz ≫ z ≫ x = zr ≫ r) :
    sweep orR fz eqf (β.base sf) = (orR.post f ef).thenOp β :=
  (post_thenAs _ _ pf rx rz sf ef rfl rfl eqf).symm

lemma sweep_cutPush (orR : Op r) (J : Op j) (δ : Op zd)
    {y : ZX ⟶ L} {u : ZD ⟶ ZX}
    (rr : BRep r) (ry : BRep y) (rzr : BRep zr) (pj : BProper j) (pfz : BProper fz)
    (ej : j ≫ r = d) (sj : IsPullback jz zd zr j)
    (eqf : fz ≫ y = zr ≫ r) (eu : jz ≫ fz = u) (equ : u ≫ y = zd ≫ d) :
    sweep orR fz eqf (J.cutPush sj δ) = sweep (orR.thenAs J ej) u equ δ := by
  subst u
  have eq1 : (zd ≫ j) ≫ r = zd ≫ d := by rw [Category.assoc, ej]
  have eq2 : jz ≫ zr ≫ r = zd ≫ d := by rw [← Category.assoc, sj.w, eq1]
  have pjz := pj.base sj.flip
  simp only [sweep_apply, cutPush, thenOp]
  rw [thenAs_post _ _ rr pjz rzr _ _ eq1 eq2,
    ← assoc _ _ _ rr pj.rep (rzr.base sj) ej rfl _ _, post_post _ pjz pfz ry _ _ equ]

end Op

/-- Pushforward formula identifying the descended class. Orientation requirements:
both special components with orientations agreeing on the common divisor;
their pushforwards must sum to the orientation on `X`. Supports assumed cartesian.
On `D→E` assume `H : Op h` with underlying class ξ.

This doesn't require `E` be a projective bundle. -/
theorem blowup_defect_sweep
    (rx : BRep x) (rz : BRep z)
    (pj : BProper j) (ph : BProper h) (pf : BProper f) (pg : BProper g)
    (ej : j ≫ r = d) (eh : h ≫ e = d) (ef : f ≫ x = r) (eg : g ≫ x = e)
    (sj : IsPullback jz zd zr j) (sh : IsPullback hz zd ze h)
    (sf : IsPullback fz zr z f) (sg : IsPullback gz ze z g)
    (eqz : jz ≫ fz = hz ≫ gz)
    {J : Op j} {H : Op h} {orR : Op r} {orE : Op e} {ξ : A E}
    (hyper : H.post h (Category.comp_id h) = ξ)
    (match_or : orR.thenAs J ej = orE.thenAs H eh)
    {a : Op zr} {b : Op ze} {β : Op z} {κ : Op ze}
    (ae : a = β.base sf + J.cutPush sj (κ.base sh))
    (be : b = β.base sg - Op.capIn ξ ze κ)
    (eqf : fz ≫ z ≫ x = zr ≫ r) (eqg : gz ≫ z ≫ x = ze ≫ e) :
    (orR.post f ef + orE.post g eg).thenOp β =
      orR.sweep fz eqf a + orE.sweep gz eqg b := by
  have rr := ef ▸ pf.rep.comp rx
  have re := eg ▸ pg.rep.comp rx
  have equ : (jz ≫ fz) ≫ z ≫ x = zd ≫ d := by
    rw [Category.assoc, eqf, ← Category.assoc, sj.w, Category.assoc, ej]
  rw [ae, be, map_add, map_sub, ← hyper,
    ← Op.cutPush_of_base (rz.base sg) ph H sh,
    Op.sweep_base _ _ rx rz pf ef, Op.sweep_base _ _ rx rz pg eg,
    Op.sweep_cutPush _ _ _ rr (rz.comp rx) (rz.base sf) pj (pf.base sf.flip) ej sj _ rfl equ,
    Op.sweep_cutPush _ _ _ re (rz.comp rx) (rz.base sg) ph (pg.base sg.flip) eh sh _ eqz.symm equ,
    match_or]
  simp only [Op.thenOp, ← Op.thenAsₗ_apply, map_add, LinearMap.add_apply]
  rw [add_assoc, add_sub_cancel]

end OAI.NumberTheory.Langlands.AG
