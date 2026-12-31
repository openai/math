module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CohomCocycle
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Zero
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CohomSplit
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inclusion

/-! # H⁰ of Gm -/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Function

variable {S : Site} {X U V : Spc}

namespace Gm

variable [S.Spatial] {u : U ⟶ X} {v : V ⟶ X}

lemma joint {P : Family X} (h : P.Cover S) : FpqcJoint P.u := by
  apply S.fpqcJoint h.chart
  rintro ⟨p, x⟩
  obtain ⟨i, y, rfl⟩ := h.lift p x
  exact ⟨i, ⟨p, y⟩, rfl⟩

lemma germ_ext (hu : S.Chart u) {a b : Section U}
    (h : ∀ q, (Gm X).eval hu q a = (Gm X).eval hu q b) : a = b := by
  choose V f hf he hq using fun p => (Gm X).eval_zero hu p
    (show (Gm X).val u from a - b) (by rw [map_sub, h, sub_self])
  refine sub_eq_zero.mp (fpqc_ext (S.fpqcJoint hf (fun p => ⟨p, hq p⟩)) ?_)
  exact fun p => (he p).trans (map_zero (res (f p))).symm

private def Holds (s : ((Gm X).sh S).gammaObj) (hu : S.Chart u) (a : Section U) : Prop :=
  ∀ q, (Gm X).eval hu q a = s.1 (q.map u)

omit [S.Spatial] in
private lemma restrict {s : ((Gm X).sh S).gammaObj} {hu : S.Chart u} {a : Section U}
    (h : Holds s hu a) (hv : S.Chart v) (g : V ⟶ U) (e : g ≫ u = v) :
    Holds s hv (res g a) := by
  subst v
  exact fun q => ((Gm X).eval_pull hu hv q a).trans (h _)

lemma toGamma_bijective : Bijective ((Gm X).toGamma S) := by
  refine ⟨fun a b h => germ_ext (S.id X) (fun p => congrArg (fun x => x.1 p) h), ?_⟩
  intro s
  have hs (p) : ∃ (U : Spc) (f : U ⟶ X) (hf : S.Chart f) (a : Section U),
      Holds s hf a ∧ ∃ q : S.Pt U, q.map f = p := by
    obtain ⟨U, f, hf, ⟨_, a, ha⟩, h⟩ := (Gm X).eval_near (S.id X) s.2 p
    exact ⟨U, f, hf, a, ha, h⟩
  choose U f hf a ha hq using hs
  obtain ⟨t, ht⟩ := fpqc_glue (S.fpqcJoint hf (fun p => ⟨p, hq p⟩)) a (fun i j => by
    have g := S.comp (S.fst (f i) (hf j)) (hf i)
    exact germ_ext g (fun q => (restrict (ha i) g _ rfl q).trans
      (restrict (ha j) g _ (pb.condition ..).symm q).symm))
  refine ⟨t, Subtype.ext (funext fun p => ?_)⟩
  obtain ⟨q, e⟩ := hq p
  rw [← e]
  exact ((Gm X).eval_pull (S.id X) (hf p) q t).symm.trans
    ((congrArg ((Gm X).eval (hf p) q) (ht p)).trans (ha p q))

lemma enter_bijective : Bijective ((Gm X).enter S) :=
  (Gm X).enter_bijective toGamma_bijective

lemma correct : (Gm X).H0Correct S :=
  fun _ _ _ => enter_bijective

lemma represent (x : (Gm X).H S 1) :
    ∃ (P : Family X) (h : P.Cover S) (z : (Gm X).Cocycle P), x = z.cls h := by
  choose N hN using fun p : S.Pt X => (Gm X).local_zero p 0 x
  let P : Family X := ⟨S.Pt X, fun p => (N p).U, fun p => (N p).u⟩
  have h : P.Cover S :=
    ⟨fun p => (N p).chart, fun p y => ⟨⟨p, y⟩, _, (N ⟨p, y⟩).w⟩⟩
  exact ⟨P, h, correct.exists_cocycle h x hN⟩

end Gm
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
