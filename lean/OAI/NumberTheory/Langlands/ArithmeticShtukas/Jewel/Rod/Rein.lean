module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Sonar
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Cockle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Braid
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Tour.Catch

/-! # Reining in a gate fee: contact and Pure hitches -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory Filter LatticeModifications DG Emission Supply PIT Cuisine Cache Cache.Freight

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {M : Type}
  {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
  {x : Years K S} {y : Years K T}
  {F G : Face} {m : S.Records} {n : T.Records}
  {H : Heart}

open Bandstand

namespace Rod

section

variable {Z : DGCat.{0}} {s : Scanner Z} {B : Bandstand s H}
  {θ : hall U x F m ⟶ Z} {a : Flute x U F m s.high H}
  {A : Cache.Tour B θ a}

theorem rein (w : Detects θ) (st : Antennas.StrictTour A) (l : Level a)
    {v u} {i : a.tube.rate v ≅ a.tube.rate u} (r : a.tube.Raft i) :
    ∃ hv hu, ∃ e : iso U x F m ⟨v, hv⟩ ⟨u, hu⟩,
      Braid _ _ e ∧
      (A.line ⟨v, hv⟩).Matches (A.line ⟨u, hu⟩) (θ.h.map e.hom) i.hom := by
  induction r with
  | atom p q d ok i eq =>
    rename_i v u
    let r : (net U x F m).edge ⟨v, p⟩ ⟨u, q⟩ := ⟨d, st.legal d ok⟩
    have mat := (A.reads_iff A).mp (st.reads r)
    change a.tube.stroke r.shoot = i.hom at eq
    erw [eq] at mat
    have : IsIso ((gen U x F m).map r) := w _ mat.isIso
    exact ⟨p, q, asIso _, .edge r (Aglet.ext (l d ok).1 (l d ok).2) rfl, mat⟩
  | refl p =>
    refine ⟨p, p, Iso.refl _, .refl _, ?_⟩
    erw [Iso.refl_hom, θ.h.map_id]
    exact Line.match_id _
  | symm _ ih =>
    obtain ⟨p, q, e, b, m⟩ := ih
    exact ⟨q, p, e.symm, b.symm, Line.Matches.inv (i := θ.h.mapIso e) m⟩
  | trans _ _ ih jh =>
    obtain ⟨p, _, e, b, m⟩ := ih
    obtain ⟨_, q, f, d, k⟩ := jh
    refine ⟨p, q, e ≪≫ f, b.trans d, ?_⟩
    rw [Iso.trans_hom, Functor.map_comp]
    exact m.comp k
end

omit [Serre.Available] in
theorem through_id {Z : DGCat.{0}} {X Y : Z.Obj} (f : X ⟶ Y) :
    (DMap.objId Z X).inv ≫ (DMap.h (𝟙 Z)).map f = f ≫ (DMap.objId Z Y).inv :=
  ((DMap.hId Z).inv.naturality f).symm

theorem detects_id : Detects (𝟙 (hall U x F m)) := by
  intro X Y f i
  have e : f = (DMap.objId _ _).inv ≫ (DMap.h (𝟙 (hall U x F m))).map f ≫
      (DMap.objId _ _).hom := by
    rw [← Category.assoc, through_id]
    simp
  rw [e]
  infer_instance

variable {θ : hall U x F m ⟶ hall V y F n} {R : Rule θ}
  {s : Scanner (hall V y F n)} {B : Bandstand s H}
  {a : Flute x U F m s.high H} {b : Flute y V F n s.high H}
  {A : Cache.Tour B θ a} {D : Cache.Tour B (𝟙 _) b}
  {g : Tube.Gate a.tube b.tube}

theorem through_gate (d : Detects θ) (st : Antennas.Stern R A D g)
    (l : Level a) (r : Level b) {v : Net U x F m} {w : Net V y F n}
    {i : a.tube.rate v.1 ≅ b.tube.rate w.1} (can : g.Can i) :
    ∃ v' w', ∃ u : Spoke θ v' w',
      ∃ (p : iso U x F m v' v) (q : iso V y F n w' w),
        R v' w' u ∧ Braid v' v p ∧ Braid w' w q ∧
        (A.line v).Matches (D.line w)
          ((θ.h.map p.inv ≫ u.hom ≫ q.hom) ≫ (DMap.objId _ _).inv) i.hom := by
  obtain ⟨v', w', j, k, h, lk, g, rh, e⟩ := can
  obtain ⟨hv, _, p, pb, pm⟩ := rein (A := A) d st.left l lk
  obtain ⟨hw, _, q, qb, qm⟩ := rein (A := D) detects_id st.right r rh
  obtain ⟨u, ru, rd⟩ := st.fee ⟨v', hv⟩ ⟨w', hw⟩ j g
  refine ⟨_, _, u, p, q, ru, pb, qb, ?_⟩
  have eq : i.hom = k.inv ≫ j.hom ≫ h.hom := by rw [e, Iso.inv_hom_id_assoc]
  erw [eq, Category.assoc, Category.assoc, ← through_id q.hom, ← Category.assoc (f := u.hom)]
  exact (Line.Matches.inv (i := θ.h.mapIso p) pm).comp (((A.reads_iff D).mp rd).comp qm)

end Rod
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
