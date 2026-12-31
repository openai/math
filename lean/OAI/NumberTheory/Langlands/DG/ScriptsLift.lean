module

public import OAI.NumberTheory.Langlands.Price.Scripts
public import OAI.NumberTheory.Langlands.DG.SeqExtend

/-!
# Lifting realizers through price displays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.seq

open CategoryTheory Limits

variable {R D A B : DGCat.{0}} {S : Diag seq R → Prop} {j : Enh R D}

lemma colim_post_null [Stable D] [Stable B] {F : Enh D B}
    {X Y : Diag seq D} {u : X ⟶ Y}
    (c : IsColim u) (s : Send F u) (n : IsNull X) : IsNull (F.comp X) :=
  (IsColim.zero_iff s).mp (F.exact.isZero (c.zero_iff.mpr n))

lemma Realizes.respects [Stable D] [Stable B]
    {F : Enh D B} (r : Realizes S j F) (a : Admits S j) :
    RespectsNull S j (F.comp j) := by
  intro X x n
  rw [DGCat.Obj.comp_assoc]
  obtain ⟨_,_,c⟩ := a X x
  exact colim_post_null c (r X x _ _ c) n

section

variable [Stable A] [Stable B] {P : Price A.triCat} {Q : Price B.triCat}
  {α : Enh A B}

lemma display_goodColim (d : P.Display Q α.h) (dc : P.DirectComplete)
    (qc : Q.DirectComplete) {X : Diag seq A} (h : Q.FiniteProfile (α.comp X)) :
    GoodColim α X := by
  obtain ⟨_,_,c⟩ := (d.finiteProfile_comp.mp h).exists_conv dc
  exact ⟨_,_,c.isColim dc,(d.profileConv_comp.mpr c).isColim qc⟩

lemma respects_of_display (d : P.Display Q α.h)
    {F : Enh R A} {L : Enh R B} (r : RespectsNull S j L)
    (e : α.comp F ≅ L)
    (h : ∀ X, S X → GoodColim α (F.comp X)) : RespectsNull S j F := by
  intro X x n
  have k : IsNull (α.comp (F.comp X)) := by
    rw [← DGCat.Obj.comp_assoc]
    exact stable_isNull.via_iso ((X.pre B).h.mapIso e.symm) (r X x n)
  obtain ⟨Y,_,c,s⟩ := h X x
  apply c.zero_iff.mp
  exact d.isZero_iff.mp ((IsColim.zero_iff s).mpr k)

end

section

variable {K : Shape}

def PointwiseRealizes (S : Diag seq R → Prop) (j : Enh R D)
    (G : Enh D (K ⤇ A)) : Prop :=
  ∀ i, Realizes S j ((vert A i).enh.comp G)

lemma post_realizes [Stable B] {G : Enh D (K ⤇ A)} {F : Enh R (K ⤇ A)}
    (r : PointwiseRealizes S j G) (e : G.comp j ≅ F)
    (α : Enh A B)
    (h : ∀ i X, S X → GoodColim α (((vert A i).enh.comp F).comp X)) :
    Realizes S j ((α.post K).comp G) := by
  apply realizes_pointwise
  intro i
  rw [← DGCat.Obj.comp_assoc]
  rw [Strict.enh_comp (vert B i), α.vert_post, DGCat.Obj.comp_assoc]
  refine (r i).post₂ α ?_ (h i)
  rw [DGCat.Obj.comp_assoc]
  exact ((vert A i).enh.post R.bar).h.mapIso e

lemma post_at (α : Enh A B) {F : Enh R (K ⤇ A)} {L : Enh D (K ⤇ B)}
    (e : (α.post K).comp F ≅ L.comp j) (i : K.Obj) :
    Nonempty (α.comp ((vert A i).enh.comp F) ≅ ((vert B i).enh.comp L).comp j) := by
  have t : α.comp (vert A i).enh = (vert B i).enh.comp (α.post K) := by
    rw [Strict.enh_comp (vert B i), α.vert_post]
  rw [← DGCat.Obj.comp_assoc,t,DGCat.Obj.comp_assoc,DGCat.Obj.comp_assoc]
  exact ⟨((vert B i).enh.post R.bar).h.mapIso e⟩

/-- Canonical associator and whiskering. -/
@[instance_reducible]
def iso_under {G : Enh D A} {F : Enh R A} (e : G.comp j ≅ F) (α : Enh A B) :
    (α.comp G).comp j ≅ α.comp F :=
  eqToIso (DGCat.Obj.comp_assoc ..) ≪≫ (α.post R.bar).h.mapIso e

def IsoOver (j : Enh R D) {G L : Enh D A} (v : G ≅ L) (u : G.comp j ≅ L.comp j) : Prop :=
  (j.pre A).h.map v.hom = u.hom

lemma ScriptUP.lift_over (up : ScriptUP S j A) {G L : Enh D A}
    (g : Realizes S j G) (l : Realizes S j L) (u : G.comp j ≅ L.comp j) :
    ∃ v : G ≅ L, IsoOver j v u :=
  up.lift_iso g l u

theorem ScriptUP.post_lift [Stable D] [Stable A] [Stable B]
    {P : Price A.triCat} {Q : Price B.triCat}
    (a : Admits S j) (up : ScriptUP S j (K ⤇ A)) (up' : ScriptUP S j (K ⤇ B))
    {α : Enh A B} (d : P.Display Q α.h)
    (dc : P.DirectComplete) (qc : Q.DirectComplete)
    {F : Enh R (K ⤇ A)} {L : Enh D (K ⤇ B)}
    (e : (α.post K).comp F ≅ L.comp j)
    (r : PointwiseRealizes S j L)
    (fin : ∀ i X, S X → Q.FiniteProfile (((vert B i).enh.comp L).comp (j.comp X))) :
    ∃ (G : Enh D (K ⤇ A)) (u : G.comp j ≅ F) (v : (α.post K).comp G ≅ L),
      IsoOver j v (iso_under u (α.post K) ≪≫ e) ∧
      PointwiseRealizes S j G := by
  have h i X (x : S X) : GoodColim α (((vert A i).enh.comp F).comp X) := by
    apply display_goodColim d dc qc
    have t := fin i X x
    rw [← DGCat.Obj.comp_assoc _ j] at t
    rw [← DGCat.Obj.comp_assoc]
    exact t.iso ((X.pre B).h.mapIso (post_at α e i).some.symm)
  obtain ⟨G,g,⟨u⟩⟩ := up.pointwise F (fun i X x => (h i X x).admits)
    (fun i => respects_of_display d ((r i).respects a) (post_at α e i).some (h i))
  obtain ⟨v,s⟩ := up'.lift_over (post_realizes g u α h) (realizes_pointwise r)
    ((iso_under u (α.post K)) ≪≫ e)
  exact ⟨G,u,v,s,g⟩

end

end OAI.NumberTheory.Langlands.DG.seq
