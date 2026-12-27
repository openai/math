module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ConeExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.HMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Ops

/-!
# Source roofs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

open CategoryTheory.Limits

variable {X : Land} {A B C : Box X} {i : ℤ}

/-!
To turn `A → resolve B` into a roof `A ← C → B` in the homotopy category,
one must annihilate a map from `A` to the (acyclic) cone of `B → resolve B`
by precomposition with a quasi-isomorphism `C → A`.

For one homogeneous component, take a shifted homotopy fiber.
For a general element (finite direct sum), do this repeatedly.
-/

private theorem kill_deg (z : IsZero B) {g} (dg : (A.raw B).H.Deg i g) :
    ∃ (C : Box X) (q : C.raw A) (hq : q.QI 0), kcomp g ((C.raw A).cl q hq.cyc) = 0 := by
  have l := (A.closed_lower i).qi_of_bij (A.bij_lower i)
  have du := (deg_kcomp dg (l.deg.cl l.cyc)).cast (neg_add_cancel _)
  obtain ⟨u,hu,du',eq⟩ := du.exists_cl
  have cu : u.Closed 0 := ⟨du',hu⟩
  have w := cu.closed_coneFst.qi_iff.mpr (cu.cone_triangle.les.rotate.rotate.isIso_iff.mpr z)
  have k : kcomp ((A.raise i |>.raw B).cl u hu)
      ((cu.cone.raw _).cl cu.coneFst w.cyc) = 0 :=
    ((cu.rawCone.kleft.post cu.cone) _).mpr ⟨kid _,kcomp_id _⟩
  have r := (cu.cone.closed_lower (1-i)).qi_of_bij (cu.cone.bij_lower _)
  refine ⟨_, _, ((l.comp w).comp r).cast (by omega), ?_⟩
  rw [← kcomp_cl (l.comp w).cyc r.cyc, ← kcomp_cl l.cyc w.cyc, ← kcomp_assoc,
    ← kcomp_assoc, ← eq, k, kzero_comp]

private theorem kill_ac (z : IsZero B) (g : (A.raw B).H) :
    ∃ (C : Box X) (q : C.raw A) (hq : q.QI 0), kcomp g ((C.raw A).cl q hq.cyc) = 0 := by
  suffices ∀ {D : Box X} {p : (D.raw A).H}, (D.raw A).H.Deg 0 p →
      ∃ (C : Box X) (q : C.raw D) (hq : q.QI 0),
        kcomp (kcomp g p) ((C.raw D).cl q hq.cyc) = 0 by simpa using this (deg_kid A)
  induction g using DG.induction with
  | deg _ _ d => exact fun dp => kill_deg z (deg_kcomp d dp)
  | add g g' a b =>
    intro D p dp
    obtain ⟨C,q,hq,k⟩ := a dp
    obtain ⟨_,r,hr,k'⟩ := b (deg_kcomp dp (hq.deg.cl hq.cyc))
    refine ⟨_, _, hq.comp hr, ?_⟩
    rw [kadd_comp,kadd_comp, ← kcomp_cl hq.cyc hr.cyc, ← kcomp_assoc, k,
      kzero_comp, zero_add, ← kcomp_assoc, kcomp_assoc p, k']

theorem exists_roof (f : A ⟶ B) :
    ∃ (C : Box X) (q : C.raw A) (u : C.raw B), q.QI 0 ∧ (C.raw B).Cycle u ∧
      dcl q ≫ f = dcl u := by
  obtain ⟨g,hg⟩ := (B.inj_resolve.bij_toD A).2 (f ≫ dcl B.embed)
  have z := B.closed_embed.cone_triangle.les.isIso_iff.mp (by infer_instance)
  obtain ⟨C,q,hq,k⟩ := kill_ac z
    (kcomp ((B.resolve.raw _).cl _ B.closed_embed.closed_coneIn.cyc) g)
  rw [kcomp_assoc] at k
  obtain ⟨u,e⟩ := ((B.closed_embed.rawCone.kmiddle.post C) _).mp k
  obtain ⟨u,hu,rfl⟩ := DG.exists_cl _ u
  refine ⟨C,q,u,hq,hu,?_⟩
  rw [← cancel_mono (dcl B.embed),Category.assoc, ← hg]
  simpa only [kpost_apply,toD_kcomp,toD_cl] using congrArg toD e.symm

/-- Left-fraction presentation by a degree-zero quasi-isomorphism
and a homogeneous raw map. -/
theorem Deg.exists_roof {f : A ⟶ B} (df : Deg i f) :
    ∃ (C : Box X) (q : C.raw A) (u : C.raw B), q.QI 0 ∧ u.Closed i ∧
      dcl q ≫ f = dcl u := by
  obtain ⟨C,q,u,hq,hu,k⟩ := Box.exists_roof f
  exact ⟨C,q,_,hq,⟨DG.deg_part _ i u,hu.part i⟩, by
    rw [← part_dcl hu, ← k, (hq.closed.deg_dcl.compL df).eq]⟩

theorem toD_eq_zero_iff (f : (A.raw B).H) :
    toD f = 0 ↔ ∃ (C : Box X) (q : C.raw A) (hq : q.QI 0),
      kcomp f ((C.raw A).cl q hq.cyc) = 0 := by
  constructor
  · intro e
    have z := B.closed_embed.cone_triangle.les.isIso_iff.mp (by infer_instance)
    obtain ⟨g,k⟩ := ((B.closed_embed.rawCone.kleft.post A) f).mp
      ((B.inj_resolve.bij_toD _).1 (by simp [e]))
    obtain ⟨C,q,hq,k'⟩ := kill_ac z g
    exact ⟨C,q,hq,by rw [← k,kpost_apply,kcomp_assoc,k',kcomp_zero]⟩
  · rintro ⟨C,q,hq,k⟩
    have := hq.iso
    rw [← cancel_epi (dcl q)]
    simpa using congrArg toD k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
