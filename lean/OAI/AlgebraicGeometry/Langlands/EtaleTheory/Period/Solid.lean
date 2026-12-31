module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coh

/-! # An abstract local quasi-isomorphism test

Consider presheaf complexes with discontinuous terms and a derived
cartesianness property: specialization, from stalk to value at any probe,
is a quasi-isomorphism. For such complexes we can test globally at probe
values. Gradually larger complexes with these properties will let us
bootstrap proper base change into proper descent. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open CategoryTheory Function

variable {S : Site} {X Y : Spc} (A : Coeff X)

/-- Specialization from stalk to value, at the complex level. -/
def specMap (q : S.Pt X) : (A.stalk S q.x).Hom (A.val q.x) where
  f i := (A.term i).probe q
  comm i x := ((A.d i).probe q x).symm

lemma spec_natural {B : Coeff X} (f : A.Hom B) (q : S.Pt X) (i x) :
    (specMap B q).f i ((f.stalk S q.x).f i x) =
      (f.app q.x).f i ((specMap A q).f i x) :=
  (f.term i).probe q x

lemma spec_germ (q : S.Pt X) (M : S.Nhd q.x) (i x) :
    (specMap A q).f i ((A.germ M).f i x) =
      (A.res _ M.w).f i x :=
  (A.term i).specialize_germ ..

lemma spec_H (q : S.Pt X) (i x) :
    (specMap A q).H i (A.stalkH S q.x i x) = A.probe q i x := by
  obtain ⟨M,x,rfl⟩ := ((A.H i).colim S q.x).rep x
  rw [Coeff.stalkH_germ]
  have e : (specMap A q).comp (A.germ M) = A.res _ M.w := by
    ext; exact spec_germ ..
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, e, ← Coeff.H_res]
  exact ((A.H i).specialize_germ M x).symm

lemma spec_qi_iff (q : S.Pt X) :
    (specMap A q).QI ↔ ∀ i, Bijective (A.probe q i) := by
  refine forall_congr' fun i => ?_
  rw [← (A.stalkH_bijective S q.x i).of_comp_iff, Function.comp_def]
  simp_rw [spec_H]

lemma spec_qi_of (q : S.Pt X) {D : Cx}
    (t : ∀ M : S.Nhd q.x, (A.val M.u).Hom D)
    (col : CColim (A.germTransitions S q.x) t)
    (s : D.Hom (A.val q.x))
    (st : ∀ M i x, s.f i ((t M).f i x) = (A.res _ M.w).f i x)
    (hs : s.QI) :
    (specMap A q).QI := by
  obtain ⟨f,hf,e⟩ := (A.colim S q.x).compare col
  have k : specMap A q = s.comp f := by
    ext i x
    obtain ⟨M,x,rfl⟩ := (A.colim S q.x i).rep x
    rw [spec_germ, Cx.Hom.comp_f, AddMonoidHom.comp_apply, e, st]
  rw [k]
  exact hs.comp (f.qi_of_bijective hf)

structure Solid (S : Site) (A : Coeff X) : Prop where
  disc (i) : (A.term i).Discontinuous S
  qi (q : S.Pt X) : (specMap A q).QI

lemma disc_pull {F : Psh X} (d : F.Discontinuous S) {u : Y ⟶ X} (h : S.Chart u) :
    (F.pull u).Discontinuous S := by
  obtain ⟨D⟩ := d
  exact ⟨⟨fun p => D.pt (p.map u), fun hv => D.coord (S.comp hv h),
    fun hv => D.bij (S.comp hv h), fun f hu hv =>
      D.natural f (S.comp hu h) (by rw [← Category.assoc]; exact S.comp hv h)⟩⟩

variable {A}

lemma Solid.detect {B : Coeff X} (f : A.Hom B) (a : Solid S A) (b : Solid S B)
    (test : ∀ q : S.Pt X, (f.app q.x).QI) : f.atX.QI := by
  have h : f.Local S := by
    rw [Coeff.Hom.local_iff_coh]
    intro i q
    have ha := (spec_qi_iff A q).mp (a.qi q) i
    have hb := (spec_qi_iff B q).mp (b.qi q) i
    apply (hb.of_comp_iff' _).mp
    have e := (test q i).comp ha
    simpa only [Function.comp_def, f.probe] using e
  refine h.on_basis (fun u => S.Chart u) (fun _ _ h => h) ?_ (S.id X)
  intro U u hu P _ l
  choose M hM using l
  let Q : Family U := ⟨S.Pt U, fun q => (M q).U, fun q => (M q).u⟩
  have c : Q.Cover S :=
    ⟨fun q => (M q).chart, fun p x => ⟨⟨p,x⟩, _, (M ⟨p,x⟩).w⟩⟩
  exact ⟨Q, Coeff.desc_of_discontinuous _ (fun i => disc_pull (a.disc i) hu) c,
    Coeff.desc_of_discontinuous _ (fun i => disc_pull (b.disc i) hu) c,
    fun _ _ => S.comp (c.base _) hu, hM⟩

section fork

variable {I : Type 1} (B : I → Coeff X)

@[instance_reducible]
def fork : Coeff X where
  val u := Cx.pi fun i => (B i).val u
  r u v := Cx.Pi.map fun i => (B i).r u v
  laws.r_id u n x := funext fun i => (B i).r_id u n (x i)
  laws.r_r u v w n x := funext fun i => (B i).r_r u v w n (x i)

def forkProj (i : I) : (fork B).Hom (B i) where
  app _ := Cx.Pi.eval i
  natural _ _ _ _ := rfl

lemma fork_res {u : Y ⟶ X} {Z : Spc} {v : Z ⟶ X} (f : Z ⟶ Y)
    (e : f ≫ u = v) (n x i) :
    ((fork B).res f e).f n x i = ((B i).res f e).f n (x i) := by
  subst v; rfl

lemma solid_fork [Finite I] (h : ∀ i, Solid S (B i)) : Solid S (fork B) where
  disc n := by
    obtain ⟨k,e⟩ := Finite.exists_equiv_fin I
    obtain ⟨e⟩ := e
    refine Psh.Discontinuous.of_pi (fun i => (h (e.symm i)).disc n)
      (fun i => (forkProj B (e.symm i)).term n) ?_
    intro Y u _
    exact (Equiv.piCongrLeft' _ e).bijective
  qi q := by
    refine spec_qi_of _ q (D := Cx.pi fun i => (B i).stalk S q.x)
      (fun M => Cx.Pi.map fun i => (B i).germ M) ?_
      (Cx.Pi.map fun i => specMap (B i) q) ?_ (Cx.Pi.qi _ (fun i => (h i).qi q))
    · intro n
      have c i := (B i).colim S q.x n
      exact {
        toSystem := ((fork B).colim S q.x n).toSystem
        w f x := funext fun i => by
          change ((B i).germ _).f _ (((fork B).res f.map f.over).f n x i) = _
          rw [fork_res]
          exact (c i).w f (x i)
        rep x := by
          obtain ⟨M,y,e⟩ := Colim.rep_pi c x
          exact ⟨M,y,funext e⟩
        kill x e := by
          obtain ⟨M,f,g⟩ := Colim.kill_pi c x (congrFun e)
          exact ⟨M,f,funext fun i => (fork_res ..).trans (g i)⟩ }
    · intro M n x
      exact funext fun i => (spec_germ (B i) q M n (x i)).trans (fork_res ..).symm

end fork
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
