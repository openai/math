module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Web
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Pull
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Products

/-!
# Good base change

Rephrasing in terms of webs, and consequences. Stability of polar lines
under isomorphisms and change of base.
-/


@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}
variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]
variable {ι κ : Type}

namespace Bundle

variable [X.Admissible] [Y.Admissible]

/-- The web of cohomology groups in degree n. -/
def Hweb (V : Bundle X m) (n : ℕ) : Web A where
  fiber φ := (V.base φ).H n
  send φ := V.Hbase φ n
  send_id x := V.Hbase_id x

variable {V : Bundle X m} {W : Bundle X p} {a : Matrix p m X.Fn}

lemma GoodBaseChange.good (h : V.GoodBaseChange) (n : ℕ) : (V.Hweb n).Good :=
  ⟨h.finite n, h.projective n, fun φ => h.bc φ n⟩

lemma goodBaseChange_iff : V.GoodBaseChange ↔ ∀ n, (V.Hweb n).Good :=
  ⟨GoodBaseChange.good, fun h => ⟨fun n => (h n).finite, fun n => (h n).projective,
    fun φ n => (h n).bc φ⟩⟩

def HwebMap (ha : a ∈ V.hom W) (n : ℕ) : Web.Hom (V.Hweb n) (W.Hweb n) where
  app φ := Hmap (extend_mem φ ha) n
  comm φ x := (Hbase_Hmap φ ha x).symm

def HwebPull (V : Bundle X m) (u : Y ⟶ X) (n : ℕ) :
    Web.Hom (V.Hweb n) ((V.pull u).Hweb n) where
  app φ := (V.base φ).Hpull (u.base φ) n
  comm φ x := (Hbase_Hpull V φ u x).symm

lemma GoodBaseChange.base (h : V.GoodBaseChange) (φ : A →+* B) :
    (V.base φ).GoodBaseChange where
  finite n := have := h.finite n; (h.bc φ n).finite_target
  projective n := have := h.projective n; (h.bc φ n).projective_target
  bc ψ n := ((h.bc φ n).comp_iff_of_eq rfl (V.Hbase_Hbase φ ψ)).mp (h.bc _ n)

omit [X.Admissible] in
lemma Concentrated.base {q : ℕ} (h : V.Concentrated q) (g : V.GoodBaseChange)
    (φ : A →+* B) : (V.base φ).Concentrated q :=
  fun n hn => (g.bc φ n).subsingleton_target (h n hn)

omit [Y.Admissible] in
lemma GoodBaseChange.pull (h : V.GoodBaseChange) (e : Y ≅ X) :
    (V.pull e.hom).GoodBaseChange := by
  have := Admissible.of_iso e.symm
  exact goodBaseChange_iff.mpr fun n => (h.good n).transfer (V.HwebPull e.hom n)
    (fun φ => Hpull_bijective (V.base φ) (baseIso e φ) n)

omit [Y.Admissible] in
lemma Concentrated.pull {q : ℕ} (h : V.Concentrated q) (e : Y ≅ X) :
    (V.pull e.hom).Concentrated q :=
  fun n hn => have := h n hn; (V.Hpull_bijective e n).2.subsingleton

omit [Y.Admissible] in
lemma Vanishes.pull (h : V.Vanishes) (e : Y ≅ X) : (V.pull e.hom).Vanishes :=
  fun n => have := h n; (V.Hpull_bijective e n).2.subsingleton

lemma zeroAll_subsingleton {n : ℕ} (h : (V.Hweb n).ZeroAll) : Subsingleton (V.H n) :=
  h (.id A)


lemma goodBaseChange_of_acyclic
    (acyc : ∀ {B : Type} [CommRing B] (φ : A →+* B), (V.base φ).Acyclic)
    (fin : Module.Finite A V.sects) (proj : Module.Projective A V.sects)
    (bc : ∀ {B : Type} [CommRing B] (φ : A →+* B), IsBC (V.Γbase φ)) :
    V.GoodBaseChange := by
  have h : V.Acyclic := acyc (.id A)
  constructor
  · rintro (_ | n)
    · exact Module.Finite.equiv V.equivH0
    · have := h (n+1) (Nat.succ_ne_zero _)
      infer_instance
  · rintro (_ | n)
    · exact Module.Projective.of_equiv V.equivH0
    · have := h (n+1) (Nat.succ_ne_zero _)
      infer_instance
  · rintro _ _ φ (_ | n)
    · exact (V.isBC_Hbase_zero_iff φ).mpr (bc φ)
    · exact IsBC.trivial_bc (h _ (Nat.succ_ne_zero _)) (acyc φ _ (Nat.succ_ne_zero _))

omit [X.Admissible] in
lemma goodBaseChange_of_affine (V : Bundle X m) (h : X.IsAffine)
    [Module.Finite A X.Reg] [Module.Projective A X.Reg] : V.GoodBaseChange :=
  have := h.admissible
  goodBaseChange_of_acyclic (fun φ => acyclic_of_affine _ (h.base φ))
    (V.finite_sects_affine h) (V.projective_sects_affine h) (fun φ => V.isBC_Γbase h φ)

end Bundle

namespace Line

variable {L M : Line X}

lemma GoodBaseChange.of_pic [X.Admissible] (h : L.GoodBaseChange)
    (e : L.pic = M.pic) : M.GoodBaseChange := by
  obtain ⟨s,hs,u⟩ := pic_eq.mp e
  exact Bundle.goodBaseChange_iff.mpr fun n =>
    (h.good n).transfer (Bundle.HwebMap (bundle_hom hs) n)
      (fun φ => Hmap_bijective (extend_mem_sub φ hs) (u.map _) n)

lemma Opens.of_pic {U : X.Sub} (h : L.Opens U) (e : L.pic = M.pic) : M.Opens U := by
  obtain ⟨s,hs,u⟩ := pic_eq.mp e
  simpa only [sub_add_cancel, (D_eq_top hs).mpr u, top_inf_eq] using (opens_D _ hs).add h

lemma AmpleCover.of_pic (h : L.AmpleCover) (e : L.pic = M.pic) : M.AmpleCover :=
  h.mono (fun _ ho => ho.of_pic e)

lemma GoodBaseChange.pull [X.Admissible] (h : L.GoodBaseChange) (e : Y ≅ X) :
    (L.pull e.hom).GoodBaseChange :=
  Bundle.GoodBaseChange.pull h e

lemma Concentrated.pull [X.Admissible] {q : ℕ} (h : L.Concentrated q) (e : Y ≅ X) :
    (L.pull e.hom).Concentrated q :=
  Bundle.Concentrated.pull h e

lemma Vanishes.pull [X.Admissible] (h : L.Vanishes) (e : Y ≅ X) :
    (L.pull e.hom).Vanishes :=
  Bundle.Vanishes.pull h e

lemma Acyclic.pull [X.Admissible] (h : L.Acyclic) (e : Y ≅ X) : (L.pull e.hom).Acyclic :=
  Concentrated.pull h e

lemma GoodBaseChange.base [X.Admissible] (h : L.GoodBaseChange) (φ : A →+* B) :
    (L.base φ).GoodBaseChange :=
  Bundle.GoodBaseChange.base h φ

lemma Concentrated.base {q : ℕ} (h : L.Concentrated q) (g : L.GoodBaseChange)
    (φ : A →+* B) : (L.base φ).Concentrated q :=
  Bundle.Concentrated.base h g φ

lemma Acyclic.base (h : L.Acyclic) (g : L.GoodBaseChange)
    (φ : A →+* B) : (L.base φ).Acyclic :=
  Concentrated.base h g φ

lemma Polar.of_pic (h : L.Polar) (e : L.pic = M.pic) : M.Polar := by
  have := h.ample.admissible
  obtain ⟨N,hN⟩ := h.positive
  refine ⟨h.ample.of_pic e,N,?_⟩
  intro n hn
  have en : (n • L).pic = (n • M).pic := by rw [map_nsmul,map_nsmul,e]
  exact ⟨Concentrated.of_pic (hN n hn).1 en,(hN n hn).2.of_pic en⟩

lemma Polar.pull (h : L.Polar) (e : Y ≅ X) : (L.pull e.hom).Polar := by
  have := h.ample.admissible
  obtain ⟨N,hN⟩ := h.positive
  refine ⟨h.ample.pull (.iso e),N,?_⟩
  intro n hn
  rw [← pull_nsmul]
  exact ⟨(hN n hn).1.pull e,(hN n hn).2.pull e⟩

lemma Polar.base (h : L.Polar) (φ : A →+* B) : (L.base φ).Polar := by
  have := h.ample.admissible
  obtain ⟨N,hN⟩ := h.positive
  refine ⟨h.ample.base φ,N,?_⟩
  intro n hn
  rw [← base_nsmul]
  exact ⟨(hN n hn).1.base (hN n hn).2 φ,(hN n hn).2.base φ⟩

lemma Polar.nsmul (h : L.Polar) {m : ℕ} (hm : 0 < m) : (m • L).Polar := by
  obtain ⟨N,hN⟩ := h.positive
  refine ⟨h.ample.nsmul hm,N,?_⟩
  intro n hn
  rw [← mul_smul]
  exact hN _ (hn.trans (Nat.le_mul_of_pos_right n hm))

lemma polar_zero_of_affine (a : X.IsAffine) [Module.Finite A X.Reg] [Module.Projective A X.Reg] :
    (0 : Line X).Polar :=
  ⟨.affine_zero a,0,fun _ _ => ⟨acyclic_of_affine _ a, Bundle.goodBaseChange_of_affine _ a⟩⟩

lemma polar_zero_pt (A : Type) [CommRing A] : (0 : Line (pt A)).Polar :=
  have := finite_pt_reg (A := A)
  have := projective_pt_reg (A := A)
  polar_zero_of_affine (.pt A)

end Line

namespace Space.Projective

lemma of_iso [h : X.Projective] (e : X ≅ Y) : Y.Projective := by
  obtain ⟨_,hp⟩ := h.exists_polar
  exact (hp.pull e.symm).projective

instance base [h : X.Projective] (φ : A →+* B) : (X.base φ).Projective := by
  obtain ⟨_,hp⟩ := h.exists_polar
  exact (hp.base φ).projective

instance point (A : Type) [CommRing A] : (pt A).Projective :=
  (Line.polar_zero_pt A).projective

end Space.Projective
end OAI.NumberTheory.BSD.RADCOM.AG
