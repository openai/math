module

public import OAI.NumberTheory.Langlands.AG.EG.Plain
import OAI.NumberTheory.Langlands.AG.QCFlat

/-! # Comparison of G and EG
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Mesh
variable {k : Type} [Field k] {X Y : Space k} {s : Set X.Pt}

namespace EG

section Lift
variable {L : Mesh k} {M N O M' N' O' : MD L}


lemma sesOfBij {a : M ⟶ M'} {b : N ⟶ N'} {d : O ⟶ O'}
    (ha : MD.Bij a) (hb : MD.Bij b) (hd : MD.Bij d)
    (t : MD.SES M' N' O') : MD.SES M N O := by
  obtain ⟨f,g,e⟩ := t
  refine ⟨a ≫ f ≫ inverse hb, b ≫ g ≫ inverse hd, fun _ x =>
    ⟨((bij_inverse hb x).1.comp (e x).1).comp (ha x).1, ?_,
      ((bij_inverse hd x).2.comp (e x).2.2).comp (hb x).2⟩⟩
  intro y
  change (isoAt hd x).symm (g.app x (isoAt hb x y)) = 0 ↔
    ∃ z, (isoAt hb x).symm (f.app x (isoAt ha x z)) = y
  simp_rw [LinearEquiv.symm_apply_eq,map_zero]
  exact ((e x).2.1 _).trans (isoAt ha x).surjective.exists

lemma compBij {a : M ⟶ N} {b : N ⟶ O} (ha : MD.Bij a) (hb : MD.Bij b) :
    MD.Bij (a ≫ b) :=
  fun _ x => (hb x).comp (ha x)

lemma vanishOfBij {a : M ⟶ N} (ha : MD.Bij a) (h : N.Vanish) : M.Vanish :=
  fun _ x _ => (ha x).1 ((h x _).trans (h x _).symm)

/-- Construct inverse on Groth by SES/isomorphism reflection and essential surjectivity. -/
lemma lift {V : Type*} [AddCommGroup V] [Module ℚ V]
    {ok : MD L → Prop} (r : Replete ok)
    {I : Type*} (A : I → MD L) (g : ∀ i, ok (A i))
    (s : ∀ M, ok M → ∃ i, ∃ a : A i ⟶ M, MD.Bij a)
    (w : I → V)
    (z : ∀ i, (A i).Vanish → w i = 0)
    (e : ∀ i j (a : A i ⟶ A j), MD.Bij a → w i = w j)
    (t : ∀ i j l, MD.SES (A i) (A j) (A l) → w j = w i + w l) :
    ∃ f : Groth ok →ₗ[ℚ] V, ∀ i, f (Groth.cl _ (A i)) = w i := by
  classical
  choose J a h using s
  let v (M : MD L) := if m : ok M then w (J M m) else 0
  have plus : MD.Additive ok v := by
    constructor
    · intro M u
      exact (dite_eq_left (r.vanish u)).trans (z _ (vanishOfBij (h _ _) u))
    · intro M N O m n o u
      unfold v
      rw [dite_eq_left m,dite_eq_left n,dite_eq_left o]
      exact t _ _ _ (sesOfBij (h _ _) (h _ _) (h _ _) u)
    · intro M N f m b
      unfold v
      rw [dite_eq_left m,dite_eq_left ((r.bij b).mp m)]
      exact e _ _ _ (compBij (compBij (h _ _) b) (bij_inverse (h _ _)))
  refine ⟨Groth.lift plus, fun i => ?_⟩
  rw [Groth.lift_cl plus (g i)]
  unfold v
  rw [dite_eq_left (g i)]
  exact e _ _ _ (h _ _)

end Lift

open Limits

structure Plain (X : Space k) : Prop where
  coh : Coh (D X)
  good : ∀ {M : QC X} {s}, M.CohOn s ↔ Ok (D X) s (mnet M)

variable [FTSep X] {M : QC X}

lemma zero (h : (mnet M).Vanish) : IsZero M :=
  (IsZero.iff_id_eq_zero M).mpr (QC.chart_hom_ext fun _ x hx => h ⟨x,hx.flat⟩)

lemma ses {S : ShortComplex (QC X)} (t : S.ShortExact) :
    MD.SES (mnet S.X₁) (mnet S.X₂) (mnet S.X₃) := by
  have := t.mono_f; have := t.epi_g
  refine ⟨mMap S.f,mMap S.g, fun _ x => ⟨?_,QC.exact_flat t.exact x.property,
    QC.surjective_of_epi S.g x.val⟩⟩
  have := QC.ev_leftExact_flat x.property
  exact (ModuleCat.mono_iff_injective ((QC.ev x.val).map S.f)).mp inferInstance

namespace Plain

lemma plus (p : Plain X) : K0.IsAdditive (QC.CohOn s)
    (fun M => Groth.cl (Ok (D X) s) (mnet M)) where
  iso m n e := Groth.eq (f := mMap e.hom) (p.good.mp m) (p.good.mp n)
    (fun _ x => (ConcreteCategory.isIso_iff_bijective ((QC.ev x.val).map e.hom)).mp inferInstance)
  rel t m n o := Groth.ses (p.good.mp m) (p.good.mp n) (p.good.mp o) (ses t)

def toEG (s : Set X.Pt) : G s →ₗ[ℚ] EG (D X) s :=
  K0.lift _ (fun M => Groth.cl _ (mnet M))

lemma toEG_cl (p : Plain X) (m : M.CohOn s) :
    toEG s (G.cl s M) = Groth.cl _ (mnet M) :=
  K0.lift_cl p.plus m

variable [MeshAPI k]

omit [FTSep X] in
lemma surj (p : Plain X) (V) (v : Ok (D X) s V) :
    ∃ M : Subtype (QC.CohOn s), ∃ f : mnet M.val ⟶ V, MD.Bij f := by
  obtain ⟨M,f,b⟩ := extend p.coh.can v.wet
  exact ⟨⟨M, p.good.mpr ((replete.bij b).mpr v)⟩,f,b⟩

lemma bij (p : Plain X) : Function.Bijective (toEG s) := by
  obtain ⟨u,e⟩ := lift replete (fun M : Subtype (QC.CohOn s) => mnet M.val)
    (fun M => p.good.mp M.property) p.surj (fun M => G.cl s M.val)
    (fun _ h => K0.cl_of_isZero _ (zero h)) (by
      intro M N f b
      obtain ⟨a,rfl⟩ := full p.coh.can f
      have := QC.isIso_of_chart a (fun _ x hx => b ⟨x,hx.flat⟩)
      exact K0.iso M.property N.property (asIso a)) (by
      rintro M N O ⟨f,g,t⟩
      obtain ⟨a,rfl⟩ := full p.coh.can f
      obtain ⟨b,rfl⟩ := full p.coh.can g
      have z : a ≫ b = 0 := QC.chart_hom_ext fun _ x hx m =>
        ((t ⟨x,hx.flat⟩).2.1 _).mpr ⟨m,rfl⟩
      exact K0.rel ((QC.shortExact_iff_chart (.mk a b z)).mpr
        (fun _ x hx => t ⟨x,hx.flat⟩)) M.property N.property O.property)
  suffices u ∘ₗ (toEG s) = LinearMap.id ∧ (toEG s) ∘ₗ u = LinearMap.id from
    (LinearEquiv.ofLinearMap _ _ this.2 this.1 : G s ≃ₗ[ℚ] EG _ _).bijective
  constructor
  · exact K0.ext fun M m => (congrArg u (p.toEG_cl m)).trans (e ⟨M,m⟩)
  apply Groth.ext
  intro V v
  obtain ⟨M,_,b⟩ := p.surj V v
  rw [← Groth.eq (p.good.mp M.property) v b, LinearMap.comp_apply, e, p.toEG_cl M.property]
  rfl

def equiv (p : Plain X) (s : Set X.Pt) : G s ≃ₗ[ℚ] EG (D X) s :=
  LinearEquiv.ofBijective _ p.bij

lemma cl (p : Plain X) (m : M.CohOn s) :
    p.equiv s (G.cl s M) = Groth.cl _ (mnet M) :=
  p.toEG_cl m

omit [FTSep X] in
lemma regular (p : Plain X) (h : ∀ M : QC X, M.CohOn s → M.Res) :
    Regular (D X) s := by
  intro V v _ x
  obtain ⟨M,_,b⟩ := p.surj V v
  exact (b.single 0 x).qi.res.mp (h M.val M.property x.val x.property)

variable [FTSep Y] {f : Y ⟶ X} {t : Set Y.Pt}

omit [MeshAPI k] in
lemma pull_cl (hf : Flat f) (h : ptMap f ⁻¹' s ⊆ t) (m : M.CohOn s) :
    G.pull f t s (G.cl s M) = G.cl t ((QC.pull f).obj M) := by
  have := hf.leftExact
  refine K0.lift_cl ⟨fun a b e => K0.iso (a.pull f h) (b.pull f h)
    ((QC.pull f).mapIso e), ?_⟩ m
  intro S u a b d
  have := u.mono_f; have := u.epi_g
  exact K0.rel (u.map (QC.pull f)) (a.pull f h) (b.pull f h) (d.pull f h)

lemma natural (p : Plain X) (q : Plain Y) (hf : Flat f) (h : ptMap f ⁻¹' s ⊆ t)
    (x : G s) :
    q.equiv t (G.pull f t s x) = pull ((D X).fromDiscrete f) hf h (p.equiv s x) := by
  induction x using K0.induction with
  | cl M m =>
    rw [pull_cl hf h m, q.cl (m.pull f h), p.cl m, EG.pull_cl _ _ _ (p.good.mp m)]
    rfl
  | _ => simp only [map_zero,map_add,map_smul, *]

end Plain
end EG

end OAI.NumberTheory.Langlands.AG
