module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location
public import OAI.NumberTheory.Langlands.AG.FpqcDesc
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Inclusion of the roots of unity sheaf into the multiplicative group -/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Site

variable {X Y : Spc} {ι : Type*} {U : ι → Spc} {f : ∀ i, U i ⟶ X}

lemma Site.fpqcJoint (S : Site) [S.Spatial]
    (h : ∀ i, S.Chart (f i)) (cov : ∀ p : S.Pt X, ∃ i q, Pt.map q (f i) = p) :
    FpqcJoint f := by
  have hs (i) := (Spatial.et (h i)).smooth
  apply FpqcJoint.of_flat_lfp (fun i => (hs i).flat)
    (fun i => (hs i).locallyFinitePresentation)
  intro t
  obtain ⟨p,rfl⟩ := S.loc_surjective X t
  obtain ⟨i,q,rfl⟩ := cov p
  exact ⟨i,q.loc,(q.loc_map _).symm⟩

namespace Gm

lemma fpqc_ext (h : FpqcJoint f) {r s : Section X}
    (e : ∀ i, res (f i) r = res (f i) s) : r = s := by
  change r.toMul = s.toMul
  exact Units.ext (h.sec_ext fun i => congrArg (fun z => z.toMul.val) (e i))

private lemma move {A : CommAlgCat.{0} ℤ} {x y : X A} (e : x = y) (a : A) :
    (QC.unit X).move e a = a := by cases e; rfl

private lemma fpqc_val (h : FpqcJoint f) (r : ∀ i, Section (U i))
    (e : ∀ i j, res (pb.fst (f i) (f j)) (r i) = res (pb.snd (f i) (f j)) (r j)) :
    ∃ s : Func X, ∀ i, Func.pull (f i) s = (r i).toMul.val :=
  h.exists_sec (M := QC.unit X) (fun i => (r i).toMul.val)
    (fun i j _ x y g => (move g _).trans
      (congrArg (fun z => Func.eval (X := pb (f i) (f j)) ⟨⟨x,y⟩,g⟩ z.toMul.val) (e i j)))

lemma fpqc_glue (h : FpqcJoint f) (r : ∀ i, Section (U i))
    (e : ∀ i j, res (pb.fst (f i) (f j)) (r i) = res (pb.snd (f i) (f j)) (r j)) :
    ∃ s : Section X, ∀ i, res (f i) s = r i := by
  obtain ⟨s,hs⟩ := fpqc_val h r e
  obtain ⟨t,ht⟩ := fpqc_val h (fun i => -r i) (by intros; rw [map_neg,map_neg,e])
  have hst : s * t = 1 := h.sec_ext fun i => by
    change Func.pull (f i) (s * t) = Func.pull (f i) 1
    rw [map_one,map_mul,hs,ht]
    exact (r i).toMul.val_inv
  refine ⟨.ofMul ⟨s,t,hst,(mul_comm ..).trans hst⟩, fun i => ?_⟩
  change _ = (r i).toMul
  exact Units.ext (hs i)

end Gm

namespace Mu

private def Models (s : Family X) (f : Y ⟶ X) (r : Gm.Section Y) : Prop :=
  ∀ q, Gm.geo q r = s (q.map f)

private lemma Models.pull {s : Family X} {f : Y ⟶ X} {r}
    (h : Models s f r) {V} (a : V ⟶ Y) : Models s (a ≫ f) (Gm.res a r) :=
  fun q => h (q.map a)

variable {n : ℕ} [Concrete]

lemma lift (hn : InvertibleOn X n) (s : ∀ p : etale.Pt X, Fiber n p)
    (hs : Mem n s) :
    ∃ r : Gm.Section X, n • r = 0 ∧ ∀ p, Gm.geo p r = read n p (s p) := by
  choose V f hf e v using hs
  choose r d hd hrd hr using e
  let w : Family X := fun q => read n q (s q)
  have M (p) : Models w (f p) (r p) := hr p
  have ht (p) : n • r p = 0 :=
    Gm.torsion_zero (hd p) (by rw [← mul_nsmul,mul_comm,mul_nsmul,hrd,smul_zero])
      (fun q => by rw [map_nsmul,hr]; exact torsion n (q.map _) _)
  have h := etale.fpqcJoint hf (fun p => ⟨p,v p⟩)
  obtain ⟨t,ht'⟩ := Gm.fpqc_glue h r (fun p p' =>
    Gm.torsion_ext (hn.pull (pb.fst _ _ ≫ f p))
      (by rw [← map_nsmul,ht,map_zero]) (by rw [← map_nsmul,ht,map_zero])
      (fun q => by
        have l := (M p).pull (pb.fst (f p) (f p'))
        rw [pb.condition] at l
        exact (l q).trans ((M p').pull (pb.snd ..) q).symm))
  refine ⟨t,Gm.fpqc_ext h (fun i => by rw [map_nsmul,ht',ht,map_zero]), ?_⟩
  suffices ∀ i q, Gm.geo (Pt.map q (f i)) t = read n _ (s (q.map (f i))) by
    intro p
    obtain ⟨q,hq⟩ := v p
    rewrite [← hq]
    exact this p q
  intro i q
  rw [← Gm.geo_res,ht',hr]

variable [NeZero n]

/-- A roots-of-unity section is canonically a unit on X. -/
def asUnit (hn : InvertibleOn X n) (s : (Mu X n).psh.Ob) : Gm.Section X :=
  (lift hn s.1 s.2).choose

lemma asUnit_killed (hn : InvertibleOn X n) (s : (Mu X n).psh.Ob) :
    n • asUnit hn s = 0 :=
  (lift hn s.1 s.2).choose_spec.1

lemma asUnit_geo (hn : InvertibleOn X n) (s : (Mu X n).psh.Ob) (p : etale.Pt X) :
    Gm.geo p (asUnit hn s) = read n p (s.1 p) :=
  (lift hn s.1 s.2).choose_spec.2 p

lemma asUnit_injective (hn : InvertibleOn X n) : Function.Injective (asUnit hn) :=
  fun _ _ e => Subtype.ext (funext fun p => read_injective n p
    ((asUnit_geo hn _ p).symm.trans ((congrArg _ e).trans (asUnit_geo hn _ p))))

lemma exists_asUnit (hn : InvertibleOn X n) (r : Gm.Section X) (h : n • r = 0) :
    ∃ s, asUnit hn s = r :=
  ⟨⟨sectionOf r h,Mem.sectionOf hn h _⟩, Gm.torsion_ext hn (asUnit_killed hn _) h
    (fun p => asUnit_geo hn _ p)⟩

lemma asUnit_zero (hn : InvertibleOn X n) : asUnit hn 0 = 0 :=
  Gm.torsion_ext hn (asUnit_killed hn _) (smul_zero _)
    (fun p => (asUnit_geo hn _ p).trans ((map_zero (read n p)).trans (map_zero _).symm))

lemma asUnit_add (hn : InvertibleOn X n) (s t : (Mu X n).psh.Ob) :
    asUnit hn (s + t) = asUnit hn s + asUnit hn t :=
  Gm.torsion_ext hn (asUnit_killed hn _)
    (by rw [nsmul_add,asUnit_killed,asUnit_killed,zero_add])
    (fun p => by rw [map_add,asUnit_geo,asUnit_geo,asUnit_geo]; exact map_add _ (s.1 p) _)

lemma asUnit_pull (hn : InvertibleOn X n) (s : (Mu X n).psh.Ob) (f : Y ⟶ X) :
    Gm.res f (asUnit hn s) = asUnit (hn.pull f) ((Mu X n).psh.ρ f s) :=
  Gm.torsion_ext (hn.pull f) (by rw [← map_nsmul,asUnit_killed,map_zero])
    (asUnit_killed (hn.pull f) _) (fun p => by erw [Gm.geo_res,asUnit_geo,asUnit_geo]; rfl)

@[expose]
def inclusion (hn : InvertibleOn X n) : (Mu X n).psh.Hom (Gm X) where
  app u := {
    toFun := asUnit (hn.pull u)
    map_zero' := asUnit_zero _
    map_add' := asUnit_add _
  }
  natural u f s := asUnit_pull (hn.pull u) s f

lemma asUnit_power {m : ℕ} [NeZero m] (hn : InvertibleOn X n) (hm : InvertibleOn X m)
    (k : ℕ) (h : n ∣ k*m) (s : (Mu X n).psh.Ob) :
    asUnit hm ((power X k h).psh.atX s) = k • asUnit hn s := by
  refine Gm.torsion_ext hm (asUnit_killed hm _) ?_ (fun p => ?_)
  · obtain ⟨a,e⟩ := h
    rw [← mul_nsmul,e,mul_nsmul,asUnit_killed,smul_zero]
  · rw [asUnit_geo,map_nsmul,asUnit_geo]
    exact read_power k h p (s.1 p)

end Mu
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
