module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Sh
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Prefix
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Sub

/-!
# Right support in Godement cochains
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory

namespace Sh

variable {S : Site} {X U : Spc} {u : U ⟶ X} {i j k : ℕ}

theorem surjective_pullR (A : Sh S X) (hu : S.Chart u) [Mono u] (i : ℕ) :
    Function.Surjective ((A.pullR u).f i) := by
  let C := A.psh.one
  exact (C.compare_bijective S u i).2.comp
    (Site.Prefix.extend (A := C) (u := 𝟙 X) hu)

variable {A B C Q : Sh S X}

/-- Vanishing after restriction to a mono chart implies the cocycle can be
chosen vanishing after restriction. -/
lemma supported_rep (hu : S.Chart u) [Mono u] {x : A.H i}
    (h : A.pullH u i x = 0) :
    ∃ a ha, A.R.cls a ha = x ∧ (A.pullR u).f i a = 0 := by
  induction x using Cx.induction with
  | cls a ha =>
    rw [pullH,Cx.Hom.H_cls] at h
    cases i with
    | zero =>
      exact ⟨_,_,rfl,(A.pull u).R.eq_zero_of_cls h⟩
    | succ i =>
      obtain ⟨b,e⟩ := (A.pull u).R.exact_of_cls h
      obtain ⟨c,rfl⟩ := A.surjective_pullR hu i b
      refine ⟨a - A.R.d i c,by simp [ha],?_,?_⟩
      · rw [Cx.cls_sub _ _ _ ha (A.R.d_d i c)]
        simp
      · rw [map_sub, ← (A.pullR u).comm, e, sub_self]

lemma Pair.strict_support (p : A.Pair B C) (e : i+j=k)
    (hu : S.Chart u) (x y)
    (left : ∀ q : S.Pt X, (¬∃ r, Site.Pt.map r u = q) → Subsingleton (A.pt q))
    (right : (B.pullR u).f j y = 0) :
    p.R.cup e x y = 0 := by
  refine Site.Prefix.right_support (u := 𝟙 X) e hu p.psh.one x y ?_ ?_
  · intro q h l
    cases l
    · have := left q h
      exact (A.bijective_atPoint q).1.subsingleton
    · exact A.psh.one_local_succ S q _
  · apply (B.psh.one.compare_bijective S u j).1
    exact right.trans (map_zero _).symm

/-- A quotient which is bijective on the closed complement. -/
structure Focus (f : A.Hom Q) (u : U ⟶ X) : Prop where
  surj : f.Surjective
  inj (q : S.Pt X) : (¬∃ r, Site.Pt.map r u = q) → Function.Injective (f.pt q)

private lemma ses_kernel {f : A.Hom Q} (hf : f.Surjective) :
    SES f.ker.ι f :=
  fun q => ⟨f.ker.injective q, fun a => ⟨fun h => ⟨⟨a,h⟩,rfl⟩,
    by rintro ⟨⟨_,h⟩,rfl⟩; exact h⟩, hf q⟩

variable {f : A.Hom Q}

lemma Hom.Surjective.surj_R (hf : f.Surjective) (i) :
    Function.Surjective (f.R.f i) :=
  ((ses_kernel hf).R i).surj

lemma Focus.strict (h : Focus f u) (p : A.Pair B C) (e : i+j=k)
    (hu : S.Chart u) {x y}
    (left : f.R.f i x = 0)
    (right : (B.pullR u).f j y = 0) :
    p.R.cup e x y = 0 := by
  obtain ⟨a,rfl⟩ := (((ses_kernel h.surj).R i).exact x).mp left
  let l : f.ker.obj.Pair B C := {
    pt q := (p.pt q).comp (f.ker.ι.pt q)
    mem := fun h => p.mem h }
  have m : l.Comm p f.ker.ι B.id C.id := fun _ _ _ => rfl
  have c := m.R e a y
  rw [id_R,id_R] at c
  refine c.symm.trans (l.strict_support e hu _ _ (fun q s => ?_) right)
  exact ⟨fun x y => Subtype.ext (h.inj q s (x.2.trans y.2.symm))⟩

lemma Focus.vanish (h : Focus f u) (p : A.Pair B C) (e : i+j=k)
    (hu : S.Chart u) [Mono u] {x y}
    (left : f.H i x = 0)
    (right : B.pullH u j y = 0) :
    p.cup e x y = 0 := by
  have ses := ses_kernel h.surj
  obtain ⟨a,rfl⟩ := (ses.exact_middle i x).mp left
  obtain ⟨b,hb,rfl,r⟩ := supported_rep hu right
  clear left
  induction a using Cx.induction with
  | cls a ha =>
    rw [Hom.H,Cx.Hom.H_cls,Pair.cup,Cx.Pair.H_cls]
    have z := h.strict p e hu ((ses.R i).exact.apply_apply_eq_zero a) r
    exact (C.R.cls_congr (hy := map_zero _) z).trans C.R.cls_zero

lemma Focus.congr (h : Focus f u) (p : A.Pair B C) (e : i+j=k)
    (hu : S.Chart u) {x x' y}
    (left : f.R.f i x = f.R.f i x')
    (right : (B.pullR u).f j y = 0) :
    p.R.cup e x y = p.R.cup e x' y := by
  have t : f.R.f i (x-x') = 0 := by rw [map_sub,left,sub_self]
  simpa [sub_eq_zero] using h.strict p e hu t right

lemma Focus.cycle (h : Focus f u) (p : A.Pair B C) (e : i+j=k)
    (hu : S.Chart u) {x y}
    (left : Q.R.d i (f.R.f i x) = 0)
    (dy : B.R.d j y = 0)
    (right : (B.pullR u).f j y = 0) :
    C.R.d k (p.R.cup e x y) = 0 := by
  rw [f.R.comm] at left
  rw [p.R.d_cup e, dy,map_zero,smul_zero,add_zero]
  exact h.strict p _ hu left right

/-- Lifting supported cochains. -/
lemma Hom.Surjective.supported_lift (hf : f.Surjective)
    (hu : S.Chart u) [Mono u] {x}
    (right : (Q.pullR u).f i x = 0) :
    ∃ a, f.R.f i a = x ∧ (A.pullR u).f i a = 0 := by
  have ses := ses_kernel hf
  obtain ⟨a,rfl⟩ := hf.surj_R i x
  rw [f.pullR] at right
  obtain ⟨b,e⟩ := (((ses.pullSES u).R i).exact _).mp right
  obtain ⟨b,rfl⟩ := surjective_pullR _ hu i b
  exact ⟨a - f.ker.ι.R.f i b,
    by rw [map_sub,(ses.R i).exact.apply_apply_eq_zero,sub_zero],
    by rw [map_sub,f.ker.ι.pullR,e,sub_self]⟩

end Sh
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
