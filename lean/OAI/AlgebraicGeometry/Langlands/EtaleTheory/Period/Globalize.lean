module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.ProDescent
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Isogeny
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Flow.Kill

/-! Globalizing local isogenies using finite covers. -/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open NumberTheory.Langlands.AG Space CategoryTheory Function Coeff

variable {X U : Spc} (p : ℕ) (A : Coeff X)

def blow (n : ℕ) : A.Hom A where
  app _ :=
    { f := fun _ => .mk' (fun x => n • x) (fun _ _ => smul_add ..)
      comm := fun _ _ => map_nsmul .. }
  natural _ _ _ _ := map_nsmul ..

def wind (k : ℕ) : A.Step A :=
  ⟨𝟙 X,blow A (p^k)⟩

lemma wind_next (k l) : (wind p A k).next (wind p A l) = wind p A (l+k) := by
  change Step.mk (𝟙 X) ((blow A (p^l)).comp (blow A (p^k))) =
    Step.mk (𝟙 X) (blow A (p^(l+k)))
  congr 1
  ext U u i x
  rw [pow_add]
  exact (mul_smul (p^l) (p^k) x).symm

def windFlow : Flow (fun _ : Unit => A) where
  ok t := ∃ k, t = wind p A k
  next := by rintro _ _ _ _ _ ⟨k,rfl⟩ ⟨l,rfl⟩; exact ⟨_,wind_next ..⟩

lemma wind_cross (u : U ⟶ X) (k i x) :
    ((wind p A k).cross (𝟙 U) (u:=u) (v:=u) rfl).H i x = p^k • x := by
  induction x using Cx.induction with
  | cls x hx =>
    rw [Cx.Hom.H_cls]
    let z := p^k • (⟨x,hx⟩ : (A.val u).cycles i)
    refine Eq.trans ?_ (map_nsmul ((A.val u).π i) (p^k) ⟨x,hx⟩)
    apply (A.val u).cls_congr (y := z.1) (hy := z.2)
    change p^k • (A.res (𝟙 U) (u:=u) rfl).f i x = p^k • x
    rw [Coeff.res_id]

abbrev S := properSite

lemma findCover (r : Radar X) (P : Psh X)
    (h : ∀ q : S.Pt X, ∀ x : P.stalk S q.x, ∃ k : ℕ, p^k • x = 0)
    (u : U ⟶ X) (hu : S.Chart u) (x : P.val u) :
    ∃ (Q : Family U) (k : ℕ), Flow.Good S S.Chart Q ∧
      ∀ a, P.r u (Q.u a) (p^k • x) = 0 := by
  classical
  obtain ⟨t,ht⟩ := r.sample hu
  have at_q (q : S.Pt U) : ∃ (M : S.Nhd q.x) (k : ℕ), P.r u M.u (p^k • x) = 0 := by
    let M : S.Nhd (q.map u).x := ⟨_,u,hu,q.x,rfl⟩
    obtain ⟨k,hk⟩ := h (q.map u) (P.germ M x)
    rw [← map_nsmul] at hk
    obtain ⟨N,f,hf⟩ := (P.germ_eq_zero ..).mp hk
    refine ⟨⟨_,f.map,f.chart,_,f.under⟩,k,?_⟩
    have aux {V} (g : V ⟶ U) (v) (e : g ≫ u = v)
        (z : P.res g e (p^k • x) = 0) : P.r u g (p^k • x) = 0 := by subst v; exact z
    exact aux f.map _ f.over hf
  choose M k hk using fun j : t => at_q j.1
  let Q : Family U := ⟨_,fun j => (M j).U, fun j => (M j).u⟩
  have c : Q.Cover S := by
    refine ⟨fun j => (M j).chart, fun i x => ?_⟩
    obtain ⟨q,hq,f⟩ := ht ⟨i,x⟩
    let j : t := ⟨q,hq⟩
    exact ⟨j,f _ (M j).chart ⟨_,(M j).w⟩⟩
  refine ⟨Q,Finset.univ.sup k,⟨c,inferInstanceAs (Finite t),c.chart⟩,fun j => ?_⟩
  obtain ⟨l,e⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f:=k) (Finset.mem_univ j))
  rw [e,add_comm, pow_add, mul_smul, map_nsmul]
  exact (congrArg _ (hk j)).trans (smul_zero _)

lemma torsion (r : Radar X) (d : A.Descent S)
    (h : ∀ i (q : S.Pt X), ∀ x : (A.H i).stalk S q.x, ∃ k : ℕ, p^k • x = 0)
    (i) (x : A.Ob.H i) : ∃ k : ℕ, p^k • x = 0 := by
  have : CompStable S.Chart := ⟨S.id,S.comp⟩
  have : BaseStable S.Chart := ⟨fun hf s => S.base_change s.flip hf⟩
  have w : (windFlow p A).Kill S.Chart i := by
    apply Flow.kill (S:=S) _ (fun _ _ u _ _ g => d u g.cover)
    intro m _ _ U u hu x
    obtain ⟨Q,k,g,e⟩ := findCover p r (A.H m) (h m) u hu x
    have s : IsPullback (𝟙 U) u u (𝟙 X) := IsPullback.of_horiz_isIso ⟨rfl⟩
    exact ⟨(),wind p A k,⟨k,rfl⟩,U,𝟙 U,u,s,Q,g,fun a => by rw [wind_cross]; exact e a⟩
  obtain ⟨_,_,⟨k,rfl⟩,hk⟩ := w.global () x
  exact ⟨k,(wind_cross p A (𝟙 X) k i x).symm.trans hk⟩

variable {p A} {B : Coeff X} {f : A.Hom B}

lemma fiber_torsion (q : S.Pt X)
    (h : ∀ i, Isogeny p ((f.H i).stalk S q.x))
    (i) (x : (f.fiber.H i).stalk S q.x) : ∃ k : ℕ, p^k • x = 0 := by
  obtain ⟨k,hk⟩ := (h i).inj _ ((Psh.stalk_exact S (f.outFiber.H i) (f.H i) q.x
    (fun M => (f.app M.u).exact_out i)).apply_apply_eq_zero x)
  rw [← map_nsmul] at hk
  cases i with
  | zero =>
    exact ⟨k,(f.outFiber.H 0).stalk_injective S q.x
      (fun M => (f.app M.u).out_injective) (by rw [hk, map_zero])⟩
  | succ i =>
    obtain ⟨b,hb⟩ := (Psh.stalk_exact S (f.loop i) (f.outFiber.H _) q.x
      (fun M => (f.app M.u).exact_fiber i) _).mp hk
    obtain ⟨l,hl⟩ := (h i).surj b
    refine ⟨l+k,?_⟩
    rw [pow_add,mul_smul, ← hb, ← map_nsmul]
    exact (Psh.stalk_exact S (f.H i) (f.loop i) q.x
      (fun M => (f.app M.u).exact_loop i) _).mpr hl

lemma global (r : Radar X) (a : A.Descent S) (b : B.Descent S)
    (h : ∀ (q : S.Pt X) i, Isogeny p ((f.stalk S q.x).H i)) (i) :
    Isogeny p (f.atX.H i) := by
  have H (q : S.Pt X) j : Isogeny p ((f.H j).stalk S q.x) :=
    (h q j).reflected _ _ (A.stalkH_bijective ..) (B.stalkH_bijective ..)
      (fun x => (f.stalkH S q.x j x).symm)
  have t (i) (x : f.atX.fiber.H i) : ∃ k : ℕ, p^k • x = 0 :=
    torsion p _ r (descent_fiber f a b) (fun j q => fiber_torsion q (H q) j) i x
  constructor
  · intro x hx
    obtain ⟨y,rfl⟩ := (f.atX.exact_out i x).mp hx
    obtain ⟨k,hk⟩ := t i y
    exact ⟨k,by rw [← map_nsmul, hk, map_zero]⟩
  · intro y
    obtain ⟨k,hk⟩ := t _ (f.atX.loop i y)
    rw [← map_nsmul] at hk
    exact ⟨k,(f.atX.exact_loop i _).mp hk⟩

public lemma globalize (r : Radar X)
    (h : ∀ (q : properSite.Pt X) i, Isogeny p ((f.stalk properSite q.x).H i)) (i) :
    Isogeny p (f.HH properSite i) := by
  refine global (f := f.derived S) r (A.descent_derived S) (B.descent_derived S) ?_ i
  intro q j
  apply (h q j).transfer _ _ (A.local_unit S q j) (B.local_unit S q j)
  have e := congrArg (fun z => (z.stalk S q.x).H j) (f.derived_unit S)
  rw [Hom.stalk_comp, Hom.stalk_comp, Cx.Hom.comp_H, Cx.Hom.comp_H] at e
  exact DFunLike.congr_fun e

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
