module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Complex
public import Mathlib.RingTheory.Localization.Away.Basic
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Charts
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.MvPolynomial.Rename

/-!
## Continuity for envelopes

Lift and detect elements on a sufficiently large subring. Proof by finite
dependence; avoiding choices of directed systems.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Env

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {I : Type}
  {s : R} {d : ℕ} (x : R →+* A) (y : R →+* B) (f : A →+* B) (hf : ∀ r, f (x r) = y r)

lemma exists_lift (z : Env s d y I) :
    ∃ F : Set B, F.Finite ∧ ∀ {C : Type} [CommRing C] (u : R →+* C)
      (g : C →+* B) (hg : ∀ r, g (u r) = y r), F ⊆ Set.range g →
        ∃ w, push u y g hg id dvd_rfl le_rfl w = z := by
  obtain ⟨p,rfl⟩ := surj s d y I z
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨∅, Set.finite_empty, fun u g hg _ ↦
      ⟨_, push_c u y g hg id dvd_rfl le_rfl a⟩⟩
  | add p q ih jh =>
    obtain ⟨F,hF,kF⟩ := ih
    obtain ⟨G,hG,kG⟩ := jh
    refine ⟨_, hF.union hG, fun u g hg h ↦ ?_⟩
    obtain ⟨a,ha⟩ := kF u g hg (Set.subset_union_left.trans h)
    obtain ⟨b,hb⟩ := kG u g hg (Set.subset_union_right.trans h)
    exact ⟨a+b, by rw [map_add,map_add,ha,hb]⟩
  | mul_X p ia ih =>
    obtain ⟨F,hF,kF⟩ := ih
    refine ⟨_, hF.insert ia.2, fun u g hg h ↦ ?_⟩
    obtain ⟨a,ha⟩ := kF u g hg ((Set.subset_insert _ _).trans h)
    obtain ⟨b,hb⟩ := h (Set.mem_insert ..)
    refine ⟨a * v s d u I ia.1 b, ?_⟩
    rw [map_mul,map_mul,ha,push_v,hb]
    rfl

private structure Back where
  C : Type
  [ring : CommRing C]
  u : R →+* C
  g : C →+* B
  hg : ∀ r, g (u r) = y r
  r : B → C
  hr : Function.LeftInverse r g

attribute [instance] Back.ring

private def Often (P : Back y → Prop) : Prop :=
  ∃ F : Set B, F.Finite ∧ ∀ t, F ⊆ Set.range t.g → P t

variable {y}

private lemma Often.all {P} (h : ∀ t, P t) : Often y P :=
  ⟨∅, Set.finite_empty, fun t _ ↦ h t⟩

private lemma Often.mp {P Q} (p : Often y P) (h : ∀ t, P t → Q t) : Often y Q := by
  obtain ⟨F,hF,p⟩ := p
  exact ⟨F,hF,fun t ht ↦ h t (p t ht)⟩

private lemma Often.two {P Q T} (p : Often y P) (q : Often y Q) (h : ∀ t, P t → Q t → T t) : Often y T := by
  obtain ⟨F,hF,p⟩ := p
  obtain ⟨G,hG,q⟩ := q
  exact ⟨_, hF.union hG, fun t ht ↦ h t (p t (Set.subset_union_left.trans ht))
    (q t (Set.subset_union_right.trans ht))⟩

variable (y)

private lemma Often.ret (a : B) : Often y fun t ↦ t.g (t.r a) = a := by
  refine ⟨{a}, Set.finite_singleton _, fun t ht ↦ ?_⟩
  obtain ⟨b,rfl⟩ := ht (Set.mem_singleton _)
  rw [t.hr]

private def send (g : A → B) :
    MvPolynomial (I × A) R →+* MvPolynomial (I × B) R :=
  (MvPolynomial.rename (fun ia ↦ (ia.1,g ia.2))).toRingHom

private def evaluate : MvPolynomial (I × A) R →+* A :=
  MvPolynomial.eval₂Hom x Prod.snd

private lemma Often.eval (p : MvPolynomial (I × B) R) :
    Often y fun t ↦ t.g (evaluate t.u (send t.r p)) = evaluate y p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact Often.all (fun t ↦ by simp [evaluate,send,t.hg])
  | add p q hp hq =>
    exact hp.two hq (fun t a b ↦ by rw [map_add,map_add,map_add,map_add,a,b])
  | mul_X p ia hp =>
    refine hp.two (Often.ret y ia.2) (fun t a b ↦ ?_)
    rw [map_mul,map_mul,map_mul,map_mul,a]
    simp [evaluate,send,b]

private lemma test_iff (p : MvPolynomial (I × A) R) :
    p ∈ RingHom.ker (test s x I) ↔ x s ∣ evaluate x p := by
  have h : test s x I = (Red.mk s x).comp (evaluate x) := by
    apply MvPolynomial.ringHom_ext <;> simp [test,evaluate]
  rw [RingHom.mem_ker,h,RingHom.comp_apply,Red.mk_eq_zero]

private lemma Often.test_ker (p : MvPolynomial (I × B) R) (h : p ∈ RingHom.ker (test s y I)) :
    Often y fun t ↦ send t.r p ∈ RingHom.ker (test s t.u I) := by
  obtain ⟨a,ha⟩ := (test_iff _ _).1 h
  refine (Often.eval y p).two (Often.ret y a) (fun t e r ↦ ?_)
  rw [test_iff]
  refine ⟨t.r a, t.hr.injective ?_⟩
  rw [map_mul,t.hg,r,e,ha]

private lemma Often.ker_pow (p : MvPolynomial (I × B) R) (h : p ∈ RingHom.ker (test s y I) ^ d) :
    Often y fun t ↦ send t.r p ∈ RingHom.ker (test s t.u I) ^ d := by
  induction d generalizing p with
  | zero => exact Often.all (fun _ ↦ by simp [Ideal.one_eq_top])
  | succ d ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h (fun a ha b hb ↦ ?_) (fun a b ha hb ↦ ?_)
    · refine (ih a ha).two (Often.test_ker y b hb) (fun t ea eb ↦ ?_)
      rw [map_mul,pow_succ]
      exact Ideal.mul_mem_mul ea eb
    · exact ha.two hb (fun _ ea eb ↦ by rw [map_add]; exact Ideal.add_mem _ ea eb)

private lemma Often.rel_mem (p : MvPolynomial (I × B) R) (h : p ∈ rel s d y I) :
    Often y fun t ↦ send t.r p ∈ rel s d t.u I := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
  refine (Often.ker_pow y b hb).mp (fun t e ↦ ?_)
  rw [map_add,rel,Submodule.mem_sup]
  refine ⟨_,?_,_,e,rfl⟩
  rw [Ideal.mem_span_singleton] at ha ⊢
  simpa [send] using map_dvd (send t.r) ha

private lemma push_send (p) :
    push x y f hf id dvd_rfl le_rfl (mk s d x I p) = mk s d y I (send f p) := by
  refine DFunLike.congr_fun (f := (push ..).comp (mk ..)) (g := (mk ..).comp (send _)) ?_ p
  apply MvPolynomial.ringHom_ext
  · intro a
    simpa [send,c] using push_c x y f hf (id : I → I) (dvd_refl s) (le_refl d) a
  · intro ia
    simpa [send,v] using push_v x y f hf (id : I → I) (dvd_refl s) (le_refl d) ia.1 ia.2

lemma detect (z : Env s d x I) (hz : push x y f hf id dvd_rfl le_rfl z = 0) :
    ∃ F : Set B, F.Finite ∧ ∀ {C : Type} [CommRing C] (u : R →+* C)
      (g : C →+* B), (∀ r, g (u r) = y r) → F ⊆ Set.range g → Function.Injective g →
        ∀ (j : A →+* C) (hj : ∀ r, j (x r) = u r), g.comp j = f →
          push x u j hj id dvd_rfl le_rfl z = 0 := by
  obtain ⟨p,rfl⟩ := surj s d x I z
  rw [push_send,mk_eq_zero] at hz
  obtain ⟨F,hF,k⟩ := Often.rel_mem y _ hz
  refine ⟨F,hF,?_⟩
  rintro C _ u g hg h ig j hj rfl
  rw [push_send,mk_eq_zero]
  have gi := Function.leftInverse_invFun ig
  have e : (send (Function.invFun g)).comp (send (g.comp j)) = send (R:=R) (I:=I) j := by
    apply MvPolynomial.ringHom_ext <;> simp [send,gi _]
  rw [← e]
  exact k ⟨C,u,g,hg,_,gi⟩ h

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Env

end
end

/-!
## Localizing a tube
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]

structure Frac (f : A →+* B) (a : A) : Prop where
  unit : IsUnit (f a)
  lift (z : B) : ∃ (n : ℕ) (w : A), f a ^ n * z = f w
  kill (z : A) : f z = 0 → ∃ n : ℕ, a ^ n * z = 0

lemma Frac.away [Algebra A B] (a : A) [IsLocalization.Away a B] :
    Frac (algebraMap A B) a where
  unit := IsLocalization.Away.algebraMap_isUnit _
  lift z := by
    obtain ⟨n,w,h⟩ := IsLocalization.Away.surj a z
    exact ⟨n,w,(mul_comm ..).trans h⟩
  kill z hz := by
    simpa using IsLocalization.Away.exists_of_eq a (hz.trans (map_zero _).symm)

lemma Red.frac (s : R) (x : R →+* A) (y : R →+* B) (f : A →+* B)
    (hf : ∀ r, f (x r) = y r) (a : A) (h : Frac f a) :
    Frac (push x y f hf dvd_rfl) (mk s x a) where
  unit := h.unit.map (mk s y)
  lift z := by
    obtain ⟨z,rfl⟩ := surj s y z
    obtain ⟨n,w,hw⟩ := h.lift z
    exact ⟨n,mk s x w,by simp [push_mk,← hw]⟩
  kill z := by
    obtain ⟨z,rfl⟩ := surj s x z
    rw [push_mk,mk_eq_zero]
    rintro ⟨w,hw⟩
    obtain ⟨n,b,hb⟩ := h.lift w
    have : f (a^n * z - x s * b) = 0 := by
      rw [map_sub,map_mul,map_mul,map_pow,hf,hw,← hb,mul_left_comm,sub_self]
    obtain ⟨m,hm⟩ := h.kill _ this
    refine ⟨m+n,?_⟩
    rw [mul_sub] at hm
    rw [← map_pow,← map_mul,mk_eq_zero,pow_add,mul_assoc,sub_eq_zero.mp hm]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ b) _

namespace Tube

variable {d : ℕ}

lemma unit (X : Tube d A) (x : X.T) (h : IsUnit (X.p x)) : IsUnit x := by
  obtain ⟨y,hy⟩ := X.surj (↑(h.unit⁻¹))
  have hk : x*y - 1 ∈ RingHom.ker X.p := by
    rw [RingHom.mem_ker,map_sub,map_mul,hy,h.mul_val_inv,map_one,sub_self]
  have hp := Ideal.pow_mem_pow hk (d+1)
  rw [X.nil] at hp
  have u := IsNilpotent.isUnit_add_one (show IsNilpotent (x*y-1) from ⟨d+1,hp⟩)
  rw [sub_add_cancel] at u
  exact isUnit_of_dvd_unit (dvd_mul_right ..) u

structure Locus (X : Tube d A) (f : A →+* B) (a : A) where
  Y : Tube d B
  j : X.T →+* Y.T
  square : Y.p.comp j = f.comp X.p
  unique {C : Type} [CommRing C] (g g' : Y.T →+* C) : g.comp j = g'.comp j → g = g'
  factor (Z : Tube d B) (g : X.T →+* Z.T) (h : Z.p.comp g = f.comp X.p) :
    ∃ k : Y.T →+* Z.T, k.comp j = g
  lift (z : Y.Layer) :
    ∃ (n : ℕ) (w : X.Layer), X.map Y f j square w = (f a)^n • z
  kill (z : X.Layer) : X.map Y f j square z = 0 → ∃ n : ℕ, a^n • z = 0

lemma exists_locus (X : Tube d A) (f : A →+* B) (a : A) (h : Frac f a) :
    Nonempty (Locus X f a) := by
  obtain ⟨x,hx⟩ := X.surj a
  let T := Localization.Away x
  let j := algebraMap X.T T
  have l : Frac j x := Frac.away x
  have u : IsUnit (f.comp X.p x) := by rw [RingHom.comp_apply,hx]; exact h.unit
  let p : T →+* B := IsLocalization.Away.lift x u
  have sq : p.comp j = f.comp X.p := IsLocalization.Away.lift_comp x u
  have pj (z) : p (j z) = f (X.p z) := DFunLike.congr_fun sq z
  have surj : Function.Surjective p := by
    intro z
    obtain ⟨n,w,hw⟩ := h.lift z
    obtain ⟨t,rfl⟩ := X.surj w
    obtain ⟨v,hv⟩ : ∃ v, j x^n * v = j t :=
      ⟨_, by rw [← mul_assoc,(l.unit.pow n).mul_val_inv,one_mul]⟩
    refine ⟨v,(h.unit.pow n).mul_right_inj.mp ?_⟩
    have e := congrArg p hv
    rw [map_mul,map_pow,pj,pj,hx] at e
    exact e.trans hw.symm
  have ker : RingHom.ker p = Ideal.map j (RingHom.ker X.p) := by
    apply le_antisymm
    · intro z hz
      rw [RingHom.mem_ker] at hz
      obtain ⟨n,t,ht⟩ := l.lift z
      have : f (X.p t) = 0 := by rw [← pj, ← ht,map_mul,hz,mul_zero]
      obtain ⟨m,hm⟩ := h.kill _ this
      rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers x)]
      have hm' : x^m * t ∈ RingHom.ker X.p := by rw [RingHom.mem_ker,map_mul,map_pow,hx,hm]
      refine ⟨(⟨_,hm'⟩,⟨x^(m+n),m+n,rfl⟩), ?_⟩
      change z * j (x^(m+n)) = j (x^m * t)
      rw [mul_comm,map_mul,map_pow,map_pow,pow_add,mul_assoc,ht]
    · rw [Ideal.map_le_iff_le_comap]
      intro z hz
      rw [RingHom.mem_ker] at hz
      rw [Ideal.mem_comap,RingHom.mem_ker,pj,hz,map_zero]
  let Y : Tube d B := {
    T := T, p := p, surj := surj
    nil := by rw [ker,← Ideal.map_pow,X.nil,Ideal.map_bot]
  }
  have hxy : Y.p (j x) = f a := (pj x).trans (congrArg _ hx)
  refine ⟨⟨Y,j,sq,?_,?_,?_,?_⟩⟩
  · exact fun _ _ e ↦ IsLocalization.ringHom_ext (S:=T) (Submonoid.powers x) e
  · intro Z g hg
    have ux : IsUnit (g x) := Z.unit _ ((DFunLike.congr_fun hg x).symm ▸ u)
    exact ⟨_,IsLocalization.Away.lift_comp x ux⟩
  · intro z
    have : Y.inc z ∈ RingHom.ker p ^ d := Y.mem z
    rw [ker,← Ideal.map_pow,IsLocalization.mem_map_algebraMap_iff (Submonoid.powers x)] at this
    obtain ⟨⟨w,⟨_,n,rfl⟩⟩,e⟩ := this
    refine ⟨n,w,Y.inj ?_⟩
    erw [inc_map,← hxy,← map_pow,Y.inc_smul,mul_comm]
    change Y.inc z * j (x^n) = _ at e
    rw [map_pow] at e
    exact e.symm
  · intro z hz
    obtain ⟨n,hn⟩ := l.kill (X.inc z) (by rw [← X.inc_map Y f j sq,hz,map_zero])
    refine ⟨n,X.inj ?_⟩
    rw [← hx,← map_pow,X.inc_smul, hn,map_zero]

end Tube
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

end
end

/-!
## Localization of the graded cohomology

We exhibit an auxiliary presentation at the localized ring whose terms are
the localizations of those of the original presentation.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {d : ℕ}

namespace Tube.Locus
variable {f : A →+* B} {a : A} {X : Tube d A} (L : X.Locus f a)
    (Z : Tube d B) (g : X.T →+* Z.T) (h : Z.p.comp g = f.comp X.p)

def extend : L.Y.T →+* Z.T :=
  (L.factor Z g h).choose

lemma back : (L.extend Z g h).comp L.j = g := (L.factor Z g h).choose_spec

lemma over : Z.p.comp (L.extend Z g h) = L.Y.p :=
  L.unique _ _ (by rw [RingHom.comp_assoc,L.back,L.square,h])

end Tube.Locus

namespace Diagram

variable {D : Diagram d A} {f : A →+* B} {a : A} (L : ∀ n, (D.X n).Locus f a)

def openFace {m n} (α : Δ (m+1) (n+1)) : (L m).Y.T →+* (L n).Y.T :=
  (L m).extend _ ((L n).j.comp (D.face α))
    (by rw [← RingHom.comp_assoc,(L n).square,RingHom.comp_assoc,D.over])

lemma openFace_j {m n} (α : Δ (m+1) (n+1)) :
    (openFace L α).comp (L m).j = (L n).j.comp (D.face α) :=
  (L m).back ..

abbrev loc : Diagram d B where
  X n := (L n).Y
  face := openFace L
  over _ := (L _).over ..
  identity n := (L n).unique _ _ (by rw [openFace_j,D.identity]; rfl)
  comp α β := (L _).unique _ _ (by
    rw [openFace_j,D.comp,RingHom.comp_assoc,openFace_j,← RingHom.comp_assoc,
      ← RingHom.comp_assoc, openFace_j])

def via : D.Hom (loc L) f where
  g n := (L n).j
  over n := (L n).square
  natural := openFace_j L

def factor {E : Diagram d B} (h : D.Hom E f) : (loc L).Hom E (RingHom.id _) where
  g n := (L n).extend _ _ (h.over n)
  over n := (L n).over ..
  natural {m n} α := (L m).unique _ _ (by
    change _ = (RingHom.comp _ (openFace L α)).comp _
    rw [RingHom.comp_assoc,RingHom.comp_assoc,(L m).back,openFace_j,← RingHom.comp_assoc,
      (L n).back,h.natural])

lemma factor_via {E : Diagram d B} (h : D.Hom E f) :
    (factor L h).chain.comp (via L).chain = h.chain := by
  ext n z
  apply (E.down _).injective
  rw [Cx.Hom.comp_f,AddMonoidHom.comp_apply,Hom.down,Hom.down,Hom.down]
  apply (E.X n).inj
  rw [Hom.inc,Hom.inc,Hom.inc]
  exact DFunLike.congr_fun ((L n).back _ _ (h.over n)) _

lemma via_lift (q) (z : (loc L).cx.X q) :
    ∃ (n : ℕ) (w : D.cx.X q), (via L).chain.f q w = ((loc L).scale (f a ^ n)).f q z := by
  obtain ⟨n,w,e⟩ := (L q).lift ((loc L).down _ z)
  refine ⟨n,(D.down _).symm w, ((loc L).down _).injective ?_⟩
  rw [Hom.down,AddEquiv.apply_symm_apply,down_scale]
  exact e

lemma via_kill (q) (z : D.cx.X q) (hz : (via L).chain.f q z = 0) :
    ∃ n : ℕ, (D.scale (a ^ n)).f q z = 0 := by
  have hz' : (via L).map q (D.down q z) = 0 := by rw [← Hom.down,hz,map_zero]
  obtain ⟨n,e⟩ := (L q).kill (D.down q z) hz'
  exact ⟨n, (D.down _).injective (by rw [down_scale,map_zero]; exact e)⟩

lemma scale_mul (a b : A) (q) (z) :
    (D.scale (a*b)).f q z = (D.scale a).f q ((D.scale b).f q z) :=
  (D.down _).injective (by rw [down_scale,down_scale,down_scale,mul_smul])

lemma via_scale (a : A) (q) (z) :
    (via L).chain.f q ((D.scale a).f q z) =
      ((loc L).scale (f a)).f q ((via L).chain.f q z) :=
  congrArg (fun h ↦ Cx.Hom.f h q z) ((via L).scale a)

lemma via_lift_H (q) (z : (loc L).cx.H q) :
    ∃ (n : ℕ) (w : D.cx.H q), (via L).chain.H q w = ((loc L).rho q (f a ^ n)) z := by
  induction z using Cx.induction with
  | cls z hz =>
    obtain ⟨n,w,e⟩ := via_lift L q z
    obtain ⟨m,s⟩ := via_kill L _ (D.cx.d q w) (by
      rw [← Cx.Hom.comm,e,Cx.Hom.comm,hz,map_zero])
    refine ⟨m+n,D.cx.cls ((D.scale (a^m)).f q w) (by rw [Cx.Hom.comm,s]), ?_⟩
    change _ = ((loc L).scale _).H _ _
    rw [Cx.Hom.H_cls,Cx.Hom.H_cls]
    apply Cx.cls_congr
    rw [via_scale,map_pow,pow_add,e,scale_mul]

lemma via_kill_H (q) (z : D.cx.H q) (hz : (via L).chain.H q z = 0) :
    ∃ n : ℕ, (D.rho q (a ^ n)) z = 0 := by
  induction z using Cx.induction with
  | cls z cz =>
    change ∃ n : ℕ, (D.scale (a ^ n)).H q _ = 0
    rw [Cx.Hom.H_cls] at hz
    cases q with
    | zero =>
      obtain ⟨n,e⟩ := via_kill L 0 z ((loc L).cx.eq_zero_of_cls hz)
      refine ⟨n,?_⟩
      rw [Cx.Hom.H_cls]
      exact (D.cx.cls_congr e).trans D.cx.cls_zero
    | succ q =>
      obtain ⟨u,eu⟩ := (loc L).cx.exact_of_cls hz
      obtain ⟨n,w,e⟩ := via_lift L q u
      obtain ⟨m,s⟩ := via_kill L _ ((D.scale (a^n)).f (q+1) z - D.cx.d q w) (by
        rw [map_sub,via_scale, ← Cx.Hom.comm,e,Cx.Hom.comm,map_pow,eu,sub_self])
      refine ⟨m+n,?_⟩
      rw [Cx.Hom.H_cls]
      refine Eq.trans ?_ (D.cx.cls_d ((D.scale (a^m)).f q w))
      apply D.cx.cls_congr
      rw [Cx.Hom.comm,pow_add,scale_mul]
      rw [map_sub,sub_eq_zero] at s
      exact s

end Diagram

namespace Diagram

variable {s : R} {x : R →+* A} {y : R →+* B} {f : A →+* B} {hf : ∀ r, f (x r) = y r} {a : A}
  (L : ∀ n, ((dg s d x).X n).Locus (Red.push x y f hf dvd_rfl) (Red.mk s x a))

def chartsLoc : Charts s ((Red.mk s y).comp y) (loc L) where
  c n := (L n).j.comp (Env.c s _ x _)
  cs n := by rw [RingHom.comp_apply,Env.c_s,map_zero]
  face_c {m n} α r := by
    change openFace L α ((L m).j _) = (L n).j (Env.c s (d+1) x _ r)
    rw [← RingHom.comp_apply,openFace_j,RingHom.comp_apply]
    change (L n).j (Env.face s (d+1) x α (Env.c s (d+1) x _ r)) = _
    rw [Env.face_c]
  pc n := by
    ext r
    rw [← RingHom.comp_assoc,(L n).square,RingHom.comp_apply,RingHom.comp_apply]
    change Red.push x y f hf dvd_rfl (Env.red s d x _ _) = _
    rw [Env.red_c,Red.push_mk,hf]
    rfl
  I := A
  w i := Red.mk s y (f i)
  v n i z := (L n).j (Env.v s _ x _ i z)
  face_v {m n} α i z := by
    change openFace L α _ = _
    rw [← RingHom.comp_apply,openFace_j,RingHom.comp_apply]
    change (L n).j (Env.face s (d+1) x α _) = _
    rw [Env.face_v]
  pv n i z := by
    rw [← RingHom.comp_apply,(L n).square,RingHom.comp_apply]
    change Red.push x y f hf dvd_rfl (Env.red s d x _ _) = _
    rw [Env.red_v,Red.push_mk]
  lift {n} Z c v cs pc pv := by
    have hc : ∀ r, Z.p (c r) = (Red.mk s y).comp f (x r) := by
      intro r; rw [RingHom.comp_apply,hf]; exact DFunLike.congr_fun pc r
    let g := Env.lift s (d+1) x (V n) c v Z.p ((Red.mk s y).comp f) cs hc pv Z.nil
    have h : Z.p.comp g = (Red.push x y f hf dvd_rfl).comp (Env.red s d x (V n)) := by
      unfold g
      apply Env.ext
      · intro; rw [RingHom.comp_apply,RingHom.comp_apply,Env.lift_c,Env.red_c,hc,Red.push_mk]; rfl
      · intro _ _; rw [RingHom.comp_apply,RingHom.comp_apply,Env.lift_v,Env.red_v,pv,Red.push_mk]
    refine ⟨(L n).extend Z g h,(L n).over ..,?_,?_⟩
    · intro; rw [RingHom.comp_apply, ← RingHom.comp_apply,(L n).back]; exact Env.lift_c ..
    · intro _ _; rw [← RingHom.comp_apply,(L n).back]; exact Env.lift_v ..
  unique {n} _ _ _ _ _ hc hv := (L n).unique _ _ (Env.ext hc hv)

lemma factor_qi : (factor L (dgMap s d x y f hf)).chain.QI := by
  apply (chartsLoc L).qi (charts s d y)
  intro n r
  rw [show (chartsLoc L).c n = (L n).j.comp (Env.c ..) from rfl]
  change (L n).extend _ _ ((dgMap s d x y f hf).over n) ((L n).j _) = _
  rw [← RingHom.comp_apply,(L n).back]
  exact Env.push_c x y f hf id dvd_rfl le_rfl r

end Diagram

open Diagram

/-- The cohomology of each graded piece is a quasi-coherent module. -/
public lemma localization (s : R) (d : ℕ) (x : R →+* A) (y : R →+* B) (f : A →+* B)
    (hf : ∀ r, f (x r) = y r) (a : A) (h : Frac f a) (q : ℕ) :
    (∀ z, ∃ (n : ℕ) (w : (grade s d x).H q),
      (transport s d x y f hf).H q w = action s d y q (f a ^ n) z) ∧
    (∀ w, (transport s d x y f hf).H q w = 0 →
      ∃ n : ℕ, action s d x q (a ^ n) w = 0) := by
  let k := dgMap s d x y f hf
  change (∀ z, ∃ (n : ℕ) (w : (dg s d x).cx.H q), k.chain.H q w = action s d y q (f a ^ n) z) ∧
    (∀ w, k.chain.H q w = 0 → ∃ n : ℕ, action s d x q (a ^ n) w = 0)
  let L := fun n ↦ Classical.choice (Tube.exists_locus ((dg s d x).X n) _ _
    (Red.frac s x y f hf a h))
  rw [← factor_via L k, Cx.Hom.comp_H]
  constructor
  · intro z
    obtain ⟨z,rfl⟩ := (factor_qi L q).2 z
    obtain ⟨n,w,e⟩ := via_lift_H L q z
    refine ⟨n,w,?_⟩
    rw [AddMonoidHom.comp_apply,e,(factor L k).rho,Red.push_mk,← map_pow]
    rfl
  · intro w hw
    have : (via L).chain.H q w = 0 :=
      (factor_qi L q).1 (hw.trans (map_zero _).symm)
    obtain ⟨n,e⟩ := via_kill_H L q w this
    rw [← map_pow] at e
    exact ⟨n,e⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf
