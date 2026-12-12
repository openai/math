import OAI.Algebra.Graded.KoszulDuality.HochschildComplex
import OAI.CategoryTheory.BigradedDG.Morita.Cohomology

/-!
This module gives criteria for quasi-isomorphisms of based complexes and describes how splitting a
bar word interacts with its differential and cyclic traces.
-/

namespace OAI.Algebra.Graded.KoszulDuality

noncomputable section

open BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X Y V : Type} [AddCommGroup V] [Module ℂ V]

def extendL (f : X → V) : Coefficients X →ₗ[ℂ] V where
  toFun a := extend a f
  map_add' _ _ := extend_add ..
  map_smul' _ _ := extend_smul ..

theorem extendL_apply (f : X → V) (a : Coefficients X) : extendL f a = extend a f := rfl

def extend₂ (f : X → Y → V) : Coefficients X →ₗ[ℂ] Coefficients Y →ₗ[ℂ] V where
  toFun a :=
    { toFun b := ⨍ₘ x ← a, extend b (f x)
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
  map_add' a b := by ext; apply extend_add
  map_smul' c a := by ext; apply extend_smul

theorem extend₂_apply (f : X → Y → V) (a : Coefficients X) (b : Coefficients Y) :
    extend₂ f a b = ⨍ₘ x ← a, extend b (f x) := rfl

open scoped Classical

def cut (p : X → Prop) (x : X) : Coefficients X := if p x then ⌜x⌝ else 0

theorem cut_supportedOn (p : X → Prop) (a : Coefficients X) :
    SupportedOn (extend a (cut p)) p :=
  SupportedOn.extend fun x _ => by unfold cut; split; exact .basisVec ‹_›; exact .zero

theorem SupportedOn.cut_yes {p : X → Prop} {a : Coefficients X} (ha : SupportedOn a p) :
    KoszulDuality.extend a (cut p) = a := by
  conv => rhs; rw [← extend_id a]
  exact extend_congr fun x hx => ite_eq_left (ha x hx)

theorem SupportedOn.cut_no {p : X → Prop} {a : Coefficients X}
    (ha : SupportedOn a (fun x => ¬p x)) :
    KoszulDuality.extend a (cut p) = 0 := by
  rw [← extend_const_zero a]
  exact extend_congr fun x hx => ite_eq_right (ha x hx)

@[elab_as_elim]
theorem coefficients_ind' {motive : Coefficients X → Prop} (a : Coefficients X)
    (zero : motive 0)
    (add : ∀ a b, motive a → motive b → motive (a+b))
    (ket : ∀ x (c : ℂ), motive (c • ⌜x⌝)) : motive a := by
  refine Finsupp.induction_linear a zero add ?_
  intro x c
  simpa [basisVec, Finsupp.smul_single] using ket x c

theorem SupportedOn.ind {p : X → Prop} {a : Coefficients X} (ha : SupportedOn a p)
    (q : Coefficients X → Prop)
    (zero : q 0) (add : ∀ a b, q a → q b → q (a+b))
    (ket : ∀ x, p x → ∀ c : ℂ, q (c • ⌜x⌝)) : q a := by
  rw [← ha.cut_yes]
  clear ha
  induction a using coefficients_ind' with
  | zero => simpa
  | add a b h k => simpa using add _ _ h k
  | ket x c => by_cases t : p x <;> simp [cut,t,zero,ket]

theorem extend_mem {R : Submodule ℂ V} {a : Coefficients X} {f : X → V}
    (h : ∀ x, a x ≠ 0 → f x ∈ R) : extend a f ∈ R := by
  rw [extend_eq]
  exact R.sum_mem fun x hx => R.smul_mem _ (h x (Finsupp.mem_support_iff.mp hx))

theorem extend_vanish {a : Coefficients X} {f : X → V}
    (h : ∀ x, a x ≠ 0 → f x = 0) : extend a f = 0 := by
  rw [← extend_const_zero a]; exact extend_congr h

namespace BasedComplex

variable {G S T : BasedComplex} {a b : Coefficients G} {g : KoszulDuality.Degree}

namespace IsHomogeneous

theorem zero : G.IsHomogeneous g 0 := SupportedOn.zero

theorem add (ha : G.IsHomogeneous g a) (hb : G.IsHomogeneous g b) : G.IsHomogeneous g (a+b) :=
  SupportedOn.add ha hb

theorem smul (c : ℂ) (ha : G.IsHomogeneous g a) : G.IsHomogeneous g (c • a) := SupportedOn.smul _ ha

theorem sub (ha : G.IsHomogeneous g a) (hb : G.IsHomogeneous g b) : G.IsHomogeneous g (a-b) :=
  SupportedOn.sub ha hb

theorem basisVec {x : G} (h : G.degree x = g) : G.IsHomogeneous g ⌜x⌝ := SupportedOn.basisVec h

theorem extend {t : Coefficients X} {f : X → Coefficients G} (h : ∀ x, t x ≠ 0 →
      G.IsHomogeneous g (f x)) :
    G.IsHomogeneous g (KoszulDuality.extend t f) := SupportedOn.extend h

end IsHomogeneous

def levels (G : BasedComplex) : Grading ℂ (Coefficients G) where
  proj g := extendL (cut (fun x => G.degree x = g))
  proj_idempotent g a := (cut_supportedOn _ a).cut_yes
  proj_orthogonal g h a e := SupportedOn.cut_no ((cut_supportedOn _ a).mono fun _ ht hg => e (hg.symm.trans ht))
  spans p add hyp a := by
    induction a using coefficients_ind' with
    | zero => exact hyp 0 _ (SupportedOn.cut_yes .zero)
    | add _ _ ha hb => exact add ha hb
    | ket x c => exact hyp (G.degree x) _ (SupportedOn.cut_yes (.smul _ (.basisVec rfl)))

theorem mem_levels : a ∈ G.levels.component g ↔ G.IsHomogeneous g a := by
  rw [G.levels.mem_component]
  exact ⟨fun e => e ▸ (cut_supportedOn _ a), SupportedOn.cut_yes⟩

def chain (G : BasedComplex) : Cochain where
  V := Coefficients G
  cx :=
    { toGrading := G.levels
      d := extendL G.d
      d_sq := G.dd'
      d_mem := fun _ _ h => mem_levels.mpr (G.at_d (mem_levels.mp h)) }

theorem mem_grade : a ∈ G.chain.G g ↔ G.IsHomogeneous g a := mem_levels

def Map.toHom (f : G ⇝ₘ S) : Hom G.chain S.chain where
  map := extendL f.m
  preservesDegree _ _ h := mem_grade.mpr (Map.at_m (mem_grade.mp h))
  comm a := (f.closed' a).symm

abbrev H (G : BasedComplex) := Morita.Cohomology G.chain

def cls (G : BasedComplex) (a : Coefficients G) (h : extend a G.d = 0) : G.H := G.chain.cl a h

theorem cls_eq {ha hb} : G.cls a ha = G.cls b hb ↔ ∃ c, extend c G.d = a-b :=
  G.chain.cl_eq ..

theorem cls_zero {ha} : G.cls a ha = 0 ↔ ∃ c, extend c G.d = a := by
  rw [← show G.cls 0 (by simp) = 0 from G.chain.cl_zero _, cls_eq, sub_zero]

@[scoped simp] theorem cls_zero' {h} : G.cls 0 h = 0 := G.chain.cl_zero _

theorem cls_congr {ha hb} (e : a = b) : G.cls a ha = G.cls b hb := by subst e; rfl

theorem cls_add (ha : extend a G.d = 0) (hb : extend b G.d = 0) :
    G.cls (a+b) (by simp [ha, hb]) = G.cls a ha + G.cls b hb := G.chain.cl_add ..

theorem cls_smul (ha : extend a G.d = 0) (c : ℂ) :
    G.cls (c • a) (by simp [ha]) = c • G.cls a ha := G.chain.cl_smul ..

theorem gr_cls {ha} (w : G.IsHomogeneous g a) : Morita.Homogeneous g (G.cls a ha) :=
  G.chain.cl_G ha (mem_grade.mpr w)

theorem cls_surj (y : G.H) : ∃ a ha, G.cls a ha = y := G.chain.surj y

theorem cls_surj_at {y : G.H} (hy : Morita.Homogeneous g y) :
    ∃ a ha, G.IsHomogeneous g a ∧ G.cls a ha = y := by
  obtain ⟨x, w, d, t⟩ := hy.representative
  exact ⟨x, d, mem_grade.mp w, t⟩

theorem cls_zero_at {ha} (w : G.IsHomogeneous g a) (h : G.cls a ha = 0) :
    ∃ c, G.IsHomogeneous (g-homShift) c ∧ extend c G.d = a := by
  obtain ⟨b, hb⟩ := cls_zero.mp h
  subst a
  refine ⟨G.levels.proj (g-homShift) b, cut_supportedOn _ b, ?_⟩
  exact (G.chain.d_proj g b).symm.trans (SupportedOn.cut_yes w)

namespace Map

theorem sends (f : G ⇝ₘ S) (ha : extend a G.d = 0) : extend (extend a f.m) S.d = 0 := by
  rw [closed', ha, extend_zero]

def h (f : G ⇝ₘ S) := Morita.CohomologyMap.ofMap f.toHom

@[scoped simp] theorem h_cls (f : G ⇝ₘ S) (ha : extend a G.d = 0) :
    f.h (G.cls a ha) = S.cls _ (f.sends ha) := mapH_cl _ ha

def Quasi (f : G ⇝ₘ S) := Function.Bijective f.h

@[scoped simp] theorem h_Id (y : G.H) : G.Id.h y = y := by
  obtain ⟨a, ha, rfl⟩ := cls_surj y
  rw [h_cls]; exact cls_congr (extend_id _)

end Map

theorem Homotopy.eq {f k : G ⇝ₘ S} (u : Homotopy G S f k) (y : G.H) : f.h y = k.h y := by
  obtain ⟨a, ha, rfl⟩ := cls_surj y
  rw [Map.h_cls, Map.h_cls]
  refine cls_eq.mpr ⟨extend a u.h, ?_⟩
  simp_rw [extend_extend, show ∀ x, extend (u.h x) S.d = _ from
    fun x => eq_sub_of_add_eq (u.ht x), extend_fsub, ← extend_extend, ha]
  simp

end BasedComplex

namespace BasedComplex.Map

open Function

variable {G S : BasedComplex} (f : G ⇝ₘ S)

/-- Acyclic cone criterion. -/
theorem quasi_iff : f.Quasi ↔
    ∀ (a : Coefficients G) (b : Coefficients S), extend a G.d = 0 → extend a f.m = extend b S.d →
    ∃ (x : Coefficients G) (y : Coefficients S), extend x G.d = a ∧ extend x f.m + extend y S.d =
      b := by
  constructor
  · intro q a b ha hb
    obtain ⟨x, hx⟩ : ∃ x, extend x G.d = a := cls_zero.mp (q.1 (show f.h (G.cls a ha) = f.h 0 by
      rw [map_zero, h_cls]; exact cls_zero.mpr ⟨b, hb.symm⟩))
    have dz : extend (b - extend x f.m) S.d = 0 := by
      rw [extend_sub, closed', hx, hb, sub_self]
    obtain ⟨z, hz⟩ := q.2 (S.cls _ dz)
    obtain ⟨t, ht, rfl⟩ := cls_surj z
    rw [h_cls] at hz
    obtain ⟨y, hy⟩ := cls_eq.mp hz.symm
    exact ⟨x+t, y, by simp [ht, hx], by rw [extend_add, hy]; abel⟩
  intro q
  refine ⟨(injective_iff_map_eq_zero f.h).mpr ?_, ?_⟩
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := cls_surj z
    rw [h_cls] at hz
    obtain ⟨b, hb⟩ := cls_zero.mp hz
    obtain ⟨x, y, hx, _⟩ := q a b ha hb.symm
    exact cls_zero.mpr ⟨x, hx⟩

  · intro z
    obtain ⟨b, hb, rfl⟩ := cls_surj z
    obtain ⟨x, y, hx, hy⟩ := q 0 b (by simp) (by simp [hb])
    refine ⟨G.cls _ hx, ?_⟩
    rw [h_cls]
    exact (cls_eq.mpr ⟨y, by rw [← hy]; abel⟩).symm

theorem quasi_of_surj (hf : Surjective (fun a => extend a f.m))
    (h : ∀ a, extend a f.m = 0 → extend a G.d = 0 →
      ∃ x, extend x f.m = 0 ∧ extend x G.d = a) :
    f.Quasi := by
  apply f.quasi_iff.mpr
  intro a b ha hb
  obtain ⟨y, hy⟩ := hf b
  subst b
  obtain ⟨x, hx, hxa⟩ := h (a-extend y G.d) (by rw [extend_sub, hb, closed', sub_self])
    (by rw [extend_sub, G.dd', ha, sub_zero])
  exact ⟨x+y, 0, by rw [extend_add, hxa, sub_add_cancel], by simp [hx]⟩

theorem quasi_of_bij (hf : Bijective (fun a => extend a f.m)) : f.Quasi := by
  apply f.quasi_of_surj hf.2
  intro a h _
  exact ⟨0, by simp, (hf.1 (by simp [h]))⟩

/-- Surjective with kernel contracted up to a lowering operator. -/
theorem quasi_lower (s : S → Coefficients G)
    (sec : ∀ x, extend (s x) f.m = ⌜x⌝)
    (t : G → Coefficients G)
    (ker : ∀ x, extend (t x) f.m = 0)
    (n : G → ℕ)

    (lower : ∀ x, SupportedOn (⌜x⌝ - extend (t x) G.d - extend (G.d x) t - extend (f.m x) s)
      (fun y => n y < n x)) : f.Quasi := by
  apply f.quasi_of_surj (fun b => ⟨extend b s, by simp [sec]⟩)
  intro a
  have : ∃ m, SupportedOn a (fun x => n x < m) :=
    ⟨a.support.sup n + 1, fun _ h =>
      Nat.lt_succ_of_le (Finset.le_sup (f := n) (Finsupp.mem_support_iff.mpr h))⟩
  obtain ⟨m, hm⟩ := this
  induction m generalizing a with
  | zero =>
    have := (hm.mono (fun _ h => Nat.not_lt_zero _ h)).empty
    subst a; exact fun _ _ => ⟨0, by simp⟩
  | succ m ih =>
    intro ha hd
    have hk : extend (extend a t) f.m = 0 := by simp [ker]
    let rem := a - extend (extend a t) G.d
    have hr : SupportedOn rem (fun y => n y < m) := by
      have h :
          SupportedOn (⨍ₘ x ← a, (⌜x⌝ - extend (t x) G.d - extend (G.d x) t - extend (f.m x) s))
          (fun y => n y < m) :=
        SupportedOn.extend fun x hx => (lower x).mono fun _ hy =>
          hy.trans_le (Nat.lt_succ_iff.mp (hm x hx))
      rwa [extend_fsub, extend_fsub, extend_fsub, extend_id, ← extend_extend,
        ← extend_extend, ← extend_extend, hd, ha, extend_zero, extend_zero, sub_zero, sub_zero] at h

    obtain ⟨x, hx, hxx⟩ := ih rem hr
      (by rw [show rem = _ from rfl, extend_sub, ha, ← closed', hk, extend_zero, sub_zero])
      (by unfold rem; rw [extend_sub, G.dd', hd, sub_zero])
    exact ⟨x+extend a t, by rw [extend_add,hx,hk,zero_add],
      by rw [extend_add,hxx]; exact sub_add_cancel ..⟩

end BasedComplex.Map

end

end OAI.Algebra.Graded.KoszulDuality

namespace OAI.Algebra.Graded.KoszulDuality

noncomputable section

variable {X Y : Type}

theorem extend_hit (a : Coefficients X) (f : X → Y) (x : X) (y : Y) (h : ∀ u, f u = y ↔ u = x) :
    (⨍ₘ u ← a, ⌜f u⌝) y = a x := by
  classical
  induction a using coefficients_ind <;> simp [*, basisVec_apply]

theorem extend_miss (a : Coefficients X) (f : X → Y) (y : Y) (h : ∀ x, f x ≠ y) :
    (⨍ₘ x ← a, ⌜f x⌝) y = 0 := by
  rw [extend_apply]
  exact extend_vanish fun x _ => basisVec_ne (h x)

theorem extend_point (a : Coefficients X) (f : X → Coefficients Y) (x : X) (y : Y)
    (h : ∀ u, u ≠ x → a u ≠ 0 → f u y = 0) :
    extend a f y = a x * f x y := by
  classical
  rw [extend_apply, ← smul_eq_mul, ← extend_singleton a (fun x => f x y) x]
  refine extend_congr fun u hu => ?_
  split
  · rfl
  · exact h u ‹_› hu

namespace Path

variable {I : Type} {C : PositiveCategory I} {i j k l : I}
open scoped Classical

def first (j : I) (p : Path C i l) : Coefficients (Path C i j × Path C j l) :=
  if e : j = i then (by subst j; exact ⌜(nil, p)⌝) else 0

def split (j : I) {i l : I} : Path C i l → Coefficients (Path C i j × Path C j l)
  | nil => first j nil
  | cons a p => first j (cons a p) +
      ⨍ₘ t ← split j p, ⌜(cons a t.1, t.2)⌝

theorem first_eq (p : Path C i l) : first i p = ⌜(nil,p)⌝ := by simp [first]

theorem first_ne (h : j ≠ i) (p : Path C i l) : first j p = 0 := dite_eq_right h

theorem first_miss (p : Path C i l) (a : C.A i k) (q : Path C k j) (r : Path C j l) :
    first j p (cons a q,r) = 0 := by
  by_cases h : j = i
  · subst j; rw [first_eq]; exact basisVec_ne (by simp)
  · rw [first_ne h]; rfl

theorem split_basisVec (p : Path C i l) (q : Path C i j) (r : Path C j l) :
    split j p (q, r) = ⌜p⌝ (q.join r) := by
  induction p with
  | nil =>
    cases q with
    | nil => simp [split,first_eq,basisVec_apply]
    | cons => simp [split,first_miss]
  | @cons i v l a p ih =>
    rw [split, Finsupp.add_apply]
    cases q with
    | nil =>
      rw [extend_miss _ _ _ (fun _ => by simp)]
      simp [first_eq, basisVec_apply]
    | @cons _ u _ b q =>
      rw [first_miss, zero_add, cons_join]
      by_cases e : v = u
      · subst u
        by_cases h : a = b
        · subst b
          rw [extend_hit _ _ (q, r), ih]
          · simp [basisVec_apply]
          · rintro ⟨_, _⟩; simp
        rw [extend_miss]
        · simp [h]
        · intro; simp [h]
      rw [extend_miss]
      · simp [e]
      · intro; simp [e]

theorem split_apply (z : Coefficients (Path C i l)) (q : Path C i j) (r : Path C j l) :
    extend z (split j) (q, r) = z (q.join r) := by

  induction z using coefficients_ind <;> simp [*, split_basisVec]

def pairDiff (t : Path C i j × Path C j l) : Coefficients (Path C i j × Path C j l) :=
  (⨍ₘ u ← t.1.μ, ⌜(u, t.2)⌝) + t.1.sign • (⨍ₘ v ← t.2.μ, ⌜(t.1, v)⌝)

theorem first_dp (p : Path C i l) (j : I) :
    extend (first j p) pairDiff = extend p.μ (first j) := by
  by_cases h : j = i
  · subst j; unfold first; simp [pairDiff,μ]
  unfold first; simp [h]

theorem split_front (a : C.A i k) (p : Path C k l) (j : I) :
    extend (front a p) (split j) =
      extend (front a p) (first j) +
      ⨍ₘ t ← split j p, ⨍ₘ u ← front a t.1, ⌜(u, t.2)⌝ := by
  have miss (q : Path C k l) :
      (⨍ₘ t ← first j q, ⨍ₘ u ← front a t.1, ⌜(u,t.2)⌝) = 0 := by
    by_cases h : j = k
    · subst j; simp [first_eq]
    · simp [first_ne h]
  cases p <;> simp [split, miss]
  rw [swap]

theorem split_μ (p : Path C i l) (j : I) :
    extend p.μ (split j) = extend (split j p) pairDiff := by
  induction p with
  | nil => rw [split,first_dp]; simp [μ]
  | cons a p ih =>
    rw [split, extend_add, first_dp, μ, extend_sub, extend_neg, split_front]
    have e := post% ih
    simp [split]
    rw [e]
    simp [pairDiff, μ]
    abel

def twist (t : Path C i j × Path C j i) : Coefficients (Path C j i × Path C i j) :=
  t.1.sign • ⌜(t.2, t.1)⌝

theorem twist_dp (t : Path C i j × Path C j i) (h : t.1.sign = t.2.sign) :
    extend (twist t) pairDiff = ⨍ₘ u ← pairDiff t, ⌜(u.2, u.1)⌝ := by
  simp [twist, pairDiff, smul_add, h, ← mul_smul]
  abel

/-- Move internal-boundary vanishing across a cut of a cyclic coefficient system. The rotation
sign before taking differential turns into ordinary swap afterwards. -/
theorem cut_zero (z : Coefficients (Path C i i)) (w : Coefficients (Path C j j))
    (rot : ∀ (p : Path C i j) (q : Path C j i), z (p.join q) = q.sign * w (q.join p))
    (even : SupportedOn w (fun r => r.sign = 1))
    (closed : extend w μ = 0)
    (p : Path C i j) (q : Path C j i) :
    extend z μ (p.join q) = 0 := by
  have turn : extend z (split j) = extend (extend w (split i)) twist := by
    ext ⟨p, q⟩
    rw [split_apply, rot, extend_point _ _ (q, p), split_apply]
    · simp [twist, mul_comm]
    · rintro ⟨r, s⟩ ne _
      have : (s, r) ≠ (p, q) := fun e => ne (congrArg Prod.swap e)
      simp [twist, basisVec_ne this]
  have gi : extend (extend w (split i)) pairDiff = 0 := by
    simp only [extend_extend, ← split_μ]
    rw [← extend_extend, closed, extend_zero]
  have gj : extend (extend z (split j)) pairDiff = 0 := by
    rw [turn, extend_extend, show (0 : Coefficients _) =
        (⨍ₘ u ← extend (extend w (split i)) pairDiff,
        ⌜(u.2,u.1)⌝) by rw [gi,extend_zero], extend_extend (extend w (split i))]
    apply extend_congr
    rintro ⟨r, s⟩ h

    rw [split_apply] at h
    apply twist_dp
    have e := even _ h
    simp only [sign_join] at e
    dsimp
    rw [← mul_one r.sign, ← s.sign_sq, ← mul_assoc, e, one_mul]
  simp only [extend_extend, ← split_μ] at gj
  rw [← extend_extend] at gj
  rw [← split_apply, gj]
  rfl

/-! Tight words (all-letter-one) and finiteness. -/

def UnitDegree {i j : I} : Path C i j → Prop
  | nil => True
  | cons a p => C.q a = 1 ∧ UnitDegree p

attribute [scoped simp] UnitDegree

@[scoped simp] theorem unitDegree_join (p : Path C i j) (q : Path C j k) :
    (p.join q).UnitDegree ↔ p.UnitDegree ∧ q.UnitDegree := by induction p <;> simp [*, and_assoc]

theorem unitDegree_iff (p : Path C i j) :
    p.UnitDegree ↔ p.Positive ∧ p.intDegree = p.len := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [UnitDegree, Positive, intDegree, len, ih]
    constructor
    · rintro ⟨h, t, w⟩
      exact ⟨⟨by omega, t⟩, by omega⟩
    · rintro ⟨⟨h, t⟩, e⟩
      have := p.len_le_intDegree t
      exact ⟨by omega, t, by omega⟩

theorem UnitDegree.positive {p : Path C i j} (h : p.UnitDegree) : p.Positive :=
  ((unitDegree_iff _).mp h).1

theorem UnitDegree.intDegree {p : Path C i j} (h : p.UnitDegree) : p.intDegree = p.len :=
  ((unitDegree_iff _).mp h).2

theorem len_zero (p : Path C i j) (h : p.len = 0) : i = j := by
  cases p; rfl; simp at h

theorem eq_nil (p : Path C i i) (h : p.len = 0) : p = nil := by

  have aux (j) (r : Path C i j) (h : r.len = 0) : HEq r (nil : Path C i i) := by
    cases r; rfl; simp at h
  exact eq_of_heq (aux _ p h)

theorem finite_len [Finite I] [∀ i j, Finite (C.A i j)] (n : ℕ) :
    Set.Finite {p : Path C i j | p.len = n} := by
  induction n generalizing i with
  | zero =>
    by_cases h : i = j
    · subst j
      exact (Set.finite_singleton nil).subset (fun p hp => Set.mem_singleton_iff.mpr (eq_nil p hp))
    · exact Set.finite_empty.subset fun p hp => (h (len_zero p hp)).elim
  | succ n ih =>
    have fin : Set.Finite (⋃ k, ⋃ a : C.A i k,
        cons a '' {p : Path C k j | p.len = n}) :=
      Set.finite_iUnion fun k => Set.finite_iUnion fun a => (ih (i := k)).image _
    refine fin.subset ?_
    rintro (_|⟨a,p⟩) h
    · simp at h
    · exact Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨a, p, by simpa using h, rfl⟩⟩

variable (P : I → Prop)

def In {i j : I} : Path C i j → Prop
  | @nil _ _ i => P i
  | @cons _ _ i _ _ _ p => P i ∧ In p

attribute [scoped simp] In

variable {P}

theorem In.first {p : Path C i j} (h : p.In P) : P i := by cases p; exact h; exact h.1

theorem In.last {p : Path C i j} (h : p.In P) : P j := by
  induction p with
  | nil => exact h
  | cons _ _ ih => exact ih h.2

@[scoped simp] theorem in_join (p : Path C i j) (q : Path C j k) :
    (p.join q).In P ↔ p.In P ∧ q.In P := by
  induction p with
  | nil => simp; exact In.first
  | cons a p ih => simp [ih,and_assoc]

theorem exists_factor_of_not_mem (p : Path C i j) (hp : ¬p.In P) :
    ∃ (k : I) (u : Path C i k) (v : Path C k j), ¬P k ∧ p = u.join v := by
  induction p with
  | nil => exact ⟨_,nil,nil,hp,rfl⟩
  | @cons i k j a p ih =>
    by_cases h : P i
    · obtain ⟨l, u, v, t, rfl⟩ := ih (fun e => hp ⟨h, e⟩)
      exact ⟨l, cons a u, v, t, rfl⟩
    · exact ⟨i, nil, _, h, rfl⟩

theorem compare_cuts (p : Path C i j) (r : Path C i k) (q : Path C j l)
    (s : Path C k l) (h : p.join q = r.join s) :
    (∃ u, r = p.join u ∧ q = u.join s) ∨ (∃ u, p = r.join u ∧ s = u.join q) := by
  induction p generalizing k with
  | nil => exact .inl ⟨r,rfl,h⟩
  | cons a p ih =>
    cases r with
    | nil => exact .inr ⟨cons a p,rfl,h.symm⟩
    | cons b r =>
      rw [cons_join, cons_join] at h
      injection h with e

      subst_vars
      rcases ih r q s (eq_of_heq (by assumption)) with ⟨u,rfl,f⟩|⟨u,rfl,f⟩
      · exact .inl ⟨u, rfl, f⟩
      · exact .inr ⟨u, rfl, f⟩

structure LocalCyclicTrace (C : PositiveCategory I) (P : I → Prop) where
  t : ∀ {i}, ¬P i → Path C i i → ℂ
  turn {i j : I} (h : ¬P i) (k : ¬P j) (p : Path C i j) (q : Path C j i) :
    t h (p.join q) = t k (q.join p)

namespace LocalCyclicTrace

variable (d : LocalCyclicTrace C P)

def read (p : Path C i i) : ℂ :=
  if h : ¬p.In P then
    let v := exists_factor_of_not_mem p h
    let u := v.choose_spec.choose
    let w := v.choose_spec.choose_spec.choose
    d.t v.choose_spec.choose_spec.choose_spec.1 (w.join u)
  else 0

theorem read_zero (p : Path C i i) (h : p.In P) : d.read p = 0 := dite_eq_right (not_not.mpr h)

theorem at_cut (p : Path C i j) (q : Path C j i) (h : ¬P j) :
    d.read (p.join q) = d.t h (q.join p) := by
  have n : ¬(p.join q).In P := fun e => h (((in_join ..).mp e).2.first)
  suffices ∀ (k : I) (u : Path C i k) (v : Path C k i),
      p.join q = u.join v → (t : ¬P k) → d.t t (v.join u) = d.t h (q.join p) by
    rw [read, dite_eq_left n]
    exact this _ _ _ (exists_factor_of_not_mem _ n).choose_spec.choose_spec.choose_spec.2 _
  intro k u v e t
  rcases compare_cuts p u q v e with ⟨s,rfl,rfl⟩|⟨s,rfl,rfl⟩
  · rw [join_join, d.turn h t, join_join]
  · rw [join_join, d.turn t h, join_join]

theorem read_at_basepoint (p : Path C i i) (h : ¬P i) : d.read p = d.t h p := by
  simpa using d.at_cut nil p h

private theorem rotate_of_not_mem (p : Path C i j) (q : Path C j i) (h : ¬p.In P) :
    d.read (p.join q) = d.read (q.join p) := by
  obtain ⟨k, u, v, t, rfl⟩ := exists_factor_of_not_mem p h
  rw [join_join, d.at_cut u _ t, ← join_join q, d.at_cut _ v t, join_join]

theorem rotate (p : Path C i j) (q : Path C j i) :
    d.read (p.join q) = d.read (q.join p) := by
  by_cases h : ¬p.In P
  · exact d.rotate_of_not_mem p q h
  by_cases k : ¬q.In P
  · exact (d.rotate_of_not_mem q p k).symm

  simp only [not_not] at h k
  rw [d.read_zero _ (by simp [h, k]), d.read_zero _ (by simp [h, k])]

end LocalCyclicTrace
end Path

end

end OAI.Algebra.Graded.KoszulDuality
