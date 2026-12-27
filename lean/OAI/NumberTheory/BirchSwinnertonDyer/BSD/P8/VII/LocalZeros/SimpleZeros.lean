module

public import Mathlib.Algebra.DualNumber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Curve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Classes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BasicOpen

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.LocalZeros

open BSDSpec.P8.VII BSD.Common Coord Classes Polynomial Classical TrivSqZeroExt

variable {K : Type} [Field K] {p : Cpt K}

def red (K : Type) [Field K] : DualNumber K →+* K := (fstHom K K K).toRingHom

instance : IsLocalHom (red K) := ⟨fun _ => isUnit_iff_isUnit_fst.mpr⟩

lemma local_dual : IsLocalRing (DualNumber K) :=
  .of_isUnit_or_isUnit_one_sub_self fun x => by
    rw [isUnit_iff_isUnit_fst, isUnit_iff_isUnit_fst]
    by_cases h : x.fst = 0 <;> simp [h]

def tangent (p : Cpt K) : Cpt (DualNumber K) :=
  ⟨inl p.x + inr (2 * p.y), inl p.y + inr ((derivative (quintic K)).eval p.x), by
    ext
    · simpa [quintic] using p.eqn
    · simp [quintic, pow_succ]
      ring⟩

lemma tangent_red (p : Cpt K) : (tangent p).map (red K) = p := by
  ext <;> simp [red, tangent]

abbrev test (p : Cpt K) : Coord K →+* DualNumber K :=
  evalPt (algebraMap _ _) (tangent p)

lemma univ_at (p : Cpt K) : (univ K).map (atPt p) = p := by
  ext <;> simp [univ]

lemma atPt_comp (p : Cpt K) :
    (atPt p).comp (algebraMap K _) = .id K := by
  ext; simp [algebra_eq]

lemma test_red (p : Cpt K) : (red K).comp (test p) = atPt p := by
  apply Coord.hom_ext
  · rw [RingHom.comp_assoc, evalPt_comp, atPt_comp]; rfl
  · rw [univ_at]
    change ((univ K).map (test p)).map (red K) = p
    rw [evalPt_univ, tangent_red]

variable [Healthy K]

lemma tangent_ne (p : Cpt K) : tangent p ≠ p.map (algebraMap K _) := by
  intro e
  have eq (x : K) : ((algebraMap K (DualNumber K)) x).snd = 0 := rfl
  have h : 2 * p.y = 0 := by simpa [tangent, eq] using congrArg snd (congrArg Cpt.x e)
  have h' : _ = _ := congrArg snd (congrArg Cpt.y e)
  simp [tangent] at h'
  exact slope_ne p ((mul_eq_zero.mp h).resolve_left (Healthy.two_ne _)) h'

lemma ord_le {g : Coord K} (h : test p g ≠ 0) : ord p g ≤ 1 := by
  by_contra! hi
  obtain ⟨_, a,b,hb,e,-⟩ := has_of_le (ne_zero_of_map h) hi
  have u : IsUnit (test p b) :=
    (isUnit_map_iff (red K) _).mp (isUnit_iff_ne_zero.mpr (by
      rwa [← RingHom.comp_apply, test_red]))
  have z : (test p (param p)).fst = 0 := by
    change (red K) (test p (param p)) = 0
    rw [← RingHom.comp_apply, test_red, atPt_param]
  have z' : test p (param p) ^ 2 = 0 := by ext <;> simp [sq, z]
  exact h (u.mul_right_cancel (by rw [← map_mul, e, map_mul, map_pow, z', zero_mul, zero_mul]))

variable {M : LineBundle (curve K)} {D : Multiset (Cpt K)}

/-- The section has this nodup zero-set with nonzero tests on the dual numbers. -/
structure Simple (s : M.Section) (D : Multiset (Cpt K)) : Prop where
  nodup : D.Nodup
  points (p : Cpt K) : s.app (f := .id K) p = 0 ↔ p ∈ D
  simple (p : Cpt K) (hp : p ∈ D) :
    s.app (f := algebraMap K (DualNumber K)) (tangent p) ≠ 0

omit [Healthy K] in
lemma Simple.iso {N : LineBundle (curve K)} (e : M.Iso N)
    {s : M.Section} (h : Simple s D) : Simple (e.sections s) D where
  nodup := h.nodup
  points p := ((e.app _).map_eq_zero_iff).trans (h.points p)
  simple p hp := mt ((e.app _).map_eq_zero_iff).mp (h.simple p hp)

/-- Pair the section with a linear form on the line module of the
universal point; this gives a function in the coordinate ring. -/
abbrev fiber (M : LineBundle (curve K)) : LineMod (Coord K) :=
  M.fiber (f := algebraMap K _) (univ K)

def fn (s : M.Section) (d : ((fiber M)⁻¹).carrier) : Coord K :=
  (fiber M).pair d (s.app (f := algebraMap K _) (univ K))

omit [Healthy K] in
lemma fn_zero (s : M.Section) {R : Type} [CommRing R] {a : K →+* R}
    (i : Coord K →+* R) (h : i.comp (algebraMap K _) = a)
    {q : Cpt R} (e : (univ K).map i = q) :
    s.app (f := a) q = 0 ↔ ∀ d, i (fn s d) = 0 := by
  change (curve K).map i h (univ K) = q at e
  rw [← s.naturality i h e]
  simp only [fn, ← (M.map i h e).pair_dual]
  refine ⟨fun he d => by rw [he, map_zero], fun H => ?_⟩
  exact (M.map i h e).ext_pair' fun d => by rw [H, map_zero]

variable {s t : M.Section} {d : ((fiber M)⁻¹).carrier}

lemma Simple.le (h : Simple s D) (p : Cpt K) (hd : fn s d ≠ 0) :
    D.count p ≤ ord p (fn s d) := by
  by_cases hp : p ∈ D
  · refine (Multiset.nodup_iff_count_le_one.mp h.nodup p).trans ((ord_pos hd).mpr ?_)
    exact (fn_zero s (atPt p) (atPt_comp p) (univ_at p)).mp ((h.points p).mpr hp) d
  · simp [hp]

lemma Simple.exact (h : Simple s D) (p : Cpt K) :
    ∃ d, fn s d ≠ 0 ∧ ord p (fn s d) = D.count p := by
  by_cases hp : p ∈ D
  · obtain ⟨d, hd⟩ := not_forall.mp (mt (fn_zero s (test p) (evalPt_comp _ _) (evalPt_univ _ _)).mpr
      (h.simple p hp))
    have hn := ne_zero_of_map hd
    exact ⟨d, hn, le_antisymm ((ord_le hd).trans (Multiset.count_pos.mpr hp)) (h.le p hn)⟩
  · obtain ⟨d, hd⟩ := not_forall.mp (mt (fn_zero s (atPt p) (atPt_comp p) (univ_at p)).mpr
      (mt (h.points p).mp hp))
    have hn := ne_zero_of_map hd
    exact ⟨d, hn, le_antisymm ((le_of_not_gt (mt (ord_pos hn).mp hd)).trans (Nat.zero_le _))
      (h.le p hn)⟩

omit [Healthy K] in
lemma swap (s t : M.Section) (d e) :
    fn s d * fn t e = fn t d * fn s e :=
  congrArg (fun z => TensorProduct.lid _ _ (TensorProduct.map ((fiber M).pair d) ((fiber M).pair e) z))
    Module.Invertible.tmul_comm

variable {E : Multiset (Cpt K)}

lemma ratio (hs : Simple s D) (ht : Simple t E)
    (hd : fn s d ≠ 0) (p : Cpt K) :
    fn t d ≠ 0 ∧
    D.count p + ord p (fn t d) ≤ E.count p + ord p (fn s d) := by
  obtain ⟨e, he, w⟩ := ht.exact p
  have h := mul_ne_zero hd he
  rw [swap] at h
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp h
  refine ⟨h₁, (Nat.add_le_add_right (hs.le p h₂) _).trans ?_⟩
  rw [add_comm, ← ord_mul p h₁ h₂, swap, ord_mul p hd he, w, add_comm]

theorem compare [IsAlgClosed K] (hs : Simple s D) {N : LineBundle (curve K)}
    {u : N.Section} (hu : Simple u E) (e : N.Iso M) : cl D = cl E := by
  have ht := hu.iso e
  obtain ⟨d, hd, -⟩ := hs.exact (Cpt.seed K)
  have h' := (ratio hs ht hd (Cpt.seed K)).1
  refine Classes.cl_eq.mpr ⟨_, _, h', hd, ?_⟩
  ext p
  rw [Multiset.count_add, Multiset.count_add, count_zeros h', count_zeros hd]
  exact le_antisymm (ratio hs ht hd p).2 (ratio ht hs h' p).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.LocalZeros
