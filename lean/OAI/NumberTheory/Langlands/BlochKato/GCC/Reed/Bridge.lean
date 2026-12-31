module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import OAI.NumberTheory.Langlands.LieCompact
public import OAI.LieTheory.Langlands.RootAPI

/-!
# Functoriality across central quotient

Compare maximal tori, roots, chambers, Weyl groups and weights along a
surjection of compact connected Lie groups with central kernel. We can
precompose by an inner automorphism to respect any chosen chambers on
both sides. We use this to recognize fundamental weights at the enlarged
level and to verify permutation behavior under the roof.
-/

open scoped RealInnerProductSpace
open Function

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Reed

open LieTheory.Langlands Langlands

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {S : SubTor G} {T : SubTor H}

/-- A central quotient respecting given maximal tori. -/
structure Bridge (S : SubTor G) (T : SubTor H) where
  f : G →ₜ* H
  surj : Surjective f
  central : f.ker ≤ Subgroup.center G
  hS : S.IsMax
  hT : T.IsMax
  mem (x : G) : f x ∈ T.S ↔ x ∈ S.S

namespace Bridge

open LinearAlgebra.Langlands



variable (B : Bridge S T)

def tor : S.S →ₜ* T.S :=
  (B.f.comp S.S.subtypeₜ).codRestrict _ fun x => (B.mem _).mpr x.prop

lemma tor_surj : Surjective B.tor := by
  rintro ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := B.surj y
  exact ⟨⟨x,(B.mem _).mp hy⟩,rfl⟩

variable [IsCompactLie G] [IsCompactLie H]

private theorem square (x : LieAlg S.S) :
    LieAlg.map B.f (LieAlg.map S.S.subtypeₜ x) =
    LieAlg.map T.S.subtypeₜ (LieAlg.map B.tor x) := by
  have h : B.f.comp S.S.subtypeₜ = T.S.subtypeₜ.comp B.tor := rfl
  have e := congrArg LieAlg.map h
  rw [LieAlg.map_comp, LieAlg.map_comp] at e
  exact DFunLike.congr_fun e x

def push : S.h →ₗ[ℝ] T.h :=
  (LieAlg.map B.f).toLinearMap.restrict (by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,(B.square x).symm⟩)

theorem push_surj : Surjective B.push := by
  rintro ⟨_,y,rfl⟩
  obtain ⟨x,rfl⟩ := LieAlg.map_surjective B.tor B.tor_surj y
  exact ⟨⟨_,x,rfl⟩, Subtype.ext (B.square x)⟩

def pull : T.h →ₗ[ℝ] S.h := B.push.adjoint

theorem inner_pull (a : T.h) (x : S.h) : ⟪B.pull a, x⟫ = ⟪a, B.push x⟫ :=
  B.push.adjoint_inner_left x a

theorem pull_inj : Injective B.pull := fun _ _ e => ext_inner_right ℝ fun y => by
  obtain ⟨x,rfl⟩ := B.push_surj y
  rw [← B.inner_pull, ← B.inner_pull, e]

/-! ## Roots

On the Lie algebras, df has central kernel. Thus any root pair pushes
forward and detects a target root. Conversely push a root pair back by
df†, which intertwines ad. -/

private theorem ker_lie (x : LieAlg G) (hx : LieAlg.map B.f x = 0) (y : LieAlg G) : ⁅y,x⁆ = 0 := by
  have fixed (g : G) : LieAlg.Ad g x = x := by
    apply LieAlg.eq_of_exp_smul
    intro t
    have h : LieAlg.exp (t • x) ∈ B.f.ker := by
      change B.f _ = 1
      rw [← LieAlg.exp_map, map_smul, hx, smul_zero, LieAlg.exp_zero]
    rw [← map_smul, LieAlg.exp_Ad, Subgroup.mem_center_iff.mp (B.central h) g, mul_inv_cancel_right]
  have d := LieAlg.hasDerivAt_Ad_exp y x
  simp_rw [fixed] at d
  exact d.unique (hasDerivAt_const _ _)

private def back := (LieAlg.map B.f).toLinearMap.adjoint

omit [IsCompactLie G] [IsCompactLie H] in
private theorem inner_back (x : LieAlg G) (y) :
    ⟪B.back y, x⟫ = ⟪y, LieAlg.map B.f x⟫ :=
  (LieAlg.map B.f).toLinearMap.adjoint_inner_left x y

private theorem back_inj : Injective B.back := fun _ _ e => ext_inner_right ℝ fun y => by
  obtain ⟨x,rfl⟩ := LieAlg.map_surjective B.f B.surj y
  rw [← B.inner_back, ← B.inner_back, e]

private theorem back_lie (x : LieAlg G) (y : LieAlg H) :
    ⁅x, B.back y⁆ = B.back ⁅LieAlg.map B.f x, y⁆ := by
  apply ext_inner_left ℝ
  intro z
  rw [← LieAlg.inner_lie, real_inner_comm, B.inner_back, LieHom.map_lie,
    real_inner_comm, LieAlg.inner_lie, real_inner_comm, ← B.inner_back, real_inner_comm]

variable [RootGeometry.{0}]

private theorem pair (a : S.h) (ha : a ≠ 0) :
    a ∈ S.roots ↔ ∃ x y : LieAlg G, y ≠ 0 ∧
    (∀ t : S.h, ⁅t.val,x⁆ = - (⟪a,t⟫ • y)) ∧ (∀ t : S.h, ⁅t.val,y⁆ = ⟪a,t⟫ • x) := by
  rw [S.mem_roots, and_iff_right ha]
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,p,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    have r (t : S.h) : ⁅t.val,x⁆ = - (⟪a,t⟫ • y) := by
      simpa using congrArg Complexif.re (p t)
    have i (t : S.h) : ⁅t.val,y⁆ = ⟪a,t⟫ • x := by
      simpa using congrArg Complexif.im (p t)
    refine ⟨x,y, ?_, r,i⟩
    rintro rfl
    have := i a
    rw [lie_zero] at this
    have zx : x = 0 := (smul_eq_zero.mp this.symm).resolve_left (real_inner_self_pos.mpr ha).ne'
    exact n (by rw [zx]; rfl)
  · rintro ⟨x,y,n,r,i⟩ e
    have h : (⟨x,y⟩ : Complexif (LieAlg G)) ∈ S.rootSpace a := by
      intro t
      ext
      · simpa using r t
      · simpa using i t
    rw [e, Submodule.mem_bot] at h
    exact n (congrArg Complexif.im h)

theorem root {a} (ha : a ∈ T.roots) : B.pull a ∈ S.roots := by
  obtain ⟨x,y,n,r,i⟩ := (pair a (T.mem_roots.mp ha).1).mp ha
  rw [pair _ ((map_ne_zero_iff _ B.pull_inj).mpr (T.mem_roots.mp ha).1)]
  refine ⟨B.back x, B.back y, (map_ne_zero_iff _ B.back_inj).mpr n, fun t => ?_, fun t => ?_⟩
  · rw [B.inner_pull, B.back_lie]
    exact (congrArg B.back (r (B.push t))).trans (by rw [map_neg, map_smul])
  · rw [B.inner_pull, B.back_lie]
    exact (congrArg B.back (i (B.push t))).trans (by rw [map_smul])

theorem root_surj {b} (hb : b ∈ S.roots) : ∃ a ∈ T.roots, B.pull a = b := by
  have nb := (S.mem_roots.mp hb).1
  obtain ⟨x,y,n,r,i⟩ := (pair _ nb).mp hb
  have h : b ∈ B.push.kerᗮ := by
    intro t ht
    have z := B.ker_lie t.val (congrArg Subtype.val (show B.push t = 0 from ht)) x
    rw [← lie_skew, r t, neg_neg] at z
    rw [real_inner_comm]
    exact (smul_eq_zero.mp z).resolve_right n
  rw [LinearMap.orthogonal_ker] at h
  obtain ⟨a,rfl⟩ := show b ∈ B.pull.range from h
  refine ⟨a,(pair _ (fun e => nb (by rw [e, map_zero]))).mpr
    ⟨LieAlg.map B.f x, LieAlg.map B.f y, ?_, ?_, ?_⟩,rfl⟩
  · intro ey
    have z := B.ker_lie y ey (B.pull a).val
    have m := (real_inner_self_pos.mpr nb).ne'
    rw [i (B.pull a)] at z
    have ex := (smul_eq_zero.mp z).resolve_left m
    have e := r (B.pull a)
    rw [ex, lie_zero, eq_comm, neg_eq_zero] at e
    exact n ((smul_eq_zero.mp e).resolve_left m)
  · intro v
    obtain ⟨t,rfl⟩ := B.push_surj v
    rw [← B.inner_pull]
    change ⁅LieAlg.map B.f t.val, _⁆ = _
    rw [← LieHom.map_lie, r t, map_neg, map_smul]
  · intro v
    obtain ⟨t,rfl⟩ := B.push_surj v
    rw [← B.inner_pull]
    change ⁅LieAlg.map B.f t.val, _⁆ = _
    rw [← LieHom.map_lie, i t, map_smul]

theorem tor_exp (x : S.h) : B.tor (S.exp x) = T.exp (B.push x) := by
  apply Subtype.ext
  change B.f (S.exp x).val = _
  rw [S.coe_exp, T.coe_exp, ← LieAlg.exp_map]; rfl

theorem mem_X {m} (hm : m ∈ T.X) : B.pull m ∈ S.X := by
  rw [S.mem_X]
  intro y hy
  rw [B.inner_pull]
  refine T.mem_X.mp hm (B.push y) ?_
  rw [T.mem_Y, ← map_smul, ← B.tor_exp, S.mem_Y.mp hy, map_one]

theorem char_pull {m} (hm : m ∈ T.X) (t : S.S) :
    S.char (B.pull m) t = T.char m (B.tor t) := by
  obtain ⟨x,rfl⟩ := S.exp_surjective t
  rw [S.char_exp (B.mem_X hm), B.inner_pull, B.tor_exp, T.char_exp hm]

/-! ## Weyl groups -/

omit [IsCompactLie G] [IsCompactLie H] [RootGeometry.{0}] in
lemma normalizer (g : G) :
    B.f g ∈ Subgroup.normalizer (T.S : Set H) ↔ g ∈ Subgroup.normalizer (S.S : Set G) := by
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff, B.surj.forall]
  simp_rw [← map_inv, ← map_mul, B.mem]

omit [RootGeometry.{0}] in
theorem push_represent {g : G} {w v}
    (hw : S.Represents g w) (hv : T.Represents (B.f g) v) (x) :
    B.push (w x) = v (B.push x) := by
  apply Subtype.ext
  rw [← hv]
  change LieAlg.map B.f (w x).val = _
  rw [← hw, LieAlg.map_Ad]; rfl

omit [RootGeometry.{0}] in
theorem pull_represent {g : G} {w v}
    (hw : S.Represents g w) (hv : T.Represents (B.f g) v) (m) :
    B.pull (v m) = w (B.pull m) := by
  apply ext_inner_right ℝ
  intro x
  obtain ⟨x,rfl⟩ := w.surjective x
  rw [B.inner_pull, B.push_represent hw hv, v.inner_map_map, w.inner_map_map, B.inner_pull]

/-- In the endomorphism case the pull intertwines under some bijection of Weyl groups. -/
theorem weyl_self (B : Bridge S S) :
    ∃ e : Equiv.Perm S.W, ∀ (w : S.W) m, B.pull ((e w).val m) = w.val (B.pull m) := by
  have step (w : S.W) : ∃ v : S.W, ∀ m, B.pull (v.val m) = w.val (B.pull m) := by
    obtain ⟨g,hg⟩ := S.exists_represents w
    obtain ⟨v,hv⟩ := S.mem_normalizer.mp ((B.normalizer g).mpr
      (S.mem_normalizer.mpr ⟨w,hg⟩))
    exact ⟨v, B.pull_represent hg hv⟩
  choose e he using step
  have hinj : Injective e := by
    intro w v h
    ext x : 2
    obtain ⟨m,rfl⟩ := (B.pull.injective_iff_surjective.mp B.pull_inj) x
    rw [← he, ← he, h]
  exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp hinj),he⟩

omit [RootGeometry.{0}] [IsCompactLie G] in
theorem neg_self (a : S.h) (ha : a ≠ 0) : S.refl a a = -a := by
  have := (real_inner_self_pos.mpr ha).ne'
  rw [S.refl_apply, SubTor.coroot, real_inner_smul_left, div_mul_cancel₀ _ this, two_smul]
  abel

theorem reflection {a} (ha : a ∈ T.roots) :
    (∀ m, ⟪S.coroot (B.pull a), B.pull m⟫ = ⟪T.coroot a, m⟫) ∧
    (∀ g, S.Represents g (S.refl (B.pull a)) → T.Represents (B.f g) (T.refl a)) := by
  let w : S.W := ⟨_, B.hS.refl_mem_W (B.root ha)⟩
  have aux (g) (hg : S.Represents g (S.refl (B.pull a))) :
      (∀ m, ⟪S.coroot (B.pull a), B.pull m⟫ = ⟪T.coroot a, m⟫) ∧
      T.Represents (B.f g) (T.refl a) := by
    obtain ⟨v,hv⟩ := T.mem_normalizer.mp ((B.normalizer g).mpr
      (S.mem_normalizer.mpr ⟨w,hg⟩))
    have va : v.val a = -a := B.pull_inj (by
      rw [B.pull_represent hg hv, neg_self _ (S.mem_roots.mp (B.root ha)).1, map_neg])
    have vm (m) : v.val m = m - ⟪S.coroot (B.pull a), B.pull m⟫ • a :=
      B.pull_inj (by rw [B.pull_represent hg hv, S.refl_apply, map_sub, map_smul])
    have eq (m) : ⟪S.coroot (B.pull a), B.pull m⟫ = ⟪T.coroot a, m⟫ := by
      have h := v.val.inner_map_map a m
      rw [va, vm, inner_neg_left, inner_sub_right, real_inner_smul_right] at h
      rw [show T.coroot a = (2 / ⟪a,a⟫) • a from rfl, real_inner_smul_left,
        div_mul_eq_mul_div, eq_div_iff (real_inner_self_pos.mpr (T.mem_roots.mp ha).1).ne']
      linarith
    have e : v.val = T.refl a := by
      ext m : 1
      rw [vm, T.refl_apply, eq]
    exact ⟨eq, e ▸ hv⟩
  obtain ⟨g,hg⟩ := S.exists_represents w
  exact ⟨(aux g hg).1, fun z hz => (aux z hz).2⟩

/-! ## Chamber alignment -/

def Based (P : S.Chamber) (Q : T.Chamber) : Prop :=
  ∀ a ∈ T.roots, (B.pull a ∈ P.pos ↔ a ∈ Q.pos)

private theorem based_of (P : S.Chamber) (Q : T.Chamber) (x : S.h)
    (hx : P.Dominant x) (hy : Q.Strict (B.push x)) : B.Based P Q := by
  intro a ha
  rcases Q.pos_or_neg ha with qa|qa
  · suffices B.pull a ∈ P.pos from iff_of_true this qa
    refine (P.pos_or_neg (B.root ha)).resolve_right fun h => ?_
    have t := hx _ h
    rw [inner_neg_left, B.inner_pull] at t
    exact (neg_nonneg.mp t).not_gt (hy _ qa)
  · have t := hy _ qa
    rw [inner_neg_left, neg_pos] at t
    apply iff_of_false _ (fun h => t.not_ge (hy _ h).le)
    exact fun h => t.not_ge (by rw [← B.inner_pull]; exact hx _ h)

section
variable {B} {P : S.Chamber} {Q : T.Chamber} (h : B.Based P Q)
include h

omit [RootGeometry.{0}] in
theorem Based.pull_pos {a} (ha : a ∈ Q.pos) : B.pull a ∈ P.pos :=
  (h a (Q.pos_subset ha)).mpr ha

theorem Based.pos_surj {b} (hb : b ∈ P.pos) : ∃ a ∈ Q.pos, B.pull a = b := by
  obtain ⟨a,ha,rfl⟩ := B.root_surj (P.pos_subset hb)
  exact ⟨_, (h a ha).mp hb, rfl⟩

theorem Based.pull_simple {a} (ha : a ∈ Q.simple) : B.pull a ∈ P.simple := by
  classical
  rw [SubTor.Chamber.simple, Finset.mem_filter] at ha ⊢
  refine ⟨h.pull_pos ha.1, ?_⟩
  rintro ⟨b,hb,c,hc,e⟩
  obtain ⟨b',hb',rfl⟩ := h.pos_surj hb
  obtain ⟨c',hc',rfl⟩ := h.pos_surj hc
  exact ha.2 ⟨b',hb',c',hc', B.pull_inj (by rw [map_add, e])⟩

theorem Based.simple_surj {b} (hb : b ∈ P.simple) : ∃ a ∈ Q.simple, B.pull a = b := by
  classical
  rw [SubTor.Chamber.simple, Finset.mem_filter] at hb
  obtain ⟨a,ha,rfl⟩ := h.pos_surj hb.1
  refine ⟨a, Finset.mem_filter.mpr ⟨ha, ?_⟩, rfl⟩
  rintro ⟨c,hc,d,hd,rfl⟩
  exact hb.2 ⟨_,h.pull_pos hc,_,h.pull_pos hd,map_add _ _ _⟩

omit [RootGeometry.{0}] in
theorem Based.pull_le {m n} (e : Q.RootLE m n) :
    P.RootLE (B.pull m) (B.pull n) := by
  let N := AddSubmonoid.closure (P.pos : Set S.h)
  rw [SubTor.Chamber.RootLE, ← map_sub]
  suffices AddSubmonoid.closure (Q.pos : Set T.h) ≤ N.comap B.pull from this e
  exact AddSubmonoid.closure_le.mpr fun a ha => AddSubmonoid.subset_closure (h.pull_pos ha)

end

end Bridge

def spin [IsTopologicalGroup G] (g : G) : G →ₜ* G :=
  ⟨(MulAut.conj g).toMonoidHom, (continuous_const.mul continuous_id).mul continuous_const⟩

lemma spin_surj [IsTopologicalGroup G] (g : G) : Surjective (spin g) :=
  (MulAut.conj g).surjective

lemma spin_val [IsTopologicalGroup G] (g x : G) : spin g x = g * x * g⁻¹ := rfl

lemma ker_spin [IsTopologicalGroup G] (p : G →ₜ* H) (g : G) :
    (p.comp (spin g)).ker ≤ p.ker := by
  intro x (h : p (g * x * g⁻¹) = 1)
  change p x = 1
  rwa [map_mul, map_mul, map_inv, mul_inv_eq_one, mul_eq_left] at h

namespace Bridge

variable [IsCompactLie G] [IsCompactLie H] [RootGeometry.{0}]

omit [RootGeometry.{0}] in
private theorem spin_exp (p : G →ₜ* H) (g : G) (x : LieAlg G) :
    LieAlg.map (p.comp (spin g)) x = LieAlg.map p (LieAlg.Ad g x) := by
  apply LieAlg.eq_of_exp_smul
  intro t
  rw [← map_smul, ← map_smul, ← map_smul, LieAlg.exp_map, LieAlg.exp_map, LieAlg.exp_Ad]
  rfl

variable [ConnectedSpace G] [ConnectedSpace H]

private theorem exists_mem (hS : S.IsMax) (hT : T.IsMax) (p : G →ₜ* H)
    (hp : Surjective p) (hc : p.ker ≤ Subgroup.center G) :
    ∃ (B : Bridge S T) (g : G), ∀ x, B.f x = p (spin g x) := by
  borelize H
  obtain ⟨t,d⟩ := T.ae_dense_zpow.exists
  obtain ⟨x,hx⟩ := hp t.val
  obtain ⟨s,e⟩ := hS.exists_isConj x
  obtain ⟨g,rfl⟩ := isConj_iff.mp e.symm
  let f := p.comp (spin g)
  let j := f.comp S.S.subtypeₜ
  have hc' := (ker_spin p g).trans hc
  refine ⟨⟨f,hp.comp (spin_surj _),hc',hS,hT,?_⟩,g,fun _ => rfl⟩
  have covers (t' : T.S) : t'.val ∈ Set.range j := by
    have js : j s = t.val := hx
    refine d.induction_on t' ((isCompact_range j.continuous).isClosed.preimage
      continuous_subtype_val) fun n => ⟨s ^ n, ?_⟩
    rw [map_zpow, js]; rfl
  intro u
  constructor
  · intro hu
    obtain ⟨v,e⟩ := covers ⟨_,hu⟩
    change f v.val = f u at e
    have z : u / v.val ∈ S.S := by
      apply hS.centralizer_eq.le
      have h : f (u / v.val) = 1 := by rw [map_div, e, div_self']
      exact fun y _ => Subgroup.mem_center_iff.mp (hc' h) y
    simpa using S.S.mul_mem z v.property
  · intro hu
    apply hT.centralizer_eq.le
    intro y hy
    obtain ⟨v,e⟩ := covers ⟨_,hy⟩
    change j v = y at e
    rw [← e]
    change j v * j ⟨_,hu⟩ = j ⟨_,hu⟩ * j v
    rw [← map_mul, ← map_mul, mul_comm v]

theorem exists_based (hS : S.IsMax) (hT : T.IsMax) (P : S.Chamber) (Q : T.Chamber)
    (p : G →ₜ* H) (hp : Surjective p) (hc : p.ker ≤ Subgroup.center G) :
    ∃ (B : Bridge S T) (g : G), B.Based P Q ∧ ∀ x, B.f x = p (spin g x) := by
  obtain ⟨B,g,hg⟩ := exists_mem hS hT p hp hc
  obtain ⟨y,hy⟩ := Q.exists_strict
  obtain ⟨x,rfl⟩ := B.push_surj y
  obtain ⟨w,hw⟩ := P.exists_w_dominant hS x
  obtain ⟨k,hk⟩ := S.exists_represents (w⁻¹)
  have n := Subgroup.mem_normalizer_iff.mp (S.mem_normalizer.mpr ⟨_,hk⟩)
  let D : Bridge S T :=
    ⟨B.f.comp (spin k), B.surj.comp (spin_surj _), (ker_spin B.f k).trans B.central,
      hS,hT,fun u => (B.mem _).trans (n u).symm⟩
  have e : D.push (w.val x) = B.push x := by
    apply Subtype.ext
    change LieAlg.map (B.f.comp (spin k)) (w.val x).val = _
    rw [spin_exp, hk]
    change LieAlg.map B.f (w.val.symm _).val = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  refine ⟨D,g*k, D.based_of P Q _ hw (e.symm ▸ hy), fun u => ?_⟩
  change B.f (spin k u) = _
  rw [hg]
  simp [spin_val, mul_assoc]

end Bridge
end OAI.NumberTheory.Langlands.BlochKato.GCC.Reed
