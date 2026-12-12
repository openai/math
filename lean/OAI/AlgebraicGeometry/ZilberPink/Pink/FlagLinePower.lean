module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.Plucker

/-!
# FlagLinePower: power relation on Lamps
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set OAI.NumberTheory.Transcendence.MumfordTate OAI.NumberTheory.Transcendence.MumfordTate.Spec PurePeriod TPower Analytic

variable {s : PureDomain}

/-- A power amplification between Lamps. -/
structure FlagLinePower (L M : FlagLine s) (d : ℕ) where
  f : (L.m → ℂ) → (M.m → ℂ)
  hol (v) : HolAt f v
  eqv (g : s.G) (v) : f (L.R (s.r g) *ᵥ v) = M.R (s.r g) *ᵥ f v
  line (x) : MapsTo f (L.line x) (M.line x)
  zero (v) : f v = 0 ↔ v = 0
  scale (c : ℂ) (v) : f (c • v) = c^d • f v
  growth {a} : s.Mod a → s.Mod (f ∘ a)

namespace FlagLinePower

variable {L M N : FlagLine s} {d e : ℕ}

def refl (L : FlagLine s) : FlagLinePower L L 1 where
  f := id
  hol _ := regAt_id
  eqv _ _ := rfl
  line _ _ := id
  zero _ := Iff.rfl
  scale _ _ := by rw [pow_one]; rfl
  growth := id

def trans (p : FlagLinePower L M d) (q : FlagLinePower M N e) {b} (h : b = d*e) : FlagLinePower L N b where
  f := q.f ∘ p.f
  hol _ := (q.hol _).comp (p.hol _)
  eqv g v := by rw [Function.comp_apply,p.eqv,q.eqv]; rfl
  line x := (q.line x).comp (p.line x)
  zero _ := (q.zero _).trans (p.zero _)
  scale _ _ := by rw [Function.comp_apply,p.scale,q.scale,h,pow_mul]; rfl
  growth a := q.growth (p.growth a)

section
variable (p : FlagLinePower L M d) {Γ : Subgroup s.G}
include p

lemma form {a} (h : L.Form Γ a) : M.Form Γ (p.f ∘ a) where
  mem x := p.line x (h.mem x)
  eqvt g hg x := (congrArg p.f (h.eqvt g hg x)).trans (p.eqv ..)
  hol x := (p.hol _).comp (h.hol x)
  moderate := p.growth h.moderate

lemma has {x} : L.Has Γ x → M.Has Γ x := by
  rintro ⟨_,h,n⟩; exact ⟨_,p.form h,(p.zero _).not.mpr n⟩

lemma sep {x y} : L.Sep Γ x y → M.Sep Γ x y := by
  rintro ⟨_,h,n,z⟩; exact ⟨_,p.form h,(p.zero _).not.mpr n,(p.zero _).mpr z⟩

end

open MatrixApprox Plucker

def amp2 {n : Type} (v : n → ℂ) := piKVec (fun _ : Fin 2 => v)

lemma amp2_apply {n : Type} (v : n → ℂ) (i) : amp2 v i = v (i 0) * v (i 1) := by
  rw [amp2,piKVec_apply,Fin.prod_univ_two]

lemma amp2_zero {n : Type} (v : n → ℂ) : amp2 v = 0 ↔ v = 0 := by
  constructor
  · intro h; funext i
    simpa [amp2_apply] using congrFun h (fun _ => i)
  · rintro rfl; ext; simp [amp2_apply]

def sq (L : FlagLine s) : FlagLine s where
  m := Fin 2 → L.m
  R := (mount (Fin 2)).comp L.R
  regular := (regular_mount _).comp L.regular
  rational := (rational_mount _).comp L.rational
  homogeneous := by
    obtain ⟨d,h⟩ := L.homogeneous
    refine ⟨d*Fintype.card (Fin 2),fun c A => ?_⟩
    rw [pow_mul]
    exact (congrArg (tmat _) (h c A)).trans (tmat_smul ..)
  flagSpace F := tspace (Fin 2) (L.flagSpace F)
  cm x hx σ e _ h := tspace_map_coeff (f := σ) (fun _ hv => L.cm x hx σ e hv) h
  push A h := (congrArg (tspace _) (L.push A h)).trans (tspace_map _)
  rank := by
    have a := (amp2_zero _).not.mpr L.baseGenerator_ne
    have e : tspace (Fin 2) (L.flagSpace (s.F s.o)) = ℂ ∙ amp2 L.baseGenerator := by
      apply le_antisymm
      · have b : L.flagSpace (s.F s.o) ≤ ℂ ∙ L.baseGenerator :=
          fun _ hv => Submodule.mem_span_singleton.mpr (L.line_mul L.baseGenerator_mem L.baseGenerator_ne hv)
        refine (tspace_mono b).trans (tspace_span_le fun v hv => ?_)
        rw [show v = fun _ => L.baseGenerator from funext hv]
        exact Submodule.mem_span_singleton_self _
      · exact Submodule.span_le.mpr (singleton_subset_iff.mpr (piKVec_mem (fun _ => L.baseGenerator_mem)))
    rw [e]; exact finrank_span_singleton a
  code p := by
    obtain ⟨K,kr,key⟩ := L.code p
    refine ⟨{b | ∃ k ∈ K, ∃ t, k * needle t = b},?_,?_⟩
    · rintro _ ⟨_,h,t,rfl⟩; exact (kr _ h).mat_mul (needle_rat _)
    intro A hA F v hv vn
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨k,h,t,rfl⟩,rfl⟩
      change (k * needle t) *ᵥ v ∈ push A (s.F s.o) p
      rw [← mulVec_mulVec,needle_mulVec]
      by_cases z : slice t.1 t.2 v = 0
      · rw [z,mulVec_zero]; exact zero_mem _
      rw [← key A hA _ (slice_mem _ _ hv) z]
      exact Submodule.subset_span ⟨_,h,rfl⟩
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp vn
      have z : slice 0 i v ≠ 0 := by
        intro h; apply hi
        simpa [slice_apply] using congrFun h (i 0)
      refine (key A hA _ (slice_mem _ _ hv) z).ge.trans (Submodule.span_mono ?_)
      rintro _ ⟨k,h,rfl⟩
      exact ⟨_,⟨k,h,(0,i),rfl⟩,by simp only [← mulVec_mulVec,needle_mulVec]⟩

def double (L : FlagLine s) : FlagLinePower L (sq L) 2 where
  f := amp2
  hol v := RegAt.pi fun i => by
    simp_rw [amp2_apply]
    exact (regAt_id.apply _).mul (regAt_id.apply _)
  eqv _ _ := (tmat_mulVec_piKVec ..).symm
  line _ _ h := piKVec_mem fun _ => h
  zero := amp2_zero
  scale c v := by
    change amp2 (c • v) = c^2 • amp2 v
    funext i
    rw [Pi.smul_apply, amp2_apply,amp2_apply,Pi.smul_apply,Pi.smul_apply]
    simp only [smul_eq_mul]; ring
  growth {a} h := by
    have q := s.mod_iff.mp h
    refine s.mod_iff.mpr (Soft.pi fun i => ?_)
    change Fin 2 → L.m at i
    change Soft _ _ (fun x => amp2 (a x) i)
    simp_rw [amp2_apply]
    exact (q.apply _).mul (q.apply _)

def high (L : FlagLine s) : ℕ → FlagLine s
  | 0 => L
  | n+1 => sq (high L n)

def tall (L : FlagLine s) : (n : ℕ) → FlagLinePower L (high L n) (2^n)
  | 0 => refl L
  | n+1 => trans (tall L n) (double _) (pow_succ ..)
