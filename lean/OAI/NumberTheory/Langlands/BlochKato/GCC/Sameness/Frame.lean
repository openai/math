module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Roof

/-!
# Fiber group synchronizing kernels

A frame identifies the kernels compatibly with relation and
up to inner with the roof actions. Its fiber group is where the
actions match on the nose.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {G P : Roof Γ}

def ad (g : G) : G.ker ≃ₜ* G.ker where
  toMulEquiv := MulAut.conjNormal g
  continuous_toFun := by
    exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  continuous_invFun := by
    exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

lemma coe_ad (g : G) (x : G.ker) : (ad g x : G) = g*x*g⁻¹ := rfl

lemma ad_one (x : G.ker) : ad (1:G) x = x := Subtype.ext (by simp [coe_ad])

lemma ad_mul (g k : G) (x : G.ker) : ad (g*k) x = ad g (ad k x) :=
  Subtype.ext (by simp [coe_ad, mul_assoc])

lemma ad_ker (y x : G.ker) : ad (y:G) x = y*x*y⁻¹ := rfl

lemma ad_cont (x : G.ker) : Continuous (fun g : G => ad g x) :=
  ((continuous_id.mul continuous_const).mul continuous_id.inv).subtype_mk _

def pull {H K : Type} [Group H] [Group K] [TopologicalSpace H] [TopologicalSpace K]
    (X : URep K) (f : H →ₜ* K) : URep H where
  dim := X.dim
  ρ := X.ρ.comp f.toMonoidHom
  continuous_ρ := X.continuous_ρ.comp f.continuous
  unitary h := X.unitary (f h)

lemma pull_char {H K : Type} [Group H] [Group K] [TopologicalSpace H] [TopologicalSpace K]
    (X : URep K) (f : H →ₜ* K) (h : H) : (pull X f).char h = X.char (f h) := rfl

def kernelIn (G : Roof Γ) (U : Subgroup Γ) : G.ker →ₜ* G.tab U where
  toMonoidHom := Subgroup.inclusion (by
    intro h hh
    rw [G.mem_tab, show G.π h = 1 from hh]
    exact U.one_mem)
  continuous_toFun := continuous_subtype_val.subtype_mk _

structure Frame (G P : Roof Γ) where
  r : G → P → Prop
  pair : Paired G P r
  e : G.ker ≃ₜ* P.ker
  match_ker (x : G.ker) (y : P.ker) : r x y → IsConj (e x) y
  over (g : G) : ∃ p : P, G.π g = P.π p ∧ ∀ x, e (ad g x) = ad p (e x)

namespace Frame
variable (D : Frame G P)

def F : Subgroup (G × P) where
  carrier := {v | G.π v.1 = P.π v.2 ∧ ∀ x, D.e (ad v.1 x) = ad v.2 (D.e x)}
  one_mem' := ⟨by simp, fun x => by simp [ad_one]⟩
  mul_mem' := by
    rintro ⟨g, p⟩ ⟨g', p'⟩ ⟨h, k⟩ ⟨h', k'⟩
    dsimp only at *
    exact ⟨by simp [h, h'], fun x => by simp [ad_mul, k, k']⟩
  inv_mem' := by
    rintro ⟨g, p⟩ ⟨h, k⟩
    dsimp only at *
    refine ⟨by simp [h], fun x => (ad p).injective ?_⟩
    rw [← k, ← ad_mul, ← ad_mul]
    simp [ad_one]

instance [T2Space Γ] : CompactSpace D.F :=
  isCompact_iff_compactSpace.mp (by
    apply IsClosed.isCompact
    exact (isClosed_eq (G.continuous.comp continuous_fst)
      (P.continuous.comp continuous_snd)).inter
      (show IsClosed {v : G × P | ∀ x, D.e (ad v.1 x) = ad v.2 (D.e x)} by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun x => isClosed_eq
          (D.e.continuous.comp ((ad_cont x).comp continuous_fst))
          ((ad_cont _).comp continuous_snd)))

def L : D.F →ₜ* G :=
  ⟨(MonoidHom.fst G P).comp D.F.subtype, continuous_subtype_val.fst⟩

def R : D.F →ₜ* P :=
  ⟨(MonoidHom.snd G P).comp D.F.subtype, continuous_subtype_val.snd⟩

lemma π_same (f : D.F) : G.π (D.L f) = P.π (D.R f) := f.property.1

lemma compatibility (f : D.F) (x : G.ker) :
    D.e (ad (D.L f) x) = ad (D.R f) (D.e x) := f.property.2 x

lemma ext {f f' : D.F} (h : D.L f = D.L f') (k : D.R f = D.R f') :
    f = f' := Subtype.ext (Prod.ext h k)

lemma onto (g : G) : ∃ f : D.F, D.L f = g := by
  obtain ⟨p, h⟩ := D.over g; exact ⟨⟨(g, p), h⟩, rfl⟩

def diag (x : G.ker) : D.F :=
  ⟨(x, D.e x), x.property.trans (D.e x).property.symm,
    fun y => by simp [ad_ker]⟩

def right (z : G.ker) (hz : z ∈ Subgroup.center _) : D.F :=
  ⟨(1, D.e z), (map_one _).trans (D.e z).property.symm, fun y => by
    dsimp only
    rw [ad_one, ad_ker, ← map_inv, ← map_mul, ← map_mul,
        ← Subgroup.mem_center_iff.mp hz y, mul_inv_cancel_right]⟩

/-- Turn a closed subgroup with diagonal and trivial vertical kernel
into desired isomorphism. Last hypothesis pins down conjugacy. -/
lemma finish [T2Space Γ] (B : Subgroup D.F) (hc : IsClosed (B : Set D.F))
    (ho : ∀ g, ∃ f ∈ B, D.L f = g)
    (hd : ∀ x, D.diag x ∈ B)
    (ht : ∀ f ∈ B, D.L f = 1 → D.R f = 1)
    (match_elem : ∀ f ∈ B, ∀ p : P, D.r (D.L f) p →
      ∃ c : P, P.π c = 1 ∧ p = c * D.R f * c⁻¹) :
    Aligned G P D.r := by
  let l := D.L.toMonoidHom.comp B.subtype
  have lb : Function.Bijective l := by
    constructor
    · apply (injective_iff_map_eq_one l).mpr
      intro f h
      apply Subtype.ext
      exact D.ext (h.trans (map_one _).symm)
        ((ht _ f.property h).trans (map_one _).symm)
    · intro g
      obtain ⟨f, h, e⟩ := ho g
      exact ⟨⟨f, h⟩, e⟩
  let : CompactSpace B := isCompact_iff_compactSpace.mp hc.isCompact
  let j := MulEquiv.ofBijective l lb
  have cj : Continuous j := D.L.continuous.comp continuous_subtype_val
  have cj' : Continuous j.symm :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := j.toEquiv) cj
  let s := D.R.toMonoidHom.comp (B.subtype.comp j.symm.toMonoidHom)
  have cs : Continuous s := D.R.continuous.comp (continuous_subtype_val.comp cj')
  have lj g : D.L (j.symm g) = g := j.apply_symm_apply _
  have π g : P.π (s g) = G.π g := (D.π_same _).symm.trans (congrArg _ (lj g))
  have vert (x : G.ker) : s x = D.e x := by
    have : j.symm x = ⟨D.diag x, hd x⟩ := j.symm_apply_apply ⟨_, hd x⟩
    exact congrArg (fun b : B => D.R b) this
  have sb : Function.Bijective s := by
    constructor
    · apply (injective_iff_map_eq_one s).mpr
      intro g hg
      let x : G.ker := ⟨g, by simp [← π, hg]⟩
      have h : D.e x = 1 := Subtype.ext ((vert x).symm.trans hg)
      exact congrArg Subtype.val (D.e.injective (h.trans (map_one _).symm))
    · intro p
      obtain ⟨g, eg⟩ := G.surjective (P.π p)
      let y : P.ker := ⟨p * (s g)⁻¹, by simp [π, eg]⟩
      refine ⟨(D.e.symm y : G) * g, ?_⟩
      rw [map_mul, vert, D.e.apply_symm_apply]
      exact inv_mul_cancel_right _ _
  let e := MulEquiv.ofBijective s sb
  have ce : Continuous e := cs
  refine ⟨{ e with continuous_toFun := ce, continuous_invFun :=
      Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) ce },
    π, fun g p h => match_elem _ (j.symm g).property p ?_⟩
  rwa [lj]

/-- Twisted relation at f on the kernel. -/
def rel (f : D.F) (x y : G.ker) : Prop := D.r (x * D.L f) (D.e y * D.R f)

lemma rel_total (f : D.F) (y : G.ker) : ∃ x, D.rel f x y := by
  obtain ⟨g, h⟩ := D.pair.right ((D.e y : P) * D.R f)
  have hg : g * (D.L f)⁻¹ ∈ G.ker := by
    have hy : P.π (D.e y) = 1 := (D.e y).property
    simp [D.pair.π_eq h, D.π_same, hy]
  exact ⟨⟨_, hg⟩, by simpa [rel]⟩

lemma rel_conj (f b : D.F) (x y : G.ker) (h : D.rel f x y) :
    D.rel (b*f*b⁻¹) (ad (D.L b) x) (ad (D.L b) y) := by
  have k := D.pair.conj h (D.π_same b)
  simpa [rel, D.compatibility, coe_ad, mul_assoc] using k

/-- Multiplied around θ; use left recurrence. -/
def spin {H : Type} [Group H] (θ : H → H) (x : H) : ℕ → H
  | 0 => 1
  | n+1 => x * θ (spin θ x n)

lemma spin_ad (g : G) (x : G.ker) (n : ℕ) :
    ((spin (ad g) x n : G.ker) : G) * g^n = (x*g)^n := by
  induction n with
  | zero => simp [spin]
  | succ n ih =>
    rw [spin, pow_succ', pow_succ', ← ih]
    simp [coe_ad, mul_assoc]

lemma rel_pow (f : D.F) (x y : G.ker) (h : D.rel f x y) (n : ℕ) :
    D.rel (f^n) (spin (ad (D.L f)) x n) (spin (ad (D.L f)) y n) := by
  have c : D.e (spin (ad (D.L f)) y n) = spin (ad (D.R f)) (D.e y) n := by
    induction n with
    | zero => simp [spin]
    | succ n ih => rw [spin, spin, map_mul, D.compatibility, ih]
  rw [rel, map_pow, map_pow, c, spin_ad, spin_ad]
  exact D.pair.pow h n

end Frame
end OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness
