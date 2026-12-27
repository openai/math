module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Trapeze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Rung

/-!
# Warp calculation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

open Function

variable {A R D B U H I M N : Type} [CommRing A] [CommRing R]
  [AddCommGroup D] [Module R D] [AddCommGroup B] [Module R B]
  [AddCommGroup U] [Module R U] [AddCommGroup H] [Module R H]
  [AddCommGroup I] [Module R I] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] {σ : R →+* R} {r : A →+* R}

/-- The double polynomial calculation.
Here `a` is the (normalized) edge, `g` and `k` the two evaluations,
`w` the window. `p` (`s`) pulls coefficients at the higher (lower)
level; `l`, `b` raise at the base via this or the opposite coordinate.
-/
structure Warp (t e : R) (a : D →ₗ[R] B) (g : B →ₗ[R] U) (k : B →ₗ[R] H)
    (w : I →ₗ[R] H) (f : U →ₛₗ[σ] H)
    (p : M →ₛₗ[r] B) (s : N →ₛₗ[r] D) (l b : N → M) : Prop where
  pair : Surjective (pairing r t e)
  two : IsUnit (2 : R)
  fix : σ t = t
  neg : σ e = -e
  flip : Bijective f
  reg (x : H) : e • x = 0 → x = 0
  regB (x : B) : t • x = 0 → x = 0
  regU (x : U) : t • x = 0 → x = 0
  window : Injective w
  thru (y) : (∃ z, w z = y) ↔ ∃ h, e • h = y
  span : Submodule.span R (Set.range p) = ⊤
  span' : Submodule.span R (Set.range s) = ⊤
  independent (x y z) : p x + e • p y = t • z → x = 0 ∧ y = 0
  step (x) : a (s x) = p (b x) - t • p (l x)
  ratio (x) : g (p (b x)) = t • g (p (l x))
  loc (x) : g (p x) = 0 → x = 0
  sharp (x) : b x = 0 → x = 0
  divide (x y) : g (p x) = t • y → ∃ z, b z = x
  generate (y) : ∃ x, Reach p t ⊤ x ∧ g x = y
  mirror (x) : k (p x) = f (g (p x))

namespace Warp

variable {t e : R} {a : D →ₗ[R] B} {g : B →ₗ[R] U} {k : B →ₗ[R] H}
  {w : I →ₗ[R] H} {f : U →ₛₗ[σ] H}
  {p : M →ₛₗ[r] B} {s : N →ₛₗ[r] D} {l b : N → M}
  (P : Warp t e a g k w f p s l b)
include P

private theorem inj : Injective a := by
  apply (injective_iff_map_eq_zero a).mpr
  intro z hz
  obtain ⟨x,y,⟨n,h⟩,⟨m,k⟩,rfl⟩ := Reach.pairs P.span' P.pair z
  suffices ∀ i, Rung s t ⊤ i x → Rung s t ⊤ i y → x + e • y = 0 from
    this _ (h.mono (le_max_left ..)) (k.mono (le_max_right ..))
  clear h k
  intro i u v
  induction i generalizing x y with
  | zero => cases u; cases v; simp
  | succ i ih =>
    cases u with
    | @step _ x z _ u =>
      cases v with
      | @step _ y r _ v =>
        obtain ⟨hx,hy⟩ := P.independent (b x) (b y)
          ((p (l x) - a z) + e • (p (l y) - a r)) (by
            simp only [map_add,map_smul,P.step,smul_add,smul_sub,smul_comm e t] at hz
            rw [smul_add,smul_sub,smul_sub,smul_sub]
            linear_combination (norm := abel) hz)
        obtain rfl := P.sharp x hx
        obtain rfl := P.sharp y hy
        rw [map_zero,zero_add,zero_add,smul_comm,←smul_add] at hz ⊢
        rw [map_smul] at hz
        rw [ih _ _ (P.regB _ hz) u v,smul_zero]

private theorem van (x) : g (a x) = 0 ∧ k (a x) = 0 := by
  have : x ∈ Submodule.span R (Set.range s) := P.span'.symm ▸ trivial
  induction this using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x,rfl⟩ := h
    rw [P.step,map_sub,map_smul,P.ratio,sub_self,map_sub,map_smul,P.mirror,P.mirror,P.ratio,
      f.map_smulₛₗ,P.fix,sub_self]
    exact ⟨rfl,rfl⟩
  | zero => simp
  | add _ _ _ _ i j => simp [i,j]
  | smul _ _ _ i => simp [i]

private theorem kernel {x} (h : Reach p t ⊤ x) (z : g x = 0) :
    ∃ y, a y = x := by
  obtain ⟨n,h⟩ := h
  induction n generalizing x with
  | zero => cases h; exact ⟨_,map_zero a⟩
  | succ n ih =>
    cases h with
    | @step _ x y _ h =>
      by_cases e : n = 0
      · subst n; cases h
        rw [smul_zero,add_zero] at z ⊢
        rw [P.loc x z,map_zero]; exact ⟨_,map_zero a⟩
      obtain ⟨x,rfl⟩ := P.divide x (-g y) (by rw [smul_neg,←add_eq_zero_iff_eq_neg,←map_smul,←map_add,z])
      have eq : p (b x) + t • y = a (s x) + t • (y + p (l x)) := by
        rw [P.step,smul_add]; abel
      rw [eq] at z ⊢
      rw [map_add,(P.van _).1,zero_add,map_smul] at z
      obtain ⟨w,hw⟩ := ih (P.regU _ z) (h.add (Rung.mono (Rung.of_mem trivial) (by omega)))
      exact ⟨s x + t • w,by rw [map_add,map_smul,hw]⟩

private theorem compare {x} (h : Reach p t ⊤ x) : k x = f (g x) := by
  obtain ⟨_,h⟩ := h
  induction h with
  | void => simp
  | step _ _ ih =>
    simp only [map_add,map_smul,P.mirror,f.map_smulₛₗ,P.fix,ih]

private theorem diff {x y} (hx : Reach p t ⊤ x) (hy : Reach p t ⊤ y)
    (z : g (x + e • y) = 0) :
    k (x + e • y) = e • (2 : R) • f (g y) := by
  rw [map_add,map_smul,add_eq_zero_iff_eq_neg] at z
  rw [map_add,map_smul,P.compare hx,P.compare hy,z,map_neg,f.map_smulₛₗ,P.neg,neg_smul,
    neg_neg,two_smul,smul_add]

theorem taut : Taut a g k w := by
  have mul : Bijective (fun x : H ↦ (2 : R) • x) := P.two.smul_bijective
  refine ⟨P.inj,P.window,?_,?_,?_⟩
  · intro z
    refine ⟨?_,by rintro ⟨x,rfl⟩; exact P.van x⟩
    obtain ⟨x,y,hx,hy,rfl⟩ := Reach.pairs P.span P.pair z
    rintro ⟨i,j⟩
    rw [P.diff hx hy i] at j
    have zy : g y = 0 := P.flip.1 (by rw [map_zero]; exact mul.1 ((P.reg _ j).trans (smul_zero _).symm))
    rw [map_add,map_smul,zy,smul_zero,add_zero] at i
    obtain ⟨m,rfl⟩ := P.kernel hx i
    obtain ⟨n,rfl⟩ := P.kernel hy zy
    exact ⟨m + e • n,by rw [map_add,map_smul]⟩
  · intro z hz
    obtain ⟨x,y,hx,hy,rfl⟩ := Reach.pairs P.span P.pair z
    exact (P.thru _).mpr ⟨_,(P.diff hx hy hz).symm⟩
  · intro z
    obtain ⟨u,eu⟩ := (P.thru _).mp ⟨z,rfl⟩
    obtain ⟨u,rfl⟩ := mul.2 u
    obtain ⟨v,rfl⟩ := P.flip.2 u
    obtain ⟨y,hy,rfl⟩ := P.generate v
    obtain ⟨x,hx,ex⟩ := P.generate (- (e • g y))
    have hz : g (x + e • y) = 0 := by rw [map_add,map_smul,ex,neg_add_cancel]
    exact ⟨_,hz,(P.diff hx hy hz).trans eu⟩

end Warp

omit [AddCommGroup D] [AddCommGroup B] [AddCommGroup I] in
theorem Taut.comp {D' : Type} {a : D → B} {g : B → U} {k : B → H} {w : I → H}
    (p : Taut a g k w) {a' : D' → B} {h : D' → D} (b : Bijective h)
    (c : ∀ x, a' x = a (h x)) :
    Taut a' g k w := by
  have : a' = a ∘ h := funext c
  subst a'
  exact ⟨p.inj.comp b.1,p.mono,fun y ↦ (p.range y).trans b.2.exists,p.through,p.onto⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric
