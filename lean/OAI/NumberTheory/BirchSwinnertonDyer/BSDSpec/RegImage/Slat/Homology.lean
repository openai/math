module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Chains
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel

/-!
Group homology, primitives, and prism.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

namespace Slat

variable {G H I : Type}

section Homology

variable [Group G] [Group H] [Group I] (d : ℕ)

def Reln (G : Type) [Group G] (d : ℕ) : Submodule ℚ (Cycle G d) :=
  (Boundary G d).comap (Cycle G d).subtype

abbrev Hom (G : Type) [Group G] (d : ℕ) :=
  Cycle G d ⧸ Reln G d

def cl : Cycle G d →ₗ[ℚ] Hom G d :=
  (Reln G d).mkQ

theorem cl_zero (z : Cycle G d) :
    cl d z = 0 ↔ z.val ∈ Boundary G d :=
  Submodule.Quotient.mk_eq_zero _

theorem cl_surj : Function.Surjective (cl (G := G) d) :=
  (Reln G d).mkQ_surjective

def fwd (f : G →* H) : Hom G d →ₗ[ℚ] Hom H d :=
  (Reln G d).mapQ _ (pushCycle d f) fun _ hx => push_boundary f hx

theorem fwd_cl (f : G →* H) (z : Cycle G d) :
    fwd d f (cl d z) = cl d (pushCycle d f z) := rfl

variable {d}

theorem fwd_id (x : Hom G d) : fwd d (.id G) x = x := by
  obtain ⟨z, rfl⟩ := cl_surj d x
  rw [fwd_cl]
  exact congrArg _ (Subtype.ext (push_id _))

theorem fwd_fwd (g : H →* I) (f : G →* H) (x : Hom G d) :
    fwd d g (fwd d f x) = fwd d (g.comp f) x := by
  obtain ⟨z, rfl⟩ := cl_surj d x
  rw [fwd_cl, fwd_cl, fwd_cl]
  exact congrArg _ (Subtype.ext (push_push _ _ _))

def Prim (G : Type) [Group G] (d : ℕ) : Submodule ℚ (Hom G d) :=
  LinearMap.ker (fwd d (diag G) - fwd d (MonoidHom.inl G G) - fwd d (MonoidHom.inr G G))

theorem mem_prim {x : Hom G d} :
    x ∈ Prim G d ↔
      fwd d (diag G) x - fwd d (MonoidHom.inl G G) x - fwd d (MonoidHom.inr G G) x = 0 :=
  Iff.rfl

theorem prim_cl (z : Cycle G d) :
    cl d z ∈ Prim G d ↔ z.val ∈ Primitive G d := by
  rw [mem_prim, mem_primitive, and_iff_right z.2,
    fwd_cl, fwd_cl, fwd_cl, ← map_sub, ← map_sub, cl_zero]
  rfl

variable (d)

def pcl : Primitive G d →ₗ[ℚ] Prim G d :=
  (cl d ∘ₗ primitiveCycle d).codRestrict _ fun z => (prim_cl _).mpr z.2

theorem pcl_zero (z : Primitive G d) :
    pcl d z = 0 ↔ z.val ∈ Boundary G d :=
  Subtype.ext_iff.trans (cl_zero d (primitiveCycle d z))

theorem pcl_surj : Function.Surjective (pcl (G := G) d) := by
  rintro ⟨x, hx⟩
  obtain ⟨z, rfl⟩ := cl_surj d x
  exact ⟨⟨z, (prim_cl _).mp hx⟩, rfl⟩

def pfwd (f : G →* H) : Prim G d →ₗ[ℚ] Prim H d :=
  (fwd d f).restrict fun x hx => by
    obtain ⟨z, rfl⟩ := cl_surj d x
    rw [fwd_cl, prim_cl]
    exact push_primitive f ((prim_cl _).mp hx)

theorem pfwd_pcl (f : G →* H) (z : Primitive G d) :
    pfwd d f (pcl d z) = pcl d (pushPrimitive d f z) := rfl

theorem coe_pfwd (f : G →* H) (x : Prim G d) :
    (pfwd d f x : Hom H d) = fwd d f x := rfl

variable {d}

theorem pfwd_id (x : Prim G d) :
    pfwd d (.id G) x = x :=
  Subtype.ext (fwd_id _)

theorem pfwd_pfwd (g : H →* I) (f : G →* H) (x : Prim G d) :
    pfwd d g (pfwd d f x) = pfwd d (g.comp f) x :=
  Subtype.ext (fwd_fwd _ _ _)

/-- The two-slot identity on primitives. -/
theorem pfwd_pair (p : G × G →* H) (x : Prim G d) :
    pfwd d (p.comp (diag G)) x =
      pfwd d (p.comp (MonoidHom.inl G G)) x + pfwd d (p.comp (MonoidHom.inr G G)) x := by
  rw [← sub_eq_zero, ← sub_sub]
  have h := congrArg (fwd d p) (mem_prim.mp x.prop)
  simp only [map_sub, fwd_fwd, map_zero] at h
  exact Subtype.ext h

end Homology

/-! ### Prism operator on raw chains -/

def cone (v : G) : Chain G →ₗ[ℚ] Chain G :=
  Finsupp.lmapDomain ℚ ℚ (add v)

theorem cone_one (v : G) (s : Slat G) :
    cone v (one s) = one (add v s) :=
  Finsupp.mapDomain_single

theorem cone_degree (v : G) {d : ℕ} {x : Chain G} (hx : x ∈ Degree G d) :
    cone v x ∈ Degree G (d+1) :=
  by_support _ hx fun s (hs : s.len = d) => by
    rw [cone_one]
    exact Finsupp.single_mem_supported _ _ (congrArg (·+1) hs)

theorem send_cone (f : G → H) (v : G) (x : Chain G) :
    send f (cone v x) = cone (f v) (send f x) := by
  rw [expand x]
  simp only [map_sum, map_smul, cone_one, send_one, map]

def ε : Chain G →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun s => s.aug)

theorem ε_one (s : Slat G) : ε (one s) = s.aug := by
  rw [ε, one, Finsupp.linearCombination_single, one_smul]

theorem ε_cone (v : G) (x : Chain G) : ε (cone v x) = 0 := by
  rw [expand x]
  simp only [map_sum, map_smul, cone_one, ε_one, aug, Int.cast_zero, smul_zero, Finset.sum_const_zero]

theorem raw_cone (v : G) (x : Chain G) :
    raw (cone v x) = x - cone v (raw x) - ε x • one (tip v) := by
  rw [expand x]
  simp only [map_sum, map_smul, Finset.sum_smul, ← Finset.sum_sub_distrib,
    smul_assoc, ← smul_sub, cone_one, raw_one, ε_one, bord,
    map_sub, ofIntegral_single, ofIntegral_mapDomain, Int.cast_one, one_smul]
  rfl

section Prism

variable (f g : G → H)

def onSimplex : Slat G → Chain H
  | tip v => cone (f v) (one (tip (g v)))
  | add v s =>
    cone (f v) (send g (one (add v s)) - onSimplex s)

def prism : Chain G →ₗ[ℚ] Chain H :=
  Finsupp.linearCombination ℚ (onSimplex f g)

private theorem prism_one (s : Slat G) :
    prism f g (one s) = onSimplex f g s := by
  rw [prism, one, Finsupp.linearCombination_single, one_smul]

theorem prism_tip (v : G) :
    prism f g (one (tip v)) = cone (f v) (one (tip (g v))) := by
  rw [prism_one, onSimplex]

theorem prism_cone (v : G) (x : Chain G) :
    prism f g (cone v x) =
      cone (f v) (send g (cone v x) - prism f g x) := by
  rw [expand x]
  simp only [map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub, cone_one, prism_one,
    onSimplex]

theorem prism_head (s : Slat G) :
    ∃ x, prism f g (one s) = cone (f s.head) x := by
  cases s <;> rw [prism_one, onSimplex] <;> exact ⟨_, rfl⟩

theorem prism_degree (s : Slat G) :
    prism f g (one s) ∈ Degree H (s.len + 1) := by
  induction s with
  | tip v =>
    rw [prism_tip]
    exact cone_degree _ (Finsupp.single_mem_supported _ _ rfl)
  | add v s ih =>
    rw [← cone_one, prism_cone, len]
    exact cone_degree _ ((Degree H _).sub_mem
      (send_degree _ (cone_degree _ (Finsupp.single_mem_supported _ _ rfl))) ih)

theorem prism_mem {d : ℕ} {x : Chain G} (hx : x ∈ Degree G d) :
    prism f g x ∈ Degree H (d+1) :=
  by_support _ hx fun s (hs : s.len = d) => hs ▸ prism_degree f g s

theorem prism_natural (p : G → G) (q : H → H)
    (hf : ∀ a, f (p a) = q (f a)) (hg : ∀ a, g (p a) = q (g a)) (x : Chain G) :
    prism f g (send p x) = send q (prism f g x) := by
  have hs (y) : send g (send p y) = send q (send g y) := by
    rw [send_send, send_send, show g ∘ p = q ∘ g from funext hg]
  have h (s) : prism f g (send p (one s)) = send q (prism f g (one s)) := by
    induction s with
    | tip v => rw [send_one, map, prism_tip, prism_tip, send_cone, send_one, map, hf, hg]
    | add v s ih =>
      rw [← cone_one, prism_cone, send_cone p, prism_cone, ih, hf,
        send_cone q, map_sub (send q), ← send_cone, hs]
  rw [expand x]
  simp only [map_sum, map_smul, h]

theorem prism_boundary (x : Chain G) :
    raw (prism f g x) =
      send g x - send f x - prism f g (raw x) := by
  have h (s) : raw (prism f g (one s)) =
      send g (one s) - send f (one s) - prism f g (raw (one s)) := by
    induction s with
    | tip v =>
      rw [prism_tip, raw_cone]
      simp [raw_one, bord, ε_one, aug, send_one, map]
    | add v s ih =>
      have hz : ε (prism f g (one s)) = 0 := by
        obtain ⟨z, he⟩ := prism_head f g s
        rw [he, ε_cone]
      rw [← cone_one, prism_cone, raw_cone, map_sub ε, send_cone g, ε_cone, hz,
        sub_self, zero_smul, sub_zero, ← send_cone g,
        map_sub raw, raw_send, raw_cone, ih]
      simp only [map_sub, map_smul, send_cone, prism_cone, prism_tip]
      rw [send_one g (tip v), map]
      abel
  rw [expand x]
  simp only [map_sum, map_smul, h, smul_sub, Finset.sum_sub_distrib]

end Prism

variable [Group G] [Group H] {d : ℕ}

/-- Conjugate homomorphisms agree on homology: prism between f and the
right translate of g. -/
theorem fwd_conj (f g : G →* H) (b : H) (h : ∀ a, b * f a = g a * b) :
    fwd d f = fwd d g := by
  let k := (· * b) ∘ g
  have desc := through_N (prism f k) fun a => by
    refine ⟨f a, prism_natural _ _ _ _ (fun v => map_mul f v a) (fun v => ?_)⟩
    change g (v * a) * b = g v * b * f a
    rw [map_mul, mul_assoc, mul_assoc, h]
  refine LinearMap.ext fun x => ?_
  obtain ⟨z, rfl⟩ := cl_surj d x
  symm
  rw [fwd_cl, fwd_cl, ← sub_eq_zero, ← map_sub, cl_zero]
  refine ⟨_, N_graded (prism_mem f k (graded_le z.prop.1)), ?_⟩
  have hz : N (raw z.val) = 0 := by rw [← bd_eq]; exact z.prop.2
  rw [bd_N, bd_eq, prism_boundary, map_sub, map_sub,
    ← desc, hz, map_zero, map_zero, sub_zero]
  change N (send ((· * b) ∘ g) z.val) - N (push f z.val) = _
  rw [← send_send, N_send]
  change N (push g z.val) - N (push f z.val) = _
  rw [N_push, N_push, N_eq z.prop.1]
  rfl

theorem fwd_one (hd : 0 < d) :
    fwd d (1 : G →* H) = 0 := by
  let f : G →* H := 1
  have hide (x) : push f (N x) = push f x := by
    have tag_eq (a : G) : f ∘ (· * a) = ⇑f := rfl
    rw [expand x]
    simp only [map_sum, map_smul, N_one, push_one, core, tag, map_map, tag_eq]
  refine LinearMap.ext fun x => ?_
  obtain ⟨z, rfl⟩ := cl_surj d x
  rw [fwd_cl, LinearMap.zero_apply, cl_zero, coe_pushCycle]
  have hz : N (raw z.val) = 0 := by rw [← bd_eq]; exact z.prop.2
  have gm := push_graded f z.prop.1
  have hm := graded_le gm
  have hp : ε (push f z.val) = 0 := by
    change ε _ ∈ (⊥ : Submodule ℚ ℚ)
    refine by_support _ hm fun s (hs : s.len = d) => ?_
    rw [ε_one, aug_eq, hs, _root_.ite_eq_right hd.ne', Int.cast_zero]
    exact zero_mem _
  refine ⟨_, N_graded (cone_degree 1 hm), ?_⟩
  rw [bd_N, bd_eq, raw_cone, raw_push, hp,
    ← hide (raw z.val), hz, map_zero, map_zero, sub_zero, zero_smul, sub_zero, N_eq gm]

end Slat
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
