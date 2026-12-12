import OAI.Geometry.Manifold.Collars.IncreasingDiffeomorphisms
import OAI.Geometry.Skein.FramedFamily.RegularFamilies

/-!
Local interior and endpoint parametrizations determine the tangent of an embedded curve.
-/

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

variable {n : ℕ}

/-- Interior point. -/
def InteriorPoint (M : OpenManifold n) (s : Set M.X) (x : M.X) : Prop :=
  ∃ (f : ℝ → M.X) (t : ℝ), f t = x ∧ ImmersionAt R M f t ∧ map f (𝓝 t) = 𝓝[s] x

def Endpoint (M : OpenManifold n) (s : Set M.X) (x : M.X) : Prop :=
  ∃ (f : ℝ → M.X) (t : ℝ), f t = x ∧ ImmersionAt R M f t ∧ map f (𝓝[≥] t) = 𝓝[s] x

def LocallyEmbedded (M : OpenManifold n) (s : Set M.X) (x : M.X) : Prop :=
  InteriorPoint M s x ∨ Endpoint M s x

structure CompactCurve (M : OpenManifold n) (s : Set M.X) : Prop where
  compact : IsCompact s
  curve : ∀ x ∈ s, LocallyEmbedded M s x

def endpoints (M : OpenManifold n) (s : Set M.X) : Set M.X := {x | Endpoint M s x}

variable {M : OpenManifold n} {s u : Set M.X} {x : M.X}
variable {f g : ℝ → M.X} {a b : ℝ}

lemma InteriorPoint.mem (h : InteriorPoint M s x) : x ∈ s := by
  obtain ⟨f, a, rfl, _, e⟩ := h
  change a ∈ f ⁻¹' s
  exact mem_of_mem_nhds (show f ⁻¹' s ∈ 𝓝 a from show s ∈ map f (𝓝 a) by
    rw [e]; exact self_mem_nhdsWithin)

lemma Endpoint.mem (h : Endpoint M s x) : x ∈ s := by
  obtain ⟨f, a, rfl, _, e⟩ := h
  change a ∈ f ⁻¹' s
  exact mem_of_mem_nhdsWithin (show a ∈ Ici a from self_mem_Ici)
    (show f ⁻¹' s ∈ 𝓝[≥] a from show s ∈ map f (𝓝[≥] a) by
      rw [e]; exact self_mem_nhdsWithin)

lemma InteriorPoint.congr (h : InteriorPoint M s x) (e : s =ᶠ[𝓝 x] u) : InteriorPoint M u x :=
  by unfold InteriorPoint at *; rwa [← nhdsWithin_eq_iff_eventuallyEqSet.mpr e]

lemma Endpoint.congr (h : Endpoint M s x) (e : s =ᶠ[𝓝 x] u) : Endpoint M u x :=
  by unfold Endpoint at *; rwa [← nhdsWithin_eq_iff_eventuallyEqSet.mpr e]

lemma LocallyEmbedded.congr (h : LocallyEmbedded M s x) (e : s =ᶠ[𝓝 x] u) : LocallyEmbedded M u x :=
  h.imp (InteriorPoint.congr · e) (Endpoint.congr · e)

lemma no_rhs (h : ImmersionAt R M f a) : ¬map f (𝓝[≤] a) ≤ map f (𝓝[≥] a) := by
  obtain ⟨r, _, e⟩ := h.ret
  intro p
  have q := map_mono (m := r) p
  rw [map_map, map_map, map_congr (e.filter_mono nhdsWithin_le_nhds), map_id,
    map_congr (e.filter_mono nhdsWithin_le_nhds), map_id] at q
  change 𝓝[≤] a ≤ 𝓝[≥] a at q
  have nn : ∀ᶠ y in 𝓝[≥] a, a ≤ y := self_mem_nhdsWithin
  have ny : ∀ᶠ y in 𝓝[<] a, y < a := self_mem_nhdsWithin
  obtain ⟨y, y1, y2⟩ :=
    (ny.and (nn.filter_mono ((nhdsWithin_mono _ Iio_subset_Iic_self).trans q))).exists
  exact y1.not_ge y2

lemma no_lhs (h : ImmersionAt R M f a) : ¬map f (𝓝[≥] a) ≤ map f (𝓝[≤] a) := by
  have k : ¬map (f ∘ Neg.neg) (𝓝[≤] (-a)) ≤ map (f ∘ Neg.neg) (𝓝[≥] (-a)) :=
    no_rhs ((show ImmersionAt R M f (- -a) by simpa).comp (Manifold.Collars.IncreasingDiffeo.here_neg _).immersionAt)
  simpa only [← map_map, Manifold.Collars.IncreasingDiffeo.neg_LE,
      Manifold.Collars.IncreasingDiffeo.neg_GE, neg_neg] using k

private lemma ray_lemma (h : ImmersionAt R M f a) (k : ImmersionAt R M g b)
    (e : f a = g b) (le : map f (𝓝[≥] a) ≤ map g (𝓝 b)) :
    ((map f (𝓝[≥] a) = map g (𝓝[≥] b)) ∧
      ∃ p : Manifold.Collars.IncreasingDiffeo, p a = b ∧ f =ᶠ[𝓝[≥] a] g ∘ p) ∨
    (map f (𝓝[≥] a) = map g (𝓝[≤] b)) := by
  obtain ⟨r, hr, ir, E⟩ := h.change k e
    (uniqueDiffWithinAt_Ici a).uniqueMDiffWithinAt le
  obtain ⟨p,u|u⟩ := Manifold.Collars.IncreasingDiffeo.germ_cases (ir.localDiffeoAt rfl)
  · have pu : p a = b := u.symm.eq_of_nhds.trans hr
    have v : f =ᶠ[𝓝[≥] a] g ∘ p :=
      E.trans ((u.filter_mono nhdsWithin_le_nhds).fun_comp g)
    exact Or.inl ⟨by rw [map_congr v, ← map_map, p.map_GE, pu], p, pu, v⟩
  · have pu : -p a = b := u.symm.eq_of_nhds.trans hr
    have v : f =ᶠ[𝓝[≥] a] g ∘ Neg.neg ∘ p :=
      E.trans ((u.filter_mono nhdsWithin_le_nhds).fun_comp g)
    right
    rw [map_congr v, ← map_map, ← map_map, p.map_GE, Manifold.Collars.IncreasingDiffeo.neg_GE, pu]

lemma split_GE (h : ImmersionAt R M f a) (k : ImmersionAt R M g b)
    (e : f a = g b) (le : map f (𝓝[≥] a) ≤ map g (𝓝 b)) :
    (map f (𝓝[≥] a) = map g (𝓝[≥] b)) ∨
    (map f (𝓝[≥] a) = map g (𝓝[≤] b)) :=
  (ray_lemma h k e le).imp_left And.left

lemma reparam_GE (h : ImmersionAt R M f a) (k : ImmersionAt R M g b)
    (e : f a = g b) (le : map f (𝓝[≥] a) ≤ map g (𝓝[≥] b)) :
    (map f (𝓝[≥] a) = map g (𝓝[≥] b)) ∧
      ∃ p : Manifold.Collars.IncreasingDiffeo, p a = b ∧ f =ᶠ[𝓝[≥] a] g ∘ p :=
  (ray_lemma h k e (le.trans (map_mono nhdsWithin_le_nhds))).resolve_right
    (fun m => no_rhs k (m ▸ le))

private lemma ray_lemma' (h : ImmersionAt R M f a) (k : ImmersionAt R M g b)
    (e : f a = g b) (le : map f (𝓝[≤] a) ≤ map g (𝓝 b)) :
    ((map f (𝓝[≤] a) = map g (𝓝[≤] b)) ∧
      ∃ p : Manifold.Collars.IncreasingDiffeo, p a = b ∧ f =ᶠ[𝓝[≤] a] g ∘ p) ∨
    (map f (𝓝[≤] a) = map g (𝓝[≥] b)) := by
  obtain ⟨r, hr, ir, E⟩ := h.change k e
    (uniqueDiffWithinAt_Iic a).uniqueMDiffWithinAt le
  obtain ⟨p,u|u⟩ := Manifold.Collars.IncreasingDiffeo.germ_cases (ir.localDiffeoAt rfl)
  · have pu : p a = b := u.symm.eq_of_nhds.trans hr
    have v : f =ᶠ[𝓝[≤] a] g ∘ p :=
      E.trans ((u.filter_mono nhdsWithin_le_nhds).fun_comp g)
    exact Or.inl ⟨by rw [map_congr v, ← map_map, p.map_LE, pu], p, pu, v⟩
  · have pu : -p a = b := u.symm.eq_of_nhds.trans hr
    have v : f =ᶠ[𝓝[≤] a] g ∘ Neg.neg ∘ p :=
      E.trans ((u.filter_mono nhdsWithin_le_nhds).fun_comp g)
    right
    rw [map_congr v, ← map_map, ← map_map, p.map_LE, Manifold.Collars.IncreasingDiffeo.neg_LE, pu]

lemma split_LE (h : ImmersionAt R M f a) (k : ImmersionAt R M g b)
    (e : f a = g b) (le : map f (𝓝[≤] a) ≤ map g (𝓝 b)) :
    (map f (𝓝[≤] a) = map g (𝓝[≤] b)) ∨
    (map f (𝓝[≤] a) = map g (𝓝[≥] b)) :=
  (ray_lemma' h k e le).imp_left And.left

lemma reparam_LE (h : ImmersionAt R M f a) (k : ImmersionAt R M g b)
    (e : f a = g b) (le : map f (𝓝[≤] a) ≤ map g (𝓝[≤] b)) :
    (map f (𝓝[≤] a) = map g (𝓝[≤] b)) ∧
      ∃ p : Manifold.Collars.IncreasingDiffeo, p a = b ∧ f =ᶠ[𝓝[≤] a] g ∘ p :=
  (ray_lemma' h k e (le.trans (map_mono nhdsWithin_le_nhds))).resolve_right
    (fun m => no_lhs k (m ▸ le))

lemma full_eq (h : ImmersionAt R M f a) (k : ImmersionAt R M g b)
    (e : f a = g b) (le : map f (𝓝 a) ≤ map g (𝓝 b)) :
    map f (𝓝 a) = map g (𝓝 b) := by
  obtain ⟨r, hr, ir, E⟩ := h.change k e (uniqueMDiffWithinAt_univ _) (by simpa using le)
  have E' : f =ᶠ[𝓝 a] g ∘ r := by simpa using E
  have m : map r (𝓝 a) = 𝓝 b := (ir.localDiffeoAt rfl).map.trans (congrArg _ hr)
  rw [map_congr E', ← map_map, m]

lemma LocallyEmbedded.full (c : LocallyEmbedded M s (f a)) (h : ImmersionAt R M f a)
    (le : map f (𝓝 a) ≤ 𝓝[s] (f a)) : map f (𝓝 a) = 𝓝[s] (f a) := by
  have model :
      ∃ (g : ℝ → M.X) (b : ℝ), g b = f a ∧ ImmersionAt R M g b ∧ 𝓝[s] (f a) ≤ map g (𝓝 b) := by
    rcases c with ⟨g,b,e,k,m⟩ | ⟨g,b,e,k,m⟩
    · exact ⟨g, b, e, k, m.ge⟩
    · exact ⟨g, b, e, k, m.ge.trans (map_mono nhdsWithin_le_nhds)⟩
  obtain ⟨g, b, e, k, m⟩ := model
  exact le.antisymm (m.trans (full_eq h k e.symm (le.trans m)).ge)

lemma Endpoint.not_interiorPoint (t : Endpoint M s x) (m : InteriorPoint M s x) : False := by
  obtain ⟨g, b, rfl, k, K⟩ := t
  obtain ⟨f, a, e, h, H⟩ := m
  rw [← K] at H
  have E := full_eq h k e (H.le.trans (map_mono nhdsWithin_le_nhds))
  exact no_rhs k ((map_mono nhdsWithin_le_nhds).trans (E.ge.trans H.le))

lemma Endpoint.ray (t : Endpoint M s (f a)) (h : ImmersionAt R M f a)
    (le : map f (𝓝[≥] a) ≤ 𝓝[s] (f a)) :
    map f (𝓝[≥] a) = 𝓝[s] (f a) :=
  let ⟨_, _, e, k, K⟩ := t
  ((reparam_GE h k e.symm (le.trans K.ge)).1.trans K)

lemma Endpoint.ray' (t : Endpoint M s (f a)) (h : ImmersionAt R M f a)
    (le : map f (𝓝[≤] a) ≤ 𝓝[s] (f a)) :
    map f (𝓝[≤] a) = 𝓝[s] (f a) := by
  obtain ⟨g, b, e, k, K⟩ := t
  have l := le.trans K.ge
  rcases split_LE h k e.symm (l.trans (map_mono nhdsWithin_le_nhds)) with p | p
  · exact (no_rhs k (p.ge.trans l)).elim
  · exact p.trans K

lemma endpoint' (h : ImmersionAt R M f a) (K : map f (𝓝[≤] a) = 𝓝[s] (f a)) :
    Endpoint M s (f a) :=
  ⟨f ∘ Neg.neg, -a, by simp, ImmersionAt.comp (by simpa) (Manifold.Collars.IncreasingDiffeo.here_neg _).immersionAt,
    by rw [← map_map,Manifold.Collars.IncreasingDiffeo.neg_GE,neg_neg,K]⟩

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

variable {m n : ℕ}

/-- Smooth Zariski tangent space. -/
def tangent (M : OpenManifold m) (s : Set M.X) (x : M.X) : Submodule ℝ (ModelSpace M) where
  carrier := {v | ∀ ⦃n : ℕ⦄ ⦃N : OpenManifold n⦄ ⦃f g : M.X → N.X⦄, SmoothAt M N f x → SmoothAt M N g x →
    f =ᶠ[𝓝[s] x] g → derivAt M N f x v = derivAt M N g x v}
  zero_mem' := fun _ _ _ _ _ _ _ => by simp
  add_mem' := by
    intro v w hv hw n N f g hf hg e
    rw [map_add, map_add, hv hf hg e, hw hf hg e]
  smul_mem' := by
    intro a v h n N f g hf hg e
    rw [map_smul, map_smul, h hf hg e]

variable {M : OpenManifold m} {N : OpenManifold n}
variable {s : Set M.X} {t : Set N.X} {x : M.X} {f : M.X → N.X}

lemma tangent_mono {u} (h : 𝓝[s] x ≤ 𝓝[u] x) :
    tangent M s x ≤ tangent M u x :=
  fun _ hv _ _ _ _ a b e => hv a b (e.filter_mono h)

lemma tangent_congr {u} (h : s =ᶠ[𝓝 x] u) :
    tangent M s x = tangent M u x :=
  have e := nhdsWithin_eq_iff_eventuallyEqSet.mpr h
  (tangent_mono e.le).antisymm (tangent_mono e.ge)

lemma tangent_map (h : SmoothAt M N f x) (hf : map f (𝓝[s] x) ≤ 𝓝[t] (f x))
    {v} (hv : v ∈ tangent M s x) :
    derivAt M N f x v ∈ tangent N t (f x) := by
  intro _ _ _ _ ha hb e
  have p := hv (ha.comp h) (hb.comp h) (e.comp_tendsto hf)
  rw [ha.d_comp h, hb.d_comp h] at p
  exact p

lemma mem_tangent_of_map_mem (h : ImmersionAt M N f x) (hf : 𝓝[t] (f x) ≤ map f (𝓝[s] x))
    {v} (hv : derivAt M N f x v ∈ tangent N t (f x)) :
    v ∈ tangent M s x := by
  obtain ⟨r, p, e⟩ := h.ret
  have k := map_mono (m := r) hf
  rw [map_map, map_congr (e.filter_mono nhdsWithin_le_nhds), map_id] at k
  have a : r (f x) = x := e.eq_of_nhds
  have b : derivAt N M r (f x) (derivAt M N f x v) = v :=
    DFunLike.congr_fun ((p.d_comp h.smoothAt).symm.trans ((d_congr e).trans d_id)) v
  simpa only [a, b] using tangent_map (t := s) p (by rwa [a]) hv

lemma tangent_within (h : ImmersionAt M N f x) (hf : 𝓝[t] (f x) ≤ map f (𝓝 x)) :
    tangent N t (f x) ≤ (derivAt M N f x).range := by
  obtain ⟨r, p, e⟩ := h.ret
  have a : r (f x) = x := e.eq_of_nhds
  have g : f ∘ r =ᶠ[𝓝[t] (f x)] id :=
    hf (show _ ∈ map f (𝓝 x) from e.fun_comp f)
  have q : SmoothAt M N f (r (f x)) := a.symm ▸ h.smoothAt
  intro v hv
  have b := hv (q.comp p) smoothAt_id g
  rw [q.d_comp p, d_id, a] at b
  exact ⟨_, b⟩

lemma tangent_all (u : UniqueMDiffWithinAt M.atlas.I s x) (hx : x ∈ s) (v) :
    v ∈ tangent M s x :=
  fun _ _ _ _ ha hb e => DFunLike.congr_fun
    (ha.d_congr_on hb u e (e.eq_of_nhdsWithin hx)) v

lemma tangent_image (h : ImmersionAt M N f x) (hf : map f (𝓝[s] x) = 𝓝[t] (f x))
    (u : UniqueMDiffWithinAt M.atlas.I s x) (hx : x ∈ s) :
    tangent N t (f x) = (derivAt M N f x).range := by
  apply (tangent_within h (hf.ge.trans (map_mono nhdsWithin_le_nhds))).antisymm
  rintro _ ⟨v, rfl⟩
  exact tangent_map h.smoothAt hf.le (tangent_all u hx v)

lemma tangent_imm (h : ImmersionAt M N f x) (hf : map f (𝓝 x) = 𝓝[t] (f x)) :
    tangent N t (f x) = (derivAt M N f x).range :=
  tangent_image h (by simpa) (uniqueMDiffWithinAt_univ _) (mem_univ x)

lemma InteriorPoint.map (a : InteriorPoint M s x) (h : ImmersionAt M N f x)
    (hf : map f (𝓝[s] x) = 𝓝[t] (f x)) : InteriorPoint N t (f x) := by
  obtain ⟨g, y, rfl, k, p⟩ := a
  exact ⟨_, _, rfl, h.comp k, by rw [← map_map, p, hf]⟩

lemma Endpoint.map (a : Endpoint M s x) (h : ImmersionAt M N f x)
    (hf : map f (𝓝[s] x) = 𝓝[t] (f x)) : Endpoint N t (f x) := by
  obtain ⟨g, y, rfl, k, p⟩ := a
  exact ⟨_, _, rfl, h.comp k, by rw [← map_map, p, hf]⟩

lemma LocallyEmbedded.map (a : LocallyEmbedded M s x) (h : ImmersionAt M N f x)
    (hf : map f (𝓝[s] x) = 𝓝[t] (f x)) : LocallyEmbedded N t (f x) :=
  a.imp (InteriorPoint.map · h hf) (Endpoint.map · h hf)

end

end OAI.Geometry.Skein.FramedCurve
