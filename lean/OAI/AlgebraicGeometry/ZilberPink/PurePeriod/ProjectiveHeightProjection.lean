module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveHeightPoly

/-!
# Height comparison for coordinate projection

Following `OAI.NumberTheory.Transcendence.Exponential.Heights.Bound`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Arith
open Analytic AG Set _root_.AlgebraicGeometry.PSpace

variable {ι κ : Type}

open OAI.NumberTheory.Transcendence.Exponential.Heights

lemma Discerns.inflate_mem {S : Set (CP ι)} {v : ι → ℂ} {w}
    (h : Discerns v w) (hv : v ∈ repSet S) : inflate w ∈ repSet S := by
  obtain ⟨a,na,r⟩ := h
  obtain ⟨p,hp,hr⟩ := hv
  rw [show inflate w = a • v from funext r]
  exact ⟨p,hp,CP.rep_smul hr na⟩

lemma inflate_ne {S : Set (CP ι)} {v : ι → qbar} (h : inflate v ∈ repSet S) : v ≠ 0 := by
  obtain ⟨_,_,h⟩ := h
  rintro rfl
  exact CP.rep_ne_zero h rfl

variable [Finite ι] [Finite κ]

lemma logs_smul (e : Emb qbar) {a : qbar} (n : a ≠ 0) {v : ι → qbar} (nv : v ≠ 0) :
    e.logs (a • v) = Real.log (e.abv a) + e.logs v := by
  rw [logs_eq,logs_eq]
  have : (fun i => e.hom ((a • v) i)) = e.hom a • fun i => e.hom (v i) :=
    funext fun _ => map_mul _ _ _
  rw [this,maxNorm_smul,e.norm_hom,Real.log_mul (e.abv.pos n).ne' (max_pos e nv).ne']

lemma projection_logs {S : Set (CP ι)} (hc : ZC S) (f : κ → ι)
    (h : ∀ x ∈ repSet S, x ∘ f ≠ 0) :
    ∃ c, Cost c ∧ ∀ e : Emb qbar, ∀ v, inflate v ∈ repSet S →
      |e.logs v - e.logs (v ∘ f)| ≤ c e := by
  choose P p q using proj_cert hc f h
  choose d hd b using fun i => (P i).bound
  obtain ⟨c,hc',m⟩ := Cost.majorant hd
  refine ⟨c,hc',fun e v hv => ?_⟩
  have nv := inflate_ne hv
  have := has_coord nv
  obtain ⟨i,hi⟩ := exists_maxNorm (fun j => e.hom (v j))
  rw [e.norm_hom] at hi
  have pos : 0 < e.abv (v i) := hi.symm ▸ max_pos e nv
  have n : v i ≠ 0 := fun w => pos.ne' (by rw [w,map_zero])
  let z := (v i)⁻¹ • v
  have hz : Discerns (inflate v) z := ⟨(((v i)⁻¹ : qbar) : ℂ),
    by exact_mod_cast inv_ne_zero n,fun _ => rfl⟩
  have B j : e.abv (z j) ≤ 1 := by
    change e.abv (_ * _) ≤ 1
    rw [map_mul,map_inv₀,inv_mul_le_iff₀ pos,mul_one,hi,← e.norm_hom]
    exact le_maxNorm (fun j => e.hom (v j)) j
  have t := b i e z B (q i z (hz.inflate_mem hv) (inv_mul_cancel₀ n))
  have ne : v ∘ f ≠ 0 := by
    intro w
    apply h _ hv
    change inflate (v ∘ f) = 0
    rw [w]; rfl
  rw [p,show z ∘ f = (v i)⁻¹ • (v ∘ f) from rfl,logs_smul e (inv_ne_zero n) ne,
    map_inv₀,hi,Real.log_inv,← logs_eq,neg_add_eq_sub, abs_sub_comm] at t
  exact t.trans (m i e)

/-- A projection without base points on a closed set preserves altitude up to O(1)
on algebraic points. -/
lemma alt_proj_closed {S : Set (CP ι)} (hc : ZC S) (f : κ → ι)
    (h : ∀ x ∈ repSet S, x ∘ f ≠ 0) :
    ∃ B, ∀ x ∈ repSet S, Seen x → |alt x - alt (x ∘ f)| ≤ B := by
  obtain ⟨c,hc',t⟩ := projection_logs hc f h
  refine ⟨Emb.mean qbar c,fun x hx s => ?_⟩
  obtain ⟨v,hv⟩ := s
  rw [hv.eq,(hv.proj f).eq,← Emb.mean_logs (finite_range _),← Emb.mean_logs (finite_range _),
      ← Emb.mean_sub]
  exact abs_mean_le hc'.light (fun e => t e v (hv.inflate_mem hx))

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
