module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.Fiber
import OAI.NumberTheory.Transcendence.Shared.DenseNF

/-!
# Constructing an approximate sheet indicator over the ground field
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems FlagGeneration.CurveDetection Coefficients Tangent Transport
open Filter _root_.Topology
open scoped unitInterval Matrix.Norms.Elementwise

variable {S : Hall} {b : CurveInduction S}

namespace EtaleChart

variable {h : b.Y.A} (c : b.EtaleChart h)

open Set Classical

private lemma approximate (i : Complex.I ∈ S.E) {ι : Type} [Finite ι]
    (y : ι → b.Y.Pt) (inj : Function.Injective y) (a : ι) (q : ℂ) (ne : q ≠ 0) :
    ∃ r : b.Y.A, ∀ j, ‖q * y j r - (if j = a then 1 else 0)‖ < (1:ℝ)/2 := by
  let f := RingHom.pi (fun j => (y j).toRingHom)
  let R := f.range.topologicalClosure
  have const (z : ℂ) : (fun _ => z) ∈ R :=
    (dense_of_I_mem i).denseRange_val.induction_on z
      (f.range.isClosed_topologicalClosure.preimage (continuous_pi fun _ => continuous_id))
      (fun x => f.range.le_topologicalClosure ⟨algebraMap S.E _ x, funext fun j => (y j).commutes x⟩)
  have lin (j : ι) (jne : j ≠ a) : ∃ z ∈ R, z a = 1 ∧ z j = 0 := by
    obtain ⟨t, ht⟩ : ∃ t, y a t ≠ y j t := by
      by_contra! e; exact jne (inj (Sol.ext e).symm)
    refine ⟨_, mul_mem (sub_mem (f.range.le_topologicalClosure ⟨t,rfl⟩) (const (y j t)))
      (const (y a t - y j t)⁻¹), mul_inv_cancel₀ (sub_ne_zero.mpr ht), ?_⟩
    change (y j t - _) * _ = 0
    rw [sub_self,zero_mul]
  choose z hz za zj using fun j : {j // j ≠ a} => lin j j.property
  let := Fintype.ofFinite {j // j ≠ a}
  let x := (fun _ => q⁻¹) * (∏ j, z j)
  have hx : x ∈ closure (f.range : Set (ι → ℂ)) :=
    show x ∈ R from mul_mem (const _) (prod_mem fun j _ => hz j)
  have e (j : ι) : q * x j = (if j = a then 1 else 0) := by
    unfold x
    rw [Pi.mul_apply, Finset.prod_apply, ← mul_assoc, mul_inv_cancel₀ ne, one_mul]
    split
    · subst j; simp [za]
    · rename_i h; exact Finset.prod_eq_zero (Finset.mem_univ (⟨j,h⟩ : {j // j ≠ a})) (zj _)
  have near : ∀ᶠ y' in 𝓝 x, ∀ j, ‖q * y' j - q * x j‖ < (1:ℝ)/2 := by
    rw [eventually_all]
    intro j
    exact (isOpen_lt (by fun_prop : Continuous (fun t : ι → ℂ => ‖q * t j - q * x j‖))
      (continuous_const (y := (1:ℝ)/2))).mem_nhds (by simp)
  simp_rw [e] at near
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually near).exists
  exact ⟨t,ht⟩

def splitVals (w : ℂ) : Prop := ‖w‖ < 1/2 ∨ ‖w-1‖ < 1/2

lemma focus (i : Complex.I ∈ S.E) :
    ∃ (x : b.Slot) (a : S.E) (y₀ : b.Y.Pt) (r : b.Y.A),
      x none = algebraMap S.E ℂ a ∧ b.coord h y₀ = x ∧
      (∀ y, b.coord h y = x → ‖y (b.Q h * r) - (if y = y₀ then 1 else 0)‖ < 1/2) ∧
      ∀ᶠ x' in 𝓝 x, x' ∈ c.B.open.good ∧ ∀ y, b.coord h y = x' → splitVals (y (b.Q h * r)) := by
  obtain ⟨u,hu⟩ := c.B.open.exists_field
  let x := (algebraMap S.E ℂ) ∘ u
  have hx := ((c.B.good_open x).mp hu).1
  let p := c.B.point x hx
  have ex : c.B.coord p = x := c.B.coord_point _ hx
  obtain ⟨z₀,hz⟩ := c.surj p
  let y₀ := c.port.loc.pt z₀
  have ey : b.coord h y₀ = x := by unfold y₀; rw [← coord_slot,hz,ex]
  let ι := {z // c.pi.pt z = p}
  have : Finite ι := (c.finite p).to_subtype
  let v (j : ι) := c.port.loc.pt j.val
  have inj : Function.Injective v := c.port.inj.comp Subtype.val_injective
  obtain ⟨r,hr⟩ := approximate i v inj (⟨z₀,hz⟩ : ι) _ ((c.B.good_open x).mp hu).2
  have apt (y : b.Y.Pt) (e : b.coord h y = x) :
      ‖y (b.Q h * r) - (if y = y₀ then 1 else 0)‖ < 1/2 := by
    have eq : y (b.Q h) = x none := congrFun e none
    rw [map_mul, eq]
    obtain ⟨z,rfl⟩ := (c.port_range y).mpr (e ▸ hx)
    let j : ι := ⟨z,c.B.injective_coord (by rw [coord_slot,e,ex])⟩
    have e' : c.port.loc.pt z = y₀ ↔ j = ⟨z₀,hz⟩ := show v j = v ⟨z₀,hz⟩ ↔ _ from inj.eq_iff
    specialize hr j
    split
    · rwa [ite_eq_left (e'.mp ‹_›)] at hr
    · rwa [ite_eq_right (e'.not.mp ‹_›)] at hr
  refine ⟨x, u none, y₀, r, rfl, ey, apt, ?_⟩
  let U := {z : c.Z.Pt | splitVals ((c.port.loc.pt z) (b.Q h * r))}
  have op : IsOpen U :=
    ((isOpen_lt continuous_norm continuous_const).union
      (isOpen_lt ((continuous_id.sub continuous_const).norm) continuous_const)).preimage
      ((Sol.continuous_apply _).comp c.port.loc.pt.continuous)
  let V := (c.pi.pt '' (Uᶜ))ᶜ
  have ov : IsOpen V := (c.closed _ op.isClosed_compl).isOpen_compl
  have pv : p ∈ V := by
    rintro ⟨z, bad, hz⟩
    apply bad
    specialize apt (c.port.loc.pt z) (by rw [← coord_slot, hz, ex])
    split at apt
    · exact .inr apt
    · exact .inl (by simpa using apt)
  filter_upwards [c.B.open.isOpen_good.mem_nhds hu,
    (c.B.isOpenEmbedding_coord.isOpenMap V ov).mem_nhds ⟨p,pv,ex⟩]
  rintro _ hx' ⟨p', hp', rfl⟩
  refine ⟨hx',fun y e => ?_⟩
  obtain ⟨z,rfl⟩ := (c.port_range y).mpr (e ▸ c.B.good_coord p')
  exact by_contra fun bad => hp' ⟨z,bad,c.B.injective_coord (by rw [coord_slot,e])⟩

end EtaleChart

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction
