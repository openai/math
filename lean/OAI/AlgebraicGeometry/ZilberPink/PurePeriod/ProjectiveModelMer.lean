module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ClearPoles
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveModel
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveModelChow

/-!
# Clearing scalar sections
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Analytic
open Set Filter Topology

lemma uniform_le {X : Type*} [TopologicalSpace X] [CompactSpace X] (P : ℕ → X → Prop)
    (mono : ∀ n m, n ≤ m → ∀ x, P n x → P m x)
    (h : ∀ x, ∃ n, ∀ᶠ y in 𝓝 x, P n y) : ∀ᶠ n in atTop, ∀ x, P n x := by
  choose n hn using h
  obtain ⟨s,_,cover⟩ := isCompact_univ.elim_nhds_subcover
    (fun x => {y | P (n x) y}) fun x _ => hn x
  filter_upwards [eventually_ge_atTop (s.sup n)] with m hm x
  obtain ⟨y,hy,hx⟩ := mem_iUnion₂.mp (cover (mem_univ x))
  exact mono _ _ ((Finset.le_sup (f := n) hy).trans hm) _ hx

open AG _root_.AlgebraicGeometry.PSpace
namespace ProjectiveModel

variable {X ι : Type} [Var X] [Fintype ι] (B : ProjectiveModel X ι)

variable [CManifold X] {d : ℕ} {s t f : X → ℂ}

lemma clear (hs : s ∈ B.H d) (hf : ∀ x, Mer f x)
    (off : ∀ x, s x ≠ 0 → HolAt f x) :
    ∀ᶠ n in atTop, (fun y => s y ^ n * f y) ∈ B.H (d*n) := by
  have := B.compact
  apply uniform_le (fun n x => B.Twist (d*n) (fun y => s y ^ n * f y) x)
  · rintro n m h x hx
    obtain ⟨k,rfl⟩ : ∃ k, m = k+n := ⟨m-n,by omega⟩
    simpa only [mul_add,pow_add,mul_assoc] using ((hs x).pow k).mul hx
  intro x
  obtain ⟨i,hi⟩ := B.some x
  obtain ⟨n,h⟩ := (hf x).clear (hs x hi)
    (.of_forall fun y hy => off _ (by intro h; apply hy; simp [h]))
  exact ⟨n,(twist_at hi (h.congr (.of_forall fun _ => by
    simp [div_pow,pow_mul]; ring))).eventually⟩

lemma mer_div (hs : s ∈ B.H d) (ht : t ∈ B.H d) (x) :
    Mer (fun y => s y / t y) x := by
  obtain ⟨i,hi⟩ := B.some x
  apply ((hs x hi).lit_mer.div (ht x hi).lit_mer).congr
  filter_upwards [B.open_v hi] with y hy
  exact div_div_div_cancel_right₀ (pow_ne_zero d hy) _ _

lemma mer_poly {x} (hs : s ∈ B.H d) (hd : 0 < d)
    (hf : ∀ y, Mer f y)
    (off : ∀ y, s y ≠ 0 → HolAt f y) (h : s x ≠ 0) :
    ∃ n, ∃ P Q : MvPolynomial ι ℂ,
      P.IsHomogeneous n ∧ Q.IsHomogeneous n ∧ Q.eval (B.v x) ≠ 0 ∧
      ∀ y, Q.eval (B.v y) * f y = P.eval (B.v y) := by
  have t : Tendsto (d * ·) atTop atTop := tendsto_atTop_mono
    (f := id) (fun n => by simpa using Nat.mul_le_mul_right n hd) tendsto_id
  obtain ⟨n,hc,hp⟩ := ((B.clear hs hf off).and (t.eventually B.high)).exists
  obtain ⟨P,hP,e⟩ := hp _ hc
  obtain ⟨Q,hQ,q⟩ := hp _ (fun y => (hs y).pow n)
  exact ⟨_,P,Q,hP,hQ,(q x ▸ pow_ne_zero n h),fun y => by rw [← q]; exact e y⟩

variable [PreconnectedSpace X] {x : X}

lemma dense (hs : s ∈ B.H d) (h : s x ≠ 0) (y) :
    ∃ᶠ z in 𝓝 y, s z ≠ 0 := by
  let U := {y | ∃ᶠ z in 𝓝 y, s z ≠ 0}
  have op : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨i,hi⟩ := B.some y
    have de : Denom (fun z => s z / B.v z i ^ d) y :=
      ⟨hs y hi, (Frequently.and_eventually hy (B.open_v hi)).mono
        fun _ hz => div_ne_zero hz.1 (pow_ne_zero d hz.2)⟩
    exact de.eventually.mono fun z hz => hz.freq.mono fun t ht h0 => ht (by simp [h0])
  have cl : IsClosed U := by
    rw [show U = closure {z | s z ≠ 0} from Set.ext fun _ => mem_closure_iff_frequently.symm]
    exact isClosed_closure
  have e : U = univ := (show IsClopen U from ⟨cl,op⟩).eq_univ
    ⟨x, fun e => e.self_of_nhds h⟩
  exact show y ∈ U from e.symm ▸ mem_univ y

/-- Use an ample twist section locally as a scalar denominator. -/
lemma denom_of (hs : s ∈ B.H d) (h : s x ≠ 0) (y) :
    ∃ a, Denom a y ∧ ∀ z, a z ≠ 0 → s z ≠ 0 := by
  obtain ⟨i,hi⟩ := B.some y
  exact ⟨_,⟨hs y hi, ((B.dense hs h y).and_eventually (B.open_v hi)).mono
    fun _ hz => div_ne_zero hz.1 (pow_ne_zero d hz.2)⟩,fun _ hz e => hz (by simp [e])⟩

end ProjectiveModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
