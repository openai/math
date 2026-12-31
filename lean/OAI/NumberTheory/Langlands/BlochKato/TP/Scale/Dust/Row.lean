module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Select
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Wand

/-!
# Integer arrays of operations

Scale algebra for the TP lower bound.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Studio DC Function

variable {R T : Type} [Ring R] [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
  {F : Fabric R T} {a : Dust F} {K : Set T} {t : T}

namespace Dust

open Filter

variable {I : ℕ → Type}

/-- Integral array action respecting the scale bounds. -/
structure Row (a : Dust F) (φ : Zrows I →+* F.A.End) : Prop extends a.OK where
  whole (z) : a.parent ≤ a.parent.comap (φ z)
  acts (z) : F.Goes F (φ z)
  uniform (d : HZ) : φ (fun n _ => d.rep n) = a.act d
  small {r s : HR} (hr : 1 ≤ r) (hs : 1 ≤ s) {z : Zrows I}
    (hz : ∀ p : Selector I, QP ((p.eval z).intReal * r/s))
    {v} (hv : v ∈ (a.b r).space) : (φ z).f v ∈ (a.b s).space
  ae {z z'} : (∀ᶠ n in uf.f, z n = z' n) → φ z = φ z'

/-- Hyperinteger array with QP entries on every selected sequence. -/
def Thin (z : Zrows I) : Prop :=
  ∀ p : Selector I, QP (p.eval z).intReal

namespace Row

variable {φ : Zrows I →+* F.A.End} (h : a.Row φ)

include h

section
omit [AddCommGroup T] [IsOrderedAddMonoid T]

lemma comm (z d x) :
    (φ z).f (a.hz d x) = a.hz d ((φ z).f x) := by
  have e : φ z * a.act d = a.act d * φ z := by
    rw [← h.uniform, ← map_mul, ← map_mul, mul_comm z]
  exact congrArg (fun f => f.f x) e

lemma wand {z} (hz : Thin z) : a.Wand (φ z) where
  toOK := h.toOK
  whole := h.whole z
  low r := by
    suffices m : ∀ r, 1 ≤ r → (a.b r).space ≤ ((a.b r).space.comap (φ z).f) by
      change (a.b r).space ≤ ((a.b r).space.comap (φ z).f)
      rw [← h.ruler.clip]
      exact m _ (le_max_right ..)
    intro s hs v hv
    exact h.small hs hs
      (fun p => by rw [mul_div_cancel_right₀ _ (zero_lt_one.trans_le hs).ne']; exact hz p) hv
  comm d _ := fun _ => h.comm z d _

end

private def operator (h : a.Row φ) (K) (z : Zrows I) : F.Op F K 0 :=
  (h.acts z).carries.op K

private lemma diag_rf (z) (x : (F.w t).cx) :
    ((h.operator K z).diag t).f ((F.rf K t).f x) =
      (F.rf K t).f ⟨(φ z).f x.val, h.acts z _ x.2⟩ := rfl

/-- Family of raw Op ring actions. -/
@[no_expose] def token (K) : Zrows I →+* F.Op F K 0 where
  toFun := h.operator K
  map_zero' := by
    refine Fabric.Op.ext_diag fun t => ?_
    ext x
    obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
    rw [diag_rf]
    change _ = 0
    rw [← map_zero (F.rf K t).f]
    apply congrArg
    apply Subtype.ext
    change (φ 0).f _ = 0
    rw [map_zero]; rfl
  map_add' z z' := by
    refine Fabric.Op.ext_diag fun t => ?_
    ext x
    obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
    rw [diag_rf, Fabric.Op.add_diag, Hom.add_f, LinearMap.add_apply,
      diag_rf, diag_rf, ← map_add]
    apply congrArg
    apply Subtype.ext
    change (φ (z+z')).f _ = (φ z).f _ + (φ z').f _
    rw [map_add]; rfl
  map_one' := by
    refine Fabric.Op.ext_diag fun t => ?_
    ext x
    obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
    rw [diag_rf, Fabric.Op.one_diag, Hom.one_f, LinearMap.id_apply]
    apply congrArg
    apply Subtype.ext
    change (φ 1).f _ = _
    rw [map_one]; rfl
  map_mul' z z' := by
    refine Fabric.Op.ext_diag fun t => ?_
    ext x
    obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
    rw [diag_rf, Fabric.Op.mul_diag, Hom.mul_f, LinearMap.comp_apply,
      diag_rf, diag_rf]
    apply congrArg
    apply Subtype.ext
    change (φ (z*z')).f _ = (φ z).f ((φ z').f _)
    rw [map_mul]; rfl

lemma token_eq (K z) : h.token K z = (h.acts z).carries.op K := by rfl

lemma token_diag (K z t) :
    (h.token K z).diag t = (h.acts z).map K t := by rfl

lemma token_restrict (z) {L} (c : F.Covers K L) :
    (h.token K z).restrict c = h.token L z := by
  rw [token_eq, token_eq, Fabric.Carries.restrict_op]

lemma slot_small (K t) {r s : HR} (hr : 1 ≤ r) (hs : 1 ≤ s) {z : Zrows I}
    (hz : ∀ p : Selector I, QP ((p.eval z).intReal * r/s)) {v}
    (hv : v ∈ (h.toOK.ball K t).b r) :
    ((h.acts z).map K t).f v ∈ (h.toOK.ball K t).b s := by
  obtain ⟨v,hv',rfl⟩ := h.toOK.mem_ball.mp hv
  rw [Fabric.Goes.map_rf]
  exact h.toOK.rf_mem_ball (h.small hr hs hz hv')

lemma select (g : a.Good K) : Select g (h.token K) where
  uniform t d := by
    rw [token_diag]
    ext v
    obtain ⟨v,rfl⟩ := F.rf_surj _ _ v
    rw [Fabric.Goes.map_rf, g.toOK.ball_hz_rf]
    apply congrArg
    apply Subtype.ext
    exact congrArg (fun f => f.f v.val) (h.uniform d)
  small t _ _ hr hs _ hz _ hv := by
    rw [token_diag]
    exact h.slot_small K t hr hs hz hv

end Row

end Dust
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
