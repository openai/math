module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Step.Gate

/-!
# After the descent test

The π-Selmer group lands in level-d Selmer downstairs,
which here is given by points. Identify π-Selmer (and thus
the invariants) exactly with the relations.

Spanning on Selmer: the difference map; its vanishing
characterizes clear steps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory _root_.Function Function
namespace BSD.P8.Wheel
open Common GS

attribute [local instance] AV.fg

variable {E : AV ℚ} {n m : ℕ} [NeZero n] [NeZero m]
  {W : Wheel E n} {V : Wheel E m} (L : Step W V)
  {p : Nat.Primes}

namespace Step

variable {L}

namespace Quiet
variable (c : L.Quiet p)

lemma gate_le : L.gate c.stage ≤ V.X.selSlice (.lev L.degree) :=
  fun _ hx => c.sound.detect c.stage (c.stage.lev L) c.calm _
    (L.gate_strand c.stage ⟨_,hx⟩)

def ray : Modn L.degree (V.X.pts ℚ) ≃+ V.X.SelLev L.degree :=
  AddEquiv.ofBijective _ ⟨V.X.injective_selMod _,V.X.surjective_selMod _
    (c.base.lev (c.stage.lev L))⟩

/-- Read the invariants as point classes. -/
def mark : L.fixedA p →+ Modn L.degree (V.X.pts ℚ) :=
  c.ray.symm.toAddMonoidHom.comp ((AddSubgroup.inclusion c.gate_le).comp
    (L.gateEquiv c.stage).symm.toAddMonoidHom)

lemma inj_mark : Injective c.mark :=
  c.ray.symm.injective.comp ((AddSubgroup.inclusion_injective c.gate_le).comp
    (L.gateEquiv c.stage).symm.injective)

lemma mark_eq (x : L.fixedA p) (y : V.X.pts ℚ) :
    c.mark x = Modn.mk _ y ↔ ((L.gateEquiv c.stage).symm x).val =
      (V.X.selKummer L.degree y).val :=
  c.ray.symm_apply_eq.trans Subtype.ext_iff

lemma mark_range (y : V.X.pts ℚ) :
    Modn.mk L.degree y ∈ c.mark.range ↔ L.IsLocal y := by
  rw [← L.gate_kummer c.stage]
  constructor
  · rintro ⟨x,hx⟩
    rw [← (c.mark_eq x _).mp hx]
    exact Subtype.property _
  · intro h
    refine ⟨L.gateEquiv c.stage ⟨_,h⟩,(c.mark_eq _ _).mpr ?_⟩
    rw [AddEquiv.symm_apply_apply]

lemma obs_mark (x : L.fixedA p) {y : V.X.pts ℚ} (hy : L.IsLocal y)
    (hx : c.mark x = Modn.mk _ y) :
    L.A.selObsSlice (.pri p) x.val = L.shaTau y hy := by
  obtain ⟨u,rfl⟩ := (L.gateEquiv c.stage).surjective x
  rw [mark_eq,AddEquiv.symm_apply_apply] at hx
  apply Subtype.ext
  change L.A.coast _ ((L.jaw c.stage).H1 u.val) = L.tau y
  rw [hx,L.gate_boundary]

lemma represents (x : L.fixedA p) :
    ∃ y, L.IsLocal y ∧ c.mark x = Modn.mk _ y := by
  obtain ⟨y,hy⟩ := Modn.mk_surjective _ (c.mark x)
  exact ⟨y,(c.mark_range _).mp ⟨_,hy.symm⟩,hy.symm⟩

lemma bij_mark (h : L.Hushed) : Bijective c.mark := by
  refine ⟨c.inj_mark,?_⟩
  intro x
  obtain ⟨y,rfl⟩ := Modn.mk_surjective _ x
  exact (c.mark_range y).mpr (h.isLocal y)

include c

lemma fin : Finite (L.fixedA p) :=
  Finite.of_injective _ c.inj_mark

lemma span (x : W.S p) :
    ∃ a y, L.inA p a + L.up p y = x :=
  L.tr_exact.span_pri L.Δ_tr (c.stage.degree L) c.cover c.base x


/-- Quotient by the downstairs Selmer group injects by the difference. -/
lemma exact_diff : Exact (L.up p) (L.diffS p) :=
  fun x => (L.fixed_iff c.stage x).symm.trans (c.calm.fixed x)

/-- The image is already given by the difference on A. -/
lemma diff_image : (L.diffS p).range = Smolder.Im (L.ρ p ^ m - 1) := by
  ext z
  rw [Smolder.im]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨a,y,rfl⟩ := c.span x
    exact ⟨a,by rw [map_add,c.exact_diff.apply_apply_eq_zero,add_zero,diff_inA,Smolder.diff]⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,L.diff_inA a⟩

/-- Difference image on the kernel Selmer group, via i, is
the full difference image. -/
lemma diff_range :
    (Smolder.Im (L.ρ p ^ m - 1)).map (L.inA p) = Smolder.Im (W.σ p ^ m - 1) := by
  rw [← c.diff_image]
  ext z
  rw [Smolder.im]
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,(L.inA_diff x).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,⟨x,rfl⟩,L.inA_diff x⟩

lemma clear_iff :
    L.Clear p ↔ Smolder.Im (L.ρ p ^ m - 1) = ⊥ := by
  rw [← AddSubgroup.map_eq_bot_iff_of_injective _ (L.inj_inA c.stage), c.diff_range]
  constructor
  · intro h
    rw [eq_bot_iff]
    intro z hz
    obtain ⟨x,rfl⟩ := Smolder.im.mp hz
    rw [Smolder.diff,h.fixed,sub_self]
    exact zero_mem _
  · intro h x
    rw [← c.calm.fixed, ← sub_eq_zero, ← Smolder.diff]
    exact (show Smolder.Im (W.σ p ^ m - 1) ≤ ⊥ from h.le) ⟨_,rfl⟩

end Quiet
end Step
end BSD.P8.Wheel

end OAI.NumberTheory.BirchSwinnertonDyer
