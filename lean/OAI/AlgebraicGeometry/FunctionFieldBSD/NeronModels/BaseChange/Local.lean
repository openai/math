module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LieAlgebras.BC
import OAI.NumberTheory.Transcendence.Geo.Smooth.NilLift

/-!
# Smooth point densities at local Artin rings
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.AGp

variable {Y : Scheme.{0}} (G : AGp Y)
  {A B : Type} [CommRing A] [CommRing B]
  {x : Y.pt A} {y : Y.pt B}

/-- Density on a finite test ring. -/
def density (x : Y.pt A) : ℚ :=
  (Nat.card (G.pt x) : ℚ) / Nat.card (G.Tan x)

variable [IsLocalRing A] [IsLocalRing B]

variable (φ : A →+* B) (surj : Surjective φ)
  (nil : RingHom.ker φ ≤ _root_.nilradical A) (e : x.map φ = y)

include surj nil in
lemma surjective_map_nil [Smooth G.alg.π] : Surjective (G.map φ e) := by
  intro t
  obtain ⟨s,a,b⟩ := (G.alg.π.smoothAt _).lift_nil surj nil (a := t.val) rfl
    (e.trans t.property.symm)
  exact ⟨⟨s,b⟩, AGp.pt.ext a⟩


variable {ι : Type} [Finite ι]

lemma card_tan_chart
    {z : ι → G.alg.X.Os (0 : G.pt x).val.support}
    (c : G.alg.π.Chart (0 : G.pt x).val.support z) :
    Nat.card (G.Tan x) = Nat.card A ^ Nat.card ι := by
  rw [← Nat.card_fun]
  exact Nat.card_congr ((G.lieTan x).symm.toEquiv.trans
    ((Lie.equiv G x).trans (Equiv.ofBijective _ c.bijective_tangentEval)))

include surj nil in
lemma kernel_chart (z : ι → G.alg.X.Raw)
    (c : G.alg.π.Chart (0 : G.pt y).val.support (fun i => z i _)) :
    Nat.card (G.map φ e).ker = Nat.card (φ.toAddMonoidHom.ker) ^ Nat.card ι := by
  have := IsLocalHom.of_surjective φ surj
  let K := (G.map φ e).ker
  have h (t : K) : t.1.val.map φ = (0 : G.pt y).val :=
    congrArg (fun a : G.pt y => a.val) t.2
  let b := (0 : G.pt x).val
  have hb (i) : φ (b.eval (z i)) = (0 : G.pt y).val.eval (z i) := by
    rw [← Scheme.pt.eval_map, ← val_map φ e, map_zero]
  let g (t : K) (i : ι) : φ.toAddMonoidHom.ker := ⟨t.1.val.eval (z i) - b.eval (z i), by
    change φ _ = 0
    rw [map_sub,hb,← Scheme.pt.eval_map,h,sub_self]⟩

  rw [← Nat.card_fun]
  refine Nat.card_congr (Equiv.ofBijective g ⟨fun t t' ht => ?_, fun v => ?_⟩)
  · apply Subtype.ext
    apply AGp.pt.ext
    refine c.ext_local z (by rw [← Scheme.pt.support_map _ φ,h]) ((h t).trans (h t').symm)
      (t.1.property.trans t'.1.property.symm) ?_
    exact fun i => sub_left_inj.mp (congrArg Subtype.val (congrFun ht i))
  · obtain ⟨s,a,d,r⟩ := c.coord.lift_nil z surj nil rfl
      (e.trans (0 : G.pt y).property.symm) (fun i => (v i).1 + b.eval (z i))
      (fun i => by rw [map_add, show φ (v i) = 0 from (v i).2,zero_add,hb])
    refine ⟨⟨⟨s,d⟩, AGp.pt.ext a⟩, funext (fun i => Subtype.ext ?_)⟩
    change s.eval (z i) - _ = _
    rw [r,add_sub_cancel_right]


private lemma card_kernel {M N : Type} [AddGroup M] [AddGroup N]
    (g : M →+ N) (h : Surjective g) :
    Nat.card M = Nat.card N * Nat.card g.ker := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g h).toEquiv]

include surj nil e in
lemma density_nil [Finite A] [Smooth G.alg.π] :
    G.density x = G.density y := by
  obtain ⟨z,-,c⟩ := (G.alg.π.smoothAt (0 : G.pt y).val.support).exists_chart_raw
  have := IsLocalHom.of_surjective φ surj
  have eq : (0 : G.pt x).val.support = (0 : G.pt y).val.support := by
    rw [← Scheme.pt.support_map _ φ, ← val_map φ e,map_zero]
  have c' : G.alg.π.Chart (0 : G.pt x).val.support (fun i => z i _) := by rwa [eq]
  rw [density,density,G.card_tan_chart c,G.card_tan_chart c',
    card_kernel φ.toAddMonoidHom surj, mul_pow,
    card_kernel _ (G.surjective_map_nil φ surj nil e), G.kernel_chart φ surj nil e z c,
    Nat.cast_mul,Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (pow_ne_zero _ Nat.card_pos.ne'))

end OAI.NumberTheory.Transcendence.AGp
