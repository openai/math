module

public import OAI.NumberTheory.Langlands.EN.Socket.Scan
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Radial

/-!
# Meter laws in the cells

Sees and Pulls are the two convenient ways to test a categorical
push. Also express the Glass laws as equalities, so a fit profile
can be loaded as a predicate in the cell.
-/

open OAI.NumberTheory.Langlands.WeightMonodromy

attribute [local instance] MT.Bank.Radial.control MT.Bank.Radial.split

public section

namespace OAI.NumberTheory.Langlands

namespace WeightMonodromy.MT

open EN Analysis.Langlands.Square

variable {G : Geo finiteKit} [Env] [Control G] [Split G] {A D : AL}

theorem pulls_iff (x : Em G A) (y : Em G D) (f : ALab.Hom A D) :
    Pulls x y f ↔ y.inverse f 0 = x := by
  constructor
  · intro h
    apply eq_of_forall_ge_iff
    intro z
    rw [Em.inverse_le]
    exact (h z.state id).symm
  · rintro rfl X z v
    exact Em.emit_inverse_iff _ _ _ _ _

theorem Pulls.inverse {x : Em G A} {y : Em G D} {f : ALab.Hom A D}
    (h : Pulls x y f) : y.inverse f 0 = x :=
  (pulls_iff _ _ _).mp h

namespace Glass

variable {B : Bank} [B.Radial] {k : ℕ} {fit : Image → Prop} {W : Image → Em B.geo A}

omit [Env] [B.Radial] in
theorem nonneg' (L : Glass B k fit W) {f} (hf : fit f) : 0 ≤ W f :=
  (Em.c_zero ..).symm.le.trans (L.nonneg hf)

omit [Env] [B.Radial] in
theorem congr (L : Glass B k fit W) {f g} (hf : fit f) (hg : fit g) (e : f =ᵐ[rays] g) :
    W f = W g :=
  le_antisymm (L.mono hf hg e.le) (L.mono hg hf e.symm.le)

theorem inf_eq (L : Glass B k fit W) {f g}
    (hf : fit f) (hg : fit g) (hs : fit (f ⊔ g)) :
    W (f ⊓ g) = W f ⊓ W g :=
  eq_of_forall_le_iff fun _ => (L.inf hf hg hs _).trans le_inf_iff.symm

theorem sup_eq (L : Glass B k fit W) {f g}
    (hf : fit f) (hg : fit g) (hs : fit (f ⊔ g)) :
    W (f ⊔ g) = W f ⊔ W g :=
  eq_of_forall_ge_iff fun _ => (L.sup hf hg hs _).trans sup_le_iff.symm

theorem shade_eq (L : Glass B k fit W) {f q}
    (hf : fit f) (hq : Reg q) (hq' : ∀ᵐ a ∂ω, 0 ≤ q a) :
    W (fun x => min (f x) (q x.1)) = W f ⊓ B.shade A q :=
  eq_of_forall_le_iff fun _ => (L.shade hf hq hq' _).trans le_inf_iff.symm

theorem peel_eq (L : Glass B k fit W) {f t} (hf : fit f) (ht : 0 ≤ t) :
    W (peel t f) = shift (W f) (-t) ⊔ 0 := by
  apply eq_of_forall_ge_iff
  intro z
  rw [sup_le_iff, and_comm, ← Em.c_zero]
  change _ ↔ _ ∧ (W f).translate (-t) ≤ _
  rw [← Em.translate_le_translate t (x := (W f).translate _), Em.translate_translate,
    neg_add_cancel, Em.translate_zero]
  exact L.peel_iff hf ht z.state id

variable {m : Mode} {w b : ℝ}

theorem le_c (L : Glass B k (Fits m w b) W) {f t}
    (hf : Fits m w b f) (ht : 0 ≤ t) (htop : TopLE f t) :
    W f ≤ Em.c B.geo A t := by
  have h := L.shade_eq hf (reg_const t) (Filter.Eventually.of_forall fun _ => ht)
  have e : f =ᵐ[rays] fun x => min (f x) t :=
    htop.mono fun _ hi => (min_eq_left hi).symm
  rwa [Bank.Radial.shade_const, ← L.congr hf (hf.congr e) e, eq_comm, inf_eq_left] at h

end Glass
end WeightMonodromy.MT

namespace EN.Socket

open MT

variable {G : Geo finiteKit} (S : Socket G) [Env] [Control G] [Split G]
variable (h : ℝ) {T U : Type} [Finite T] [Finite U] [AddCommGroup T] [AddCommGroup U]

theorem sees_scan (f : T →+ U) (u v) :
    Sees (S.scan h U u) (S.scan h T v).state f ↔
      (S.castAt h f).push u ≤ v :=
  (S.test_cast h f u v).symm

theorem pulls_scan (f : T →+ U) (u v) :
    Pulls (S.scan h T v) (S.scan h U u) f ↔
      (S.castAt h f).push u = v := by
  rw [← (S.scan_injective h T).eq_iff, scan_push]
  exact pulls_iff (S.scan h T v) (S.scan h U u) ⟨f, trivial⟩

end EN.Socket

end OAI.NumberTheory.Langlands
