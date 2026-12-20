module
public import OAI.NumberTheory.BSD.RADCOM.C03.Cyl.Saturation
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Subdivision
import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Spec

/-!
# Dressing in local cylinders

Dressing with a specialized cut: adding it as right context
via cylinder sum, on the full lattice of cuts in a reduction.
Preserves lattice operations, commutes with projecting down, scales
charge gaps (also evaluated under suitable hypotheses).

`Dom.spec_cyl`: specialization of sum of cylinders. See
`OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Spec` for the main API on mixed local crosses,
including preimages and the analogous context on the left.
-/

public section
set_option maxHeartbeats 60000
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} (v : W.Place)

/-- Dress arbitrary local cut U with specialization of Y on the right. -/
@[expose] def dress (h : ℝ) (A B : W.C.Ob) (Y : W.G.Cut) (U : W.C.Cut) :=
  (v.red h A).cross (v.red h B) U (v.spec h B Y)

theorem dress_mono (h : ℝ) (A B : W.C.Ob) (Y : W.G.Cut) :
    Monotone (v.dress h A B Y) :=
  fun _ _ h => Ob.cross_mono _ _ h le_rfl

theorem dress_sup (h : ℝ) (A B : W.C.Ob) (Y : W.G.Cut) (U V : W.C.Cut) :
    v.dress h A B Y (U ⊔ V) = v.dress h A B Y U ⊔ v.dress h A B Y V :=
  Ob.cross_sup_left ..

variable [W.Strict]

theorem down_mul_down (h k : ℝ) (A B : W.C.Ob) :
    v.down h k A * v.down h k B = v.down h k (A * B) := by
  rw [down, down, down, reduce_mul_reduce, red_mul_red]

namespace Dom

variable {v} {A B : W.C.Ob} {h k : ℝ} {X Y : W.G.Cut} {U V : W.C.Cut}

theorem cyl (hx : v.Dom A X) (hy : v.Dom B Y) :
    v.Dom (A * B) (W.cyl A B X Y) :=
  hx.cross hy

theorem dress_le (hy : v.Dom B Y) (p : 0 ≤ h) (hu : U ≤ (v.red h A).full) :
    v.dress h A B Y U ≤ (v.red h (A * B)).full := by
  rw [← red_mul_red]
  exact Ob.cross_le_full hu (hy.spec_le p)

theorem down_dress (hy : v.Dom B Y) (p : 0 ≤ k) (le : k ≤ h)
    (hu : U ≤ (v.red h A).full) :
    (v.down h k (A * B)).map (v.dress h A B Y U) =
      v.dress k A B Y ((v.down h k A).map U) := by
  have t := (v.epi_down h k A).map_mul_cross (v.epi_down h k B)
    (by rwa [src_down] : U ≤ _)
    (by rw [src_down]; exact hy.spec_le (p.trans le) : v.spec h B Y ≤ _)
  rw [src_down, src_down, v.tgt_down p le, v.tgt_down p le,
      down_mul_down, hy.down_spec p le] at t
  exact t

theorem eval_dress (hy : v.Dom B Y) (p : 0 ≤ h) (a : W.Bundle A)
    (ℓ : W.C.LocLen) (hl : ℓ.Local (v.red h (A * B)).full)
    (hf : ∀ S ≤ (v.red h A).full, ℓ (S * (v.red h B).full) = ℓ S * W.r B)
    (hs : ∀ S ≤ (v.red h A).full, ℓ (S * v.spec h B Y) = ℓ S * len Y)
    (hu : U ≤ (v.red h A).full) :
    ℓ (v.dress h A B Y U) =
      ℓ U * (W.r B - len Y) + ℓ (v.red h A).full * len Y := by
  have hlocal := hl.of_le (hy.dress_le p hu)
  unfold dress Ob.cross at hlocal ⊢
  obtain ⟨h1, h2⟩ := ℓ.local_sup_iff.mp hlocal
  rw [eq_sub_of_add_eq' (ℓ.val h1 h2), hy.exchange' p a hu,
      hf _ hu, hs _ le_rfl, hs _ hu]
  ring

theorem charge_dress (hy : v.Dom B Y) (p : 0 ≤ h) (a : W.Bundle A)
    (hu : U ≤ (v.red h A).full) :
    W.charge (v.dress h A B Y U) =
      W.charge U * (W.r B - len Y) + W.charge (v.red h A).full * len Y :=
  hy.eval_dress p a W.charge.loc
    (Charge.loc_local.mpr (v.tor_red p _).strict)
    (by
      intro S hs
      rw [← v.spec_full p hy.bundle]
      exact (hy.bundle.dom_full v).charge_mul' p a hs)
    (fun _ hs => hy.charge_mul' p a hs) hu

theorem dress_inf (hy : v.Dom B Y) (p : 0 ≤ h) (a : W.Bundle A)
    (hu : U ≤ (v.red h A).full) (hv : V ≤ (v.red h A).full) :
    v.dress h A B Y (U ⊓ V) = v.dress h A B Y U ⊓ v.dress h A B Y V :=
  hy.cross_inf' p a hu hv

theorem gap_dress (hy : v.Dom B Y) (p : 0 ≤ h) (a : W.Bundle A)
    (hu : U ≤ (v.red h A).full) (hv : V ≤ (v.red h A).full) :
    W.charge.gap (v.dress h A B Y U) (v.dress h A B Y V) =
      W.charge.gap U V * (W.r B - len Y) :=
  (hy.gap_cross' p a hu hv).trans (mul_comm ..)

theorem dress_spec (hx : v.Dom A X) (p : 0 ≤ h) (hy : v.Dom B Y) :
    v.dress h A B Y (v.spec h A X) =
      v.spec h (A * B) (W.cyl A B X Y) :=
  (hx.spec_cross p hy).symm

theorem spec_cyl (hx : v.Dom A X) (p : 0 ≤ h) (hy : v.Dom B Y) :
    v.spec h (A * B) (W.cyl A B X Y) =
      (v.red h A).cross (v.red h B) (v.spec h A X) (v.spec h B Y) :=
  (hx.dress_spec p hy).symm

end Dom

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
