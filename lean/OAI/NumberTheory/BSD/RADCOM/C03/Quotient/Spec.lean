module
public import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Cost

/-!
# Specialized quotient cuts

Tensoring specialized quotients preserves preimages; the mixed
cross rules require one specialized factor but allow an arbitrary
local cut in the other.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Strict] {v : W.Place} {h : ℝ}
  {A B D : W.C.Ob} {U V U' V' : W.C.Cut} {X Y : W.G.Cut}

namespace Dom

lemma cross (a : v.Dom A X) (b : v.Dom B Y) :
    v.Dom (A*B) (W.cyl A B X Y) :=
  (a.mul (b.bundle.dom_full v)).sup ((a.bundle.dom_full v).mul b)

lemma codim_spec (a : v.Dom A X) (p : 0 ≤ h) :
    W.charge.codim (v.red h A) (v.spec h A X) =
      v.weight * h * (W.η.ob A).codim X := by
  change W.d (v.red h A) - _ = _
  rw [v.d_red p a.bundle, a.charge_spec p, Ob.codim, mul_sub]
  rfl

lemma codim_cross (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) :
    W.charge.codim (v.red h A * v.red h B)
        ((v.red h A).cross (v.red h B) (v.spec h A X) U) =
      (W.η.ob A).codim X * W.charge.codim (v.red h B) U := by
  have hr {U} (hu : U ≤ (v.red h B).full) :
      W.charge ((v.red h A).full * U) = (W.η.ob A).rk * W.charge U := by
    have e := (a.bundle.dom_full v).charge_mul p b hu
    rwa [v.spec_full p a.bundle] at e
  rw [Charge.codim, Charge.obj, Ob.full_mul, hr le_rfl, Ob.cross,
    show ∀ s t, W.charge (s ⊔ t) = W.charge s + W.charge t - W.charge (s ⊓ t) from
      fun s t => by rw [← W.charge.val]; ring,
    a.exchange p b u, a.charge_mul p b le_rfl, hr u,
    a.charge_mul p b u, Ob.codim, Charge.codim, Charge.obj]
  ring

lemma codim_cross' (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) :
    W.charge.codim (v.red h B * v.red h A)
        ((v.red h B).cross (v.red h A) U (v.spec h A X)) =
      W.charge.codim (v.red h B) U * (W.η.ob A).codim X := by
  rw [mul_comm _ ((W.η.ob A).codim X), ← a.codim_cross p b u,
      ← Ob.map_swap_cross u (a.spec_le p)]
  rw [Charge.codim, Charge.codim, W.charge.map_mono_arr (Ob.mono_swap ..)]
  · change W.d _ - _ = W.d _ - _
    rw [W.d_mul_comm]
  · rw [Ob.src_swap]
    exact Ob.cross_le_full u (a.spec_le p)

omit [W.Strict] in
private lemma eq_of_codim (t : W.Tor A)
    (hu : U ≤ A.full) (hVU : V ≤ U)
    (e : W.charge.codim A U = W.charge.codim A V) :
    U = V := by
  rcases hVU.eq_or_lt with h|h
  · exact h.symm
  exact ((t.strict (hVU.trans hu) hu h).ne (sub_right_inj.mp e).symm).elim

lemma spec_cross (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom B Y) :
    v.spec h (A * B) (W.cyl A B X Y) =
      (v.red h A).cross (v.red h B) (v.spec h A X) (v.spec h B Y) := by
  apply eq_of_codim (v.tor_red p _) ((a.cross b).spec_le p)
  · rw [Ob.cross, ← a.spec_mul_red_full p b.bundle,
      ← b.spec_red_full_mul p a.bundle]
    exact (a.mul (b.bundle.dom_full v)).le_spec_sup p ((a.bundle.dom_full v).mul b)
  · rw [(a.cross b).codim_spec p, ← v.red_mul_red h A B,
      a.codim_cross p b.bundle (b.spec_le p), b.codim_spec p,
      W.η.ob_mulT, cyl, Ob.codim_cross a.le b.le]
    ring

omit [W.Strict] in
private lemma gap_of_codim {φ : W.C.Cut → W.C.Cut} {r : ℝ}
    (cd : ∀ ⦃X⦄, X ≤ A.full → W.charge.codim B (φ X) = r * W.charge.codim A X)
    (add : ∀ X Y, φ (X ⊔ Y) = φ X ⊔ φ Y)
    (u : U ≤ A.full) (v : V ≤ A.full) :
    W.charge.gap (φ U) (φ V) = r * W.charge.gap U V := by
  have h := cd (sup_le v u)
  rw [add, W.charge.codim_sup, cd v, W.charge.codim_sup, mul_sub] at h
  exact sub_right_inj.mp h

omit [W.Strict] in
private lemma inf_of_codim {φ : W.C.Cut → W.C.Cut} {r : ℝ}
    (t : W.Tor B)
    (cd : ∀ ⦃X⦄, X ≤ A.full → W.charge.codim B (φ X) = r * W.charge.codim A X)
    (full : ∀ ⦃X⦄, X ≤ A.full → φ X ≤ B.full)
    (mono : Monotone φ) (add : ∀ X Y, φ (X ⊔ Y) = φ X ⊔ φ Y)
    (u : U ≤ A.full) (v : V ≤ A.full) :
    φ (U ⊓ V) = φ U ⊓ φ V := by
  refine (eq_of_codim t (inf_le_left.trans (full u))
    (le_inf (mono inf_le_left) (mono inf_le_right)) ?_).symm
  apply add_right_cancel (b := W.charge.codim B (φ U ⊔ φ V))
  rw [W.charge.codim_val, ← add, cd u, cd v, cd (sup_le u v),
    cd (inf_le_left.trans u), ← mul_add, ← mul_add, W.charge.codim_val]

lemma gap_cross (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) (u' : U' ≤ (v.red h B).full) :
    W.charge.gap
        ((v.red h A).cross (v.red h B) (v.spec h A X) U)
        ((v.red h A).cross (v.red h B) (v.spec h A X) U') =
      (W.η.ob A).codim X * W.charge.gap U U' :=
  gap_of_codim (φ := (v.red h A).cross (v.red h B) (v.spec h A X))
    (fun _ u => a.codim_cross p b u) (fun _ _ => Ob.cross_sup_right ..) u u'

lemma gap_cross' (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) (u' : U' ≤ (v.red h B).full) :
    W.charge.gap
        ((v.red h B).cross (v.red h A) U (v.spec h A X))
        ((v.red h B).cross (v.red h A) U' (v.spec h A X)) =
      (W.η.ob A).codim X * W.charge.gap U U' :=
  gap_of_codim (φ := (fun U => (v.red h B).cross (v.red h A) U (v.spec h A X)))
    (fun _ u => (a.codim_cross' p b u).trans (mul_comm ..)) (fun _ _ => Ob.cross_sup_left ..) u u'

lemma cross_inf (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) (u' : U' ≤ (v.red h B).full) :
    (v.red h A).cross (v.red h B) (v.spec h A X) (U ⊓ U') =
      (v.red h A).cross (v.red h B) (v.spec h A X) U ⊓
      (v.red h A).cross (v.red h B) (v.spec h A X) U' :=
  inf_of_codim (φ := (v.red h A).cross (v.red h B) (v.spec h A X))
    ((v.tor_red p _).mul_right _) (fun _ u => a.codim_cross p b u)
    (fun _ u => Ob.cross_le_full (a.spec_le p) u)
    (fun _ _ h => Ob.cross_mono _ _ le_rfl h)
    (fun _ _ => Ob.cross_sup_right ..) u u'

lemma cross_inf' (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) (u' : U' ≤ (v.red h B).full) :
    (v.red h B).cross (v.red h A) (U ⊓ U') (v.spec h A X) =
      (v.red h B).cross (v.red h A) U (v.spec h A X) ⊓
      (v.red h B).cross (v.red h A) U' (v.spec h A X) :=
  inf_of_codim (φ := (fun U => (v.red h B).cross (v.red h A) U (v.spec h A X)))
    ((v.tor_red p _).mul_right _) (fun _ u => (a.codim_cross' p b u).trans (mul_comm ..))
    (fun _ u => Ob.cross_le_full u (a.spec_le p))
    (fun _ _ h => Ob.cross_mono _ _ h le_rfl)
    (fun _ _ => Ob.cross_sup_left ..) u u'

private lemma sup_insert_left {L : Type*} [SemilatticeSup L] (x y z : L) :
    x ⊔ (y ⊔ z) = (y ⊔ x) ⊔ (y ⊔ z) := by
  rw [sup_comm y x, sup_assoc x, ← sup_assoc y y, sup_idem]

private lemma sup_insert_right {L : Type*} [SemilatticeSup L] (x y z : L) :
    x ⊔ (z ⊔ y) = (x ⊔ y) ⊔ (z ⊔ y) := by
  rw [sup_comm z y, sup_comm x y]
  exact sup_insert_left x y z

lemma comap_cross (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B) (d : W.Bundle D)
    {f} (hf : f :ₒ v.red h B ⟶ v.red h D) (u : U ≤ (v.red h D).full) :
    ((v.red h A).id * f).comap
      ((v.red h A).cross (v.red h D) (v.spec h A X) U) =
      (v.red h A).cross (v.red h B) (v.spec h A X) (f.comap U) := by
  have src : ((v.red h A).id * f).src = (v.red h A) * (v.red h B) := by
    rw [Arr.src_mul, hf.src, Ob.src_id]
  have hu : f.comap U ≤ (v.red h B).full := hf.src ▸ f.comap_le_full U
  have hi : f.im ≤ (v.red h D).full := hf.tgt ▸ f.im_le_full
  apply eq_of_codim ((v.tor_red p _).mul_right _)
  · rw [← src]
    exact Arr.comap_le_full ..
  · simpa only [hf.src, hf.tgt, Ob.src_id, Ob.tgt_id, Ob.comap_id,
      inf_of_le_left (a.spec_le p)] using
      Arr.cross_le_comap_mul (v.red h A).id f (v.spec h A X) U
  rw [a.codim_cross p b hu,
    show W.charge.codim (v.red h B) (f.comap U) = W.charge.gap f.im U by
      rw [← hf.src, Charge.codim_comap],
    ← src, Charge.codim_comap, Arr.im_mul, Ob.im_id,
    ← a.gap_cross p d hi u, Charge.gap_eq_sup, Charge.gap_eq_sup,
    Ob.cross, Ob.cross]
  congr 2
  exact sup_insert_left ..

lemma comap_cross' (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B) (d : W.Bundle D)
    {f} (hf : f :ₒ v.red h B ⟶ v.red h D) (u : U ≤ (v.red h D).full) :
    (f * (v.red h A).id).comap
      ((v.red h D).cross (v.red h A) U (v.spec h A X)) =
      (v.red h B).cross (v.red h A) (f.comap U) (v.spec h A X) := by
  have src : (f * (v.red h A).id).src = (v.red h B) * (v.red h A) := by
    rw [Arr.src_mul, hf.src, Ob.src_id]
  have hu : f.comap U ≤ (v.red h B).full := hf.src ▸ f.comap_le_full U
  have hi : f.im ≤ (v.red h D).full := hf.tgt ▸ f.im_le_full
  apply eq_of_codim ((v.tor_red p _).mul_right _)
  · rw [← src]
    exact Arr.comap_le_full ..
  · simpa only [hf.src, hf.tgt, Ob.src_id, Ob.tgt_id, Ob.comap_id,
      inf_of_le_left (a.spec_le p)] using
      Arr.cross_le_comap_mul f (v.red h A).id U (v.spec h A X)
  rw [a.codim_cross' p b hu, mul_comm,
    show W.charge.codim (v.red h B) (f.comap U) = W.charge.gap f.im U by
      rw [← hf.src, Charge.codim_comap],
    ← src, Charge.codim_comap, Arr.im_mul, Ob.im_id,
    ← a.gap_cross' p d hi u, Charge.gap_eq_sup, Charge.gap_eq_sup,
    Ob.cross, Ob.cross]
  congr 2
  exact sup_insert_right ..

end Dom
end OAI.NumberTheory.BSD.RADCOM.Coh.Place
