module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice.Shoal
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Turning a tide

Pointwise shift on evaluated bands implies a roll of waves.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite Category Subobject
namespace BSD.P4.Shore

open Sound SharedCat Adic Wide Local

variable {R : P2.Realization}

abbrev beachBand (X : Shore R) (p : Nat.Primes) (c : ℝ) (n : ℕᵒᵖ) :=
  ((X.test p n).X c).band (.finite p)

structure Blow (X : Shore R) (p : Nat.Primes) where
  act (k : ℕ) (c : ℝ) (n : ℕᵒᵖ) : X.beachBand p c n ⟶ X.beachBand p c n
  iso (k c n) : IsIso (act k c n)
  zero (c n) : act 0 c n = 𝟙 _
  add (k l c n) : act (k+l) c n = act k c n ≫ act l c n
  lift (k n) {c d : ℝ} (h : c ≤ d) :
    ((X.test p n).inc h).localMap (.finite p) ≫ act k d n =
      act k c n ≫ ((X.test p n).inc h).localMap (.finite p)
  red (k c) {n m} (f : n ⟶ m) :
    (X.rinse p c f).localMap (.finite p) ≫ act k c m =
      act k c n ≫ (X.rinse p c f).localMap (.finite p)
  gain (k c n t) : (act k c n).Allows t (t + (k : ℝ) / (p : ℕ) * Real.log (p : ℕ))
  loss (k c n t) :
    letI := iso k c n
    (inv (act k c n)).Allows (t + k * Real.log (p : ℕ)) t
  height : ℕ
  descent (q n) :
    ∃ f : X.beachBand p (grid p (q+1)) n ⟶ X.beachBand p (grid p q) n,
      (∀ t, f.Allows t t) ∧
      f ≫ ((X.test p n).inc ((grid_strictMono p).monotone (Nat.le_succ q))).localMap (.finite p) =
        iter (act ((p : ℕ)^(q+1)) _ n - (p : ℕ) • 𝟙 _) height

namespace Blow

attribute [instance] iso

variable {X : Shore R} {p : Nat.Primes} (b : X.Blow p)

open Band.Hom (mapL mapL_comp mapL_id mapL_sub mapL_depth)

private def stream (k : ℕ) :
    X.waveNet p (.finite p) ⟶ X.waveNet p (.finite p) where
  app c := {
    app n := (b.act k c n).mapL
    naturality _ _ f := by
      change mapL ((X.rinse p c f).localMap _) ≫ _ = _ ≫ mapL _
      rw [← mapL_comp, ← mapL_comp, b.red]
      rfl
  }
  naturality c d f := NatTrans.ext <| funext fun n => by
    change mapL (((X.test p n).inc (leOfHom f)).localMap _) ≫ (b.act k d n).mapL =
      (b.act k c n).mapL ≫ mapL _
    rw [← mapL_comp, ← mapL_comp, b.lift]
    rfl

private def rotor (k : ℕ) :
    X.wave p (.finite p) ⟶ X.wave p (.finite p) :=
  poolMap (b.stream k)

@[reassoc] private lemma waveι_rotor (k c n) :
    (X.waveι p (.finite p) c).app n ≫ (b.rotor k).app n =
      (b.act k c n).mapL ≫ (X.waveι p (.finite p) c).app n :=
  pool_map (b.stream k) c n

private lemma poolMap_iso {C : Type*} [Category* C] [HasColimitsOfSize.{0,0} C] {X Y : Net C}
    (f : X ⟶ Y) (n) (h : ∀ c i, IsIso ((f.app c).app i)) :
    IsIso ((poolMap f).app n) := by
  have : ∀ c, IsIso (f.app c) := fun c => NatIso.isIso_of_isIso_app _
  have : IsIso f := NatIso.isIso_of_isIso_app _
  refine ⟨(poolMap (inv f)).app n, pool_ext X (fun c => ?_), pool_ext Y (fun c => ?_)⟩
  · rw [pool_map_assoc, pool_map]
    simp
  · rw [pool_map_assoc, pool_map]
    simp

private lemma rotor_iso (k n) : IsIso ((b.rotor k).app n) := by
  apply poolMap_iso
  intro c n
  change IsIso ((Band.laurent _).map (b.act k c n))
  infer_instance

private lemma mapL_iter {B : Band R.sat.RAb} (f : B ⟶ B) (k) :
    (iter f k).mapL = iter f.mapL k :=
  map_iter (Band.laurent _) f k

def roll : Splice.Roll p (X.shingle p (.finite p)) where
  x := b.rotor
  x_zero n := X.wave_ext p fun c => by rw [waveι_rotor, b.zero, mapL_id, id_comp, comp_id]
  x_add k l n := X.wave_ext p fun c => by
    rw [waveι_rotor, b.add, mapL_comp, assoc, waveι_rotor_assoc, waveι_rotor]
  x_iso := b.rotor_iso
  push_x_le k n c t := by
    rw [shingle, shingle, ← push_comp, waveι_rotor, push_comp]
    exact push_mono _ (push_le_iff_le_pull.mpr (mapL_depth _ (b.gain k c n t)))
  le_push_x k n c t := by
    rw [shingle, shingle, ← push_comp, waveι_rotor, push_comp]
    apply push_mono
    have h := push_mono (b.act k c n).mapL (push_le_iff_le_pull.mpr (mapL_depth _ (b.loss k c n t)))
    rw [← push_comp, ← mapL_comp, IsIso.inv_hom_id, mapL_id, push_id] at h
    exact h
  height := b.height
  step q n t := by
    obtain ⟨f, hf, h⟩ := b.descent q n
    rw [MapsTo, shingle, shingle, ← push_comp]
    have e :
        (X.waveι p (.finite p) (grid p (q+1))).app n ≫
          iter ((b.rotor ((p : ℕ)^(q+1))).app n - (p : ℕ) • 𝟙 _) b.height =
        f.mapL ≫ (X.waveι p (.finite p) (grid p q)).app n := by
      rw [← X.waveι_comm p _ n ((grid_strictMono p).monotone (Nat.le_succ q)),
        ← assoc, ← mapL_comp, h, mapL_iter]
      symm
      apply iter_sq
      rw [mapL_sub, Preadditive.comp_sub, Preadditive.sub_comp,
        waveι_rotor]
      have sm (B : Band R.sat.RAb) :
          mapL ((p : ℕ) • 𝟙 B) = (p : ℕ) • mapL (𝟙 B) :=
        (Band.laurent _).map_nsmul ..
      rw [sm, mapL_id, Preadditive.comp_nsmul, Preadditive.nsmul_comp, id_comp, comp_id]
    rw [e, push_comp]
    exact push_mono _ (push_le_iff_le_pull.mpr (mapL_depth _ (hf t)))

lemma roll_height : b.roll.height = b.height := by rfl

@[reassoc] lemma waveι_roll (k c n) :
    (X.waveι p (.finite p) c).app n ≫ (b.roll.x k).app n =
      (b.act k c n).mapL ≫ (X.waveι p (.finite p) c).app n :=
  b.waveι_rotor k c n

end Blow
end BSD.P4.Shore

end OAI.NumberTheory.BirchSwinnertonDyer
