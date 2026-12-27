module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Roll
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Return

/-!
# Restoring the cutoff after a roll
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat Msg Node Tile

variable {C : Context} {W : WX C} {m : Msg} {ℓ : Nat.Primes}
  {b : m.Bind ℓ} {R : Reel W b} {n : ℕ}

variable [Subsingleton W.α]

namespace Msg

variable {cut : ℝ} (m) (i : W.I) (s : Cut ℝ)

private lemma mul_hom {C : Type*} [Category* C] [Preadditive C]
    {U X Y T : C} (x : U ⟶ X) {f : X ⟶ Y} {g : Y ⟶ X} {z : ℤ}
    {a : X ⟶ T} {b : Y ⟶ T}
    (k : g ≫ a = b) (h : f ≫ g = z • 𝟙 _) :
    (x ≫ f) ≫ b = z • (x ≫ a) := by
  rw [Category.assoc, ← k, ← Category.assoc f, h, Preadditive.zsmul_comp,Category.id_comp,
    Preadditive.comp_zsmul]

private lemma shim (R : Reel W b) (hc : 0 ≤ cut) (t : W.T) :
    ∃ z : ℤ, z ≠ 0 ∧ ∀ y : (m.groove i t s).col R (m.word i cut), Wrote y →
      ∃ x : (m.groove i t s).col R (m.word i 0), Wrote x ∧
        ∀ n r, recd (here n x) r = z • recd (here n y) r := by
  obtain ⟨g,h,-,e⟩ := m.return_cut i s hc t
  refine ⟨m.fare s 0 cut, Int.natCast_ne_zero.mpr (m.fare_pos ..).ne',fun y wy =>
    ⟨_,wy.comp h,fun n r => ?_⟩⟩

  rw [m.hears.trace,m.hears.trace]
  have k : m.cut (m.line i s) i t 0 cut (R.v n) ≫ R.head.out _ _ _ cut r =
      R.head.out _ _ _ 0 r :=
    R.head.cut _ _ (m.hears (t := t)) hc _
  have f : g (R.v n) ≫ m.cut _ _ _ 0 cut (R.v n) = (m.fare s 0 cut : ℤ) • 𝟙 _ := by
    rw [natCast_zsmul]
    exact congrFun e _
  exact mul_hom (y (R.v n)) k f

end Msg

public lemma Reel.RollTo.shim {L K J c} {p : Pace L K J c} {cut : ℝ} {i : W.I} {t}
    (r : R.RollTo i t p cut) (h : 0 ≤ cut) : R.RollTo i t p 0 := by
  obtain ⟨d,z,nz,r⟩ := r
  obtain ⟨w,nw,s⟩ := m.shim i (J+d) R h (t + m.drift i d.val)
  refine ⟨d,w*z,mul_ne_zero nw nz,fun x hx => ?_⟩
  obtain ⟨y,hy,v⟩ := r x hx
  obtain ⟨y',hy',e⟩ := s y hy
  refine ⟨y',hy',fun n B dom => ?_⟩
  have o := v n B dom
  constructor
  · intro r q
    rw [e,o.dom r q,smul_zero]
  · intro r q
    rw [e,map_zsmul,o.short r q,mul_smul]
  · intro u v hu hv cost z r q
    rw [e,map_zsmul,o.depth hu hv cost z r q,smul_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
