module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.Edges
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.Grace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Vial.Reflect

/-! # From pointwise to Cross -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle

open _root_.CategoryTheory CategoryTheory Common Plate Filter
open scoped Analytic

set_option autoImplicit false

open Cross Pin AlgebraicGeometry _root_.Topology Topology Hodge Function Drop Modular.Geo Sing

variable {p : Nat.Primes}
local notation "K" => PadicAlgCl p
local notation "C" => Cp p
local notation "ι" => algebraMap K C

open Vista (qq)

variable {s : Intake qq (noK p)} {Y : QP ℚ} {E : EC ℚ}

private lemma leaf_C (x : E.pt (iceK p)) (t) :
    leaf E _ (E.space.tangentMap ι rfl rfl t) = ι (leaf E x t) := by
  rw [leaf,leaf]
  erw [E.tangentLie_map x ι rfl rfl]
  exact E.lieBasisBC_repr_lieMap ..

variable {f : Y ⟶ E.qp} {z : Sheet p Y qq.emb} {r : RatForm Y}

lemma voices
    (plain : ∀ x, s.snow ((ratPlace p).prolong x) = qbarComplex x)
    (whole : Whole z) (dy : Y.Dim 1)
    (hf : Fork qq.emb f)
    {w : qq.pt Y → ℤ_[p]} {c : K}
    (hc : Decants z hf w c) :
    ∃ m, Dye m w ∧ Voices s (vein z) f m c := by
  obtain ⟨m,e,sp,pour⟩ := hc
  have color : Vial.Bur.Colorless s.ρ := RingHom.ext plain
  let u : Stack p qq.emb Y := fun n => (m n).mark
  have h : Dye u w := ⟨fun n => (m n).deg, fun n => (m n).at_pt⟩
  refine ⟨u,h,fun g => Vial.stream _ (e g),?_,?_⟩
  · filter_upwards [pour] with g hg
    exact s.bank_pour dy E.qp_dim (map_zero (E.map _ _)) hf
      ((flows whole g).cup h.flows) (Vial.flows_stream _ _) ((level whole g).cup h.zero) hg
  · have t : Strain (fun g => Vial.shadow E (base p) (Vial.j E _ (e g))) c :=
      let ⟨b,h⟩ := sp
      ⟨b,h.mono fun g hz => by rw [← ell_iota] at hz; exact hz⟩
    intro x u
    rw [mul_comm]
    refine (t.mul _).congr (.of_forall fun g => ?_)
    dsimp only
    rw [Intake.drip_def,Vial.tap_stream s color,← leaf_C,mul_comm]
    rfl

lemma Contains.endow
    (R : Contains s (vein z) r)
    (plain : ∀ x, s.snow ((ratPlace p).prolong x) = qbarComplex x)
    (whole : Whole z)
    (dy : Y.Dim 1)
    (fin : IsFinite r.j.hom.scheme.left)
    (b : ∀ᶠ x : qq.pt Y in cofinite, val r.b x ≠ 0)
    {ω : (Y.space.scene qq.emb).Form}
    (smooth : SmoothOne _ ω)
    (match_ : ∀ᶠ x : qq.pt Y in cofinite, ∀ t, Blade.read (ω x) t = r.eval x t)
    (h : Fork qq.emb f)
    (j : Warp p) (y : E.cofShape → ℤ) :
    Endow j z h y (fun W => (Y.space.scene qq.emb).integral
      ((W • ω) * (Y.space.scene qq.emb).pull (E.space.scene qq.emb).toStage
        (f.hom.app qq.emb) (E.flageta qq.emb y))) := by
  intro w _ inv d hd σ W lc compat
  obtain ⟨m,hm,sp⟩ := voices plain whole dy h hd
  exact (mul_comm ..).trans
    (R.pair (flows whole) plain dy fin b smooth match_ h hm sp inv j σ lc compat y).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle
