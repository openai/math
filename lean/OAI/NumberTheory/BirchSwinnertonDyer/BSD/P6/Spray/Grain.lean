module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Scint.Sends
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Tint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BCoeffs

/-!
# The slant comparison with signed entries

Apply the cone rule to the formal diagonal postcomposed with
both signed actions. If inputs are already signed there is
essentially only one term. Then pass to integral ultralimits.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Plate

namespace BSD.P6.Spray

open Common Sing
open Esis Edge

variable {W : QP ℚ}
variable {A : Type} [CommRing A]

/-- Ordered cup in the square. -/
abbrev boxPair (W : QP ℚ) (x y : W.B here A) :=
  bCup _ A ((ProdCat.fst W W).B here A x) ((ProdCat.snd W W).B here A y)

variable {D t : ℕ} [NeZero D] {U : Scene (W.pt here)} {b : Book D t U}
  (F : Family W b)

private lemma amount_sq (p) : F.lantern.amount p * F.lantern.amount p = 1 := by
  rw [Lantern.amount, mul_mul_mul_comm]
  simp [Family.weight_lantern]

private lemma double_collapses {M : Type} [AddCommGroup M] (x : M) :
    ∑ i, F.lantern.amount i • F.lantern.amount i • x =
      (F.lantern.mass:ℤ)^2 • x := by
  simp only [← mul_smul, amount_sq, one_smul, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod]
  change (F.lantern.mass * F.lantern.mass) • x = _
  rw [sq, ← Nat.cast_mul, natCast_zsmul]

open Scint

/-- Finite discrepancy. Choose the edge **first**, then realize it
in the slant cone. -/
lemma slant_comparison [Finite A] (a d : Scint Vista.qq W A)
    (sa : ∀ g, a.pull (F.turn g) = iscale g.sign a)
    (sd : ∀ g, d.pull (F.turn g) = iscale g.sign d)
    {x} (hx : (a * d).Sends x) :
    ∃ u : F.lantern.C A,
      F.lantern.outC _ u = boxPair W a.betti d.betti ∧
      ∀ σ, (a * d).tw σ • F.lantern.gact _ σ u - u =
        (F.lantern.mass:ℤ)^2 • F.lantern.inC _ (x σ) := by
  let c := a.pull (ProdCat.fst W W) * d.pull (ProdCat.snd W W)
  have h i : (c.pull (F.lantern.fork i)).Sends (fun σ => F.lantern.amount i • x σ) := by
    unfold c
    rw [pull_mul, ← Scint.pull_comp, ← Scint.pull_comp, Lantern.fork, ProdCat.fork_fst,
      ProdCat.fork_snd,
      F.spot_lantern, F.spot_lantern, sa, sd, iscale_mul, mul_iscale, iscale_iscale]
    exact hx.iscale _
  obtain ⟨u, _, hu, eq⟩ := c.canCone _ _ F.lantern.slant_eq_sum _ h
  refine ⟨u, hu.trans ?_, fun σ => ?_⟩
  · unfold c
    rw [betti_mul, betti_pull, betti_pull]
    rfl
  · specialize eq σ
    dsimp only at eq
    rw [double_collapses, map_zsmul, Vista.ga_qq] at eq
    exact eq

/-! ## Passing to the ultralimit -/

variable {p : Nat.Primes} {S : Dia (QP ℚ)}

lemma exists_print (S : Dia (QP ℚ)) (p : Nat.Primes)
    (y : ∀ j : ℕ, (S.pt here).B (ZMod (p.val ^ j))) :
    ∃ x, Tint (S.pt here) p x y :=
  exists_tint_of (Et.ft S _) (fun _ => (Et.ft S _).finite_type _) y

lemma Tint.gact {x y} (h : Tint (S.pt here) p x y) (σ : GalAbs ℚ) :
    Tint (S.pt here) p (S.gact (algebraMap ℚ Qbar) _ σ x)
      (fun j => S.gact (algebraMap ℚ Qbar) _ σ (y j)) :=
  h.map (T := S.pt here)
    (fun A _ _ => S.gact (algebraMap ℚ Qbar) A σ)
    (fun f z => S.extB_gact (algebraMap ℚ Qbar) f σ z)

/-- Tint on an individual variety. -/
abbrev Print (W : QP ℚ) (p : Nat.Primes) (x : W.B here ℤ_[p])
    (y : ∀ j : ℕ, W.B here (ZMod (p.val ^ j))) :=
  Tint ((Dia.of W).pt here) p x y

variable {V : QP ℚ} {x x' : W.B here ℤ_[p]}
variable {y y' : ∀ j : ℕ, W.B here (ZMod (p.val ^ j))}

lemma Print.exists (W : QP ℚ) (p : Nat.Primes)
    (y : ∀ j : ℕ, W.B here (ZMod (p.val ^ j))) :
    ∃ x, Print W p x y :=
  exists_print (.of W) p y

lemma Print.pour (h : Print W p x y)
    (V : QP ℚ) {B : Scene (V.pt here)} {e : V.pt here} {f}
    (w : U.Feeds B t e f) :
    Print V p (w.pour _ x) (fun j => w.pour _ (y j)) :=
  h.map (T := (Dia.of V).pt here) (fun A _ _ => w.pour A)
    (fun f z => (w.pour_bCoeff f.toAddMonoidHom z).symm)

lemma Print.B (h : Print W p x y) (f : V ⟶ W) :
    Print V p (f.B here _ x) (fun j => f.B here _ (y j)) :=
  h.pull ((Dia.ofHom f).pt here)

lemma Print.bCup (h : Print W p x y) (h' : Print W p x' y') :
    Print W p (bCup _ _ x x') (fun j => bCup _ _ (y j) (y' j)) := by
  intro n
  filter_upwards [h n, h' n] with j e e'
  obtain ⟨f, e⟩ := e
  obtain ⟨_, e'⟩ := e'
  refine ⟨f, (bCoeff_bCup _ x x').trans (Eq.trans ?_ (bCoeff_bCup ..).symm)⟩
  exact congrArg₂ (fun u v => Sing.bCup (W.pt here) (ZMod (p.val ^ n)) u v) e e'

lemma Print.box (h : Print W p x y) (h' : Print W p x' y') :
    Print (W ×ᶜ W) p (boxPair W x x') (fun j => boxPair W (y j) (y' j)) :=
  (h.B (ProdCat.fst W W)).bCup (h'.B (ProdCat.snd W W))

/-- Integral discrepancy. No compatibility needed among any of the
auxiliary lifts. -/
theorem limit_slant (l : Lantern W) (c d : ∀ j : ℕ, Scint Vista.qq W (ZMod (p.val ^ j)))
    {τ : GalAbs ℚ → ℤ_[p]} (tw : ∀ j σ,
      PadicInt.toZModPow j (τ σ) = (c j * d j).tw σ)
    {e : ∀ j : ℕ, GalAbs ℚ → W.B here (ZMod (p.val ^ j))}
    (he : ∀ j, ∃ u : l.C (ZMod (p.val ^ j)),
      l.outC _ u = boxPair W (c j).betti (d j).betti ∧
        ∀ σ, (c j * d j).tw σ • l.gact _ σ u - u =
          (l.mass:ℤ)^2 • l.inC _ (e j σ))
    (hc : Print W p x (fun j => (c j).betti))
    (hd : Print W p x' (fun j => (d j).betti))
    {z : GalAbs ℚ → W.B here ℤ_[p]} (hz : ∀ σ, Print W p (z σ) (fun j => e j σ)) :
    ∃ u : l.C ℤ_[p],
      l.outC _ u = boxPair W x x' ∧
      ∀ σ, τ σ • l.gact _ σ u - u =
        (l.mass:ℤ_[p])^2 • l.inC _ (z σ) := by
  choose v outV inV using he
  obtain ⟨u, hu⟩ := exists_print l.slant.cone p v
  refine ⟨u, ?_, fun σ => ?_⟩
  · exact (hu.pull (l.slant.ι.pt here)).unique (Et.ft _ _)
      (hc.box hd) outV
  · have hm : ((↑((l.mass:ℤ)^2)):ℤ_[p]) = (l.mass:ℤ_[p])^2 := by
      push_cast; rfl
    rw [← hm, Int.cast_smul_eq_zsmul]
    refine (((hu.gact σ).smul (τ σ)).sub hu).unique (Et.ft _ _)
      (((hz σ).pull (l.slant.π.pt here)).zsmul _) (fun j => ?_)
    rw [tw]
    exact inV j σ

end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer
