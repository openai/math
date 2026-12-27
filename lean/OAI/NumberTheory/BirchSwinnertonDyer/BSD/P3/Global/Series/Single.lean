module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Bank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Tools
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Route
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Series.Double
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Factor.Exists
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Factor.Last


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global.Series

open SharedCat Filter SharedCat.FM
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C] {t : Stats C}
variable {S : Series σ} {a : Block I} {W : RObj R C}
variable {i m : ℤ}

local notation "A₀" => Act.full σ W

open Factor

lemma below_zero (pos : S.Positive) (hi : i < 0) : IsZero (S.hw W a i) := by
  rw [FM.isZero_iff]
  intro y
  obtain ⟨x,hx⟩ := exists_repr (S.onW a W) i y
  have : x = 0 := low (hi.trans_le (pos a)) x
  rw [this] at hx
  exact hx.zero_iff.mpr (isBoundary_zero ..)

private lemma test_bottom (pos : S.Positive) (s : t.Solid W.X) {i : ℤ} (hi : i ≤ 0)
    (hi' : t.e.Finite (S.piece a A₀ i)) : IsZero (S.piece a A₀ i) := by
  let π := (S.bd a A₀ i).gradeπ (S.cyc a A₀ i)
  let f := (S.cyc a A₀ i).arrow
  have h : f = 0 := by
    refine s.power.kill hi' π f fun x hx => ?_
    obtain ⟨z,hz⟩ := (mem_imageSubobject ..).mp ((grade_zero ..).mp hx)
    rw [low ((show i-1<0 by omega).trans_le (pos a)) z, map_zero] at hz
    exact hz.symm
  rw [FM.isZero_iff]
  intro y
  obtain ⟨x,rfl⟩ := surjective_ap π y
  rw [show x = 0 from injective_ap f (by rw [map_zero,h,ap_zero]), map_zero]

theorem bottom_zero (pos : S.Positive) (s : t.Solid W.X)
    (rank : t.r (S.hw W a 0) = 0) : IsZero (S.hw W a 0) := by
  let e := (S.piece_iso (Act.valid_full σ W a.s) 0).some
  exact (test_bottom pos s (le_refl 0) ((t.small rank).mono e.hom)).of_iso e.symm

variable [Uncountable I] [S.Bond C]

lemma inner_exact (rank : t.r (S.hw W a i) = 0)
    (van : ∃ b h, ∀ j, IsZero (S.double W a b h i j)) :
    S.Exact t.e (S.inner W a i) := by
  obtain ⟨b,h,w⟩ := van
  refine ⟨(S.residual W a h i).empty,
    (t.small rank).mono (S.piece_iso (Act.valid_full σ W a.s) i).some.hom, fun j => ?_⟩
  exact t.e.ext.len_of_isZero ((w j).of_iso (S.doubleIso W a b h i j).symm)

lemma inner_exact_of_zero (h : IsZero (S.hw W a i)) :
    S.Exact t.e (S.inner W a i) :=
  S.exact_of_zero t.e (S.residual W a (by simp) i)
    (t.e.ext.len_of_isZero (h.of_iso (S.piece_iso (Act.valid_full σ W a.s) i).some))

theorem single {d} (bounds : S.Bounds d m) (p : PathSpine I (chainLength d m))
    (pos : S.Positive) (tor : t.HasTorsion) (s : t.Solid W.X)
    (rank : ∀ i, 0 ≤ i → i ≤ m → t.r (S.hw W (p.v 0) i) = 0)
    (van : ∀ i, 0 ≤ i → i ≤ m → ¬ IsZero (S.hw W (p.v 0) i) →
      ∃ c h, ∀ j, IsZero (S.double W (p.v 0) c h i j)) :
    (S.comparison p).H W m = 0 := by
  obtain ⟨P,rfl⟩ := p.complete
  let a := P.v 0
  let T := S.comparison P.toPathSpine
  have good : ∀ i ≤ m, S.Exact t.e (S.inner W a i) := by
    intro i hi
    by_cases w : IsZero (S.hw W a i)
    · exact inner_exact_of_zero w
    have l : 0 ≤ i := le_of_not_gt fun l => w (below_zero pos l)
    exact inner_exact (rank i l hi) (van i l hi w)
  obtain ⟨N⟩ := factor pos bounds P
  refine ap_ext fun y => ?_
  rw [ap_zero]
  obtain ⟨x,hx⟩ := exists_repr (S.onW a W) m y
  refine (hx.map (T.run W)).zero_iff.mpr ?_
  rw [isBoundary_iff _ (m-1) m (by simp)]
  exact N.detect W tor s good x (hx.isCycle (m+1))

theorem criterion (pos : S.Positive) (routes : S.Routes W)
    (tor : t.HasTorsion) (s : t.Solid W.X)
    (generic : ∃ a, ∀ i, t.r (S.hw W a i) = 0)
    (van : ∀ a i, ∃ b h, ∀ j, IsZero (S.double W a b h i j))
    (c : Block I) (m : ℤ) : IsZero (S.hw W c m) := by
  obtain ⟨d,h⟩ := generic
  let link (a b i) := (S.cohFull W a i).symm ≪≫ S.cohFull W b i
  have r (a i) : t.r (S.hw W a i) = 0 := (t.r.iso (link a d i)).trans (h i)
  rcases lt_trichotomy m 0 with lo | rfl | hi
  · exact below_zero pos lo
  · exact bottom_zero pos s (r _ _)
  obtain ⟨δ,bounds,p,mono⟩ := routes m hi
  have zero := single bounds p pos tor s (fun _ _ _ => r _ _) (fun i _ _ _ => van _ i)
  refine IsZero.of_iso ?_ (link c (p.v 0) m)
  rw [FM.isZero_iff]
  exact fun x => injective_ap ((S.comparison p).H W m) (by rw [map_zero, zero, ap_zero])

end BSD.P3.Global.Series

end OAI.NumberTheory.BirchSwinnertonDyer
