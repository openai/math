module

public import OAI.Logic.Langlands.Mix.Weights
public import OAI.NumberTheory.Langlands.CoreBasic
public import OAI.NumberTheory.Langlands.PiAbel
public import OAI.CategoryTheory.Langlands.PiQLinear
public import OAI.NumberTheory.Langlands.Length.LengthPrecomp
public import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.DepthCuts

@[expose] public section

noncomputable section

namespace OAI.Logic.Langlands.Mix

open NumberTheory.Langlands

open scoped Ac
open Depths _root_.MeasureTheory

variable {J : Type*} {C : J → Ac}

/-- Product category with pointwise local structure; the particular reference law
(for the ordinary Length) uses equal weights, independently of subsequent reweighting. -/
def tray (C : J → Ac) : Ac := Ac.pi C

namespace tray

def get (j : J) : AF (tray C) (C j) := Ac.eval C j

variable {X Y Z : tray C}

def family (x : ∀ j, C j) : tray C := Ac.piObj x

def mor (f : ∀ j, Mor (get j X) (get j Y)) : Mor X Y := Ac.piMor f

theorem ext {f g : Mor X Y} (h : ∀ j, (get j).map f = (get j).map g) : f = g :=
  Mor.pi_ext h

instance [∀ j, QLinear (C j)] : QLinear (tray C) :=
  (inferInstance : QLinear (Ac.pi C))

variable [∀ j, Abel (C j)]

instance : Abel (tray C) := (inferInstance : Abel (Ac.pi C))

theorem mono (f : Mor X Y) : f.Monic ↔ ∀ j, ((get j).map f).Monic := Mor.monic_pi_iff f

theorem epi (f : Mor X Y) : f.Epic ↔ ∀ j, ((get j).map f).Epic := Mor.epic_pi_iff f

theorem mid (f : Mor X Y) (g : Mor Y Z) :
    ExactA f g ↔ ∀ j, ExactA ((get j).map f) ((get j).map g) :=
  ExactA.pi_iff f g

variable (C) in
theorem get_exact (j : J) : (get (C := C) j).Exact := Ac.eval_exact C j

section
variable [Fintype J] [Nonempty J] [∀ j, Measured (C j)]

def avg (X : tray C) : ℝ :=
  ∑ j, ((Weights.uniform J).w j : ℝ) * len (C j) (get j X)

instance : Measured (tray C) where
  len := {
    toFun := avg
    zero := Finset.sum_eq_zero (fun j _ => by
      change (_ : ℝ) * len (C j) 0 = _
      rw [Length.zero, mul_zero])
    add h := by
      unfold avg
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by rw [Length.add _ (get_exact C j h), mul_add])
    nonneg _ := Finset.sum_nonneg (fun _ _ => mul_nonneg (by positivity) (Length.nonneg ..))
  }
  faithful X hx := by
    change avg X = 0 at hx
    unfold avg at hx
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => mul_nonneg (by positivity) (Length.nonneg ..))] at hx
    refine ext (fun j => len_faithful (C j) (get j X) ?_)
    exact (mul_eq_zero.mp (hx j (Finset.mem_univ _))).resolve_left
      (NNReal.coe_pos.mpr (Weights.uniform_pos j)).ne'

end

variable [∀ j, TauDepth (C j)]

instance : TauDepth (tray C) := by
  letI : Tau (tray C) := {
    tau t X := mor (fun j => tau t (get j X))
    tau_nonpos ht X := ext (fun j => tau_nonpos ht (get j X))
    tau_add hs ht X := ext (fun j => tau_add hs ht (get j X))
    tau_nat t {_ _} f := ext (fun j => tau_nat t ((get j).map f))
  }
  exact Tau.withDepth _

theorem get_tau (X : tray C) (j) (t) : (get j).map (tau t X) = tau t (get j X) := rfl

theorem killed (d) (X : tray C) :
    Killed d X ↔ ∀ j, Killed d (get j X) := by
  simp only [killed_iff_tau]
  exact ⟨fun h j => congrArg (get j).map h, fun h => ext h⟩

variable [∀ j, Measured (C j)] [∀ j, LocalCore (C j)]

def price : Palette (fun j => Eval (C j)) → Length (tray C) ℝ
  | ⟨j, e⟩ => (evlen e).precomp (get_exact C j)

theorem continuous_price (X : tray C) : Continuous (fun e => price e X) :=
  (Palette.continuous_iff _).mpr (fun j => continuous_evlen (get j X))

theorem price_ker {j : J} (e : Eval (C j)) (t) (X : tray C) :
    (price (C := C) (Palette.mk j e)).sb (tau t X).ker =
      (evlen e).sb (tau t (get j X)).ker := by
  change ((evlen e).precomp (get_exact C j)).sb _ = _
  rw [Length.precomp_sb, (get_exact C j).sub_ker, get_tau]

variable [Fintype J] [Nonempty J]

instance : LocalCore (tray C) where
  Ω := Palette (fun j => Eval (C j))
  μ := (Weights.uniform J).mix (fun j => evalLaw (C j))
  pos := Weights.pos _ _ (fun j => (Weights.uniform_pos j).ne')
  ev := price
  continuous := continuous_price
  mean X := by
    rw [Weights.expectation _ _ (continuous_price X)]
    change _ = avg X
    exact Finset.sum_congr rfl (fun j _ => congrArg (_ * ·) (integral_evlen (get j X)))
  torsion X := by
    choose d hd using fun j => LocalCore.torsion (get j X)
    obtain ⟨t, ht⟩ := Finite.exists_le d
    exact ⟨t, killed_iff_tau.mp ((killed ..).mpr
      (fun j => (killed_iff_tau.mpr (hd j)).mono (ht j)))⟩
  bounded X := by
    choose b hb using fun j => bounded_evlen (get j X)
    obtain ⟨c, hc⟩ := Finite.exists_le b
    refine ⟨c, ?_⟩
    rintro ⟨j, e⟩ t ht
    exact (price_ker e t X).trans_le
      ((hb j e t ht).trans (mul_le_mul_of_nonneg_right (hc j) ht))

def pick (j : J) (e : Eval (C j)) : Eval (tray C) := Palette.mk j e

theorem exists_pick (e : Eval (tray C)) : ∃ j x, pick j x = e := by
  obtain ⟨j,x⟩ := e
  exact ⟨j,x,rfl⟩

variable {j : J} (e : Eval (C j))

theorem ev (X : tray C) : evlen (pick j e) X = evlen e (get j X) := rfl

theorem rk (f : Mor X Y) :
    (evlen (pick j e)).sb f.range = (evlen e).sb ((get j).map f).range :=
  Length.precomp_rk _ (get_exact C j) f

theorem h (X : tray C) (t) :
    (evlen (pick j e)).h X t = (evlen e).h (get j X) t := by
  rw [← Length.sb_tau_ker, ← Length.sb_tau_ker]
  exact price_ker e t X

theorem profile (X : tray C) (t) :
    (evlen (pick j e)).profile X t = (evlen e).profile (get j X) t := by
  simp only [Length.profile, h]

end tray

end OAI.Logic.Langlands.Mix
