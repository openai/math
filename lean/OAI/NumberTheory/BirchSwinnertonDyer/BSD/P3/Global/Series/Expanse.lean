module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Detection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Sparse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Packed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Ledger.Frame.Access
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Extreme


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global.Series

universe d v d' v' r u

open SharedCat Probe Vol

variable {I : Type} {R : Type r} [Ring R] {σ : Supports I R}
variable {P : Probe.{u}} [P.Saturated]
variable (S : Series σ) (W : RObj R (QForm P))


/-- Require packing unless the degree is below all floors. -/
def Covered (j : ℤ) : Prop :=
  S.Packed.{d,v} W j ∨ ∀ a, j < S.lo a

/-- Coefficient from a block disjoint from A. -/
def Seed (A : Set I) (X : RObj (σ.R A) (QForm P)) : Prop :=
  ∃ a h i, X = S.coefficient W a h i

variable [Uncountable I] [S.Bond (QForm P)]
variable (lat : Mono W.X.model.hom) (one : QForm.rank W.X = 1)
    (generic : ∃ a, ∀ i, QForm.rank (S.hw W a i) = 0)

include lat one generic

private lemma no_near {j} (covered : S.Covered.{d,v} W j) :
    ¬ S.Near (Ledger.Frame.canonical lat).bank (Act.full σ W) j := by
  let b := Ledger.Frame.canonical lat
  have ex := full_generic (t := Ledger.m) W generic
  intro near
  obtain ⟨c,pos,max⟩ := near.distinguished ex one
  obtain ⟨U,hi⟩ := max c pos le_rfl
  obtain ⟨F,gen,packed⟩ := covered.resolve_right hi.degree
  obtain ⟨D,hD,h⟩ := b.digitCost rfl F gen U ((Ledger.m.full_iff U).mp hi.zero) hi.mass
  obtain ⟨k,T,hk,g⟩ := packed D hD
  obtain ⟨c₀,K,pos,cost⟩ := h k hk
  exact Clash.impossible {
    W := W
    S := S
    T := T
    U := U
    j := j
    c := c
    ex := ex
    one := one
    distinguished := hi
    h := b.height
    recovers := radixTest W.X D k
    good := g
    c₀ := c₀
    c₀_pos := pos
    K := K
    price := Real.log k
    price_pos := Real.log_pos (by exact_mod_cast show 1 < k by omega)
    cost := cost }

theorem cell {j} (covered : S.Covered.{d,v} W j)
    (U : Subobject W.X) (inv : (Act.full σ W).Inv ∅ U) (h : QForm.rank U.quot = 0) :
    IsZero (S.coh ((Act.full σ W).quot U) j) := by
  by_contra bad
  exact no_near S W lat one generic covered
    ((full_generic (t := Ledger.m) W generic).near_of_full _ inv h j bad)

theorem double_vanish {j}
    (below : S.Covered.{d',v'} W (j-1)) (covered : S.Covered.{d,v} W j)
    (a b) (h : Disjoint a.s b.s) (i) :
    IsZero (S.double W a b h i j) := by
  by_contra bad
  exact ((full_generic (t := Ledger.m) W generic).near_of_double one _ a b h i j bad).elim
    (no_near S W lat one generic covered) (no_near S W lat one generic below)

theorem external (covered : ∀ j, S.Covered.{d,v} W j)
    {A : Set I} [Uncountable A] {X} (g : Grown (S.Seed W A) X)
    (b : Block I) (hb : b.s ⊆ A) (j) :
    IsZero ((S.H b j).obj (σ.res X hb)) := by
  let t := Ledger.m (P := P)
  refine t.faithful (S.hereditary t.e ?_ g b hb j)
  rintro _ ⟨a,h,i,rfl⟩
  refine ⟨t.small ?_, b,hb,fun j' => t.e.ext.len_of_isZero
    (S.double_vanish W lat one generic (j := j') (covered _) (covered _)
      a b (h.mono_right hb) i)⟩
  rw [t.r.real_eq]
  have ex := full_generic (t := t) W generic
  have hx : t.r.ext (S.coefficient W a h i).X = 0 := ex.piece_van (Act.valid_full σ W a.s) i
  rw [hx, ENNReal.toReal_zero]

theorem global_exact (pos : S.Positive) (covered : ∀ j, S.Covered.{d,v} W j)
    (routes : S.Routes W) (a : Block I) (m) : IsZero (S.hw W a m) := by
  refine exact_of_double pos (Ledger.clean lat) generic ?_ routes a m
  intro c i
  obtain ⟨b,h⟩ := (fresh_avoid c.countable).exists
  exact ⟨b,h,fun _ => S.double_vanish W lat one generic (covered _) (covered _) c b h i⟩

end BSD.P3.Global.Series

end OAI.NumberTheory.BirchSwinnertonDyer
