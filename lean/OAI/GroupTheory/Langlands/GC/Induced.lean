module

public import OAI.GroupTheory.Langlands.GC.Shapiro
public import OAI.GroupTheory.Langlands.GC.Test
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Reduction to an induced line

For devissage with a fixed splitting field, reduce the quality (dual
injections and finiteness) to the single module obtained by coinducing
the trivial μₚ line from a Sylow subgroup.
-/

@[expose] public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

variable {G J Δ : Type} [Group G] [TopologicalSpace G] [Group J] [TopologicalSpace J]
  [Group Δ] {p : ℕ}

namespace Incl

variable (c : Cover G Δ) (P : Subgroup Δ) (j : Incl J G)

/-- The subgroup over P. -/
def Over :=
  ∀ g, (∃ x, j.r x = g) ↔ c.q g ∈ P

namespace Over

variable {c P j} (h : Over c P j)

include h

theorem card : Nat.card j.Cos = P.index := by
  have e : j.r.toMonoidHom.range = P.comap c.q := Subgroup.ext h
  change j.r.toMonoidHom.range.index = _
  rw [e,P.index_comap_of_surjective c.surj]

theorem mem (x) : c.q (j.r x) ∈ P :=
  (h _).mp ⟨_,rfl⟩

theorem surj (d) (hd : d ∈ P) : ∃ x, c.q (j.r x) = d := by
  obtain ⟨g,rfl⟩ := c.surj d
  obtain ⟨x,rfl⟩ := (h g).mpr hd
  exact ⟨_,rfl⟩

abbrev cover := c.res P j.r h.mem h.surj

theorem split {A : GMod G} (s : c.Split A) :
    h.cover.Split (A.res j.r) :=
  s.res _ _ _ _

omit h in
theorem coprime [Finite Δ] [Fact p.Prime] {P : Sylow p Δ}
    (h : Over c P j) : (Nat.card j.Cos).Coprime p := by
  rw [h.card]
  exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr P.not_dvd_index).symm

end Over

variable [IsTopologicalGroup G]

/-- For compact Hausdorff groups we can build Incl over a subgroup
with purely algebraic checks (given the continuous hom). -/
abbrev ofCompact [T2Space G] [CompactSpace G] [CompactSpace J]
    (r : J →ₜ* G) (inj : Function.Injective r)
    (over : ∀ g, (∃ x, r x = g) ↔ c.q g ∈ P) : Incl J G :=
  let op : IsOpen (r.toMonoidHom.range : Set G) := by
    apply Subgroup.isOpen_of_mem_nhds (g := 1)
    change ∀ᶠ g in nhds (1 : G), g ∈ r.toMonoidHom.range
    exact c.smooth.mono (fun g hg ↦ (over g).mpr (by rw [hg]; exact P.one_mem))
  letI := QuotientGroup.discreteTopology_iff.mpr op
  { r := r
    inj := inj
    openMap :=
      (show Topology.IsOpenEmbedding r from
        ⟨(r.continuous.isClosedEmbedding inj).isEmbedding, op⟩).isOpenMap
    finite := finite_of_compact_of_discrete }

end Incl

variable [IsTopologicalGroup G] {D : GMod G}

/-- The induced line paired with itself by trace. -/
abbrev induced [NeZero p] (d : Dualizing p D) (j : Incl J G)
    (l : Line p ((D.tor p).res j.r)) : DM p D :=
  ⟨_,_, ((j.pair l.pair).post (j.trace (D.tor p))).post (D.torIncl p),
    j.finiteP _ l.finiteP, j.finiteP _ l.finiteP,
    (j.pair_trace _ l.pair l.pair_dual).post
      (show Function.Injective (D.torIncl p).f from Subtype.val_injective),
    d⟩

namespace Test

theorem core_induced [Fact p.Prime] [Finite Δ]
    {c : Cover G Δ} {P : Sylow p Δ} {j : Incl J G}
    (h : Incl.Over c P j) (d : Dualizing p D) (s : c.Split (D.tor p))
    (T : Test p D)
    (base : ∀ l, T.Quality (induced d j l)) :
    T.Core c := by
  have := d.discrete
  obtain ⟨l⟩ := (h.split s).line P.2 (D.kills_tor p) d.card_tor
  intro X k sx
  obtain ⟨r,hr⟩ := Incl.retract_coprime k h.coprime

  let co (A : GMod J) (a : A.FiniteP p) := DM.left d _ (j.finiteP A a)
  apply T.quality_retract X (co _ (X.hA.res j.r)) (j.diag X.A) r hr
  refine Cover.induction_line l P.2 (fun A a ↦ T.Quality (co A a))
    ?_ ?_ (X.hA.res j.r) (h.split sx) k
  · intro A a z
    exact T.quality_zero _
  · intro A B f g ses a b ih
    exact T.quality_ses (induced d j l) (co A a) (co B b) (j.map f) (j.map g)
      (j.map_ses f g ses) (base l) ih

end Test

/-! For the ordinary test, reduce the base case over K to H¹ nondegeneracy
over E, an H² injection over K and an H² size inequality. -/
section Ordinary

theorem Line.sep20 {A : GMod G} (l : Line p A) :
    SeparatesLeft (l.pair.cup (show 2+0=2 from rfl)) := by
  let y := A.mk0 (l.b.symm 1)
  have hy := (A.d_mk0 _).mpr (fun g ↦ l.triv g (l.b.symm 1))
  intro x h
  obtain ⟨x,hx,rfl⟩ := A.cx.exists_cls x
  rw [← h (A.cx.cls y), GMod.Pair.cup, l.pair.cxPair.cup_cls _ hx hy]
  apply congrArg A.cx.cls
  apply A.eval2_inj
  funext g k
  rw [GMod.Pair.eval2_mul_20,l.triv,A.eval0_mk0,l.pair_one_right]

theorem Incl.trace_injective (j : Incl J G) (M : GMod G)
    (k : Kills p M) (cp : (Nat.card j.Cos).Coprime p)
    (i : ℕ) [Finite ((M.res j.r).H i)]
    (bound : Nat.card ((M.res j.r).H i) ≤ Nat.card (M.H i)) :
    Function.Injective ((j.trace M).H i) := by
  have := Finite.of_injective _ (j.shapiro (M.res j.r) i).injective
  refine (Function.Surjective.bijective_of_nat_card_le ?_
    ((j.card_co _ i).le.trans bound)).injective
  intro x
  obtain ⟨y,hy⟩ := exists_smul cp x (k.H i x)
  exact ⟨_, (j.trace_diag_H M y).trans hy⟩

theorem Test.quality_ordinary_induced [NeZero p] [IsTopologicalGroup J]
    (d : Dualizing p D) (j : Incl J G) (cp : (Nat.card j.Cos).Coprime p)
    (l : Line p ((D.tor p).res j.r)) (inv : D.H 2 →+ QZ)
    (det : Function.Injective (inv.comp ((D.torIncl p).H 2)))
    (fin : ((D.tor p).res j.r).cx.FiniteLow)
    (bound : Nat.card (((D.tor p).res j.r).H 2) ≤ Nat.card ((D.tor p).H 2))
    (sep : SeparatesRight (l.pair.cup (show 1+1=2 from rfl))) :
    (ordinary p inv).Quality (induced d j l) := by
  let M := (D.tor p).res j.r
  have rule {a b : ℕ} (t : a+b=2) (x y)
      (h : inv ((induced d j l).e.cup t x y) = 0) :
      l.pair.cup t (j.sh M _ x) (j.sh M _ y) = 0 := by
    rw [← j.sh_cup]
    have := fin.two
    suffices z : (j.pair l.pair).cup t x y = 0 by rw [z,map_zero]
    apply j.trace_injective _ (D.kills_tor p) cp 2 bound
    apply det
    rw [map_zero,map_zero,AddMonoidHom.comp_apply,
      ← GMod.Pair.post_cup,← GMod.Pair.post_cup]
    exact h
  have low : (j.co M).cx.FiniteLow :=
    Cx.finiteLow_of fun i hi ↦
      letI := fin.finite i hi
      Finite.of_injective _ (j.shapiro M i).injective
  refine ⟨low,low,?_,?_⟩
  · intro x hx
    apply (j.shapiro M 2).injective
    rw [map_zero]
    apply l.sep20
    intro y
    obtain ⟨y,rfl⟩ := (j.shapiro M 0).surjective y
    exact rule _ _ _ (hx y)
  · intro y hy
    apply (j.shapiro M 1).injective
    rw [map_zero]
    apply sep
    intro x
    obtain ⟨x,rfl⟩ := (j.shapiro M 1).surjective x
    exact rule _ _ _ (hy x)

end Ordinary

end OAI.GroupTheory.Langlands.GC
