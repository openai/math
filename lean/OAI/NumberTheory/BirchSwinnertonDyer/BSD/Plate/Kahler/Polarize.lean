module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.KahlerCompact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Kahler.Pairing

/-!
# Polarization identity in even middle degree

For primitive classes; also an anti criterion for primitivity.
An L² estimate on pairing against a local isometric pullback.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Function
open scoped ComplexOrder

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {C : Scene X} {D : Scene Y}
    {p q : ℤ}

namespace Kahler
variable (g : Kahler C) {a b : C.Form}

lemma pair_left (p a b x) :
    g.pair (C.left p a) b x = g.pair a (C.left p b) x := by
  rw [g.pair_vol, g.pair_vol]
  exact congrArg (· • g.vol x) ((g.herm x).h_left p (a x) (b x))

lemma length_left (p a x) :
    g.length (C.left p a) x ≤ g.length a x :=
  Real.sqrt_le_sqrt ((g.herm x).h_left_le p (a x)).1

private lemma test_left (p) (ha : C.Test a) : C.Test (C.left p a) :=
  ⟨fun x ↦ (ha.good x).left p,
   ha.compact.of_isClosed_subset (C.isClosed_supp _) (C.supp_left ..)⟩

lemma L2_left (p) (ha : C.Test a) :
    g.L2 (C.left p a) ≤ g.L2 a :=
  g.L2_mono (test_left _ ha) ha (g.length_left _ _)

structure MiddleAt (g : Kahler C) (p q : ℤ) (b : C.Form) (x : X) : Prop where
  dim : (C.cdim x : ℤ) = p+q
  even : Even (C.cdim x)
  both : (C.J x).Both p q (b x)
  prim : (g.herm x).L (b x) = 0

namespace MiddleAt
variable {g} {x : X} (h : MiddleAt g p q b x)
include h

private lemma pair (ha : C.Deg (p+q) a) :
    g.pair a b x = (-1:ℂ)^p • (a * C.bar b) x :=
  (g.herm x).pair_even ((ha.apply x).congr h.dim.symm) h.both h.dim.symm h.even h.prim

private lemma bar : MiddleAt g q p (C.bar b) x := by
  refine ⟨h.dim.trans (add_comm ..), h.even,(C.J x).bar_both h.both,?_⟩
  rw [C.bar_apply,← (g.herm x).bar_L,h.prim,map_zero]

end MiddleAt

lemma MiddleAt.pull {g} {g' : Kahler D} {f : X → Y} {b' : D.Form} {x}
    (h : MiddleAt g' p q b' (f x)) (hf : C.HolAt D f x) (hi : Iso g g' f x) :
    MiddleAt g p q (C.pull D f b') x := by
  have d : C.cdim x = D.cdim (f x) :=
    congrArg (· / 2) (LinearEquiv.ofBijective _ hi.isometry.bij).finrank_eq
  refine ⟨by rw [d,h.dim],by rw [d]; exact h.even,
    ⟨hf.left_pull h.both.left,hf.right_pull h.both.right⟩,?_⟩
  rw [C.pull_apply,← hi.isometry.pull_L,h.prim,map_zero]

/-- The signed wedge computes the L² pairing. -/
lemma ip_middle (ha : C.Deg (p+q) a) (h : ∀ x, MiddleAt g p q b x) :
    g.ip a b = (-1:ℂ)^p * C.integral (a * C.bar b) := by
  rw [ip,← smul_eq_mul,← map_smul]
  exact congrArg _ (funext fun x ↦ (h x).pair ha)

private lemma ip_left_middle (ha : C.Deg (p+q) a)
    (h : ∀ x ∈ C.supp a, MiddleAt g p q b x) :
    g.ip (C.left p a) b = (-1:ℂ)^p * C.integral (a * C.bar b) := by
  rw [ip,← smul_eq_mul,← map_smul]
  congr 1
  funext x
  rw [g.pair_left]
  by_cases hx : x ∈ C.supp a
  · exact (congrArg ((g.herm x).pair (a x)) (h x hx).both.left).trans ((h x hx).pair ha)
  · simp [pair,C.eq_zero_of_notMem_supp hx]

theorem middle_estimate (g' : Kahler D) {b' : D.Form}
    (ha : C.Test a) (d : C.Deg (p+q) a)
    (hb : D.Test b') (h : ∀ y, g'.MiddleAt p q b' y)
    {U : Set X} (hu : IsOpen U) (hs : C.supp a ⊆ U)
    {f : X → Y}
    (hi : Set.InjOn f U)
    (hf : ∀ x ∈ U, C.HolAt D f x)
    (hd : ∀ x ∈ U, Bijective (C.D D f x))
    (iso : ∀ x ∈ C.supp a, g.Iso g' f x) :
    ‖C.integral (a * C.pull D f b')‖ ≤ g.L2 (C.left q a) * g'.L2 b' := by
  have cs := g.cs_local g' hu hi hf hd (test_left q ha)
    ((C.supp_left ..).trans hs) (fun x hx ↦ iso x (C.supp_left _ _ hx)) hb.bar
  have m x (hx : x ∈ C.supp a) : g.MiddleAt q p (C.pull D f (D.bar b')) x :=
    (h _).bar.pull (hf x (hs hx)) (iso x hx)
  rw [g.ip_left_middle (by rwa [add_comm]) m,g'.L2_bar,C.pull_bar,C.bar_bar,
      norm_mul,norm_zpow,norm_neg,norm_one,one_zpow,one_mul] at cs
  exact cs

variable [CompactSpace X] {u : C.dR.H}

/-- Conditions on cohomology guaranteeing positivity and estimates:
even middle degree, pure type, and primitive. -/
structure Prim (g : Kahler C) (p q : ℤ) (u : C.dR.H) : Prop where
  dim (x : X) : (C.cdim x : ℤ) = p+q
  even : Even (p+q)
  deg : C.dR.H.Deg (p+q) u
  left : u ∈ (C.dRF p).hIm
  right : C.dRBar.H u ∈ (C.dRF q).hIm
  primitive : g.LHom.H u = 0

lemma prim_anti
    (dim : ∀ x, (C.cdim x : ℤ) = p+q) (he : Even (p+q))
    {σ : X → X} (h : C.Smooth C σ) (e : C.pull C σ g.ω = g.ω)
    (hz : ∀ v, C.dR.H.Deg (p+q+2) v → (C.dRPull C.toStage h).H v = -v → v = 0)
    (hd : C.dR.H.Deg (p+q) u) (ha : (C.dRPull C.toStage h).H u = -u)
    (hl : u ∈ (C.dRF p).hIm) (hr : C.dRBar.H u ∈ (C.dRF q).hIm) :
    g.Prim p q u := by
  refine ⟨dim,he,hd,hl,hr,g.rep_injective ?_⟩
  rw [map_zero,g.rep_L]
  exact g.primitive h e hz hd ha

lemma test_rep (u) : C.Test (g.rep u).val :=
  C.test_compact (g.rep u).2

lemma trace_cup (t : C.dR.H → ℂ)
    (ht : ∀ a h, t (C.dR.cl a h) = C.integral a.val)
    (u v) :
    t (C.dRCup.H u (C.dRBar.H v)) =
    C.integral ((g.rep u).val * C.bar (g.rep v).val) := by
  have e : C.dRCup.H u (C.dRBar.H v) =
      C.dRCup.H (C.dR.cl _ (g.cycle_rep u)) (C.dRBar.H (C.dR.cl _ (g.cycle_rep v))) := by
    rw [g.cl_rep,g.cl_rep]
  rw [e,C.dRBar.H_cl,C.dRCup.H_cl,ht]
  rfl

namespace Prim
variable {g} (hu : g.Prim p q u)
include hu

lemma both : C.Both p q (g.rep u).val :=
  g.rep_both hu.deg hu.left hu.right

lemma middle (x) : g.MiddleAt p q (g.rep u).val x := by
  refine ⟨hu.dim x,?_, C.both_iff_forall.mp hu.both x, ?_⟩
  · have e : Even (C.cdim x : ℤ) := by rw [hu.dim]; exact hu.even
    exact_mod_cast e
  · rw [← g.L_apply,← g.rep_L,hu.primitive,map_zero]
    rfl

lemma sign :
    (-1:ℂ)^p * C.integral ((g.rep u).val * C.bar (g.rep u).val) =
      ↑(g.L2 (g.rep u).val ^ 2 : ℝ) := by
  rw [← g.ip_middle hu.both.degree hu.middle,g.ip_self (g.test_rep u)]

lemma pos (hne : u ≠ 0) :
    0 < (-1:ℂ)^p * C.integral ((g.rep u).val * C.bar (g.rep u).val) := by
  rw [hu.sign]
  have h : (g.rep u).val ≠ 0 := by
    intro e
    apply hne
    apply g.rep_injective
    rw [map_zero]
    exact C.dR_ext e
  exact_mod_cast sq_pos_of_pos (g.L2_pos (g.test_rep _) h)

lemma unit
    (hn : (-1:ℂ)^p * C.integral ((g.rep u).val * C.bar (g.rep u).val) = 1) :
    g.L2 (g.rep u).val = 1 := by
  rw [hu.sign] at hn
  have : g.L2 (g.rep u).val ^ 2 = 1 := by exact_mod_cast hn
  nlinarith [g.L2_nonneg (g.rep u).val]

/-- Estimate for pairing against the representative, with local isometry. -/
lemma estimate (g' : Kahler D) {a : D.Form}
    (ha : D.Test a) (d : D.Deg (p+q) a)
    {U : Set Y} (hu' : IsOpen U) (hs : D.supp a ⊆ U)
    {f : Y → X}
    (hi : Set.InjOn f U)
    (hf : ∀ y ∈ U, D.HolAt C f y)
    (hd : ∀ y ∈ U, Bijective (D.D C f y))
    (iso : ∀ y ∈ D.supp a, g'.Iso g f y) :
    ‖D.integral (a * D.pull C f (g.rep u).val)‖ ≤
      g'.L2 (D.left q a) * g.L2 (g.rep u).val :=
  g'.middle_estimate g ha d (g.test_rep _) hu.middle hu' hs hi hf hd iso

end Prim
end Kahler
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
