module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Tick
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Pear
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Skein

/-!
# Recolor on the tower
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.instCategoryObj DGCat.Obj.post
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)

open SSP DG.Brand Vat
open scoped Ac

variable {X Y Z : x.Spool} {X' Y' Z' : x.Spool}

variable {b : U.Branch V} {H : Galley.Flight z w b g}
variable {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D} (W : Wake H A B η)

open Probe Filter
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

variable {a : Aperture z F d} {a' : Aperture w F d}
variable (R : Antenna H a a') (m : S.Move)


open Press
variable {T : Type} (t : T → z.Y F L)


abbrev clock (d : σ → ℕ) (n i) := (tock p n i).post (shape ℚ d)

variable {p m} {u : Cider p a A m}
variable [PrismLaw]
variable (n : ℕ ↪ ℕ) (i : DyeIndex)

local notation "lamp" => a.lamp A m
local notation "re" => glitter p n i
local notation "step" => clock p d n i

omit [Serre.Available] [Db.Law] [PrismLaw] in
private lemma flipThrough {C : Type} [Category C] {x y z x' y' z' : C} {a b c d e f : Brand C}
    {r : x ⟶ x'} {s : y ⟶ y'} {t : z ⟶ z'} (i : Across a b r s) (j : Across c d r t)
    (h : a * e = c) (k : b * f = d) : Across e f s t := by
  subst c d; simpa only [inv_mul_cancel_left] using i.symm.trans j

lemma clockwork (c : Currency p) (h : a.Inked A m) (s : Fragrant u) :
    ∃ w, u.To (u.recolor re) step w := by
  obtain ⟨l,f,r⟩ := ticking p n i
  have fl := f.high (shape ℚ d)
  rw [DGCat.Obj.comp_post] at fl
  have k := fl.pre lamp
  rw [DGCat.Obj.comp_assoc] at k
  refine ⟨_,k,fun v X Y g => ?_⟩
  refine test_corner ⟨Db.integral _,c.color⟩ (flame p h v _).lit (flame p h v _).lit
    (k.vertex _) (k.vertex _) ?_
  have z : ∀ᶠ t in probeHigh d, a.Sees v t := h.opens.high v
  filter_upwards [z, s v g, s v (re g)] with t e b d
  simp only [vertex_pre,vertex_high]
  rewrite [atV_post_enh (tock p n i) (u.act v g)]
  have j := ((tickMark p n i).across ((rainbow p).A.wr g _)).trans
    (b.push (tock p n i))
  rw [tick_wr] at j
  have k (X) := r (x.t (X ⊗ₒ a.page v t)) _ _ (trail_fits _ (h.iso v X t e))
  have out := flipThrough j d (k X) (k Y)
  with_unfolding_all exact out


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
