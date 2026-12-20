module

public import OAI.NumberTheory.BSD.C14.Detect.Beacon
public import OAI.NumberTheory.BSD.C14.Detect.Ramp
public import OAI.NumberTheory.BSD.C14.Dual.Tensor
import OAI.NumberTheory.RankCircuits.Cash

/-!
# The affordable roof

Price the interpolation mechanism over the sectors. Output a cut
of low lift price going beyond the floor by a positive fraction.
Its generic support prepares the peel argument.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C14.Detect
open ShaFiniteness Stage Obj HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen

/-! ## Rectangle reassociations -/

section

variable {C : Stage} [C.Tensor] [C.Strict] [C.TensorVol]
  {X Y P : C.Obj}

/-- Rectangle law in split coordinates. -/
def via (e : P ≅ₒ X ⊗ₒ Y) : Rect X.DCut Y.DCut P.DCut where
  left := (e.dmapIso : BoundedLatticeHom _ _).comp (X.drect Y).left
  right := (e.dmapIso : BoundedLatticeHom _ _).comp (X.drect Y).right
  box a b := e.hom.dmap (a ⊗ᵈ b)
  box_eq_inf a b := by
    rw [DCut.tens_eq_inf]
    exact map_inf e.dmapIso _ _
  len_box a b := (e.len_dmap _).trans (DCut.len_tens ..)
  len_bot_left := DCut.len_bot
  len_bot_right := DCut.len_bot

private lemma reassociate (e : P ≅ₒ X ⊗ₒ Y) (Z : C.Obj) :
    ∃ r : Rect P.DCut Z.DCut (X ⊗ₒ Y ⊗ₒ Z).DCut, ∀ x y z,
      r.box ((via e).box x y) z = x ⊗ᵈ y ⊗ᵈ z := by
  refine ⟨via ((X.assoc Y Z).symm.trans (e.symm.tens (.refl Z))), fun x y z => ?_⟩
  simp only [via, Iso.trans_hom, Hom.comp_dmap]
  rw [show (e.symm.tens (.refl Z)).hom = e.symm.hom ⊗ₕ (Iso.refl Z).hom from rfl,
    Iso.dmap_tens, ← e.dcomap_eq, e.dcomap_dmap,
    show (Iso.refl Z).hom = Z.id from rfl, Hom.id_dmap, dmap_assoc_symm_tens]

private lemma support {x : X.DCut} {y : Y.DCut} {l : P.DCut} {k : (X ⊗ₒ Y).DCut}
    {a : (Y ⊗ₒ P).DCut} (ha : a ≤ (Y.drect P).cross y l)
    (hk : x ⊗ᵈ y ≤ k) :
    x ⊗ᵈ a ≤ (X.assoc Y P).hom.dcomap (k.cross l) := by
  rw [Rect.cross] at ha
  refine (DCut.tens_mono le_rfl ha).trans ?_
  rw [← Hom.dmap_le_iff_le_dcomap, ← X.drect_box, Rect.box_sup_right, Hom.dmap_sup]
  simp only [drect_box, drect_left, drect_right, dmap_assoc_tens]
  exact sup_le ((DCut.tens_mono hk le_rfl).trans (DCut.tens_le_cross_left ..))
    (DCut.tens_le_cross_right ..)

end

variable {A : AC} [A.Tensor]
variable {ι : Type} {v : A.Place} {Z Y : A.Bundle}

/-- Gluing over sector blocks. -/
def bind (b : ι → Z.DCut) (x : ι → Y.DCut) : (Z ⊗ᵦ Y).DCut :=
  ⨆ i, b i ⊗ᵈ x i

/-- The sector pricing rule we need. -/
structure Venue (v : A.Place) (T : ℝ) (Z Y D : A.Bundle) (b : ι → Z.DCut) where
  P : (ι → (Y ⊗ᵦ D).DCut) → ℝ → Prop
  mono {x r s} : P x r → r ≤ s → P x s
  bot : P ⊥ 0
  top : P ⊤ 0
  meet {x r y s} : P x r → P y s → P (x ⊓ y) (r+s)
  join {x r y s} : P x r → P y s → P (x ⊔ y) (r+s)
  seed {x r K} :
    liftPrice v T (Z ⊗ᵦ Y ⊗ᵦ D) (bind b x) ≤ r →
    (∀ i, (Y ⊗ᵦ D).DGood (x i) ∧
      (Y ⊗ᵦ D).fee (x i) ≤ K * (Y ⊗ᵦ D).rank) →
    P x (r + 2*K / T)
  left {y K} : Y.DGood y → Y.fee y ≤ K * Y.rank →
    P (fun _ => y ⊗ᵈ (⊤ : D.DCut)) (4*K / T)
  right {y K} : D.DGood y → D.fee y ≤ K * D.rank →
    P (fun _ => (⊤ : Y.DCut) ⊗ᵈ y) (4*K / T)
  out {x r} : P x r → liftPrice v T (Z ⊗ᵦ Y ⊗ᵦ D) (bind b x) ≤ r
  length (x : ι → (Y ⊗ᵦ D).DCut) {l : ℝ} :
    (∀ i, l ≤ len (x i)) → Z.rank * l ≤ len (bind b x)

/-- The data needed for peeling over exception set `K`. -/
structure Roof (v : A.Place) (T r : ℝ) (Z Y : A.Bundle) (K : (Z ⊗ᵦ Y).DCut) where
  D : A.Bundle
  pos : 0 < D.rank
  neutral : D.Neutral
  c : ℝ
  gain : 0 < c
  L : D.DCut
  good : D.DGood L
  fee : D.fee L ≤ r*c/4 * T * D.rank
  H : (Z ⊗ᵦ Y ⊗ᵦ D).DCut
  large : (Z ⊗ᵦ Y).rank * len L + c * (Z ⊗ᵦ Y ⊗ᵦ D).rank ≤ len H
  support : (Z.fiber.assoc Y.fiber D.fiber).hom.dmap H ≤ K.cross L
  cheap : liftPrice v T (Z ⊗ᵦ Y ⊗ᵦ D) H < r*c/4

variable {u : Param} {b : ι → Z.DCut} {mark : ι → u.Γ}
  {V : A.Bundle} {Q : u.Γ → V.DCut}
  (r : Beacon v u Z b mark Y V Q)

variable {s : Sizes} {w : ℚ} {K : ℝ}

private lemma floor_offer (p : Venue v u.T Z Y (V ⊗ᵦ r.B) b) (hK : 0 ≤ K) :
    p.P (fun _ => (⊤ : Y.DCut) ⊗ᵈ r.L) (leafCost u K) := by
  refine p.mono (p.right r.cheap.1 r.cheap.2) ?_
  unfold leafCost
  cash only [toll_nn u, hK, u.T_pos]

private lemma leaf_offer (p : Venue v u.T Z Y (V ⊗ᵦ r.B) b)
    (k : ℤ) (hk : |(k:ℝ)| ≤ u.L)
    (y : Y.DCut) (hy : Y.DGood y ∧ Y.fee y ≤ K * Y.rank)
    (z : u.Γ) :
    p.P (fun i => y ⊗ᵈ (⊤ : V.DCut) ⊗ᵈ r.X (k • mark i + z)) (leafCost u K) := by
  have cheap : p.P (fun i =>
        (⊤ : Y.DCut) ⊗ᵈ (⊤ : V.DCut) ⊗ᵈ r.X (k • mark i + z)) (toll u + 2*3/u.T) :=
    p.seed (r.price k hk z) (fun _ => r.cheapX _)
  have both := p.meet (p.left hy.1 hy.2) cheap
  simp only [Pi.inf_def, ← DCut.inf_tens_inf, inf_top_eq, top_inf_eq] at both
  refine p.mono both ?_
  unfold leafCost
  cash only [u.T_pos]

/-- Interpolating a beacon over sectors gives the input for peeling. -/
theorem roof (h : Ready s w u K)
    (py : 0 < Y.rank) (pv : 0 < V.rank) (dn : (V ⊗ᵦ r.B).Neutral)
    (p : Venue v u.T Z Y (V ⊗ᵦ r.B) b)
    (J U : u.Γ → Y.DCut)
    (frac : ∀ t, len (J t) = fracY s w * Y.rank)
    (cheapJ : ∀ t, Y.DGood (J t) ∧ Y.fee (J t) ≤ K * Y.rank)
    {P : A.G.Obj} (e : P ≅ₒ Y.fiber ⊗ₒ V.fiber)
    (graph : ∀ t z, GraphTest s (via e) J Q t z (U t)) :
    Nonempty (Roof v u.T tol Z Y (bind b (U ∘ mark))) := by
  let D := V ⊗ᵦ r.B
  let F := Y ⊗ᵦ D
  let d := Y.fiber.drect D.fiber
  let vr := V.fiber.drect r.B.fiber
  have pd : 0 < D.rank := by
    unfold D
    rw [V.rank_tens]
    exact mul_pos pv r.pos
  have pf : 0 < len (⊤ : F.DCut) := by
    rw [DCut.len_top]
    change 0 < (Y ⊗ᵦ D).rank
    rw [Y.rank_tens]
    exact mul_pos py pd
  obtain ⟨hr,assoc⟩ := reassociate e r.B.fiber
  obtain ⟨t,hx⟩ := r.detects
  have hl : len r.L ≤ (r.theta + 0.0005) * len (⊤ : D.DCut) := by
    rw [DCut.len_top]
    exact r.small
  obtain ⟨a,offer,rank,supp⟩ := interpolate s (via e) vr hr d assoc pf
    J U Q r.X r.L h.toRamp.frac_pos (leafCost_nn u h.nonneg) graph
    (fun t => by rw [DCut.len_top]; exact frac t)
    r.contains
    (escape vr _ _ t hl (by rw [DCut.len_top]; exact hx))
    r.shift
    (fun x => p.P (x ∘ mark))
    (fun hr => p.mono hr)
    p.bot p.top (fun h k => p.meet h k) (fun h k => p.join h k)
    (floor_offer r p h.nonneg)
    (fun k hk t z => leaf_offer r p k (h.range_test hk) _ (cheapJ t) z)
  refine ⟨{
    D := D
    pos := pd
    neutral := dn
    c := gain (fracY s w)
    gain := gain_pos h.toRamp.frac_pos
    L := r.L
    good := r.cheap.1
    fee := r.cheap.2.trans (mul_le_mul_of_nonneg_right h.fee pd.le)
    H := bind b (a ∘ mark)
    large := ?_
    support := ?_
    cheap := (p.out offer).trans_lt h.peel
  }⟩
  · rw [Z.rank_tens, Z.rank_tens, mul_assoc, mul_left_comm (gain _) Z.rank, ← mul_add]
    exact p.length _ (fun i => by simpa only [DCut.len_top] using! rank (mark i))
  · rw [Hom.dmap_le_iff_le_dcomap]
    exact iSup_le fun i => support (supp (mark i))
      (le_iSup (fun i => b i ⊗ᵈ U (mark i)) i)

end OAI.NumberTheory.BSD.C14.Detect
