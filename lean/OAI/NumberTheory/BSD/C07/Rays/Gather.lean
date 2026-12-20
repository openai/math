module

public import OAI.NumberTheory.BSD.C07.Pair.BoardAPI
public import OAI.NumberTheory.BSD.C07.Rays.Growth
public import OAI.NumberTheory.BSD.C07.Rays.Together

/-!
# Gather two cones into one

Raw board estimates used after the two-factor spread calculation.
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.C07.Board

open ShaFiniteness Stage Obj HeckeWeil.AR Rays
open scoped HeckeWeil.AR.DualLen
open RankCircuits.EC (Geo)

variable [RFClosed] {S : ArithSys} {G : Geo} {κ η : Type} [Finite κ] [Finite η]
variable (T : Board S G κ η)

public abbrev yPkt (u : Col κ) (g : Dyad) (d : ℝ) : T.vert.DCut :=
  T.X.Y T.a T.B T.w u g d

public abbrev zPkt (j : η) (g : Dyad) (k : ℝ) : T.horiz.DCut :=
  horizPkt S.coord G T.c j g k

public abbrev yRect (u : Bool → Col κ) (g h : Dyad) (d : ℝ) :=
  T.yPkt (u false) g d ⊓ T.yPkt (u true) h d

public abbrev zRect (j : Bool → η) (g h : Dyad) (k : ℝ) :=
  T.zPkt (j false) g k ⊓ T.zPkt (j true) h k

private lemma pair_tens (u : Col κ) (j : η) (τ g : Dyad) (d k) :
    T.yPkt u g d ⊗ᵈ T.zPkt j (g+τ) k = T.rect u j τ g d k :=
  DCut.tens_eq_inf ..

variable [BoardAPI] {m : PktMode} {T}
namespace Valid

/-- Inner bound by a rectangle of packets (no width restrictions). -/
public lemma tens_le_diag (ht : T.Valid m) (u j τ g) {l e d k}
    (hd : 0 ≤ d) (hk : 0 ≤ k)
    (h : l * T.B.h + (T.B.band.upper * d + k) ≤ e) :
    T.yPkt u g d ⊗ᵈ T.zPkt j (g+τ) k ≤ T.diag u j τ l e := by
  rw [pair_tens]
  refine le_trans ?_ (le_diagCut (slot:=T.slot) (rect:=T.rect u j τ) (g:=g) le_rfl hd hk h)
  rw [ht.box_generic.self, top_inf_eq]

public lemma rect_le_pair (ht : T.Valid m) (u j) (g h : Dyad) {l e d k}
    (hd : 0 ≤ d) (hk : 0 ≤ k)
    (hc : l * T.B.h + (T.B.band.upper * d + k) ≤ e) :
    T.yRect u g h d ⊗ᵈ T.zRect j g h k ≤
      T.diags u j 0 (fun _ => l) (fun _ => e) := by
  rw [yRect, zRect, DCut.inf_tens_inf, T.diags_def]
  apply le_iInf
  intro i
  refine le_trans ?_ (ht.tens_le_diag _ _ _ (if i then h else g) hd hk hc)
  rw [Pi.zero_apply, add_zero]
  cases i
  · exact inf_le_left
  · exact inf_le_right

private lemma le_cover (ht : T.Valid m) (D : Envelope T.B)
    {u : Bool → Col κ} (hu : m.Frame T.a u)
    {j : Bool → η} (hj : Function.Injective j) (τ : Bool → Dyad)
    {l e : Bool → ℝ}
    (hl : ∀ i, T.B.band.upper ≤ l i)
    (he : ∀ i, e i ≤ T.crit (u i) (j i))
    (hc : ∀ i, D.Covers (e i)) :
    T.diags u j τ l e ≤ ⨆ g, ⨆ h,
      T.yRect u g h D.L ⊗ᵈ T.zRect j (g+τ false) (h+τ true) D.L := by
  have gp := S.A.genPoint_good (S.goodEnv G).place
  have eq := ht.diags_gen gp hu hj τ hl he (ht.box gp).bandStable_top (by simp)
  rw [inf_top_eq] at eq
  refine Eq.trans_le eq (iSup_le fun k => le_iSup₂_of_le (k.g false) (k.g true) ?_)
  rw [yRect, zRect, DCut.inf_tens_inf, pair_tens, pair_tens]
  have bound (i) :
      T.rectAt S.A.genPoint (u i) (j i) (τ i) (k.g i) (k.d i) (k.k i) ≤
      T.rect (u i) (j i) (τ i) (k.g i) D.L D.L := by
    have b := D.packets (hc i) (hl i) ⟨_, k.sub, _, _, k.hd i, k.hk i, k.bound i⟩
    exact inf_le_inf ((ht.vLocal (hu.column i)).panel.mono _ b.1)
      ((ht.hLocal (j i)).panel.mono _ b.2)
  exact inf_le_left.trans (inf_le_right.trans
    (le_inf (iInf_le_of_le false (bound false)) (iInf_le_of_le true (bound true))))

open MeasureTheory

private lemma len_cloud (ht : T.Valid m) (D : Envelope T.B) {t} (h : D.Large t)
    {u} (hu : m.Column u) (j : η) (τ : Dyad)
    (ha : (t : ℝ) ≤ T.span u)
    (hc : (t : ℝ) ≤ T.c j) :
    len (T.diag u j τ T.B.band.upper D.budget) ≤ T.obj.fiber.vol * (D.K / t) := by
  have hh := ht.diag_len_generic hu j τ le_rfl (h.fits ha hc).le
  have mono : _ ≤ ∫ _, D.K / t ∂T.B.vol :=
    integral_mono_ae hh.frac.integrable_vol (integrable_const _)
      (T.B.ae_vol.mono fun _ hz => h.fraction ha hc hz.1.1.le hz.2.1.le)
  rw [integral_const, Box.vol_real_univ, smul_eq_mul] at mono
  rw [hh.len, DCut.total_dcut]
  refine (mul_le_mul_of_nonneg_left mono (div_nonneg (vol_nonneg _) T.B.m_pos.le)).trans ?_
  rw [← mul_assoc, div_mul_cancel₀ _ T.B.m_pos.ne']

/-- The two bursts send high rectangles into low packets on the
combined columns; supports and lengths are computed on a board
with the new widths. Then tensor-burst send of the pair of cones
has small length as a fraction of new ambient rank. -/
public lemma gather (ht : T.Valid m) (D : Envelope T.B) {t} (h : D.Large t)
    {u : Bool → Col κ} (hu : m.Frame T.a u)
    {j : Bool → η} (hj : Function.Injective j) (τ : Bool → Dyad)
    {l e : Bool → ℝ}
    (hl : ∀ i, T.B.band.upper ≤ l i)
    (he : ∀ i, e i ≤ T.crit (u i) (j i))
    (hc : ∀ i, D.Covers (e i))
    {α β : Type*} {X Y : S.A.G.Obj}
    (b : Burst X T.vert.fiber α) (c : Burst Y T.horiz.fiber β)
    (s : ℤ) (a' : Herm κ ℚ) (c' : η → ℚ)
    {v} (hv : m.Column v) (i : η) :
    let R := {T with a := a', c := c'}
    R.Valid m → (t : ℝ) ≤ R.span v → (t : ℝ) ≤ R.c i →
    (f : X ≅ₒ R.vert.fiber) → (g : Y ≅ₒ R.horiz.fiber) →
    (∀ p q, b.send (T.yRect u p q D.L) ≤ f.hom.dmap (R.yPkt v (s • p + q) (2 * D.L))) →
    (∀ p q, c.send (T.zRect j p q D.L) ≤ g.hom.dmap (R.zPkt i (s • p + q) (2 * D.L))) →
    len ((b.tens c).send (T.diags u j τ l e)) ≤ (X ⊗ₒ Y).vol * (D.K / t) := by
  intro R hR ha' hc' f g hb hz
  let ρ := s • τ false + τ true
  have hlen := hR.len_cloud D h hv i ρ ha' hc'
  rw [← (f.tens g).len_dmap] at hlen
  rw [(f.tens g).vol_eq]
  refine le_trans (len_mono ?_) hlen
  refine ((b.tens c).mono (ht.le_cover D hu hj τ hl he hc)).trans ?_
  rw [Burst.send_iSup]
  refine iSup_le fun p => ?_
  rw [Burst.send_iSup]
  refine iSup_le fun q => ?_
  rw [Burst.tens_send]
  refine (DCut.tens_mono (hb p q) (hz _ _)).trans ?_
  rw [show s • (p + τ false) + (q + τ true) = s • p + q + ρ by
    rw [smul_add, add_add_add_comm]]
  rw [← Iso.dmap_tens]
  have L : 0 ≤ (2 : ℝ) * D.L := by exact_mod_cast mul_nonneg (by norm_num) D.pos.le
  exact (f.tens g).hom.dmap_mono (hR.tens_le_diag v i ρ _ L L D.covers_cloud)

end Valid
end OAI.NumberTheory.BSD.C07.Board
