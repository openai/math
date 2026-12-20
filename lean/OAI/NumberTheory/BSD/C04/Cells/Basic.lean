module

public import OAI.NumberTheory.BSD.C04.Cells.Defs
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More
import OAI.NumberTheory.BSD.C04.Cells.Loss
import OAI.NumberTheory.BSD.C02.Tape.HubRad

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Hub

open Filter HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage.Obj

variable {C : ℝ} {s : Scale} {K : NF} (H : Hub C s K)
  (X : Coord s) {w w' : ℝ} {B : Box} {c : Tint} {v : K.Pl} {d : ℝ} {k : ℕ}

structure Blueprint {X : Coord s} {w : ℝ} (B : Box) {c : Tint} (hc : c.F ≤ K)
    (U : (H.T X w).Cut) : Prop where
  length : len U ≤ X.mass K B c
  finite : H.cost U ≠ ⊤
  contains {v : K.Pl} {d k} (he : Enough v.1 k B d) :
    (H.send v d k X w).map (H.slot v d k X B (c.colors hc)) ≤ H.spec v d U

lemma seed_spec (hc : c.F ≤ K) (hw : B.h * Real.log 2 < w) :
    len (H.seedCell X w B c) = X.mass K B c ∧
    H.cost (H.seedCell X w B c) ≤
      ↑(X.mass K B c * B.band.avg * (w + B.tax C c.F) : ℝ) ∧
    H.Blueprint B hc (H.seedCell X w B c) := by
  rw [seedCell, dite_eq_left (And.intro hc hw)]
  obtain ⟨hl,hcost,hs⟩ := (H.exists_cell X hc hw).choose_spec
  exact ⟨hl, hcost, hl.le, (hcost.trans_lt (WithTop.coe_lt_top _)).ne, fun he => hs _ _ _ he⟩

public lemma len_send_inj (A : Finset K.Gal)
    (he : Enough v.1 k B d) (ha : B.h * logp v.1 ≤ w) :
    len ((H.send v d k X w).map (H.slot v d k X B A)) =
      len (H.slot v d k X B A) := by
  rw [Hom.len_map, gap_eq, H.send_slot_inj _ _ he ha, Cut.len_bot, sub_zero]

section
variable {H X} {hc : c.F ≤ K} {U : (H.T X w).Cut} (bU : H.Blueprint B hc U)
include bU

lemma Blueprint.active (he : Enough v.1 k B d) (ha : B.h * logp v.1 ≤ w) :
    (H.send v d k X w).map (H.slot v d k X B (c.colors hc)) = H.spec v d U := by
  apply eq_of_len (bU.contains he)
  rw [H.len_spec, H.len_send_inj _ _ he ha, H.len_slot_tint _ he]
  exact mul_le_mul_of_nonneg_left bU.length (le_max_right ..)

lemma Blueprint.nominal (ha : B.h * logp v.1 ≤ w) : len U = X.mass K B c := by
  obtain ⟨k,hk⟩ := (eventually_enough v.1 B 1).exists
  simpa [H.len_spec, H.len_send_inj _ _ hk ha, H.len_slot_tint _ hk] using
    congrArg len (bU.active hk ha).symm

lemma Blueprint.project (hw : w' ≤ w) :
    H.Blueprint B hc ((H.act w w' (Tbl.ident X ℂ)).map U) := by
  refine ⟨(Hom.len_map_le ..).trans bU.length,
    ne_top_of_le_ne_top bU.finite (H.cost_map_le ..), ?_⟩
  intro v d k he
  apply le_trans _ (H.map_spec_le ..)
  have hp := (Tbl.price_ident K X).mono (sub_nonneg.mpr hw)
  apply le_trans _ (Hom.map_mono _ (bU.contains he))
  change _ ≤ (H.actL v d w w' _).map _
  rw [← Hom.comp_map, ← H.send_comp_onD v d k hp, H.onD_ident, Hom.comp_id]
end

/-- Property of a cut at v: we can test inclusion of its image into
any finite-cost cut by supplying the slot inclusion data here. -/
def Tests {X : Coord s} (B : Box) {c : Tint} (hc : c.F ≤ K) (v : K.Pl)
    (U : (H.T X w).Cut) : Prop :=
  ∀ ⦃Y : Coord s⦄ ⦃u : ℝ⦄ ⦃a : Tbl X Y ℂ⦄ ⦃V : (H.T Y u).Cut⦄,
    a.Price K (w - u) → H.cost V ≠ ⊤ →
      (∀ d, ∀ᶠ k in atTop,
        (H.send v d k Y u).map (H.slot v d k Y B (c.colors hc)) ≤ H.spec v d V) →
      (H.act w u a).map U ≤ V

section
variable {H X} {hc : c.F ≤ K} {U : (H.T X w).Cut}

lemma Blueprint.tests (bU : H.Blueprint B hc U) (ha : B.h * logp v.1 ≤ w) :
    H.Tests B hc v U := by
  intro Y u a V hp hf h
  apply H.reflect_map_le (K.wt_pos v) _ bU.finite hf
  intro d _
  obtain ⟨k,he,hk⟩ := ((eventually_enough v.1 B d).and (h d)).exists
  change (H.actL v d w u a).map _ ≤ _
  rw [← bU.active he ha, ← Hom.comp_map, ← H.send_comp_onD v d k hp, Hom.comp_map]
  exact (Hom.map_mono _ (H.maps_slot _ _ he)).trans hk

lemma Tests.project (tU : H.Tests B hc v U) (hw : w' ≤ w) :
    H.Tests B hc v ((H.act w w' (Tbl.ident X ℂ)).map U) := by
  intro Y u a V hp hf h
  rw [← Hom.comp_map, ← H.act_mul w (Tbl.price_ident _ _).intg hp, Tbl.ident_mul]
  exact tU (hp.mono (sub_le_sub_right hw _)) hf h

lemma Tests.le (tU : H.Tests B hc v U) {V : (H.T X w).Cut} (hf : H.cost V ≠ ⊤)
    (h : ∀ d, ∀ᶠ k in atTop,
      (H.send v d k X w).map (H.slot v d k X B (c.colors hc)) ≤ H.spec v d V) :
    U ≤ V := by
  simpa [H.act_ident] using tU ((Tbl.price_ident _ _).mono (sub_nonneg.mpr le_rfl)) hf h

lemma Tests.le_blueprint (tU : H.Tests B hc v U) {V} (bV : H.Blueprint B hc V) :
    U ≤ V :=
  tU.le bV.finite fun d => (eventually_enough v.1 B d).mono fun _ he => bV.contains he

end

/-- Fixed auxiliary prime. -/
@[expose] public def cellTwo : Nat.Primes := ⟨2, Nat.prime_two⟩

public lemma log_cellTwo : logp cellTwo = Real.log 2 := by
  change Real.log ((2 : ℕ) : ℝ) = _
  rw [Nat.cast_ofNat]

def pl (K : NF) (p : Nat.Primes) : K.Pl := ⟨p, Classical.ofNonempty⟩

lemma seed_both (hc : c.F ≤ K) (hw : B.h * Real.log 2 < w) :
    H.Blueprint B hc (H.seedCell X w B c) ∧
    H.Tests B hc (pl K cellTwo) (H.seedCell X w B c) := by
  have b := (H.seed_spec X hc hw).2.2
  refine ⟨b, b.tests ?_⟩
  change B.h * logp cellTwo ≤ _
  exact log_cellTwo.symm ▸ hw.le

lemma cell_both (w : ℝ) (B : Box) (hc : c.F ≤ K) :
    H.Blueprint B hc (H.cell X w B c) ∧
    H.Tests B hc (pl K cellTwo) (H.cell X w B c) := by
  obtain ⟨b,t⟩ := H.seed_both X (B := B) hc
    ((lt_add_one _).trans_le (le_max_right w _))
  exact ⟨b.project (le_max_left w _), t.project (le_max_left w _)⟩

lemma cell_blueprint (w : ℝ) (B : Box) (hc : c.F ≤ K) :
    H.Blueprint B hc (H.cell X w B c) := (H.cell_both X w B hc).1

lemma cell_eq_seed (hc : c.F ≤ K) (hw : B.h * Real.log 2 < w) :
    H.cell X w B c = H.seedCell X w B c := by
  obtain ⟨b,t⟩ := H.cell_both X w B hc
  obtain ⟨b',t'⟩ := H.seed_both X hc hw
  exact (t.le_blueprint b').antisymm (t'.le_blueprint b)

public lemma cell_ident_aux (B : Box) (hc : c.F ≤ K) (hw : w' ≤ w) :
    (H.act w w' (Tbl.ident X ℂ)).map (H.cell X w B c) = H.cell X w' B c := by
  obtain ⟨b,t⟩ := H.cell_both X w B hc
  obtain ⟨b',t'⟩ := H.cell_both X w' B hc
  exact ((t.project hw).le_blueprint b').antisymm (t'.le_blueprint (b.project hw))

lemma cell_tests (w : ℝ) (B : Box) (hc : c.F ≤ K) (v : K.Pl) :
    H.Tests B hc v (H.cell X w B c) := by
  rw [← H.cell_ident_aux X B hc (le_max_left w (B.h * logp v.1))]
  exact ((H.cell_blueprint X _ B hc).tests (le_max_right ..)).project (le_max_left ..)

public section

lemma cell_len_le (w : ℝ) (B : Box) (hc : c.F ≤ K) :
    len (H.cell X w B c) ≤ X.mass K B c :=
  (H.cell_blueprint X w B hc).length

lemma cell_finite (w : ℝ) (B : Box) (hc : c.F ≤ K) : H.cost (H.cell X w B c) ≠ ⊤ :=
  (H.cell_blueprint X w B hc).finite

lemma cell_len_active (hc : c.F ≤ K) {p : Nat.Primes} (ha : B.h * logp p ≤ w) :
    len (H.cell X w B c) = X.mass K B c :=
  (H.cell_blueprint X w B hc).nominal (v := pl K p) ha

lemma cell_len_seed (hc : c.F ≤ K) (hw : B.h * Real.log 2 < w) :
    len (H.cell X w B c) = X.mass K B c := by
  rw [H.cell_eq_seed X hc hw]
  exact (H.seed_spec X hc hw).1

lemma cell_cost_seed (hc : c.F ≤ K) (hw : B.h * Real.log 2 < w) :
    H.cost (H.cell X w B c) ≤
      ↑(X.mass K B c * B.band.avg * (w + B.tax C c.F) : ℝ) := by
  rw [H.cell_eq_seed X hc hw]
  exact (H.seed_spec X hc hw).2.1

lemma send_slot_le_aux (w : ℝ) (hc : c.F ≤ K) (he : Enough v.1 k B d) :
    (H.send v d k X w).map (H.slot v d k X B (c.colors hc)) ≤
      H.spec v d (H.cell X w B c) :=
  (H.cell_blueprint X w B hc).contains he

lemma send_slot_eq_aux (hc : c.F ≤ K) (he : Enough v.1 k B d)
    (ha : B.h * logp v.1 ≤ w) :
    (H.send v d k X w).map (H.slot v d k X B (c.colors hc)) =
      H.spec v d (H.cell X w B c) :=
  (H.cell_blueprint X w B hc).active he ha

lemma cell_map_aux {X Y : Coord s} (B : Box) (hc : c.F ≤ K)
    {a : Tbl X Y ℂ} (hp : a.Price K (w - w')) :
    (H.act w w' a).map (H.cell X w B c) ≤ H.cell Y w' B c :=
  (H.cell_tests X w B hc (pl K cellTwo)) hp (H.cell_finite Y w' B hc)
    fun d => (eventually_enough _ B d).mono fun _ he => H.send_slot_le_aux Y w' hc he

lemma cell_mono_aux (w : ℝ) {B' : Box} {c' : Tint}
    (hc : c.F ≤ K) (hc' : c'.F ≤ K)
    (hb : B ≤ B') (h : c.colors hc ⊆ c'.colors hc') :
    H.cell X w B c ≤ H.cell X w B' c' :=
  (H.cell_tests X w B hc (pl K cellTwo)).le (H.cell_finite X w B' hc')
    fun d => (eventually_enough _ B' d).mono fun _ he =>
      (Hom.map_mono _ (H.slot_mono X he hb h)).trans (H.send_slot_le_aux X w hc' he)

lemma cell_rad_aux (p : Nat.Primes) (B : Box) (hc : c.F ≤ K) (hw : w' ≤ w) :
    (H.rad X w w' p).map (H.cell X w B c) = H.cell X w' B c := by
  refine (H.cell_map_aux B hc (Tbl.price_radix K X p (sub_nonneg.mpr hw))).antisymm ?_
  obtain ⟨q,hq⟩ := exists_ne p
  let v := pl K q
  refine (H.cell_tests X w' B hc v).le
    (ne_top_of_le_ne_top (H.cell_finite X w B hc) (H.cost_map_le ..)) ?_
  intro d
  filter_upwards [eventually_enough v.1 B d] with k he
  refine le_trans ?_ ((Hom.map_mono _ (H.send_slot_le_aux X w hc he)).trans
    (H.map_spec_le ..))
  change _ ≤ (H.radL v d X w w' p).map _
  rw [← Hom.comp_map, H.radL_send _ _ _ _ _ hw, Hom.comp_map,
    H.onD_radix_map X _ he hq.symm]

/-! ### Loss on projection by active radix -/

variable {X}

lemma loss_here (A : Finset K.Gal) (hw : w' ≤ w)
    (ha : B.h * logp v.1 ≤ w) (he : Enough v.1 k B d)
    (hd : (w - w' + B.h * logp v.1) * B.band.upper < d)
    {U : (H.T X w).Cut}
    (hc : (H.send v d k X w).map (H.slot v d k X B A) ≤ H.spec v d U) :
    X.mult * A.card * B.M * (w - w') ≤
      len (H.spec v d U ⊓ (H.radL v d X w w' v.1).ker) := by
  rw [← H.len_slot_radix_loss X A he (sub_nonneg.mpr hw) hd,
    ← Hom.len_map_eq_of_le (H.len_send_inj X A he ha) inf_le_left]
  refine len_mono (le_inf ((Hom.map_mono _ inf_le_left).trans hc) ?_)
  refine (Hom.map_mono _ inf_le_right).trans ?_
  rw [Hom.map_le]
  intro x hx
  rw [Hom.mem_ker, ← Hom.comp_apply, H.radL_send _ _ _ _ _ hw,
    Hom.comp_apply, Hom.mem_ker.mp hx, map_zero]

/-- Project a cut from an active width by radix, assuming generic rank
is preserved. The width term of the cost at the exact slope here is
entirely taken up by losses over the radix prime. The remainder must
then cover the cost of the image and losses at any other place. -/
lemma radial_estimate (A : Finset K.Gal) (hw : w' ≤ w)
    {p : Nat.Primes} (ha : B.h * logp p ≤ w)
    {U : (H.T X w).Cut}
    (hl : len ((H.rad X w w' p).map U) = len U)
    (hc : ∀ v : K.Pl, v.1 = p → ∀ d k, Enough v.1 k B d →
      (H.send v d k X w).map (H.slot v d k X B A) ≤ H.spec v d U)
    (b : ℝ)
    (hu : H.cost U ≤ ↑(b + X.mult * A.card * B.M * (w - w') : ℝ)) :
    H.cost ((H.rad X w w' p).map U) ≤ ↑b ∧
    ∀ v : K.Pl, v.1 ≠ p → ∀ d,
      len (H.spec v d U ⊓ (H.radL v d X w w' p).ker) ≤ K.deg * b := by
  let f := (Tbl.radix X ℂ p (w-w')).write K w w'
  obtain ⟨d,hd⟩ := exists_gt ((w - w' + B.h * logp p) * B.band.upper)
  have here (v : K.Pl) (hv : v.1 = p) :
      X.mult * A.card * B.M * (w - w') ≤ H.loss v d f U ⊥ := by
    subst p
    obtain ⟨k,he⟩ := (eventually_enough v.1 B d).exists
    rw [H.loss_of_bot f U v d hl]
    exact H.loss_here A hw ha he hd (hc v rfl d k he)
  constructor
  · rw [WithTop.coe_add] at hu
    exact (WithTop.add_le_add_iff_right (WithTop.coe_lt_top _).ne).mp
      ((H.cost_map_loss_prime _ _ _ _ _ here).trans hu)
  · intro v hv d'
    have h := H.loss_prime_add _ _ _ _ _ _ here hv d'
    rw [H.cost_bot, add_zero, H.loss_of_bot f U v d' hl, NF.wt] at h
    exact (inv_mul_le_iff₀ (by exact_mod_cast K.deg_pos)).mp
      ((le_of_add_le_add_right (WithTop.coe_le_coe.mp (h.trans hu))))

/-- Cell cost estimate whenever length is nominal. -/
lemma cost_of_nominal (hc : c.F ≤ K)
    (hl : len (H.cell X w B c) = X.mass K B c) :
    H.cost (H.cell X w B c) ≤
      ↑(X.mass K B c * B.band.avg * (w + B.tax C c.F) : ℝ) := by
  obtain ⟨W,hW⟩ := exists_gt (max w (B.h * Real.log 2))
  have hw : w ≤ W := (le_max_left ..).trans hW.le
  have ha := (le_max_right ..).trans_lt hW
  have ha' : B.h * logp cellTwo ≤ W := log_cellTwo.symm ▸ ha.le
  rw [← H.cell_rad_aux X cellTwo B hc hw]
  refine (H.radial_estimate (c.colors hc) hw ha' ?_
    (fun _ _ _ _ he => H.send_slot_le_aux _ _ hc he) _ ?_).1
  · rw [H.cell_rad_aux X cellTwo B hc hw, hl, H.cell_len_seed X hc ha]
  · apply (H.cell_cost_seed X hc ha).trans
    apply WithTop.coe_le_coe.mpr
    apply le_of_eq
    rw [← B.m_mul_avg, Tint.card_colors, Coord.mass, Coord.vol]
    ring

end

end OAI.NumberTheory.BSD.C02.Hub
