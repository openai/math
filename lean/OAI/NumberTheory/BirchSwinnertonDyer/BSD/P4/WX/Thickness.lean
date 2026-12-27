module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor.LiftFil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Chamber.MistAccessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RefineFee
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure

/-!
# Vanishing with shifted fees

`shifted_row` and `col_shifted` give vanishing criteria in terms
of the de Rham filtration, the weight bounds and the slot thickness.
-/

@[expose] public section
noncomputable section

/-!
## Width formulas for columns and rows

* The leg uniformizer has exact duration, by associativity to the
  Tate cutoff coefficient.
* The jet row on a leg of thickness τ, paired with the ascension,
  kills the annihilator of Fil^{1−τ}.
* On Fil^{-k}, the column multiplied by the k-th power of the
  uniformizer goes through ascension.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log Common Hodge Leg.Card

private def singleton {C : Type*} [Category* C] [Preadditive C]
    {A X : C} (d : Deck A X Unit) : A ≅ X where
  hom := d.ι ()
  inv := d.π ()
  hom_inv_id := d.ι_π _
  inv_hom_id := by simpa using total d

open scoped ObjLinear

variable {C : Context} {W : WX C}
variable {ps : List (Cut W.T)} {x : W.I} {a b : ℝ} {τ : ℕ}

namespace Chamber
variable (h : W.Chamber ps x a b τ) (p : Nat.Primes)

local notation "q" => W.bandCut h.toHolster.light x h.le
local notation "ρ" => h.action p Rear.solo
local notation "ν" => Vapor.of p a b τ
local notation "ξ" => ν (Brume.xi p a b)
local notation "tg" => Glass.towerPlus C.R p

/-- ξ delays by one leg, via Tate ascension. -/
lemma delays_xi : Delays (ρ ξ) q := by
  have ex := (Brume.assoc_asc_tate p h.le).symm.map ν
  refine Delays.by_associated (ρ).toMonoidHom ex ?_
  let t := Primary.tate
  have readout := (h.reads_cutoff p t h.le).atEntry () ()
  have wt : t.obj.DRWeights ((1 : ℕ) : ℤ) ((1 : ℕ) : ℤ) := Coeff.DRWeights.tate
  have m := h.toHolster.cutoff_delay tg t (i := x) h.le 1 wt
  rw [one_smul] at m
  exact readout ▸ ((m.append (singleton (h.pos p .solo t b)).inv).prepend
    (singleton (h.pos p .solo t a)).hom)

lemma duration_t : P3.Patch.NatDuration (h.mist p (GJet.t p τ)).coeHom q := by
  rw [h.mist_eq]
  obtain ⟨a, ha, e⟩ := Delays.by_associated (ρ).toMonoidHom (Vapor.assoc_t p a b τ) (h.delays_xi p)
  exact ⟨a, ha, e.symm⟩

variable (V : Primary)

lemma cutoff_row_zero
    (l : Module.Dual ℚ_[p] (V.dR p))
    (hl : ∀ u ∈ DR.fil (base p) (V.obj.localRep p).V (1 - τ), l u = 0) :
    W.evalG0 tg ps (fun _ => WOp.cutoff (.plus V) x a b) ≫
      (h.ward.jet V p).row l = 0 :=
  ((h.reads_cutoff p V h.le).comp (h.ward.reads_row h p .solo V l)).eq
    (Reads.zero ..) (Vapor.row_asc_zero_thick V le_rfl le_rfl h.le l hl)

lemma col_factor (k : ℕ)
    (u : V.dR p) (hu : u ∈ DR.fil (base p) (V.obj.localRep p).V (-k)) :
    ∃ f : W.stage tg ps 1 ⟶ _, Delays f (k • q) ∧ ∃ g,
      f ≫ (h.ward.jet V p).col u =
        g ≫ W.evalG0 tg ps (fun _ => WOp.cutoff (.plus V) x a b) := by
  obtain ⟨M, hM⟩ := Vapor.col_asc_fil (τ := τ) V le_rfl le_rfl h.le k u hu
  refine ⟨_, (h.delays_xi p).pow k, draw ρ (solo _) (h.pos p .solo V a) M, ?_⟩
  have m := h.ward.reads_col h p .solo V u
  have r := (Reads.draw ρ (solo _) (h.pos p .solo V a) M).comp (h.reads_cutoff p V h.le)
  have l := (Reads.act ρ (ξ ^ k)).comp m
  rw [map_pow ρ] at l
  exact l.eq r (by rw [hM, Matrix.mul_smul, Matrix.mul_one, map_pow])

lemma col_factor_app (k : ℕ)
    (u : V.dR p) (hu : u ∈ DR.fil (base p) (V.obj.localRep p).V (-k))
    {s t : W.T} (st : s ≤ t) (pay : s + k • (q).val = t) :
    ∃ g, (W.stage tg ps 1).map (homOfLE st) ≫
        ((h.ward.jet V p).col u).app t =
      g ≫ (W.evalG0 tg ps (fun _ => WOp.cutoff (.plus V) x a b)).app t := by
  obtain ⟨_, ⟨d, hd, rfl⟩, g, e⟩ := h.col_factor p V k u hu
  have iso := hd.app_eq (show t + -(k • q).val = s by rw [← pay]; simp)
  refine ⟨inv (d.app t s _) ≫ g.app t, ?_⟩
  rw [Category.assoc, IsIso.eq_inv_comp, ← Category.assoc, d.post]
  exact congrArg (fun f => f.app t) e

/-- Vanishing for descent on low-weight column,
after paying extra. To see this, use the factorization
through ascension after precomposing by a delay. -/
lemma backward (k : ℕ)
    (weight : V.obj.DRWeights 0 τ)
    (u : V.dR p) (hu : u ∈ DR.fil (base p) (V.obj.localRep p).V (-k)) :
    ((W.evalG tg ps (τ • (q).val)
        (fun _ => WOp.rollFee (.plus V) x a b τ)).prepend
        ((h.ward.jet V p).col u)).relax (le_add_of_nonneg_right (k • q).prop) = 0 := by
  obtain ⟨f, hf, g, e⟩ := h.col_factor p V k u hu
  refine hf.relief _ ?_
  have z := h.toHolster.cutoff_round tg V h.le τ weight h.restricts
  ext s t r : 1
  have hz := congrArg (fun a => a.app s t r) z
  simp only [Sat.prepend_app, Sat.zero_app] at hz ⊢
  rw [← Category.assoc, ← NatTrans.comp_app, e, NatTrans.comp_app, Category.assoc, hz, comp_zero]

end Chamber

namespace Chamber
variable (h : W.Chamber ps x a b τ) (p : Nat.Primes) (V : Primary)
local notation "q" => W.bandCut h.toHolster.light x h.le
local notation "tg" => Glass.towerPlus C.R p

lemma forward (m : ℕ) {hi : ℤ} (weight : V.obj.DRWeights m hi)
    (l : Module.Dual ℚ_[p] (V.dR p))
    (hl : ∀ u ∈ DR.fil (base p) (V.obj.localRep p).V (1 - τ), l u = 0) :
    ((W.evalG tg ps (-(m • (q).val))
        (fun _ => WOp.rollFee (.plus V) x b a m)).append
        ((h.ward.jet V p).row l)).relax (le_add_of_nonneg_right (m • q).prop) = 0 := by
  have f := h.toHolster.ascend_fast tg V (i := x) h.le m weight
  have hz := h.cutoff_row_zero p V l hl
  unfold evalG0 at hz
  rw [← f] at hz
  ext s t r : 1
  have st : s ≤ t := by simpa using r
  change _ ≫ _ = 0
  have z := congrArg (fun g => g.app t) hz
  have le : t + -(m • (q).val) ≤ t := add_le_of_nonpos_right (neg_nonpos.mpr (m • q).prop)
  rw [← Sat.pre _ (homOfLE st) le,
    Category.assoc]
  refine (congrArg (fun k => _ ≫ k) z).trans (comp_zero)

end Chamber

namespace Ward
variable (h : W.Ward ps x a) (V : Primary) (p : Nat.Primes)
local notation "tg" => Glass.towerPlus C.R p

lemma rear_cutoff (r : W.Rear) (ab : a ≤ b)
    (hw : W.station.Works .glob 0 (fun i => (WOp.cutoff (.plus V) x a b).onRight (r.bg i)))
    (l : Module.Dual ℚ_[p] (V.dR p)) :
    W.evalG0 tg ps (fun i => (WOp.cutoff (.plus V) x a b).onRight (r.bg i)) ≫
      ((h.mono ab).jetRear r V p).row l =
    (h.jetRear r V p).row l := by
  obtain ⟨c, n, k⟩ := h.chamber
  have t : Reads (k.action p r) (k.pos p r V a) (k.pos p r V b) _
      ((Brume.asc p V a b).map (Vapor.of p c a n)) :=
    k.reads_coeff p r _ _ _
      (fun i n => Sense.dyed_dew _ (by simp) (by simp) (Brume.dew_asc p V ab x))
      (fun _ => rfl) hw
  exact (t.comp ((h.mono ab).reads_row k p r V l)).eq (h.reads_row k p r V l)
    (Vapor.row_asc V le_rfl ab l)

lemma solo_cutoff (ab : a ≤ b)
    (l : Module.Dual ℚ_[p] (V.dR p)) :
    W.evalG0 tg ps (fun _ => WOp.cutoff (.plus V) x a b) ≫
      ((h.mono ab).jet V p).row l =
    (h.jet V p).row l :=
  h.rear_cutoff V p .solo ab (ascend_works V x h.toHolster.light ab) l

lemma cutoff_zero (ba : b ≤ a)
    (r : W.station.Restr [W.bandCut h.toHolster.light x ba] ps)
    (l : Module.Dual ℚ_[p] (V.dR p)) (hl : ∀ u ∈ V.fil p, l u = 0) :
    W.evalG0 tg ps (fun _ => WOp.cutoff (.plus V) x b a) ≫ (h.jet V p).row l = 0 := by
  have k : W.Chamber ps x b a 1 := ⟨h.toHolster, ba, by simpa⟩
  exact k.cutoff_row_zero p V l (by norm_num; exact hl)

lemma col_geo (A : Primary) (f : V ⟶ A) (u : V.dR p) :
    (h.jet V p).col u ≫ W.evalG0 tg ps
      (fun _ => (WAtom.coeff (.ins (.plus V) x a) (.ins (.plus A) x a)
        (Coeff.Hom.geo f.hom).matrix).op) = (h.jet A p).col (Primary.dRMap p f u) := by
  obtain ⟨c, n, k⟩ := h.chamber
  refine (k.jet_geo V p A (Coeff.Hom.geo f.hom) u _ _
    (Coeff.GeoMap.DRFormula_geo f.hom u)).trans ?_
  simp
  exact Category.id_comp _

end Ward
end BSD.P4.WX

/-!
## Recovering fee loss

We use the backward (column) and forward (row) formulas
on a thicker slot to deduce vanishing at the sharper fee.
-/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Common Hodge LegTwist
open scoped ObjLinear

variable {C : Context} {W : WX C} {i : W.I} {ps : List (Cut W.T)}
variable {a b : ℝ} {τ : ℕ}

namespace Chamber

variable (h : W.Chamber ps i a b τ)

local notation "q" => W.bandCut h.toHolster.light i h.le

lemma forest (k : ℕ) : W.Forest true [k • q] := by
  unfold bandCut
  have eq (l : Cut W.L) : k • (legCut i l : Cut W.T) = legCut i (k • l) :=
    Subtype.ext (map_nsmul (oneLeg i) k l.val).symm
  rw [eq]
  exact Rooted.forest (Rooted.mark (.leg _ rfl))

lemma reg (k : ℕ) (g : Glass C.R) {w} (hw : W.Valid w) :
    QSlot.Reg (W.XG g w) (k • q) :=
  QSlot.regular_singleton.mp ((W.loose_bounded g h.bounded).regular hw (h.forest k))

lemma wide (n : ℕ) : W.Chamber [n • q] i a b n :=
  ⟨(h.forest n).holster h.bounded, h.le, W.station.restr_of_le (fun x hx => ⟨x, hx, le_rfl⟩)⟩

lemma from_wide {n k : ℕ} (e : n = τ + k) :
    W.station.Restr [n • q] ps :=
  (h.mono le_rfl le_rfl (show τ ≤ n by omega)).restricts

/-- From vanishing with extra payment on thicker slot,
deduce vanishing itself on this slot. -/
lemma relent (g : Glass C.R) {x y} (hx : W.Valid x) (hy : W.Valid y)
    {n k : ℕ} (e : n = τ + k) {d : W.T}
    {f : Sat (W.stage g [n • q] x) (W.stage g [n • q] y) d}
    (hz : f.relax (le_add_of_nonneg_right (k • q).prop) = 0)
    (j : Sat (W.stage g ps x) (W.stage g ps y) d)
    (dj : f.descend (h.orderly.restrG (h.from_wide e) hx g)
        (h.orderly.restrG (h.from_wide e) hy g) = j) :
    j = 0 :=
  dj ▸ Sat.relief f (by rw [e, add_smul]) (h.reg k g hy)
    (h.orderly.restrG h.restricts hy g) _ _ hz

variable (V : Primary) (p : Nat.Primes)
local notation "tg" => Glass.towerPlus C.R p

lemma shifted_row (m : ℕ)
    {hi : ℤ} (weight : V.obj.DRWeights m hi)
    (l : Module.Dual ℚ_[p] (V.dR p))
    (hl : ∀ u ∈ DR.fil (base p) (V.obj.localRep p).V (1 - m - τ), l u = 0) :
    (W.evalG tg ps (-(m • (q).val))
        (fun _ => WOp.rollFee (.plus V) i b a m)).append
        ((h.ward.jet V p).row l) = 0 := by
  have tx := h.toHolster.up_works V (i := i) h.le m weight
  have w := h.wide (τ + m)
  refine h.relent tg tx.src W.one_ok rfl (w.forward p V m weight l ?_) _ ?_
  · rwa [Nat.cast_add, add_comm, sub_add_eq_sub_sub]
  · have t := h.from_wide (n := τ + m) rfl
    refine (Sat.descend_append_of _ _ (h.orderly.restrG t tx.tgt tg) _ _ _
      (w.ward.res_row p .solo V h.ward t l)).trans ?_
    rw [w.orderly.descend tg tx _ _ h.orderly]
    rfl

lemma col_shifted (n : ℕ) (le : τ ≤ n)
    (weight : V.obj.DRWeights 0 n)
    (u : V.dR p) (hu : u ∈ DR.fil (base p) (V.obj.localRep p).V (τ - n)) :
    (W.evalG tg ps (n • (q).val)
        (fun _ => WOp.rollFee (.plus V) i a b n)).prepend
        ((h.ward.jet V p).col u) = 0 := by
  have tx := h.toHolster.down_works V (i := i) h.le n weight
  have w := h.wide n
  have e : n = τ + (n - τ) := by omega
  refine h.relent tg W.one_ok tx.tgt e (w.backward p V (n - τ) weight u ?_) _ ?_
  · rwa [Nat.cast_sub le, neg_sub]
  · have t := h.from_wide e
    refine (Sat.descend_prepend_of _ (h.orderly.restrG t tx.src tg) _ _ _ _
      (w.ward.res_col p .solo V h.ward t u)).trans ?_
    rw [w.orderly.descend tg tx _ _ h.orderly]
    rfl

end Chamber

lemma Ward.elevate (h : W.Ward ps i b) (ab : a ≤ b)
    (r : W.station.Restr [τ • W.bandCut h.toHolster.light i ab] ps) :
    W.Chamber ps i a b τ :=
  ⟨h.toHolster, ab, r⟩

end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
