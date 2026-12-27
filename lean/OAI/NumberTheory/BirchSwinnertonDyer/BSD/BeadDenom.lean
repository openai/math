module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns.ColumnTransport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Day.TestJet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Flex

/-!
# Prime denominators for motions

We need bounded prime denominator **before** choosing coarse level.
The argument uses pin increments away from p (leg and away-pin cuts disjoint
in sensor categories).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Realization.TestF

open _root_.CategoryTheory CategoryTheory Log Proj.Hom

variable {R : Realization} {p : Nat.Primes} {n : ℕ}
variable {X Y Z : Raw R.A}

lemma of_over {f : X.finite p ⟶ Y.finite p} (hf : f.over (R.fi p)) :
    ∃ a, R.TestF p n f a := by
  obtain ⟨g, rfl⟩ : ∃ g : (R.floorF p).obj X ⟶ (R.floorF p).obj Y,
      (Raw.baseChange (R.fi p).subtype).map g = f :=
    Columns.lift_hom (R.fi p).subtype _ (fun i j => ⟨⟨_, hf i j⟩, rfl⟩)
  have he (U : Raw R.A) : ((R.trialF p n).obj U).proj =
      ((R.floorF p).obj U).proj.map (R.redF p n) := by
    funext i j
    exact (R.redF_afi p (U.proj i j) n).symm
  refine ⟨Raw.hom (g.matrix.map (R.redF p n)) ?_ ?_, of_floor _ _ _ g _ rfl⟩
  · rw [he, ← Matrix.map_mul, right_matrix]
  · rw [he, ← Matrix.map_mul, left_matrix]

lemma scaled_iff (f : X.finite p ⟶ Y.finite p) :
    R.TestF p n ((p.val ^ n) • f) 0 ↔ f.over (R.fi p) := by
  constructor
  · intro h i j
    obtain ⟨x, hx⟩ := (R.redF_zero_iff p _ n).mp (h.at_entry h.over i j)
    have he : (x : R.F p) = f.matrix i j := by
      apply ncancel (pow_pos p.property.pos n)
      rw [← entry_nsmul]
      exact congrArg Subtype.val hx
    exact he ▸ x.property
  · intro hf
    refine ⟨Matrix.of (fun i j => (p.val ^ n) • (⟨_, hf i j⟩ : R.Fi p)), ?_, ?_⟩
    · funext i j
      exact (entry_nsmul ..).symm
    · funext i j
      exact (R.redF_zero_iff ..).mpr ⟨_,rfl⟩

lemma determinate {f : X.finite p ⟶ Y.finite p} {a b} (ha : R.TestF p n f a)
    (hb : R.TestF p n f b) : a = b := by
  apply ext_matrix; funext i j
  exact (ha.at_entry ha.over i j).symm.trans (hb.at_entry hb.over i j)

lemma clear (f : X.finite p ⟶ Y.finite p) :
    ∃ k : ℕ, ((p.val ^ k) • f).over (R.fi p) := by
  obtain ⟨k,hk⟩ := R.clear_finite p (fun i : Y.shape × X.shape => f.matrix i.1 i.2)
  refine ⟨k,fun i j => ?_⟩
  rw [entry_nsmul]
  exact hk (i,j)

lemma reflect_over (f : X.finite p ⟶ Y.finite p) (g : Y ⟶ Z)
    (h : ∀ n, IsIso ((R.trialF p n).map g))
    (hf : (f ≫ g.finite p).over (R.fi p)) :
    f.over (R.fi p) := by
  obtain ⟨n,hn⟩ := clear f
  obtain ⟨a,ha⟩ := of_over (n := n) hn
  have hc := ha.comp (finite R p n g)
  rw [Preadditive.nsmul_comp] at hc
  have hz : a = 0 := by
    apply (cancel_mono ((R.trialF p n).map g)).mp
    rw [Limits.zero_comp]
    exact hc.determinate ((scaled_iff _).mpr hf)
  exact (scaled_iff (n := n) f).mp (hz ▸ ha)

end BSD.P2.Realization.TestF

namespace BSD.P4.Sense

open _root_.CategoryTheory CategoryTheory SharedCat P2 P3 LegTwist

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I) (w : Wrd I)

lemma leg_inc_away (i : I) (l : Cut Leg)
    (q : Cut (RefinedPole p)) (hq : q.val.here = 0) :
    IsIso (QSlot.increase (S.slot w [legCut i l]) (pinCut i q)) :=
  ((S.isPMat w).toIsSheaf.slot_increase_iff
    (QSlot.regular_singleton.mpr (S.reg _ _))).mpr
    ((S.acyclic_leg_away w i l hq).subperm (List.Perm.swap ..).subperm)

end BSD.P4.Sense

namespace BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory SharedCat P2 P3 LegTwist Log Scroll
open RefinedPole _root_.MeasureTheory MeasureTheory

abbrev prime (p : Nat.Primes) : Place ℚ := .finite (ratPlace p)

lemma here_away (p : Nat.Primes) {P : Width} (h : P (prime p) = 0) :
    (ordinary (RefinedPole p) (Pole.uniform P)).here = 0 := by
  rw [here_ordinary]
  apply Lp.ext
  filter_upwards [duration_ae p (Pole.uniform P)] with q e
  rw [e, Duration.zero_apply, Pole.uniform_inl, q.place.property]
  exact h

variable {C : Context} (B : Bead C)
variable {P Q : Width}

namespace Day
variable {B} (d : B.Day)

lemma date_mono (le : P ≤ Q) : d.date P ≤ d.date Q :=
  (WX.Box.tw d.k).monotone ((master C).twist_mono le)

abbrev postage (le : P ≤ Q) :=
  (WX.Box.tw d.k).cut (pinCut () ((master C).interval le))

lemma postage_val (le : P ≤ Q) : (d.postage le).val = d.date Q - d.date P := by
  change WX.Box.tw d.k ((master C).twist (Q-P)) = _
  rw [twist_sub]
  exact map_sub _ _ _

lemma inc_postage (le : P ≤ Q) (he : P (prime d.p) = Q (prime d.p)) (w τ) :
    IsIso (QSlot.increase (d.hall w τ) (d.postage le)) := by
  rewrite [hall, cuts_leg, postage, WX.Box.tw, WX.tw_pinCut, STw.ordPin_apply]
  exact d.watch.leg_inc_away w () (B.edge τ) _
    (here_away d.p (P := Q-P) (by rw [Finsupp.sub_apply, he, sub_self]))

lemma peer_bandMap (le : P ≤ Q) (w τ) :
    (d.bandView w P τ).peer (d.bandView w Q τ) ((Γ (d.hall w τ)).go (d.date_mono le)) =
    d.red.map (B.bandMap w le τ) :=
  WX.Box.peer_lamp d.k (tray_solid ..) (tray_solid ..)
    (bandRep C B.toSpec w P τ) (bandRep C B.toSpec w Q τ)
    (rel_bandGo ..) (WX.Box.tracks_go d.k (tray C B.toSpec w τ) (tray_solid ..)
      ((master C).twist_mono le))

lemma red_bandMap_iso (le : P ≤ Q) (he : P (prime d.p) = Q (prime d.p)) (w τ) :
    IsIso (d.red.map (B.bandMap w le τ)) := by
  have := slotGo_iso _ _ (d.inc_postage le he w τ) (d.date_mono le) (d.postage_val le)
  rw [← d.peer_bandMap le w τ]; infer_instance
end Day

open Proj.Hom Realization

lemma Pays.of_allowance {B : Bead C} {m : B.Move} {w : Width}
    (h : m.Admits (totalPole w)) (hw : P + w ≤ Q) : B.Pays m P Q :=
  h.mono (by
    unfold fee totalPole; rw [← Pole.uniform_sub]
    exact Pole.uniform_le.mpr (le_sub_iff_add_le'.mpr hw))

variable (p : Nat.Primes) {τ : ℕ}

lemma act_over_raise (hp : B.roofS ≤ P) (ht : Small τ)
    {m}
    (le : P ≤ Q) (he : P (prime p) = Q (prime p))
    (pay : B.Pays m B.roofS Q) :
    ((B.enact m τ).toFinite p ≫ (B.raise hp τ).finite p).over (C.R.fi p) := by
  refine TestF.reflect_over _ (B.bandMap 1 le τ)
    (fun n => Day.red_bandMap_iso (B := B) ⟨p,n⟩ le he _ _) ?_
  rw [Category.assoc, ← finite_comp, raise, B.rise_map]
  change ((B.enact m τ).toFinite p ≫ (B.raise (hp.trans le) τ).rational.toFinite p).over _
  rw [← toFinite_comp, B.act_raise le_rfl (hp.trans le) ht pay,
    ← rational_comp, rational_toFinite]
  exact (TestF.finite _ p 0 _).over

theorem denominator (b : ℝ) (ht : Small τ) :
    ∃ d : ℕ, 0 < d ∧
      ∀ m : B.Move, ∀ w : Width, m.Admits (totalPole w) → w (prime p) ≤ b →
        (d • (B.enact m τ).toFinite p).over (C.R.fi p) := by
  let P := B.roofS + Finsupp.single (prime p) (max 0 b)
  have hp : B.roofS ≤ P :=
    le_add_of_nonneg_right (Finsupp.single_nonneg.mpr (le_max_left ..))
  let f : (B.S τ).finite p ⟶ _ := (B.raise hp τ).finite p
  have : IsIso f := finite_iso p _
  obtain ⟨k,hk⟩ := TestF.clear (inv f)
  refine ⟨p.val ^ k, pow_pos p.property.pos _, fun m w hw hb => ?_⟩
  let Q := P ⊔ (B.roofS + w)
  have eq : P (prime p) = Q (prime p) := by
    simp only [Q, P, Finsupp.sup_apply, Finsupp.add_apply, Finsupp.single_eq_same]
    exact (max_eq_left (by gcongr; exact hb.trans (le_max_right ..))).symm
  have hi : ((B.enact m τ).toFinite p ≫ f).over (C.R.fi p) :=
    B.act_over_raise p hp ht le_sup_left eq (Pays.of_allowance hw le_sup_right)
  simpa only [Preadditive.comp_nsmul, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    using hi.comp hk

end BSD.P4.Bead

end OAI.NumberTheory.BirchSwinnertonDyer
