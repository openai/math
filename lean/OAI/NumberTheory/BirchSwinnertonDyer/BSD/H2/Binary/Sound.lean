module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Binary.Readout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Dyadic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Score
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Realization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorOpposite.Opposite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Lamp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Grade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw.Indicators
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Laws

/-!
# From free readings to hyaline scores

Transport through horizontal realization (order-dual). From a
zero-height state: all levels have height zero. Hence we can match
levels to cuts of the realized category.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Opposite Functor.Monoidal
open _root_.Filter Filter Topology

namespace BSD.H2.Binary
open SharedCat H.Bundles P2 P2.H
open scoped Score

variable {P : Places} {G : Rig}
variable (S : HSystem P G) {X Y : G}
variable {A : Arith.{0}} (r : Horizontal S.toSystem S.h A)

def Sound (x : S.gen.pt X) (f : Score (Cut (r.F.obj (op X)))) : Prop :=
  S.h x = 0 ∧ ∀ t, r.Matches (threshold t x).val (OrderDual.ofDual (f.op.level t))

variable {x : S.gen.pt X}

lemma zero_threshold_cost (hx : S.h x = 0) (t : ℝ) :
    S.h (threshold t x).val = 0 := by
  have hz : prox (S.h (A := X)) = 0 := by simpa using (S.isAR X).prox_geom ∅ hx
  have hc : IsExpense.Contact S.h x := by simp [IsExpense.Contact, hz, hx]
  simpa [IsExpense.Contact, hz] using (S.isAR X).isExpense.contact_threshold hc t

private lemma mirror_dist {a b : Inds (S.gen.pt X)} {U V}
    (ha : r.Matches a.val U) (hb : r.Matches b.val V) :
    dist U V = wt X * dist a b := by
  rw [LengthLattice.dist_eq, LengthLattice.dist_eq, (ha.inf hb).size_cut,
    (ha.sup hb).size_cut, Inds.size_eq_vol, Inds.size_eq_vol, Inds.val_sup, Inds.val_inf]
  ring

theorem exists_sound (hx : S.h x = 0) : ∃ f, Sound S r x f := by
  choose u hu using fun t => r.exists_matches (threshold t x).2
    ((zero_threshold_cost S hx t).trans_ne WithTop.coe_ne_top)
  have pass {a : Inds (S.gen.pt X)} {U} (ha : r.Matches a.val U)
      {l : Filter ℝ} (h : Tendsto (score x).level l (𝓝 a)) :
      Tendsto (fun t => OrderDual.toDual (u t)) l (𝓝 (OrderDual.toDual U)) := by
    rw [tendsto_iff_dist_tendsto_zero] at *
    simp only [level_score] at h
    change Tendsto (fun t => dist (u t) U) l (𝓝 0)
    simp_rw [fun t => mirror_dist S r (hu t) ha]
    simpa using h.const_mul (wt X)
  let g := Score.ofValid (fun t => OrderDual.toDual (u t)) (Score.valid_of_limits
    (fun _ _ h => ((hu _).le_iff (hu _)).mpr ((score x).antitone h))
    (fun t => pass (hu t) ((score x).tendsto_level_left t))
    (pass (r.matches_one X) (score x).tendsto_level_atBot)
    (pass (r.matches_zero X) (score x).tendsto_level_atTop))
  let f : Score (Cut (r.F.obj (op X))) := g.op
  have ef : f.op = g := g.op_op
  exact ⟨f, hx, fun t => by rw [ef]; exact hu t⟩

namespace Sound
variable {S r}
variable {f g : Score (Cut (r.F.obj (op X)))}

private lemma op_inj (h : f.op = g.op) : f = g := by
  rw [← f.op_op, ← g.op_op, h]

theorem uniq (hf : Sound S r x f) (hg : Sound S r x g) : f = g :=
  op_inj (Score.ext (fun t => (hf.2 t).uniq (hg.2 t)))

theorem match_strict (hf : Sound S r x f) (t : ℝ) :
    r.Matches (threshold t x).val (f.strict (-t)) := hf.2 t

theorem hyaline (hf : Sound S r x f) : f.Hyaline := by
  intro t
  rw [Score.level_eq_iInf_strict]
  apply clear_iInf
  intro u
  apply clear_iInf
  intro _
  simpa using (hf.match_strict (-u)).clear (zero_threshold_cost S hf.1 (-u)).le

open ProbabilityTheory MeasureTheory

theorem gaussian (hf : Sound S r x f) (hX : wt X = 1)
    {v : NNReal} (h : disp 0 x = gaussianReal 0 v) :
    f.law = gaussianReal 0 v := by
  have lop : f.op.law = (score x).law := by
    apply Measure.ext_of_Ici
    intro t
    rw [← ofReal_measureReal (μ := f.op.law), ← ofReal_measureReal (μ := (score x).law),
      Score.law_Ici, Score.law_Ici, level_score, Inds.size_eq_vol, Score.level_op,
      size_toDual, size_top, (hf.match_strict t).size_cut]
    have : len (A.η.obj (r.F.obj (op X))) = wt X := r.mass_obj _
    rw [this, hX, one_mul, sub_sub_cancel]
  rw [Score.law_op, law_score, h] at lop
  apply_fun (Measure.map (fun x => -x)) at lop
  rw [Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_neg] at lop
  simpa [Function.comp_def] using lop

theorem act (hf : Sound S r x f) (e : X ≅ Y) :
    Sound S r (e ◃ x) (r.F.mapIso e.op.symm ▶ₛ f) := by
  refine ⟨by rw [S.h_act, hf.1], fun t => ?_⟩
  rw [Raw.threshold_act, Score.level_op, Score.strict_slideIso]
  exact (hf.2 t).act e

theorem left (hf : Sound S r x f) (Y : G) :
    Sound S r (x ⊗ₛ (0 : S.gen.pt Y))
      (μIso r.F (op X) (op Y) ▶ₛ f.leftCy (r.F.obj (op Y))) := by
  refine ⟨by simp [hf.1], fun t => ?_⟩
  rw [Raw.threshold_ten_zero, Score.level_op, Score.strict_slideIso, Score.strict_leftCy]
  exact (hf.2 t).left Y

theorem right (hf : Sound S r x f) (Y : G) :
    Sound S r ((0 : S.gen.pt Y) ⊗ₛ x)
      (μIso r.F (op Y) (op X) ▶ₛ f.rightCy (r.F.obj (op Y))) := by
  refine ⟨by simp [hf.1], fun t => ?_⟩
  rw [Raw.threshold_zero_ten, Score.level_op, Score.strict_slideIso, Score.strict_rightCy]
  exact (hf.2 t).right Y

theorem plus {y : S.gen.pt X} (hf : Sound S r x f) (hg : Sound S r y g) :
    Sound S r (CAT.plus x y) (f + g) := by
  have h : S.h (CAT.plus x y) = 0 :=
    le_antisymm (by simpa [hf.1, hg.1] using S.h_plus x y) (S.h_nonneg _)
  obtain ⟨k, hk⟩ := exists_sound S r h
  suffices f + g = k from this.symm ▸ hk
  apply op_inj
  rw [Score.op_add, Score.add_eq_iff']
  intro a b
  obtain ⟨h₁, h₂⟩ := Score.add_eq_iff'.mp (score_plus x y).symm a b
  exact ⟨((hk.2 _).le_iff ((hf.2 _).inf (hg.2 _))).mpr h₁,
    (((hf.2 _).sup (hg.2 _)).le_iff (hk.2 _)).mpr h₂⟩

theorem ten {y : S.gen.pt Y} {g : Score (Cut (r.F.obj (op Y)))}
    (hf : Sound S r x f) (hg : Sound S r y g) :
    Sound S r (x ⊗ₛ y) (μIso r.F (op X) (op Y) ▶ₛ (f ⊠ₛ g)) := by
  rw [Score.boxtimes, Score.slideIso_add]
  simpa [← Raw.ten_plus] using
    (hf.left Y).plus (hg.right X)

theorem zero : Sound S r (0 : S.gen.pt X) 0 := by
  refine ⟨S.h_zero _, fun t => ?_⟩
  rw [threshold_zero, Score.op_zero, Score.level_zero]
  split
  · exact r.matches_one _
  · exact r.matches_zero _

end Sound
end BSD.H2.Binary

namespace BSD.H2.Binary
/-! ## Building a BitDeck -/

open Obs P2 P2.H H.Bundles SharedCat Functor.LaxMonoidal
open scoped Score

variable {A : Arith.{0}}

abbrev asIso {α β : Type} [FinAlphabet α] [FinAlphabet β] (e : α ≃ β) :
    Alphabet.of α ≅ Alphabet.of β :=
  Alphabet.iso e

def toRack (F : Alphabet ⥤ A.C) [F.Braided]
    (h : ∀ a, P2.H.mass (F.obj a) = 1)
    (n : ∀ a, Neutral (F.obj a)) : BitRack A where
  obj α _ := F.obj (.of α)
  move e := F.mapIso (Alphabet.iso e)
  pair α β _ _ := μIso F (.of α) (.of β)
  unit := εIso F
  mass_obj _ _ := h _
  neutral _ _ := n _
  move_refl _ _ := F.mapIso_refl _
  move_trans e d := F.mapIso_trans (asIso e) (asIso d)
  pair_nat e d := Iso.ext (μ_natural F (asIso e).hom (asIso d).hom).symm
  pair_assoc _ _ _ _ _ _ := Iso.ext (associativity ..)
  pair_comm _ _ _ _ := Iso.ext (Functor.Braided.braided ..)
  pair_left _ _ := Iso.ext (left_unitality ..).symm
  pair_right _ _ := Iso.ext (right_unitality ..).symm

variable {P : Places} {G : Rig} {σ : Count.Scale}
variable (S : Anchored P G σ) (r : Horizontal S.toSystem S.h A)

theorem wt_wire (a : Alphabet) : wt ((Wire S).obj a) = 1 := by
  change (cnt (S.F.obj (register σ a)) : ℝ) = 1
  simp

def rack : BitRack A :=
  toRack (turn ⋙ (Wire S).op ⋙ r.F)
    (fun a => (r.mass_obj _).trans (wt_wire S a))
    (fun _ => r.neutral' _)

theorem rack_pair (α β : Type) [FinAlphabet α] [FinAlphabet β] :
    (rack S r).pair α β =
      μIso r.F _ _ ≪≫
        r.F.mapIso ((μIso (Wire S) (.of α) (.of β)).op.symm) := by
  apply Iso.ext
  have aux {X} {Y} (f : X ⟶ ((Wire S).op ⋙ r.F).obj Y) :
      f ≫ ((Wire S).op ⋙ r.F).map (𝟙 Y) = f := by
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  exact aux _

abbrev Reads {C : Alphabet} (x : Point S C)
    (f : Score (Cut ((rack S r).obj C))) :=
  Sound S.toHSystem r x f

variable {S r} {C D : Alphabet}

theorem Reads.move {x : Point S C} {f} (h : Reads S r x f) (e : C ≃ D) :
    Reads S r ((Wire S).mapIso (Alphabet.iso e) ◃ x) ((rack S r).move e ▶ₛ f) :=
  h.act ((Wire S).mapIso (Alphabet.iso e))

theorem Reads.pair {x : Point S C} {y : Point S D} {f g}
    (h : Reads S r x f) (j : Reads S r y g) :
    Reads S r (C := C ⊗ D) (μIso (Wire S) C D ◃ (x ⊗ₛ y))
      ((rack S r).pair C D ▶ₛ (f ⊠ₛ g)) := by
  rw [rack_pair]
  exact (Score.slideIso_trans ..).symm ▸ (h.ten j).act (μIso (Wire S) C D)

theorem build (Q : Bouquet S) (dyadic : ∀ X, HasDyadic (Q.set none X))
    (r : Horizontal S.toSystem S.h A) :
    Nonempty (BitDeck A) := by
  choose read hr using fun (α : Alphabet) (o : Obs α) =>
    show ∃ f, Reads S r (sight S o) f from exists_sound _ _ (h_sight ..)
  choose minus hm using fun (α : Alphabet) =>
    show ∃ f, Reads S r (pole S (-1) α) f from exists_sound _ _ (h_pole ..)
  refine ⟨{
    toBitRack := rack S r
    read := fun {α} _ o => read (.of α) o
    minus := fun α _ => minus (.of α)
    read_hyaline := fun {α} _ o => (hr (.of α) o).hyaline
    minus_hyaline := fun α _ => (hm (.of α)).hyaline
    read_law := ?_
    move_read := ?_
    pair_read := ?_
    minus_law := ?_
    move_minus := ?_
    pair_minus := ?_
    full_add_minus := ?_ }⟩
  · intro α _ o
    apply (hr (.of α) o).gaussian (wt_wire ..)
    rw [← norm_sight S (A := .of α) o]
    exact (dyadic _).gaussian (sight_mem S Q (A := .of α) o)
  · intro α β _ _ e o
    have h := (hr (.of α) o).move (D := .of β) e
    rw [move_sight] at h
    exact h.uniq (hr _ _)
  · intro α β _ _ o p
    have h := (hr (.of α) o).pair (hr (.of β) p)
    rw [pair_sight] at h
    exact h.uniq (hr _ _)
  · intro α _
    apply (hm (.of α)).gaussian (wt_wire ..)
    have hn : dist 0 (pole S (-1) (.of α)) ^ 2 = Real.log (Nat.card α) := by
      rw [norm_pole, neg_sq, one_pow, one_mul]
    rw [← hn]
    exact (dyadic _).gaussian (pole_mem S Q (-1) (.of α))
  · intro α β _ _ e
    have h := (hm (.of α)).move (D := .of β) e
    rw [move_pole] at h
    exact h.uniq (hm _)
  · intro α β _ _
    have h := (hm (.of α)).pair (hm (.of β))
    rw [pair_pole] at h
    exact h.uniq (hm _)
  · intro α _
    have h := (hr (.of α) full).plus (hm (.of α))
    rw [sight_full_plus] at h
    exact h.uniq Sound.zero

end BSD.H2.Binary

end OAI.NumberTheory.BirchSwinnertonDyer
