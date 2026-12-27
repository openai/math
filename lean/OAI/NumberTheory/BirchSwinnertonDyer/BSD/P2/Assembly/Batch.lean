module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly.Parcel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly.Fol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AssemblyRestrict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectator
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth

/-!
# One batch in the Følner assembly

A station, a Følner window indexing seats, and a neutral bundle
serving as an equalizing weight. For any width `v`, we solve
the deal (exactly, at `small v`) by averaging over seats.
For the pin moves we have the composition and other relations
up to the fringe of the window.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter
open scoped Classical

namespace BSD.P2.Assembly
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat

variable {ι : Type} {P : ι → Pencil} {r : Factorial} {a : ι → ℚ} {t : Tariff}

structure Batch (r : Factorial) (P : ι → Pencil) (a : ι → ℚ) (t : Tariff) (i : Index ι) where
  Ω : Window i
  axes : Finset ι
  includes : i.2.2 ⊆ axes
  s : Station (reference r (P ∘ (Subtype.val : axes → _)) (a ∘ Subtype.val)) t Ω.W
  coin : s.A.C
  [neutral : Neutral coin]
  equalize : mass coin = (Fintype.card Ω.E : ℝ)⁻¹

attribute [instance] Batch.neutral

namespace Batch
variable {i : Index ι} (b : Batch r P a t i)

def seat (v : ℝ) (e : b.Ω.E) : Seat :=
  ⟨b.Ω.prior v e,b.Ω.big v e,b.Ω.pin v e⟩

abbrev obj (v : ℝ) : b.s.A.C :=
  ⨁ fun e => b.s.obj (b.seat v e) ⊗ b.coin

def tab (v : ℝ) : Table (P ∘ (Subtype.val : b.axes → _)) (Cut (b.obj v)) :=
  Table.merge (pack (fun _ => b.coin)) (fun e => b.s.lot (b.seat v e))

lemma width_seat (v e) :
    b.Ω.W - (b.seat v e).prior.width = small i v := by
  dsimp [seat]; rw [b.Ω.width]; ring

lemma deal (v : ℝ) :
    Deal (reference r (P ∘ (Subtype.val : b.axes → _)) (a ∘ Subtype.val)) t (small i v) (cutTests _) (b.tab v) := by
  refine pack_deal _ ?_ (fun e => ?_)
  · simp [b.equalize]
  · simpa only [b.width_seat] using b.s.deal_lot (b.seat v e)

lemma tab_zero (v : ℝ) : (b.tab v).cut 0 = ⊤ := by
  simp [tab,Table.merge,b.s.zero_lot,pack_top]

lemma mass_obj (v) : mass (b.obj v) = (small i v)⁺ := by
  have h := (b.deal v).models.size_eq le_rfl
  rw [tab_zero,size_top,Pole.width_zero,sub_zero] at h
  exact h

variable {u v w : ℝ} {Q D : Pole}

/-- Full blocks on the core of the window. -/
def center (v : ℝ) : Cut (b.obj v) :=
  pack (fun _ => b.coin) (fun e => if e ∈ b.Ω.core then ⊤ else ⊥)

lemma size_center (v : ℝ) :
    size (b.center v) = (small i v)⁺ * ((b.Ω.core.card : ℝ) / Fintype.card b.Ω.E) := by
  rw [center,size_pack]
  have aux (e : b.Ω.E) :
      size (if e ∈ b.Ω.core then (⊤ : Cut (b.s.obj (b.seat v e))) else ⊥) =
        if e ∈ b.Ω.core then (small i v)⁺ else 0 := by
    split
    · rw [size_top]; exact (b.s.mass_obj _).trans (congrArg _ (b.width_seat ..))
    · exact size_bot
  simp_rw [aux, b.equalize, ← Finset.sum_mul, ← Finset.sum_filter]
  simp
  ring

def Hit (u v : ℝ) (Q : Pole) (e f : b.Ω.E) :=
  (b.seat u e).prior = (b.seat v f).prior + Q

def HitCore (u v : ℝ) (Q : Pole) :=
  ∀ e ∈ b.Ω.core, ∃ f, b.Hit u v Q e f

private lemma uniq {e f f' : b.Ω.E} (h : b.Hit u v Q e f) (k : b.Hit u v Q e f') : f = f' :=
  b.Ω.inj v (add_right_cancel (h.symm.trans k))

abbrev inj (v e) : b.s.obj (b.seat v e) ⊗ b.coin ⟶ b.obj v :=
  biproduct.ι (fun j => b.s.obj (b.seat v j) ⊗ b.coin) e

abbrev lane (u v e f) :=
  b.s.lane (b.seat u e) (b.seat v f) ▷ b.coin

/-- Match each source block to the unique target seat, whenever
there is one; otherwise send to zero. -/
def incl (u v : ℝ) (Q : Pole) : b.obj u ⟶ b.obj v :=
  biproduct.desc (fun e =>
    if h : ∃ f, b.Hit u v Q e f then b.lane u v e h.choose ≫ b.inj v h.choose else 0)

private lemma incl_hit {e f} (h : b.Hit u v Q e f) :
    b.inj u e ≫ b.incl u v Q = b.lane u v e f ≫ b.inj v f := by
  have k : ∃ f, b.Hit u v Q e f := ⟨f,h⟩
  rw [inj,incl,biproduct.ι_desc,_root_.dite_eq_left k,b.uniq k.choose_spec h]

lemma incl_zero (u : ℝ) : b.incl u u 0 = 𝟙 _ := by
  refine biproduct.hom_ext' _ _ fun e => ?_
  have h : b.Hit u u 0 e e := (add_zero _).symm
  rw [b.incl_hit h,lane,b.s.lane_id]
  simp

private lemma pack_low {v} (x : ∀ e, Cut (b.s.obj (b.seat v e))) (e) :
    pushCut (b.inj v e) (x e ⊗ₖ ⊤) ≤ pack (fun _ => b.coin) x :=
  pushCut_le_blocks (X := fun j => b.s.obj (b.seat v j) ⊗ b.coin) (fun j => x j ⊗ₖ ⊤) e

private lemma pack_high {v} {x : ∀ e, Cut (b.s.obj (b.seat v e))} {K : Cut (b.obj v)}
    (h : ∀ e, pushCut (b.inj v e) (x e ⊗ₖ ⊤) ≤ K) :
    pack (fun _ => b.coin) x ≤ K :=
  Finset.sup_le (fun e _ => h e)

private lemma kill {Z : b.s.A.C} (f : b.obj v ⟶ Z)
    (hf : ∀ e ∈ b.Ω.core, b.inj v e ≫ f = 0) :
    pushCut f (b.center v) ≤ ⊥ := by
  rw [pushCut_le_iff]
  apply pack_high
  intro e
  rw [← pushCut_le_iff, ← pushCut_comp]
  split
  · rename_i he; rw [hf e he, pushCut_zero]
  · rw [bot_tensorCut, pushCut_bot]

lemma incl_add (hq : 0 ≤ Q) (hd : 0 ≤ D)
    (h : b.HitCore u v Q) (k : b.HitCore u w (Q + D)) :
    pushCut ((b.incl u v Q ≫ b.incl v w D) - b.incl u w (Q+D))
      (b.center u) ≤ ⊥ := by
  apply b.kill
  intro e he
  obtain ⟨f,hf⟩ := h e he
  obtain ⟨z,hz⟩ := k e he
  have mid : b.Hit v w D f z := by
    apply add_right_cancel (b := Q)
    rw [← hf,hz]
    abel
  have step := b.s.lane_add (hf.ge.trans' (le_add_of_nonneg_right hq))
    (mid.ge.trans' (le_add_of_nonneg_right hd))
  rw [Preadditive.comp_sub, ← Category.assoc, b.incl_hit hf,
    Category.assoc, b.incl_hit mid, b.incl_hit hz, ← Category.assoc]
  unfold lane
  rw [← comp_whiskerRight,step,sub_self]

/-- Image agrees away from the window fringe. -/
structure Wrap (v : ℝ) (a c : Cut (b.obj v)) : Prop where
  le : a ≤ c
  core : c ⊓ b.center v ≤ a

private lemma inch (hback : b.HitCore v u (-Q))
    (x : ∀ e, Cut (b.s.obj (b.seat u e)))
    (y : ∀ f, Cut (b.s.obj (b.seat v f)))
    (walk : ∀ {e f}, b.Hit u v Q e f →
      pushCut (b.s.lane (b.seat u e) (b.seat v f)) (x e) = y f) :
    b.Wrap v
      (pushCut (b.incl u v Q) (pack (fun _ => b.coin) x))
      (pack (fun _ => b.coin) y) := by
  have on {e f} (h : b.Hit u v Q e f) :
      pushCut (b.incl u v Q) (pushCut (b.inj u e) (x e ⊗ₖ ⊤)) =
      pushCut (b.inj v f) (y f ⊗ₖ ⊤) := by
    rw [← pushCut_comp,b.incl_hit h,pushCut_comp,lane,pushCut_whiskerRight,walk h]
  constructor
  · rw [pushCut_le_iff]
    apply pack_high
    intro e
    rw [← pushCut_le_iff]
    by_cases h : ∃ f, b.Hit u v Q e f
    · obtain ⟨f,hf⟩ := h
      rw [on hf]
      exact b.pack_low y f
    · rw [← pushCut_comp,inj,incl,biproduct.ι_desc,_root_.dite_eq_right h,pushCut_zero]
      exact bot_le
  · rw [center,← pack_inf]
    apply pack_high
    intro f
    split
    · rename_i hf
      obtain ⟨e,he⟩ := hback f hf
      have h : b.Hit u v Q e f := by rw [Hit,he,add_assoc,neg_add_cancel,add_zero]
      rw [inf_top_eq, ← on h]
      exact pushCut_mono _ (b.pack_low x e)
    · rw [inf_bot_eq,bot_tensorCut,pushCut_bot]
      exact bot_le

lemma incl_cut (hq : 0 ≤ Q) (hd : 0 ≤ D)
    (hback : b.HitCore v u (-Q)) :
    b.Wrap v (pushCut (b.incl u v Q) ((b.tab u).cut D)) ((b.tab v).cut (Q+D)) :=
  b.inch hback _ _ (fun h => b.s.lane_cut hq h hd)

lemma incl_jet (hq : 0 ≤ Q) (hback : b.HitCore v u (-Q)) (j z a) :
    b.Wrap v (pushCut (b.incl u v Q) ((b.tab u).jet j z a))
      ((b.tab v).jet j z a ⊓ (b.tab v).cut Q) := by
  dsimp only [tab,Table.merge]
  rw [← pack_inf]
  exact b.inch hback _ _ (fun h => b.s.lane_jet hq h ..)


def extend (v : ℝ) : Table P (Cut (b.obj v)) where
  cut := (b.tab v).cut
  jet j := if h : j ∈ b.axes then (b.tab v).jet ⟨j,h⟩ else fun _ _ => ⊥

lemma jet {v : ℝ} {j} (hj : j ∈ b.axes) :
    (b.extend v).jet j = (b.tab v).jet ⟨j,hj⟩ := _root_.dite_eq_left hj

lemma extended [arith : ∀ i, (P i).IsArith] (ha : ∀ i, 0 < a i) (v)
    {κ : Type} [Finite κ] (f : κ ↪ ι) (hf : ∀ j, f j ∈ b.axes) :
    Deal (reference r (P ∘ f) (a ∘ f)) t (small i v) (cutTests _) ((b.extend v).restrict f) := by
  let g : κ ↪ b.axes := ⟨fun j => ⟨f j, hf j⟩,
    fun _ _ h => f.injective (congrArg Subtype.val h)⟩
  have eq : (b.extend v).restrict f = (b.tab v).restrict g :=
    Table.ext rfl (funext fun j => b.jet (hf j))
  rw [eq]
  have h := b.deal v
  refine ⟨?_, h.price, fun i => h.jet (g i), h.span, h.direct⟩
  refine ⟨h.models.sup,h.models.size_eq,fun i => h.models.jet_le (g i), ?_⟩
  intro p hp
  have l := h.models.law hp
  have hp : ∀ j, (P ∘ f) j = (P ∘ Subtype.val) (g j) := fun _ => rfl
  have hw : ∀ j, (a ∘ f) j = (a ∘ Subtype.val) (g j) := fun _ => rfl
  refine ⟨fun m => l.scores (Marker.map g hp m), fun m z => ?_, fun e z => ?_⟩
  · exact (l.level (Marker.map g hp m) z).trans (by cases m <;> rfl)
  · rw [← reference_rename g g.injective hp hw (fun j => arith j) (fun j => ha j),
      ← l.size_eval, Term.eval_rename]

end Batch
end BSD.P2.Assembly

end OAI.NumberTheory.BirchSwinnertonDyer
