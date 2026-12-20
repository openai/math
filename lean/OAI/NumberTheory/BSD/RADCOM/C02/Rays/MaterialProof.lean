module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Material
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Folio
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Pay
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.BoxPrice
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Realize
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.JetRowAPI
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.DigitAPI
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.BoxAPI
import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Screen
import OAI.NumberTheory.BSD.RADCOM.C02.Rays.BandPrice
import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Original

/-!
# Physical band caption and exact shear
-/

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rays
open Witt Dusk Filter CT Fan OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil

section
variable {S : Scene} {p : Nat.Primes} {α G : Type} [AddCommGroup G]

def Shadow (f : α → G) (x : Ledger S p α) (y : Ledger S p G) : Prop :=
  pre Prod.fst x + pre (fun z : α × G => z.2 - f z.1) y = pre Prod.fst x + pre Prod.snd y

namespace Shadow
variable {x : Ledger S p α} {y : Ledger S p G} {f : α → G}

lemma plus (h : Shadow f x y) (w) : Shadow f (w+x) y := by
  unfold Shadow
  rw [map_add, add_assoc, h, add_assoc]

lemma cash (h : Shadow f x y) (a b) : Shadow f (x + cash a) (y + cash b) := by
  unfold Shadow
  simp only [map_add, pre_cash]
  rw [add_add_add_comm, h, add_add_add_comm]

lemma rep (h : Shadow f x y) (J : Type) [Fintype J] :
    Shadow (fun z k => f (z k)) (repeatBy J x) (repeatBy J y) := by
  unfold Shadow
  simp only [repeatBy_apply, map_sum, pre_pre, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  let k (z : (J → α) × (J → G)) := (z.1 j, z.2 j)
  have e := congrArg (pre k) h
  rw [map_add, map_add, pre_pre, pre_pre, pre_pre] at e
  exact e

open OAI.NumberTheory.RankCircuits.Spectrum

lemma ask [Dusk.DigitAPI] [Finite α] [Nonempty α] [Finite G]
    (F : Frame S) (q : F.M) (f : α → G) {l : Folio p G F.M} (i : l.OK) :
    Shadow f (ask F q f l) (ask F q id l) := by
  unfold Shadow
  rw [pre_ask _ _ _ _ i, pre_ask _ _ _ _ i, pre_ask _ _ _ _ i]
  exact Down.ask_shear F q (f ∘ Prod.fst) Prod.snd i

end Shadow
end

variable {F : NF} {M : Tape.WeightPlan}

lemma shears_of_shadow {D : TPM.Deck E} {p : Nat.Primes}
    {A B : Ent.Reg M.scale} (f : Ent.Value A B)
    {x : Vox p (labels A)} {y : Vox p (labels B)}
    (h : ∀ᶠ n in Tape.limFilter, ∀ ι q, Shadow (f n) (x.bill D n ι q) (y.bill D n ι q)) :
    Shears D x y f := by
  refine h.mono fun n hn ι q => ?_
  rw [Vox.bill_act, Vox.bill_tensor, map_add, pre_pre, pre_pre]
  have e : Prod.snd ∘ (shearGate f n).symm =
      fun z : A n × B n => z.2 - f n z.1 := by
    funext z
    rw [sub_eq_add_neg]
    rfl
  rw [e]
  exact hn ι q

namespace BandCaption
open Dusk.Down

variable (D : TPM.Deck E) (v : FinPlace F) (R : Tape.Request F M)
  (W : Tape.Modulus) (L : Lamp R.B.band)

variable [Density] [Dusk.DigitAPI] [BranchAPI]

lemma shadow_stripe {n k : ℕ} [NeZero k] {t}
    {rs : List (Row v.1 (Tile.Box R.K k))}
    (h : Lamp.Ready (v.2.comp R.σ) R.B t n rs) (ht : 0 ≤ t)
    (ι) (q) :
    Shadow (Tile.code R.K k ∘ Tile.read)
      (stripe D v R W L t n ι q)
      (roll D.frm q id rs (up ι (L.depth t n))) := by
  have := R.ok.gal
  let g := up ι (L.depth t n)
  have i : Licit g := (L.radial ht n).licit ι
  let c := Tile.code R.K k
  let ts := rs.map (fun r => r.comp c)
  have ker (z) :
      (Witt.Rows.uniform ts (g z)).ker = jet (v.2.comp R.σ) 0 (CT.layers R.B n) (g z) := by
    have e : Witt.Rows.uniform ts (g z) = (Witt.Rows.uniform rs (g z)).comp c := by
      simp only [Witt.Rows.uniform, Witt.Rows.comp, ts, List.map_map]
      rfl
    rw [e]
    exact h.ker_code (L.depth_cap' ht _)
  have e : stripe D v R W L t n ι q =
      ask D.frm q Tile.read ((Folio.uniform rs g).comp c) := by
    have eq : (Folio.uniform rs g).comp c = Folio.uniform ts g := by
      simp only [Folio.comp,Folio.uniform,ts,List.map_map]
      rfl
    rw [eq]
    exact (branchLaw D.frm _).conversion _ _ _ i ts (.of_forall ker)
  rw [e, ask_comp]
  exact (Shadow.ask D.frm q _ (.uniform rs i)).plus _

abbrev tape (w : ℝ) := tapeDigit v.1 R.K R.d w

abbrev goal (w t : ℝ) : (tape v R w).Pos :=
  box (v.2.comp R.σ) R.d w R.B t

abbrev project (w : ℝ) := Tape.digit R.K R.d W v.1 w

variable [RowAPI] [BoxAPI] [RealizeAPI]

lemma single {n : ℕ} {w t}
    {rs : List (Row v.1 (Tile.Box R.K ((Tape.radix v.1 w).val n)))}
    (h : Lamp.Ready (v.2.comp R.σ) R.B t n rs) (ht : 0 ≤ t) :
    ∃ l, Specimen (goal v R w t) n l (L.fog v.1 t n) (t * v.1.val) ∧
      Make D (Lamp.slope t n) (l.ticket D) ∧
      ∀ ι q, Shadow (project v R W w n) (ticket D v R W L t n ι q) (l.ticket D ι q) := by
  have := R.ok.gal
  let l := (L.screen rs t n).copies (R.d.idx n)
  have good := L.screen_good rs ht n
  refine ⟨l,⟨good.copies _,?_⟩,?_⟩
  · intro r hr
    rw [goal, BoxAPI.box_val]
    exact Piece.trace_copies _ (L.trace_screen h ht hr)
  have eq (ι q) : l.ticket D ι q =
      repeatBy (R.d.idx n) (roll D.frm q id rs (up ι (L.depth t n))) + cash l.offset := by
    rw [Piece.ticket, good.ask_copies (R.d.idx n) D ι q, L.ask_screen D ι q rs ht n]
  constructor
  · exact (((Make.uniform id rs (by unfold Lamp.slope; positivity)
        (L.pulse_depth ht n)).copies (R.d.idx n)).cash l.offset).eq (fun ι q => (eq ι q).symm)
  · intro ι q
    rw [eq]
    exact ((shadow_stripe D v R W L h ht ι q).rep (R.d.idx n)).cash _ _

variable [JetRowAPI] {D v R W L} {x : Range v.1 (rows R W)}

lemma Starts.shear (s : Starts D v R W L x)
    {w t} (ht : 0 ≤ t) (hw : Precise v.1 w R.B t) :
    ∃ y, Sketch D (goal v R w t) y ∧ Shears D (x t) y (project v R W w) := by
  have := R.ok.gal
  let P (n) (z : Tilt → Base → Ledger D.S v.1 ((tape v R w).reg n)) : Prop :=
    ∀ ι q, Shadow (project v R W w n) ((x t).bill D n ι q) (z ι q)
  refine (make_sketch D (goal v R w t) P
    (by positivity : 0 ≤ t * v.1.val) (L.fog_loss v.1 ht) ?_).imp
      (fun y h => ⟨h.1,shears_of_shadow _ h.2⟩)
  filter_upwards [Lamp.ready_exists (v.2.comp R.σ) ht hw,Lamp.slope_le t,s.bill ht]
    with n hh e eq
  obtain ⟨_,hc⟩ := hh
  obtain ⟨l,u,m,g⟩ := single D v R W L hc ht
  exact ⟨l,u,m.mono e,fun ι q => by rw [eq]; exact g ι q⟩

end BandCaption

open BandCaption

public theorem material_service
    [Density] [RealizeAPI] [Dusk.DigitAPI] [BranchAPI] [RowAPI] [BoxAPI] [JetRowAPI]
    [Witt.DigitAPI] [BoxPriceAPI] [AskCopyAPI] [AskCostAPI] [PayAPI] :
    Material := by
  constructor
  intro D M
  refine ⟨sketch D M, (fun p => good_sketch (sketch_exists D)), ?_⟩
  intro F R W
  obtain ⟨L⟩ := lamp_exists R.B.band
  refine ⟨L.ψ,L.error,?_⟩
  intro v dvd
  obtain ⟨x,s⟩ := has_start D v R W L
  exact ⟨x,s.good dvd,s.bills,fun h => s.shear h.le⟩

end OAI.NumberTheory.BSD.RADCOM.Rays
