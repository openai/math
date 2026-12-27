module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Settle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Stamina

/-!
# Yaw in sensors

On a short edge, an operation of small fee becoming invertible on
slots with an extra probe on either end.
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.SharedCat.Sat
open QSlot

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* C] [Abelian C]
    {F G : T ⥤ C} {ps qs : List (Cut T)} {d : T}
    {f : Sat (QSlot F ps) (QSlot G ps) d}


lemma invert_on_extra {hF : Restr F ps (qs ++ ps)} {hG : Restr G ps (qs ++ ps)}
    (hf : (f.descend hF hG).IsInvertible) : (f.qslot qs).IsInvertible := by
  have hs (X : T ⥤ C) : Restr (QSlot X ps) (qs ++ ps) qs := by
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact killed _ h
    · exact (killed X h).of_epi (π _ qs)
  refine IsInvertible.res (IsInvertible.of_app₀ (fun x => ?_)) (hs F) (hs G)
  have := hf.app₀ x
  rw [← isIso_comp_right_iff _ ((absorbIso hG).hom.app _),qslot_absorbIso_hom _ hF]
  infer_instance

end BSD.SharedCat.Sat


namespace BSD.P4.Short
open P2 Log Filter SharedCat

variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
    {p : Nat.Primes} {a c : Wrd I} {S : Sense R p I}
    {ps qs : List (Cut (STw p I))} {x y d : STw p I} {f : WOp a c}

/-- An allowed fee d. -/
structure Allowed (S : Sense R p I) (ps : List (Cut (STw p I)))
    (d : STw p I) (f : WOp a c) : Prop where
  heard : f.Heard S ps
  cost : STw.ofTT p f.cost ≤ d

namespace Allowed

def sat (h : Allowed S ps d f) :
    Sat (S.slot a ps) (S.slot c ps) d :=
  (f.eval S ps).relax h.cost

variable (h : Allowed S ps d f)
include h

lemma vote (hxy : x + d ≤ y) : S.Vote ps x y f :=
  ⟨h.heard,(add_le_add le_rfl h.cost).trans hxy⟩

lemma res (r : S.Restr ps qs) : Allowed S qs d f :=
  ⟨h.heard.res r,h.cost⟩

lemma cons (q) : Allowed S (q :: ps) d f :=
  h.res (S.restr (List.subset_cons_of_subset _ (List.Subset.refl _)))

lemma descend (r : S.Restr ps qs) :
    h.sat.descend (r _) (r _) = (h.res r).sat := by
  simp only [sat,Sat.descend_relax,h.heard.descend]

def Fast (i : I) : Prop :=
  ∃ᶠ q in large, (h.cons ((singleRail p).cut (unaryCut i q))).sat.IsInvertible

lemma reads {i : I} (hi : h.Fast i) :
    ReadsIso (singleRail p) h.sat i := by
  refine hi.mono fun q hq => ?_
  have r : S.Restr ps ((singleRail p).cut (unaryCut i q) :: ps) :=
    S.restr (List.subset_cons_of_subset _ (List.Subset.refl _))
  exact Sat.invert_on_extra (hF:=r _) (hG:=r _) ((h.descend r).symm ▸ hq)

end Allowed

lemma allowed_id (hd : 0 ≤ d) :
    Allowed S ps d (.id a) :=
  ⟨by simp, by simpa⟩

variable {o : Ends I}

/-- Allowed at this fee, invertible after adding a suitable unary probe. -/
structure Quick (o : Ends I) (S : Sense R p I) (ps : List (Cut (STw p I)))
    (d : STw p I) (f : WOp a c) : Prop where
  allowed : Allowed S ps d f
  fast (i : I) : i ∈ o.set → allowed.Fast i

variable {α : Type} {u : α → ℝ} {E : Edge u} {D e : OrdTw I} {r : Rates}

/-- Length bound on any cokernel. -/
structure LowLoss {C : Type*} [Category* C] [Abelian C] (L : Len C ENNReal)
    {X Y : C} (f : X ⟶ Y) (z : ENNReal) : Prop where
  cost {Z : C} {g : Y ⟶ Z} : IsSES f g → L Z ≤ z

lemma lowLoss {C : Type*} [Category* C] [Abelian C] {L : Len C ENNReal}
    {X Y : C} {f : X ⟶ Y} {z} (h : L (cokernel f) ≤ z) :
    LowLoss L f z := by
  refine ⟨fun {Z} {g} w => ?_⟩
  have := w.epi
  have := epi_of_epi_fac (cokernel.π_desc f g w.zero)
  exact (L.len_le_of_epi (cokernel.desc f g w.zero)).trans h

/-- Pointwise yaw bound. -/
lemma Quick.bound {i : α} (h : Quick o S ps ((singleRail p).lin e) f)
    (r : Rates) (scale : Scale S r)
    (tr : Transfer o.x o.y (price S r a) (price S r c))
    (fee : Fee (E.w i) (E.ε i) o.x o.y e)
    (wide : (o.link E i).Outside (safe a) D)
    (panel : ps = [(singleRail p).cut (o.link E i).cut])
    (top : singleRail p D + (singleRail p).lin e = y)
    (v : S.Vote ps (singleRail p D) y f) :
    Mono v.arrow ∧
      LowLoss S.len v.arrow (ENNReal.ofReal (E.ε i * E.w i *
        (yaw (o.link E i) (price S r a) (price S r c) *
          (price S r a).box D o.set))) := by
  subst y
  subst ps
  have hx := h.allowed.reads (h.fast _ o.x_mem)
  have hy := h.allowed.reads (h.fast _ o.y_mem)
  have hb := scale.turn (x := a) (y := c) (L := o.link E i) (e := e)
    ⟨E.flash i,(E.ε_small i).trans (by norm_num),tr,fee⟩ hx hy wide
  exact ⟨hb.1, without_expected_type lowLoss hb.2⟩

end BSD.P4.Short

namespace BSD.P4.Short
open P2 Log SharedCat

variable {α I K : Type} [Finite I] [LinearOrder I] {b : Budget α} {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R}
    {A : Net.Walls α K} {B : Net.Walls α I}

variable {w z : α × ℕ → Wrd I}
    {f : ∀ i, WOp (w i) (z i)} {x y t : OTb b.bump I} {P : Panel b.bump I}
    {o : Ends I} {E : Edge b.bump.u} {n : α × ℕ → ℕ} {m : Cost b I}

/-- Yaw-capable, arriving with twist shift t. -/
structure Propel (o : Ends I) (E : Edge b.bump.u) (R : Realization) [R.World]
    (B : Net.Walls α I) (P : Panel b.bump I)
    (f : ∀ i, WOp (w i) (z i)) (t : OTb b.bump I) : Prop where
  fee (i) : Fee (E.w i) (E.ε i) o.x o.y (t.eval i)
  tr (s : Sonde R b.bump B) (r : Rates) :
    Transfer o.x o.y (price s.sense r (w s.i)) (price s.sense r (z s.i))
  quick (s : Sonde R b.bump B) :
    Quick o s.sense (P.on s) ((plate s).lin t) (f s.i)

lemma Propel.vote (hp : Propel o E R B P f t) (h : x+t ≤ y) :
    Vote R B P x y f :=
  ⟨fun s => (hp.quick s).allowed.vote (by rw [← TMap.add]; exact (plate s).monotone h)⟩


omit [LinearOrder I] [R.World] in
lemma Meter.outside [LinearOrder I] {b : Budget α} {R : Realization} [R.World]
    {B : Net.Walls α I} {w : α × ℕ → Wrd I}
    {x : OTb b.bump I} {o : Ends I} {E : Edge b.bump.u} {m : Cost b I}
    (h : Meter b w m)
    (hx : Room (rate₀ b) o.set x m)
    (s : Sonde R b.bump B) :
    (o.link E s.i).Outside (safe (w s.i)) (x.eval s.i) := by
  obtain ⟨_,ha,hle⟩ := hx
  refine ⟨_,(ha.wide.eval s.i).big.fits, fun i hi => ?_⟩
  rw [Pi.sub_apply]
  exact (add_le_add le_rfl ((h.covers i s.i).trans (hle i hi s.i))).trans (sub_add_cancel ..).le

omit [Finite I] [LinearOrder I] [R.World] in
lemma panel_link [Finite I] [LinearOrder I] {b : Budget α} {R : Realization} [R.World]
    {B : Net.Walls α I} {P : Panel b.bump I} {o : Ends I} {E : Edge b.bump.u}
    (cut : P.cuts = [o.cut E]) (s : Sonde R b.bump B) :
    P.on s = [(singleRail s.p).cut (o.link E s.i).cut] := by
  rw [Panel.on_eq,cut,List.map_singleton]
  congr 1
  exact Subtype.ext (congrArg (singleRail s.p).toFun (o.eval_cut E s.i))

namespace Echo

omit [Finite I] [LinearOrder I] [R.World] in
lemma iso_of [Finite I] [LinearOrder I] {b : Budget α} {R : Realization} [R.World]
    {Φ : Drapery.{u,v,w,h} R} {A : Net.Walls α K} {B : Net.Walls α I}
    {n : α × ℕ → ℕ}
    (e : Echo Φ b A B n) {X Y : Seen R b.bump B}
    (g : X ⟶ Y) (mono : ∀ s, Mono (g s))
    (tiny : ∀ {Z : Seen R b.bump B} {k : Y ⟶ Z},
      (∀ s, IsSES (g s) (k s)) → Tiny n Z) :
    IsIso (e.F.map g) := by
  have := (Pi.mono_iff _).mpr mono
  have h := IsSES.cokernel g
  exact (h.map e.F).isIso_f_iff.mpr (e.zero (tiny (k:=cokernel.π g)
    (fun s => h.map (Pi.eval _ s))))

lemma spin (e : Echo Φ b A B n) (gust : Gust b n E)
    (hw : Meter b w m) (hz : WrdCtrl (rate₀ b) z)
    (coast : Coast (rate₀ b) o E x m)
    (cut : P.cuts = [o.cut E])
    (hp : Propel o E R B P f t)
    (top : x+t=y) :
    IsIso (e.F.map (hp.vote top.le).arrow) := by
  choose r hr using fun s : Sonde R b.bump B => stamina s.sense
  have shift (s : Sonde R b.bump B) : plate s x + (plate s).lin t = plate s y := by
    rw [← TMap.add,top]
  have ans (s : Sonde R b.bump B) :=
    (hp.quick s).bound (e:=t.eval s.i) (r s) (hr s) (hp.tr s _) (hp.fee s.i)
      (hw.outside coast.hot.room s) (panel_link cut s)
      (shift s) ((hp.vote top.le).on s)
  apply e.iso_of _ (fun s => (ans s).1)
  intro Z k h
  rw [tiny_iff]
  have hw' := (hw.mild r).yaw (price_mild Sonde.sense r (hz.comp Sonde.i)) o E Sonde.i
  have hbox := (hw.mild r).box o.set (fun j _ => coast.hot.room.width j)
  exact gust.weigh (hw'.mul hbox) (fun s => (ans s).2.cost (h s))

end Echo
end BSD.P4.Short

end OAI.NumberTheory.BirchSwinnertonDyer
