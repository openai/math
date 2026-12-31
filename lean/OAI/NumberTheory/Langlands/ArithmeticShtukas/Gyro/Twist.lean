module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fitted
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Sleeve
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pocket
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro.Charge
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Exposing a released panel
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro

open CategoryTheory.Langlands

open scoped Ac
open LatticeModifications Supply PIT Coat
variable {b : Bench} {X Y T E R U V : b.N} {d : Medium b.A}

def Spark (d : Medium b.A) (v : Coin b Y) (n : Mor R (Y ⊗ₒ E)) :=
  ∃ i o, d.admits i ∧ d.admits o ∧ v = cash n i.hom o.hom

variable {v : Coin b Y} {n : Mor R (Y ⊗ₒ E)}

lemma Spark.exposes (h : Spark d v n) : Exposes v n := by
  obtain ⟨i,o,_,_,h⟩ := h
  exact ⟨_,_,h,i.hom_isIso,o.hom_isIso⟩

lemma Spark.ok (h : Spark d v n) (hn : d.ok (b.F.map n)) : d.ok v := by
  obtain ⟨_,_,hi,ho,rfl⟩ := h
  exact d.seq hi.1 (d.seq hn (d.seq (d.wl ho.1 _) (d.runit _)))

lemma Spark.move (h : Spark d v n) (c : d.Clear) (m : b.S.Move) :
    Spark d (b.s.move m v) n := by
  obtain ⟨i,o,hi,ho,rfl⟩ := h
  refine ⟨b.s.moveIso m i,b.s.moveIso m o,⟨c.move m hi.1, c.move m hi.2⟩,
    ⟨c.move m ho.1,c.move m ho.2⟩,?_⟩
  rw [cash, Stored.move_seq, Stored.move_seq, Stored.move_seq, Stored.move_wl,
    Stored.move_passive, Stored.move_passive]
  rfl

lemma Spark.mono (h : Spark d v n) {d' : Medium b.A}
    (le : ∀ {X Y} {f : b.Arr X Y}, d.ok f → d'.ok f) :
    Spark d' v n := by
  obtain ⟨i,o,hi,ho,h⟩ := h
  exact ⟨i,o,⟨le hi.1, le hi.2⟩,⟨le ho.1, le ho.2⟩,h⟩

lemma Spark.project (h : Spark d v n) (a : Mor Y X) :
    Spark d (v ≫ₐ b.F.map a) (n ≫ₐ (a ▷ₐ E)) := by
  obtain ⟨i,o,hi,ho,rfl⟩ := h
  refine ⟨i,o,hi,ho,?_⟩
  change (i.hom ≫ₐ b.F.map n ≫ₐ redeem Y o.hom) ≫ₐ b.F.map a =
    i.hom ≫ₐ _ ≫ₐ redeem _ _
  rw [Mor.seq_assoc, Mor.seq_assoc, redeem_natural, AF.map_seq, Mor.seq_assoc]

open Insert

lemma Spark.trim {p : Mor T (Y ⊗ₒ E)} {g : Mor R (T ⊗ₒ R)}
    (h : Spark d v (through p g)) (a : Mor Y X) :
    Spark d (v ≫ₐ b.F.map a) (through (p ≫ₐ (a ▷ₐ E)) g) := by
  have : through (p ≫ₐ (a ▷ₐ E)) g = through p g ≫ₐ (a ▷ₐ (E ⊗ₒ R)) := by
    simp only [through, wr_seq, Mor.seq_assoc, tAssoc_nat₁]
  rw [this]
  exact h.project a

private lemma cash_through (p : Mor T (Y ⊗ₒ E)) (g : Mor R (T ⊗ₒ R)) (i : Coin b R)
    (o : ReturnCoin b R) (u : ReturnCoin b E) :
    cash (through p g) i (redeem E o ≫ₐ u) =
      i ≫ₐ b.F.map g ≫ₐ redeem T o ≫ₐ b.F.map p ≫ₐ redeem Y u := by
  rw [← Mor.seq_assoc (redeem T o), redeem_natural, Mor.seq_assoc]
  rw [redeem_assoc]
  simp only [cash, through, AF.map_seq, Active.wl_seq, Mor.seq_assoc, redeem]

section
variable {p : Mor T (Y ⊗ₒ E)} {f : b.Arr U Y} {s : IsoA (b.F E) (b.F E)}
  {a : b.Arr T (U ⊗ₒ E)}

private lemma port
    (h : b.F.map p ≫ₐ b.A.wl Y s.hom = a ≫ₐ b.A.wr f E)
    (o : ReturnCoin b E) (c : b.A.Commute f o) :
    b.F.map p ≫ₐ redeem Y (s.hom ≫ₐ o) = a ≫ₐ redeem U o ≫ₐ f := by
  unfold Active.Commute at c
  rw [redeem,Active.wl_seq,Mor.seq_assoc,← Mor.seq_assoc,h,Mor.seq_assoc]
  rw [← Mor.seq_assoc (b.A.wr f E),c,Mor.seq_assoc,Active.wr_unit,redeem,Mor.seq_assoc]

lemma trigger_factored (c : d.Clear) (hs : d.admits s)
    (h : b.F.map p ≫ₐ b.A.wl Y s.hom = a ≫ₐ b.A.wr f E)
    (he : b.rank E = 1) (hr : b.rank R = 1) (g : Mor R (T ⊗ₒ R)) :
    ∃ v : Coin b U, Spark d (v ≫ₐ f) (through p g) := by
  obtain ⟨i,hi⟩ := c.full _ _ (b.rank_unit.trans hr.symm)
  obtain ⟨t,ht,hf⟩ := b.s.exists_tiny f
  obtain ⟨o,ho,ho'⟩ := c.iso (b.S.bank_top.sdiff ht) (he.trans b.rank_unit.symm)
  refine ⟨i.hom ≫ₐ b.F.map g ≫ₐ redeem T i.inv ≫ₐ a ≫ₐ redeem U o.hom,
    i, _, hi, ((d.addIso hi E).symm.trans (hs.trans ho)), ?_⟩
  change _ = cash _ _ (redeem E i.inv ≫ₐ s.hom ≫ₐ o.hom)
  rw [cash_through, port h _ (hf.commute ho' disjoint_sdiff_self_right)]
  simp only [Mor.seq_assoc]

end

variable {e : Socket b} {r : b.S.Region} {Γ : Sb (e.eye.eval Y)}

lemma Spark.localize (c : d.Clear) (h : Spark d v n)
    (hr : b.S.Bank r) (hs : e.fit.ctrl.Supports r Γ)
    (hv : (e.eye.map v).range ≤ Γ) :
    ∃ v : Coin b Y, Spark d v n ∧ b.s.Supports r v ∧ (e.eye.map v).range ≤ Γ := by
  obtain ⟨t,ht,le,hs'⟩ := hs.shrink
  obtain ⟨m,hm,hb,_⟩ := hr.fresh ht
  refine ⟨_,h.move c m,(b.s.supports_move m _).mono (hb.trans (sup_le le le_rfl)),?_⟩
  have hm' : (e.fit.ctrl.run m).wireSb Γ = Γ := hs'.fix hm
  rw [← Mor.push_top] at hv ⊢
  have t := (e.fit.ctrl.run m).wireSb_mono hv
  rw [RawPP.Hom.wireSb_push, RawPP.Hom.wireSb_top, hm'] at t
  rw [Bench.Eye.map_move, ← e.fit.move]
  exact t

theorem trigger (c : d.Clear) {p : Mor T (Y ⊗ₒ E)} {f : b.Arr U Y}
    {s : IsoA (b.F E) (b.F E)} {a : b.Arr T (U ⊗ₒ E)} (hs : d.admits s)
    (h : b.F.map p ≫ₐ b.A.wl Y s.hom = a ≫ₐ b.A.wr f E)
    (he : b.rank E = 1) (hr : b.rank R = 1) (g : Mor R (T ⊗ₒ R))
    (hb : b.S.Bank r) (hΓ : e.fit.ctrl.Supports r Γ) (hf : (e.eye.map f).range ≤ Γ) :
    ∃ v : Coin b Y, Spark d v (through p g) ∧ b.s.Supports r v ∧ (e.eye.map v).range ≤ Γ := by
  obtain ⟨v,hv⟩ := trigger_factored c hs h he hr g
  refine hv.localize c hb hΓ ?_
  rw [Bench.Eye.map_seq]
  exact (Mor.range_seq_le ..).trans hf

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro

/-!
## Covering a panel range after release
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro

open scoped Ac
open LatticeModifications Supply PIT Coat

section
variable {N C : Ac.{0}} [Tensor N] {F : AF N C}
  {X Y Z E : N}

/-- Packetized release equation. -/
def twist (a : Active F) (s : Mor (F E) (F E)) (f : Mor (F X) (F Y)) :=
  a.wl X s ≫ₐ a.wr f E ≫ₐ a.wl Y s

lemma twist_post (a : Active F) (s : Mor (F E) (F E)) (f : Mor (F X) (F Y)) (g : Mor Y Z) :
    twist a s f ≫ₐ F.map (g ▷ₐ E) = twist a s (f ≫ₐ F.map g) := by
  simp only [twist, Mor.seq_assoc, a.wl_natural, a.wr_seq, a.wr_passive]

lemma twist_cancel (a : Active F) {s : Mor (F E) (F E)} (hs : s ≫ₐ s = aid _)
    (f : Mor (F X) (F Y)) :
    twist a s f ≫ₐ a.wl Y s = a.wl X s ≫ₐ a.wr f E := by
  rw [twist,Mor.seq_assoc,Mor.seq_assoc,← a.wl_seq,hs,a.wl_aid,Mor.seq_aid]

end

variable {b : Bench} {X Y E R : b.N} {e : Socket b}
  {J : Sb (e.eye.eval Y)} {d : Medium b.A}

lemma eye_twist (e : Socket b) (s : b.Arr E E) (f : b.Arr X Y) :
    e.eye.map (twist b.A s f) = twist e.eye.active (e.eye.map s) (e.eye.map f) := by
  simp only [twist, Bench.Eye.map_seq, Bench.Eye.map_wr, Bench.Eye.map_wl]

lemma cyl_range (f : Mor (e.eye.eval X) (e.eye.eval Y)) (E : b.N) :
    cyl e E f.range = (e.eye.active.wr f E).range := by
  have h : e.fit.port.ten.cylSb E (⊤ : Sb (e.eye.eval X)) = ⊤ :=
    e.fit.port.ten.cyl_top E
  rw [cyl, ← Mor.push_top, TensorPP.cyl_push, h, Mor.push_top, ← e.fit.wr]

lemma cyl_mono (e : Socket b) (E : b.N) :
    Monotone (cyl e E (X := X)) :=
  e.port.ten.cyl_mono E

lemma cyl_stable (hj : e.ctrl.Supports ⊥ J)
    (s : Mor (e.eye.eval E) (e.eye.eval E)) :
    (e.eye.active.wl Y s).push (cyl e E J) ≤ cyl e E J := by
  have hw : e.eye.active.wl Y s = e.fit.port.ten.active.wl Y s := by
    rw [Active.wl, Active.wl, ← e.fit.wr]
  rw [hw]
  exact e.ctrl.apart hj (e.ctrl.stored.supports_top s) disjoint_bot_left

/-- Quota for coverage; the smaller the parameter, the closer to saturation. -/
structure Quota (J : Sb (e.eye.eval Y)) (L : Sb (e.eye.eval Y)) (δ : ℝ) : Prop where
  le : L ≤ J
  gap : (len _).sb J - (len _).sb L ≤ δ

lemma Quota.full (J : Sb (e.eye.eval Y)) : Quota J J 0 :=
  ⟨le_rfl, sub_self _ |>.le⟩

theorem Cover.twisted {δ : ℝ} {p : Mor (X ⊗ₒ E) (Y ⊗ₒ E)}
    {s : Mor (e.eye.eval E) (e.eye.eval E)} (hs : s ≫ₐ s = aid _)
    {f : Mor (e.eye.eval X) (e.eye.eval Y)}
    (hp : e.eye.eval.map p = twist e.eye.active s f)
    (he : b.rank E = 1) (hj : e.ctrl.Supports ⊥ J) (hq : Quota J f.range δ) :
    Cover e J p δ := by
  have hi (X : b.N) : (e.eye.active.wl X s).IsIso := by
    have t : (e.eye.active.wl X s ≫ₐ e.eye.active.wl X s) = aid _ := by
      rw [← Active.wl_seq, hs, Active.wl_aid]
    exact ⟨_,t,t⟩
  constructor
  · rw [hp,twist,(hi X).epic.range_seq,Mor.range_seq,← cyl_range]
    exact ((e.eye.active.wl Y s).push_mono (cyl_mono e E hq.le)).trans (cyl_stable hj s)
  · rw [hp,twist,Length.rk_epic_seq _ (hi X).epic,Length.rk_seq_monic _ _ (hi Y).monic,
      e.eye.rk_wr, he, mul_one]
    exact hq.gap

def Wrapped (d : Medium b.A) (f : b.Arr X Y) (p : Mor (X ⊗ₒ E) (Y ⊗ₒ E)) :=
  ∃ s : b.Arr E E, d.ok s ∧ s ≫ₐ s = aid _ ∧ b.F.map p = twist b.A s f

variable {f : b.Arr X Y} {p : Mor (X ⊗ₒ E) (Y ⊗ₒ E)}

lemma Wrapped.post (h : Wrapped d f p) {Z : b.N} (g : Mor Y Z) :
    Wrapped d (f ≫ₐ b.F.map g) (p ≫ₐ (g ▷ₐ E)) := by
  obtain ⟨s,ho,hs,hp⟩ := h
  exact ⟨s,ho,hs,by rw [AF.map_seq,hp,twist_post]⟩

lemma Wrapped.mono (h : Wrapped d f p) {d' : Medium b.A}
    (le : ∀ {X Y} {f : b.Arr X Y}, d.ok f → d'.ok f) :
    Wrapped d' f p := by
  obtain ⟨s,ho,hs,hp⟩ := h
  exact ⟨s,le ho,hs,hp⟩

lemma Wrapped.ok (h : Wrapped d f p) (hf : d.ok f) : d.ok (b.F.map p) := by
  obtain ⟨s,ho,-,hp⟩ := h
  rw [hp]
  exact d.seq (d.wl ho _) (d.seq (d.wr hf _) (d.wl ho _))

lemma Wrapped.cover {δ : ℝ} (h : Wrapped d f p) (he : b.rank E = 1)
    (hj : e.ctrl.Supports ⊥ J) (hq : Quota J (e.eye.map f).range δ) :
    Cover e J p δ := by
  obtain ⟨s,-,hs,hp⟩ := h
  have hp' : e.eye.eval.map p = _ := congrArg (fun x => e.eye.map x) hp
  rw [eye_twist] at hp'
  refine Cover.twisted ?_ hp' he hj hq
  rw [← Bench.Eye.map_seq, hs]
  exact e.eye.view.map_aid _

lemma Wrapped.ignite (h : Wrapped d f p) (c : d.Clear)
    (he : b.rank E = 1) (hr : b.rank R = 1) (g : Mor R ((X ⊗ₒ E) ⊗ₒ R))
    {r} (hb : b.S.Bank r) (hJ : e.ctrl.Supports r J)
    (hf : (e.eye.map f).range ≤ J) :
    ∃ v : Coin b Y, Spark d v (Insert.through p g) ∧ b.s.Supports r v ∧
      (e.eye.map v).range ≤ J := by
  obtain ⟨s,ho,hs,hp⟩ := h
  have ha : d.admits (X := E) (Y := E) ⟨s,s,hs,hs⟩ := ⟨ho,ho⟩
  refine trigger (a := b.A.wl _ s) c ha ?_ he hr g hb hJ hf
  rw [hp]
  exact twist_cancel _ hs _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro
