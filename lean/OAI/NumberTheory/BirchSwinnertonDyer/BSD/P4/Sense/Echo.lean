module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Drift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Pilot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.White
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Walk

/-!
# The error term comparing a crew to a walk

`Crew.echo` lives on each channel; `Crew.Match` is the assertion
that this error vanishes everywhere. Reduce matching to smaller
seams (`match_pair`) and up to fee (`match_net`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 SharedCat Surf Patch _root_.CategoryTheory CategoryTheory Limits LegTwist
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}
variable [Finite I] [LinearOrder I] (S : Sense R p I)
variable {ps qs : List (Cut (SBase p I))} {rs : List (Cut (STw p I))}
variable {x y i : I} {E D : Cut Seam}

variable {S} {r : Crossing I} {bg : Option (Wrd I)} {d : Cut (SBase p I)}
variable {l : I → Leg} {s t u v : SBase p I}


namespace Crossing
variable (r)

abbrev both := [r.x, r.y]
abbrev Paid (E) (d : Cut (SBase p I)) := Walkable r.x r.y E (r.job p) d

omit [Finite I] [LinearOrder I] in section
lemma unaryX : r.X.axes ⊆ {r.src} := r.A.hull ..
lemma unaryY : r.Y.axes ⊆ {r.dest} := r.A.hull ..

lemma src_mem : r.src ∈ r.both := by
  rw [src,both]
  cases r.o <;> simp

lemma dest_mem : r.dest ∈ r.both := by
  rw [dest,both]
  cases r.o <;> simp
end

end Crossing

namespace Channel
variable (c : S.Channel r.x r.y E ps) (bg)

include c
lemma rides (w : r.Paid E d) : S.Walk r.x r.y E ps (r.job p) d :=
  ⟨w,c.wade⟩

lemma mooredX : S.Moored (shallow ps) r.src := c.harbor _ r.src_mem
lemma mooredY : S.Moored (shallow ps) r.dest := c.harbor _ r.dest_mem

abbrev whiteX := S.canvas r.A r.src r.cs bg c.mooredX
abbrev whiteY := S.canvas r.A r.dest r.cd bg c.mooredY

lemma boards : S.Restr (r.seam p E) (shallow ps) :=
  S.restr_cons.mpr ⟨c.edge, S.restr_nil _⟩

end Channel

variable (S)
abbrev route (r : Crossing I) (E ps) (d : Cut (SBase p I)) :=
  S.walk r.x r.y E ps (r.job p) d

variable {S}

namespace Crew
variable (f : S.Crew r bg E d)
variable (c : S.Channel r.x r.y E ps)

abbrev here := f.onSlot c.boards

abbrev move (l) (st : s + d.val ≤ t) :=
  (f.here c).app (atLeg l s) (atLeg l t) (atLeg_paid l st)

def ship (l) : Sat (S.raft (r.X.onRight bg) l ps) (S.raft (r.Y.onRight bg) l ps) d.val :=
  (f.here c).reindex (LegTwist.slice l).functor (fun _ => atLeg_paid l le_rfl)

open _root_.CategoryTheory.Functor CategoryTheory.Functor
variable (ψ : S.Spy r.both (bg.getD 1) l)

def aboard (i : r.ι) :=
  ((f.ship c l).append (whiskerLeft _ ((c.whiteY bg).π i))).comp (ψ.see c.harbor)

def echo (i : r.ι) :=
  f.aboard c ψ i -
    (∑ k, ((ψ.see c.harbor).prepend (whiskerLeft _ ((c.whiteX bg).π k))).comp
      (S.route r E ps d i k)).relax (add_comm ..).le

abbrev sound (i : r.ι) (st : s + (d.val + ψ.cost) ≤ t) :
    (S.slot (r.X.onRight bg) (shallow ps)).obj (atLeg l s) ⟶ (S.pond ps).obj t :=
  (f.echo c ψ i).app _ _ st

lemma sound_eq (i : r.ι) (su : s + d.val ≤ u) (ut : u + ψ.cost ≤ t)
    (sv : s + ψ.cost ≤ v) (vt : v + d.val ≤ t)
    {st : s + (d.val + ψ.cost) ≤ t} :
    f.sound c ψ i st =
      f.move c l su ≫ ((c.whiteY bg).π i).app _ ≫ ψ.watch c.harbor ut -
        ∑ k, ((c.whiteX bg).π k).app _ ≫ ψ.watch c.harbor sv ≫ (S.route r E ps d i k).app _ _ vt := by
  rw [sound,echo,aboard,Sat.sub_app,Sat.comp_app _ _ su ut,Sat.append_app, Category.assoc,
    Sat.relax_app, Sat.sum_app]
  simp_rw [Sat.comp_app _ _ sv vt, Sat.prepend_app, Category.assoc]
  rfl

section
variable (w : r.Paid E d) (k : S.Restr (shallow ps) (shallow qs))

@[reassoc] lemma res_move (l) (st : s + d.val ≤ t) :
    (S.res _ k).app (atLeg l s) ≫ f.move (c.res k) l st =
      f.move c l st ≫ (S.res _ k).app (atLeg l t) := by
  have h : ((f.here c).descend (k _) (k _)) = f.here (c.res k) :=
    Crew.descend_onSlot _ k
  rw [move, ← h]
  exact Sat.res_descend ..

include w c in
@[reassoc] lemma res_route (i j) (st : s + d.val ≤ t) :
    (QSlot.res _ _ _ k.pond).app s ≫ (S.route r E qs d i j).app _ _ st =
      (S.route r E ps d i j).app _ _ st ≫ (QSlot.res _ _ _ k.pond).app t :=
  congrArg (fun z => z.app _ _ st) ((c.rides w).walk_res k.pond i j).symm

variable (bg)
@[reassoc] lemma res_whiteX (j a) :
    (S.res _ k).app a ≫ (((c.res k).whiteX bg).π j).app a =
      ((c.whiteX bg).π j).app a ≫ (S.res _ k).app a :=
  NatTrans.congr_app ((S.res_canvas r.A _ r.cs bg c.mooredX k).π j) a

@[reassoc] lemma res_whiteY (j a) :
    (S.res _ k).app a ≫ (((c.res k).whiteY bg).π j).app a =
      ((c.whiteY bg).π j).app a ≫ (S.res _ k).app a :=
  NatTrans.congr_app ((S.res_canvas r.A _ r.cd bg c.mooredY k).π j) a

variable {bg}
include w in
lemma res_sound (i) (st : s + (d.val + ψ.cost) ≤ t) :
    (S.res _ k).app _ ≫ f.sound (c.res k) ψ i st =
      f.sound c ψ i st ≫ (QSlot.res _ _ _ k.pond).app t := by
  have ut := (add_assoc ..).le.trans st
  have vt := (add_right_comm ..).le.trans ut
  rw [sound_eq _ _ _ _ le_rfl ut le_rfl vt, sound_eq _ _ _ _ le_rfl ut le_rfl vt,
    Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.comp_sum, Preadditive.sum_comp]
  apply congrArg₂ (· - ·)
  · rw [res_move_assoc f c k, res_whiteY_assoc bg c k, ψ.res_watch c.harbor k,
      Category.assoc,Category.assoc]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [res_whiteX_assoc bg c k, ψ.res_watch_assoc c.harbor k, res_route c w k,
      Category.assoc,Category.assoc]

end

variable (w : r.Paid E d)

include w in
lemma sound_restrict (he : D ≤ E) (c : S.Channel r.x r.y D ps)
    (i) (st : s + (d.val + ψ.cost) ≤ t) :
    (f.restrict he).sound c ψ i st = f.sound (c.edge_mono he) ψ i st := by
  have hw : S.route r E ps d = S.route r D ps d :=
    ((c.edge_mono he).rides w).walk_restrict he c.wade.seam
  have ut := (add_assoc ..).le.trans st
  have vt := (add_right_comm ..).le.trans ut
  rw [sound_eq _ _ _ _ le_rfl ut le_rfl vt, sound_eq _ _ _ _ le_rfl ut le_rfl vt,
    hw,move,here,onSlot_restrict]

include w in
def drift (i : r.ι) (st : s + (d.val + ψ.cost) ≤ t) :
    S.Drift r.x r.y E ((S.X (r.X.onRight bg)).obj (atLeg l s)) t where
  val {_} c := (S.π _ _).app _ ≫ f.sound c ψ i st
  restrict {_ _} c k := by rw [Category.assoc,← res_sound f c ψ w k,π_res_app_assoc]

def Match :=
  ∀ ⦃ps⦄ (c : S.Channel r.x r.y E ps) ⦃l⦄ (ψ : S.Spy r.both (bg.getD 1) l)
    (i) ⦃s t⦄ (st : s + (d.val + ψ.cost) ≤ t), f.sound c ψ i st = 0

lemma drift_still {he : D ≤ E} (h : (f.restrict he).Match)
    (i) (st : s + (d.val + ψ.cost) ≤ t) :
    (f.drift ψ w i st).Still D := by
  intro ps c hk
  have c' : S.Channel r.x r.y D ps := ⟨c.left,c.right,hk⟩
  change (S.π _ _).app _ ≫ f.sound c ψ i st = _
  rw [← sound_restrict f ψ w he c', h,comp_zero]

lemma match_of_zero
    (h : ∀ ⦃l⦄ (ψ : S.Spy r.both (bg.getD 1) l) (i) ⦃s t⦄ (st : s + (d.val + ψ.cost) ≤ t),
      (f.drift ψ w i st).Zero) :
    f.Match := by
  intro ps c l ψ i s t st
  rw [← cancel_epi ((S.π _ _).app _), comp_zero]
  exact h ψ i st c

include w
lemma match_pair {a b : Cut Seam} (hab : a+b=E) (ap : apart a.val b.val)
    (ha : (f.restrict (le_self_add.trans hab.le)).Match)
    (hb : (f.restrict (le_add_self.trans hab.le)).Match) :
    f.Match :=
  f.match_of_zero w fun _ ψ i _ _ st => Drift.zero_pair r.ne w.compact hab ap
    (f.drift_still ψ w ha i st) (f.drift_still ψ w hb i st)

omit w in
lemma sound_shift (i) (st : s + (d.val + ψ.cost) ≤ t) (e : Cut (SBase p I)) :
    f.sound c ψ i st ≫ (S.pond ps).map (homOfLE (le_add_of_nonneg_right e.2)) =
      (S.slot (r.X.onRight bg) (shallow ps)).map
        (homOfLE (atLeg_mono l (le_add_of_nonneg_right e.2))) ≫
        f.sound c ψ i ((add_right_comm s e.val _).le.trans (add_le_add_left st e.val)) :=
  ((f.echo c ψ i).post _ _).trans
    ((f.echo c ψ i).pre (homOfLE (le_add_of_nonneg_right e.2)) _).symm

lemma match_net (n : ℕ)
    (h : ∀ ⦃ps⦄ (c : S.Channel r.x r.y E ps) ⦃l⦄ (ψ : S.Spy r.both (bg.getD 1) l)
      (i) (s) ⦃t⦄ (st : s + (n • S.unet.c r.src).val + (d.val + ψ.cost) ≤ t),
      (S.slot (r.X.onRight bg) (shallow ps)).map
        (homOfLE (atLeg_mono l (le_add_of_nonneg_right (n • S.unet.c r.src).2))) ≫
        f.sound c ψ i st = 0) :
    f.Match :=
  f.match_of_zero w fun _ ψ i _ _ st => Drift.zero_net r.ne w.compact r.src_mem n
    (fun _ c => by
      change ((S.π _ _).app _ ≫ f.sound c ψ i st) ≫ _ = _
      rw [Category.assoc,sound_shift f c ψ i st (n • S.unet.c r.src),h,comp_zero])

end Crew
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
