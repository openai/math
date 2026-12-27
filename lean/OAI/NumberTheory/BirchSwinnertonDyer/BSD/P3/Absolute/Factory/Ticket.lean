module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Factory.Cue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Dispatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PriceGuard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Travel

/-!
# Play tickets

For each cue we get a ticket from finite box to jet prefix, epi with
prescribed kernel, compatible with coefficients and (using sufficiently
high depth) with any pass.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute.Factory

open P2 Raw SharedCat Filter
open scoped Cut Classical FastTower

variable {C : P4.Context} {b : Cabin C} {p : Nat.Primes} {D E : Sheet C} {a a' : Spokes} {M : FAb}


abbrev tune (p : Nat.Primes) (D : Sheet C) (a : Spokes) (M : FAb) :=
  (D.wide a M).band (v p)

namespace Band

variable (S : Band b p M)
variable {U : ZoneAt p} {l l' : ℝ} {n m : ℕ}

def ticket (h : b.Covers D a) (k : S.Cue a ⊤ l n) :
    S.B.obj (step b p a n) (tick b p D) ⟶ (tune p D a M).B 0 l :=
  (k.slice D).res ≫ (S.read _).hom ≫ (h.tape M (v p) 0 l).hom

lemma ticket_look (h : b.Covers D a) (k : S.Cue a ⊤ l n) (u : S.Cue a U l n) :
    S.ticket h k ≫ h.look M (v p) U 0 l = (u.zoom D).res ≫ (S.read _).hom := by
  rw [ticket,Category.assoc,Category.assoc,Cabin.Covers.tape_look,
    ← S.lift_read,Folio.Sends.res_comp_assoc]

lemma look_trace (h : b.Covers D a) (k : S.Cue a ⊤ l n) (u : S.Cue a U l n) :
    kernelSubobject (S.ticket h k ≫ h.look M (v p) U 0 l) =
      ⨆ e ∈ score b p a U l, S.B.ideal (step b p a n) (tick b p D) e := by
  rw [S.ticket_look h k u, Subobject.kernel_comp,
    Subobject.kernel_eq_bot_iff.mpr inferInstance, Subobject.pull_bot, (u.reads h).2]

lemma ticket_epi (h : b.Covers D a) (k : S.Cue a ⊤ l n) :
    Epi (S.ticket h k) := by
  have := h.iso_look_top M (v p) 0 l
  rw [← Category.comp_id (S.ticket h k), ← IsIso.hom_inv_id (h.look M (v p) ⊤ 0 l),
    ← Category.assoc, S.ticket_look h k k]
  have := (k.reads h).1
  infer_instance

lemma ticket_trace (h : b.Covers D a) (k : S.Cue a ⊤ l n) :
    kernelSubobject (S.ticket h k) =
      ⨆ e ∈ score b p a ⊤ l, S.B.ideal (step b p a n) (tick b p D) e := by
  have := h.iso_look_top M (v p) 0 l
  symm
  rw [← S.look_trace h k k, Subobject.kernel_comp,
    Subobject.kernel_eq_bot_iff.mpr inferInstance, Subobject.pull_bot]

abbrev turnBox (P : Box b.I p) (x) (f : M ⟶ M) := (P.page x).map (S.turn f.hom)

lemma ticket_coeff (h : b.Covers D a) (k : S.Cue a ⊤ l n) (f : M ⟶ M) :
    S.ticket h k ≫ ((D.coeff a f).localMap (v p)).app
        ((D.coeff_fits a f (v p)).refl 0) ((D.coeff_fits a f (v p)).refl l) =
      S.turnBox _ _ f ≫ S.ticket h k := by
  rw [ticket,Category.assoc,Category.assoc,h.tape_coeff, ← S.turn_read_assoc,
    Folio.Sends.res_nat_assoc _ (k.slice D)]

lemma ticket_tr (h : b.Covers D a) (k : S.Cue a ⊤ l n) (k' : S.Cue a ⊤ l' m)
    (e : l' ≤ l) (r : step b p a n ≤ step b p a m) :
    S.ticket h k ≫ (tune p D a M).tr le_rfl e =
      S.B.res r (tick b p D) ≫ S.ticket h k' := by
  rw [ticket,Category.assoc,Category.assoc,h.tape_tr, ← S.lift_read_assoc,
    Folio.Sends.res_comp_assoc,ticket,Folio.Sends.res_comp_assoc]

abbrev flow (p : Nat.Primes) (D E : Sheet C) (a a' : Spokes) (M : FAb) :=
  (D.shift E a a' M).localMap (v p)

lemma clear (s : Pass D E a a') (p : Nat.Primes) (M : FAb) :
    (flow p D E a a' M).Allows 0 0 :=
  s.integral M _ (by simp)

lemma sees (s : Pass D E a a') (h : b.Covers D a) (h' : b.Covers E a')
    (p : Nat.Primes) (M : FAb) (hl : 0 ≤ l') :
    ∃ l, (flow p D E a a' M).Allows l l' ∧ b.Reads M D E a a' (v p) 0 l 0 l' := by
  rcases eq_or_ne a.root a'.root with e | e
  · exact ⟨_,(s.strict e M (v p)).refl _, b.reads_same M s.sheet e _ le_rfl le_rfl⟩
  have nn := (a'.spoke a.root).revPrice_nonneg (v p) hl
  have g := (a'.spoke a.root).guards_revPrice (v p) hl
  exact ⟨_, s.allows_depth M e nn hl g,
    h.reads_guard h' M (v p) s.sheet s.star e nn hl g⟩

lemma ticket_pass (s : Pass D E a a') (h : b.Covers D a) (h' : b.Covers E a')
    (k : S.Cue a ⊤ l n) (k' : S.Cue a' ⊤ l' n)
    (f : (flow p D E a a' M).Allows l l') (g : b.Reads M D E a a' (v p) 0 l 0 l') :
    S.ticket h k ≫ (flow p D E a a' M).app (clear s p M) f =
      S.B.tr (Row.stage_le (floor_le b p s.star) n) (tick_mono b p s.sheet) ≫ S.ticket h' k' := by
  rw [ticket,Category.assoc,Category.assoc,h.tape_shift h' M (v p) s.sheet s.star g,
    ← S.lift_read_assoc,Folio.Sends.res_comp_assoc,ticket,Folio.Sends.res_comp_assoc]

/-! ## Opening -/

abbrev lid (b : Cabin C) (p : Nat.Primes) (D : Sheet C) :=
  (b.cover D).image (embed p)

lemma lid_le (P : Box b.I p) (D : Sheet C) :
    lid b p D ≤ P.page (tick b p D) :=
  Folio.le_of_subset le_rfl (List.nil_subset _)

def peg (hr : b.Room D) : (lid b p D).val S.X ≅ D.W.obj M.obj :=
  S.read _ ≪≫ hr.rectSec M

def hammer (hr : b.Room D) (P : Box b.I p) :
    D.W.obj M.obj ⟶ S.B.obj P (tick b p D) :=
  (S.peg hr).inv ≫ Folio.restrict _ (lid_le P D)

@[reassoc] lemma hammer_res (hr : b.Room D) {P Q : Box b.I p} (r : P ≤ Q) :
    S.hammer hr P ≫ S.B.res r _ = S.hammer hr Q := by
  rw [hammer,Category.assoc,Folio.Sends.res_comp]; rfl

lemma hammer_iso (hr : b.Room D) {P : Box b.I p} (e : P.active = ∅) :
    IsIso (S.hammer hr P) := by
  have r : P.page (tick b p D) ≤ lid b p D :=
    Folio.le_of_subset le_rfl (by simp [Row.pins,Row.members,e])
  have := (Folio.sends S.X (lid_le P D)).res_iso (Folio.sends _ r)
  unfold hammer; infer_instance

lemma hammer_coeff (hr : b.Room D) (P : Box b.I p) (f : M ⟶ M) :
    S.hammer hr P ≫ S.turnBox _ _ f = D.W.map f.hom ≫ S.hammer hr P := by
  have eq : (lid b p D).map (S.turn f.hom) ≫ (S.peg hr).hom =
      (S.peg hr).hom ≫ D.W.map f.hom := by
    rw [peg,Iso.trans_hom, S.turn_read_assoc, Category.assoc, hr.rect_coeff f]
  rw [hammer,Category.assoc,Folio.Sends.res_nat _ (Folio.sends S.X (lid_le P D)),
    ← cancel_epi (S.peg hr).hom,Iso.hom_inv_id_assoc, ← Category.assoc, ← eq,
    Category.assoc,Iso.hom_inv_id_assoc]

lemma hammer_slice (h : b.Covers D a) (k : S.Cue a ⊤ l n)
    (e : b.cover D ≤ b.slice D a (v p) 0 l) :
    (h.room.rectSec M).hom ≫ S.hammer h.room _ ≫ S.ticket h k =
      b.res M e ≫ (h.tape M (v p) 0 l).hom := by
  rw [← cancel_epi (S.read (b.cover D)).hom, ← S.lift_read_assoc,
    ← Category.assoc, ← Iso.trans_hom, ← peg,
    hammer, Category.assoc, Iso.hom_inv_id_assoc,ticket,Folio.Sends.res_comp_assoc]

/-- Wire through tickets is the jet expansion. -/
lemma hammer_jet (h : b.Covers D a) :
    ∃ j : D.W.obj M.obj ⟶ (tune p D a M).J 0,
      j ≫ (tune p D a M).jetι 0 = D.trigger a M ≫ (D.wide a M).expand (v p) ∧
      ∀ {l n} (k : S.Cue a ⊤ l n),
        S.hammer h.room _ ≫ S.ticket h k = j ≫ (tune p D a M).jetπ 0 l := by
  have le : b.upper D a 0 ≤ b.upper D a (Finsupp.single (v p) (-0)) :=
    b.upper_mono D a (by simp)
  have x := b.cover_le_page D a
  have y := b.page_le_upper D a
  obtain ⟨j,g,pr⟩ := h.read M (v p) 0
  refine ⟨(h.room.rectSec M).inv ≫ b.res M x ≫ b.res M y ≫ b.res M le ≫ j, ?_, ?_⟩
  · rw [Category.assoc,Category.assoc,Category.assoc,Category.assoc,g,
      ← cancel_epi (h.room.rectSec M).hom,Iso.hom_inv_id_assoc,h.seed_assoc,
      h.res_send_assoc M (show 0 ≤ Finsupp.single (v p) (-0 : ℝ) by simp)]
  · intro l n k
    rw [← cancel_epi (h.room.rectSec M).hom,
      S.hammer_slice h k (x.trans (y.trans (le.trans (b.upper_slice ..)))),
      Category.assoc,Iso.hom_inv_id_assoc,Category.assoc,Category.assoc,Category.assoc,pr,
      Folio.Sends.res_comp_assoc,Folio.Sends.res_comp_assoc,Folio.Sends.res_comp_assoc]

end Band
end BSD.P3.Absolute.Factory

end OAI.NumberTheory.BirchSwinnertonDyer
