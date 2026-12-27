module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HeaderJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Flags
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zest.Atrium.Atrium
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardBallast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.ZipOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Restr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works.Inverted
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rep

/-!
# Both zippers with shifted prices

For weights in `[m,m+1]`, price ascent/descent at `-m` and `m+1` on
plus; on minus, `m+1` and `-m`. See `Atrium` for the chain argument.
Here, take width nominal at upper, allowing the lower widths on
either side to differ.

Transfer the resulting splitting to finite glasses and test by columns and rows.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zest
open Bead
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log

section

universe h

variable {I : Type*} [Finite I] [LinearOrder I]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {P Q : Type*} [Category.{h} P] [Preadditive P] [Category.{h} Q] [Preadditive Q]
    {a b t : T}
    {X Y : Sh I T (Obj P)} {y : P}

/-- A pair of complementary terms factoring the two ways. -/
def Projects (r : RepAt Y t y) (f : Sat X Y a) (g : Sat Y X b) (e : y ⟶ y) : Prop :=
  (∃ x, ∃ s : RepAt X (t-a) x, ∃ i,
    i ≫ s.send r (f.Γ.app _ _ (sub_add_cancel t a).le) = e) ∧
  (∃ x, ∃ s : RepAt X (t+b) x, ∃ i,
    r.send s (g.Γ.app _ _ le_rfl) ≫ i = 𝟙 y - e)

variable {r : RepAt Y t y} {f : Sat X Y a} {g : Sat Y X b} {e : y ⟶ y}

omit [LinearOrder I] in
lemma projects (r : RepAt Y t y)
    (rep : ∀ u, (reps P).essImage ((Γ X).obj u))
    (h : AbsExact (f.Γ.app _ _ (sub_add_cancel t a).le) (g.Γ.app _ _ le_rfl)) :
    ∃ e, Projects r f g e := by
  obtain ⟨_, ⟨s⟩⟩ := RepBy.exists_repBy (rep (t-a))
  obtain ⟨_, ⟨s'⟩⟩ := RepBy.exists_repBy (rep (t+b))
  obtain ⟨i,j,h⟩ := h.weak
  have e := congrArg (r.send r) h
  rw [RepBy.send_id, RepBy.send_add, RepBy.send_comp _ s, RepBy.send_comp _ s'] at e
  exact ⟨_, ⟨_, s, _, rfl⟩, _, s', _, by rw [e, add_sub_cancel_left]⟩

lemma Projects.push (pe : Projects r f g e)
    {F : P ⥤ Q} [F.Additive]
    {X' Y' : Sh I T (Obj Q)}
    {S : Txn (Obj.change F) (TMap.id T) X X'}
    {R : Txn (Obj.change F) (TMap.id T) Y Y'}
    {f' : Sat X' Y' a} {g' : Sat Y' X' b}
    (hf : S.Rel R f f') (hg : R.Rel S g g') (r' : RepAt Y' t (F.obj y))
    (hr : r.viaTxn R = r') :
    Projects r' f' g' (F.map e) := by
  subst r'
  constructor
  · obtain ⟨_,s,i,h⟩ := pe.1
    refine ⟨_, s.viaTxn S, F.map i, ?_⟩
    erw [S.viaTxn_send R s r (hf.comm _ _ (sub_add_cancel t a).le), ← F.map_comp, h]
  · obtain ⟨_,s,i,h⟩ := pe.2
    refine ⟨_, s.viaTxn S, F.map i, ?_⟩
    erw [R.viaTxn_send S r s (hg.comm t _ le_rfl), ← F.map_comp, h,
      F.map_sub, F.map_id]

variable {Z : Sh I T (Obj P)} {z : P}

omit [LinearOrder I]
lemma Projects.row (pe : Projects r f g e) (q : RepAt Z t z) (l : Y ⟶ Z)
    (h : f.append l = 0) :
    e ≫ r.send q ((Γmap l).app t) = 0 := by
  obtain ⟨_,s,i,hi⟩ := pe.1
  rw [← hi, Category.assoc, ← RepBy.send_comp, ← Sat.append_app, ← Sat.Γ_append, h,
    Sat.Γ_zero, Sat.zero_app, RepBy.send_zero, comp_zero]

lemma Projects.col (pe : Projects r f g e) (q : RepAt Z t z) (v : Z ⟶ Y)
    (h : g.prepend v = 0) :
    q.send r ((Γmap v).app t) ≫ e = q.send r ((Γmap v).app t) := by
  obtain ⟨_,s,i,hi⟩ := pe.2
  rw [eq_comm, ← sub_eq_zero, ← Category.comp_id (q.send _ _)]
  rw [Category.assoc, Category.id_comp, ← Preadditive.comp_sub, ← hi]
  rw [← Category.assoc, ← RepBy.send_comp, ← Sat.prepend_app, ← Sat.Γ_prepend, h,
    Sat.Γ_zero, Sat.zero_app, RepBy.send_zero, zero_comp]

lemma Projects.neg_lift {g : Sat Y X 0} (pe : Projects r f g e) {x} (s : RepAt X t x) :
    ∃ i, r.send s ((Γmap g.nat).app t) ≫ i = 𝟙 _ - e := by
  have h (y) (l : t + 0 ≤ y)
      (pe : ∃ x, ∃ s : RepAt X y x, ∃ i, r.send s (g.Γ.app t y l) ≫ i = 𝟙 _ - e)
      (eqn : y = t) : ∃ i, r.send s ((Γmap g.nat).app t) ≫ i = 𝟙 _ - e := by
    subst y
    obtain ⟨_,q,i,h⟩ := pe
    exact ⟨s.send q (𝟙 _) ≫ i, by rw [← Category.assoc, ← RepBy.send_comp, Category.comp_id]; exact h⟩
  exact h _ _ pe.2 (add_zero _)

end

noncomputable section

open scoped ObjLinear
open WX

variable (C : Context) (s : Spec)

local notation "W" => hub C
local notation "H" => Header.main C s
local notation "gl" => Glass.clear C.R

abbrev ww (x : Wrd Unit) (_ : (W).α) := x.reaxis (fun _ => ())
abbrev Ops (x y : Wrd Unit) := ∀ i, WOp (ww C x i) (ww C y i)

variable (x y : Wrd Unit) {a b : (hub C).T}

abbrev swing (f : Ops C x y) (a : (W).T) (g : Glass C.R) :
    Sat ((H).slot g (x,1)) ((H).slot g (y,1)) a :=
  (W).evalG g ((H).cuts 1) a f

variable (f : Ops C x y) (g : Ops C y x)

abbrev Chosen (a b : (W).T) :=
  Projects ((H).rep gl (y,1)) ((W).station.eval ((H).cuts 1) a f) ((W).station.eval ((H).cuts 1) b g)

lemma choose
    (hf : (W).station.Works .glob a f)
    (hg : (W).station.Works .glob b g)
    (cost : a + b = (H).band.val)
    (fg : ∀ i p l, (g i).mat p l * (f i).mat p l = 1)
    (gf : ∀ i p l, (f i).mat p l * (g i).mat p l = 1) :
    ∃ e, Chosen C s x y f g a b e := by
  let dx := x.reaxis fun _ => ()
  let dy := y.reaxis fun _ => ()
  refine projects _ (tray_represented C s dx 1) ?_
  have X := ((H).ward 1).orderly hf.src
  have Y := ((H).ward 1).orderly hf.tgt
  rw [← hf.has.evalX_qslot X Y, ← hg.has.evalX_qslot Y X]
  exact Atrium.in_interval C s (w := dx) (v := dy)
    (hf.invertedBy hg (cost.symm ▸ (H).band.prop)
      (fun _ _ _ _ => fg ..) (fun _ _ _ _ => gf ..))
    (cost.trans (congrArg Subtype.val (H).cut_one.symm))
    (sub_add_cancel ..) rfl

lemma swung (e) (h : Chosen C s x y f g a b e) (p) :
    Projects ((H).rep ((H).G p) (y,1))
      (swing C s x y f a ((H).G p)) (swing C s y x g b ((H).G p))
      ((((H).G p).pushVP W).map e) :=
  h.push ((W).rel_evalG ((H).G p) ((H).cuts 1) a f)
    ((W).rel_evalG ((H).G p) ((H).cuts 1) b g) _ ((H).onRep gl _ _)

lemma cuts_one : (W).station.Restr [(1:ℕ) • (H).band] ((H).cuts 1) := by
  rw [one_smul, ← (H).cut_one]
  exact (W).station.restr (fun _ => id)

variable (V : Primary) (m : ℕ)

/-- Intermediate step on positive letters. -/
public theorem sweet (wt : V.obj.DRWeights m (m+1)) :
    ∃ e : (H).vp gl ((H).D V 1) ⟶ (H).vp gl ((H).D V 1), ∀ p,
      ((H).dVP V p 1).Crop (V.flag p m) ((((H).G p).pushVP W).map e) := by
  obtain ⟨e,h⟩ := choose C s (plus V s.lo) (plus V s.hi) ((W).zipUp () s V m)
    ((W).zipDown () s V (m+1))
    (((H).loose _).shift_up V _ _ s.lt.le m wt)
    (((H).loose _).shift_down V _ _ s.lt.le (m+1) (wt.mono (by omega) (by omega)))
    (by rw [succ_nsmul, neg_add_cancel_left])
    (by simp [zipUp, zipDown]) (by simp [zipUp, zipDown])
  refine ⟨e, fun p => ⟨fun v hv => ?_, fun l hl => ?_⟩⟩
  · rw [Header.dVP_col]
    exact (swung _ _ _ _ _ _ e h p).col ((H).rep _ ((H).S 1)) _
      (((H).ward 1).col_shifted_zero V p s.lt.le (m+1) 1 (cuts_one C s)
        (by omega) (wt.mono (by omega) (by omega)) v
        (by rw [show ((1:ℕ):ℤ) - ↑(m+1) = -(m:ℤ) by omega]; exact hv))
  · rw [Header.dVP_row]
    exact (swung _ _ _ _ _ _ e h p).row ((H).rep _ ((H).S 1)) _
      (((H).ward 1).shifted_row_zero V p s.lt.le m 1 (cuts_one C s) wt l
        (by rw [show 1 - (m:ℤ) - ↑(1:ℕ) = -(m:ℤ) by omega]; exact hl))

@[expose] public section

abbrev pen (p : Nat.Primes) := ((H).G p).pushVP W
abbrev jar := (H).vp gl ((H).N V 1)
abbrev test (p : Nat.Primes) := ((H).nVP V p 1).op

/-- Free descent on the negative VP gauge. -/
abbrev drop : jar C s V ⟶ (H).vp gl (minus V s.lo,1) :=
  (H).record gl ((H).N V 1) (minus V s.lo,1)
    ((W).station.eval0 ((H).cuts 1)
      (fun _ => WOp.cutoff (.minus V) () s.hi s.lo))

lemma ok_drop :
    (W).station.Works .glob 0 (fun _ => WOp.cutoff (.minus V) () s.hi s.lo) :=
  Station.Ports.cutoff (self := (W).ports) _ _ _ _ (fun _ => s.lt.le)
    (hub_valid C _) (hub_valid C _)

end

local notation "X" => minus V s.lo
local notation "Y" => minus V s.hi
abbrev sour : Ops C X Y :=
  fun _ => WOp.rollFee (.minus V) () s.hi s.lo (m+1)
abbrev price := (m+1) • (H).band.val

lemma ready_sour (wt : V.obj.DRWeights m (m+1)) :
    (W).station.Works .glob (price C s m) (sour C s V m) :=
  ((H).loose _).shift_neg_up V _ _ s.lt.le (m+1) (wt.mono (by omega) (by omega))

lemma left (wt : V.obj.DRWeights m (m+1)) {g : Ops C Y X} (e)
    (h : Chosen C s X Y (sour C s V m) g (price C s m) b e)
    (p) (x) (hx : x ∈ V.flag p m) :
    (test C s V p).col x ≫ ((pen C s p).map (𝟙 _ - e)).op =
      (test C s V p).col x := by
  apply Quiver.Hom.unop_inj
  let v := Module.Dual.eval ℚ_[p] _ x
  change (pen C s p).map _ ≫ ((H).nVP V p 1).row v = ((H).nVP V p 1).row v
  erw [(pen C s p).map_sub, (pen C s p).map_id, Preadditive.sub_comp, Category.id_comp,
    sub_eq_self, Header.nVP_row]
  exact (swung _ _ _ _ _ _ e h p).row ((H).rep _ ((H).S 1)) _
    (((H).ward 1).shifted_row_neg V p s.lt.le (m+1) 1 (cuts_one C s)
      (by omega) (wt.mono (by omega) (by omega)) x
      (by rw [show ((1:ℕ):ℤ) - ↑(m+1) = -(m:ℤ) by omega]; exact hx))

public lemma drop_lands (p : Nat.Primes) :
    (test C s V p).Lands (V.flag p 0) ((pen C s p).map (drop C s V)).op := by
  intro l hl
  apply Quiver.Hom.unop_inj
  change ((H).nVP V p 1).col l ≫ (((H).G p).pushVP W).map (drop C s V) = 0
  rw [Header.nVP_col]
  have g : (pen C s p).map (drop C s V) =
    (H).record ((H).G p) ((H).N V 1) (X,1)
      ((W).evalG0 ((H).G p) ((H).cuts 1) (fun _ => WOp.cutoff (.minus V) () s.hi s.lo)) :=
    (H).push_record gl _ _ ((H).G p) ((W).rel_evalG0 _ _ _)
  change _ ≫ (pen C s p).map _ = 0
  erw [g, ← Header.record_comp, ← (H).record_zero ((H).G p) ((H).S 1) (X,1)]
  have k := cuts_one C s
  rw [one_smul] at k
  exact congrArg _ (((H).ward 1).col_cutoff_neg V p s.lt.le k l hl)

/-- Intermediate step on negative letters, as a projector onto
the *complementary* weights in the opposite category. -/
public theorem tart (wt : V.obj.DRWeights m (m+1)) :
    ∃ e : jar C s V ⟶ jar C s V, ∀ p,
      (test C s V p).Crop (V.flag p m) ((pen C s p).map e).op := by
  obtain ⟨e,h⟩ := choose C s X Y _ (fun _ => WOp.rollFee (.minus V) () s.lo s.hi m)
    (ready_sour C s V m wt) (((H).loose _).shift_neg_down V _ _ s.lt.le m wt)
    (by rw [add_comm, price, succ_nsmul, neg_add_cancel_left])
    (by simp [sour]) (by simp [sour])
  refine ⟨𝟙 _ - e, fun p => ⟨left C s V m wt e h p, fun l hl => ?_⟩⟩
  apply Quiver.Hom.unop_inj
  change ((H).nVP V p 1).col l ≫ (pen C s p).map _ = 0
  erw [(pen C s p).map_sub, (pen C s p).map_id, Preadditive.comp_sub, Category.comp_id,
    sub_eq_zero, Header.nVP_col]
  exact ((swung _ _ _ _ _ _ e h p).col ((H).rep _ ((H).S 1)) _
    (((H).ward 1).col_shifted_neg V p s.lt.le m 1 (cuts_one C s) wt l
      (by rw [show 1 - (m:ℤ) - ↑(1:ℕ) = -(m:ℤ) by omega]; exact hl))).symm

/-- Low case: arrange for the complementary projector in actual fact
to factor through free descent, not just in jet evaluations. -/
public theorem mellow (wt : V.obj.DRWeights 0 1) :
    ∃ i : _ ⟶ jar C s V, ∀ p,
      (test C s V p).Crop (V.flag p 0) ((pen C s p).map (drop C s V ≫ i)).op := by
  obtain ⟨e,h⟩ := choose C s X Y _ _
    (ready_sour C s V 0 wt) (ok_drop C s V)
    (by rw [price, zero_add, one_smul, add_zero])
    (by simp [sour]) (by simp [sour])
  obtain ⟨i,k⟩ := h.neg_lift ((H).rep gl (X,1))
  change drop C s V ≫ i = 𝟙 _ - e at k
  refine ⟨i, fun p => ⟨?_,?_⟩⟩
  · erw [k]; exact left C s V 0 wt e h p
  · erw [(pen C s p).map_comp (drop C s V) i]
    exact (drop_lands C s V p).pre ((pen C s p).map i).op

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zest
