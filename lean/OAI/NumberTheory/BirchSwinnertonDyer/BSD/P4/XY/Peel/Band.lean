module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Peel.Flight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HodgeMark
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Sep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Step.StepPeer


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Peel

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P2 Log Bead Scroll WX SharedCat

variable {C : Context} {S : Scroll C} {V : Primary} {q : ℝ} {a b : S.W.T} {X Y : S.W.vp}
variable {P Q : Width} {s t : Spec}

abbrev aq (S : Scroll C) := (gq C).pushVP S.W

abbrev Slate (S : Scroll C) (t : Spec) (V : Primary) (q : ℝ) :=
  S.slate t 1 (plus V q)

/-! ## Restriction to band -/

namespace Reach
variable (k : Reach a) (t : Spec)

def bank (w : Wrd Unit) :
    S.W.Gem [S.band t 1] (fun _ => w) a (S.slate t 1 w) :=
  Holds.lift (S.groundQ t w 1) (k.iso t w)

lemma holds (w) : Holds k.le (S.groundQ t w 1) (k.bank t w) :=
  Holds.holds_lift ..

abbrev mast (r : Frame V q a X) :
    S.W.Gem [] (fun _ => plus V q) a ((aq S).obj X) :=
  mount r

def cut (r : Frame V q a X) : (aq S).obj X ⟶ Slate S t V q :=
  (mast r).send (k.bank t _) ((Γmap (S.W.propπ _ _)).app _)

lemma cut_rise (l : Reach b) (le : a ≤ b) {r : Frame V q a X} {u : Frame V q b Y} {p : X ⟶ Y}
    (h : r.Rel u ((Γ _).go le) p) :
    (aq S).map p ≫ l.cut t u = k.cut t r := by
  let T := S.sheetTray (plus V q)
  have m : (mast r).Rel (mast u) ((Γ _).go le) ((aq S).map p) :=
    ((T.box _).along_more (g := .clear _) (gq C) r).rel
      ((T.box _).along_more (g := .clear _) (gq C) u) h
      (T.go_more _ _ le)
  have n : Holds le (k.bank t (plus V q)) (l.bank t (plus V q)) :=
    (k.holds t _).tail (l.holds t _)
  rw [← m.send, cut, ← RepBy.send_comp, NatTrans.go_naturality,
    RepBy.send_comp _ (k.bank t _), n.rel.send, Category.comp_id]
  rfl

lemma cut_batch (r : Frame V q a X) (f : S.Batch)
    {c : f.dst.W.T} (eq : f.step.tm a = c) (l : Reach c) :
    l.cut t (r.step f eq) = (f.step.pullG (gq C)).map (k.cut t r) := by
  let Z := f.plinthVault t 1 (plus V q)
  have tgt := Z.holds f.step.tm_base eq (k.holds t _) l.le
  rw [f.ground_step] at tgt
  let U : f.step.Vault [] [] (fun _ => plus V q) (fun _ => plus V q) :=
    ⟨Z.src.leaf,Z.tgt.leaf,Z.sync.toLeaf⟩
  have src : U.gem eq (mast r) = mast (r.step f eq) :=
    U.gem_mount (W := S.W) (ps := []) (x := fun _ => plus V q) r eq (S.blank _) (f.dst.blank _)
  rw [cut, ← tgt.ext (l.holds t _), ← src]
  exact (f.step.π_rel Z.src Z.tgt Z.sync eq
    (f.step.along_step ..) (f.step.along_step ..)
    ((mast r).rel_send (k.bank t _) _)).send

/-- Splitting comes from the integral split on restriction to band at high width. -/
lemma cut_split {a : (master C).W.vp} (hp : eaves C t (plus V q) ≤ P)
    (r : Frame V q ((master C).twist P) a) (k : Reach ((master C).twist P)) :
    IsSplitEpi (k.cut t r) := by
  obtain ⟨A⟩ := exists_book C t (plus V q)
  have epi := A.split_take hp (.inl rfl)
  have h := (bandLeaf C t (plus V q) P 1).more_take (A.leaf hp) (gq C)
  have g := h.epi.mpr (inferInstance)
  exact ((mast r).rel_send (k.bank t _) _).epi.mp g

end Reach

/-! ## Raising the cutoff -/

-- Adapted from `OAI/NumberTheory/BirchSwinnertonDyer/BSD/P4/Beam.lean` (`iso_beadRise`).
open QSlot in
lemma disjoint_iso {W : WX C} (s : W.Stair) (t : Spec) (low : ∀ i, s.r i ≤ t.lo) (V : Primary) :
    IsIso (s.beadRise t 1 V) := by
  have inc {w} (hw : W.Valid w) (m : ℕ) :
      IsIso (increase (QSlot (W.XQ w) [W.beadCut s.light s.x t 1]) (m • s.cut)) := by
    rw [Stair.thick_cut]
    refine W.sep_rat s.light hw s.x (W.beadFibre s.light t 1) _ ?_
    intro i z
    change ((1:ℕ) • Leg.band t.lo t.hi) z = 0 ∨ (m • Leg.band (s.q i) (s.r i)) z = 0
    rw [Leg.nsmul_apply, Leg.nsmul_apply]
    rcases lt_or_ge z t.lo with h|h
    · left
      rw [Leg.band_apply, ite_eq_right h.not_ge, ite_eq_right (h.trans t.lt).not_ge, sub_self, smul_zero]
    · right
      have le := (low i).trans h
      rw [Leg.band_apply, ite_eq_left ((s.le i).trans le), ite_eq_left le, sub_self, smul_zero]
  have hv : ∀ z, IsIso ((s.beadRise t 1 V).app z) := by
    intro z
    refine (((s.exchange V).invertedG (.rat _)).qslot _).iso_at (a := V.height • s.cut)
      (zero_add _) ?_ ?_ (add_zero z)
    · exact @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (inc (s.valid_lo V) _)
    · exact @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (inc (s.valid_hi V) _)
  exact NatIso.isIso_of_isIso_app _

section
variable (S)

abbrev stairs (h : q ≤ t.lo) : S.W.Stair :=
  ⟨(),_,_,S.light,.const _ q,.const _ t.lo,fun _ => h⟩

variable (V) (h : q ≤ t.lo)

def jump : Slate S t V q ⟶ Slate S t V t.lo :=
  (S.groundQ t (plus V q) 1).send (S.groundQ t (plus V t.lo) 1)
    ((Γmap ((stairs S h).beadRise t 1 V)).app S.datum)

lemma jump_iso : IsIso (jump S V h) := by
  have := disjoint_iso (stairs S h) t (fun _ => le_rfl) V
  unfold jump
  infer_instance

lemma jump_batch (f : S.Batch) :
    jump f.dst V h = (f.step.pullG (gq C)).map (jump S V h) := by
  have A := ((stairs S h).exchange V).works
  have B := ((stairs f.dst h).exchange V).works
  have m : f.step.Matches [] [] ((stairs S h).rise V) ((stairs f.dst h).rise V) :=
    .of_works A B (fun _ => rfl) (fun _ _ _ _ => HEq.rfl)
  let L := f.plinthVault t 1 (plus V q)
  let T := f.plinthVault t 1 (plus V t.lo)
  have sk := (m.rel_runG A.has B.has L.src T.src L.tgt T.tgt L.sync T.sync
    (by simp)).nat.square_skip f.step.tm_base
  rw [jump, ← f.ground_step t 1 (plus V q), ← f.ground_step t 1 (plus V t.lo)]
  have hl := f.step.along_step L.src L.tgt (L.sync.box f.step.tm_base) (S.groundQ t _ 1)
  have ht := f.step.along_step T.src T.tgt (T.sync.box f.step.tm_base) (S.groundQ t _ 1)
  have z := (hl.rel ht (RepBy.rel_send ..) sk).send
  exact z

end

/-! ## Split surjection -/

abbrev FinVP (S : Scroll C) (t : Spec) (V : Primary) :=
  (S.via (gq C)).obj ((family C t).F V)

abbrev ascend (S : Scroll C) (t : Spec) (V : Primary) :
    Slate S t V t.lo ⟶ FinVP S t V :=
  (S.via (gq C)).map ((family C t).lowerF V)

namespace Reach

variable (k : Reach a) (h : q ≤ t.lo)

def response (r : Frame V q a X) : (aq S).obj X ⟶ FinVP S t V :=
  k.cut t r ≫ jump S V h ≫ ascend S t V

lemma response_rise (l : Reach b) (le : a ≤ b)
    {r : Frame V q a X} {u : Frame V q b Y} {p : X ⟶ Y} (rise : r.Rel u ((Γ _).go le) p) :
    (aq S).map p ≫ l.response h u = k.response h r := by
  rw [response, ← Category.assoc, k.cut_rise t l le rise]
  rfl

lemma response_batch (r : Frame V q a X) (f : S.Batch)
    {c : f.dst.W.T} (eq : f.step.tm a = c) (l : Reach c) :
    l.response h (r.step f eq) = (f.step.pullG (gq C)).map (k.response h r) := by
  rw [response, response, k.cut_batch t r f eq l, jump_batch S V h f,
    Functor.map_comp, Functor.map_comp]
  rfl

end Reach

lemma Low.nominal (hp : Low C s V P) : nominal C ≤ P := (eaves_nominal _ _ _).trans hp

variable (h : s.lo ≤ t.lo)

abbrev masterFrame (hp : Low C s V P) : Frame V s.lo ((master C).twist P)
    ((primaryBook C s V).vp P) :=
  (primaryBook C s V).rep hp

/-- Canonical AQ response for any point. -/
def answer (hp : Low C s V P) (x : (hub C).α) :
    ((s.on C x).sec V P).rational ⟶ ((t.on C x).F V).rational :=
  ((Reach.fixed hp.nominal).response h (masterFrame hp)).raw x

lemma answer_split (hp : Low C s V P) (hq : eaves C t (plus V s.lo) ≤ P) (x) :
    IsSplitEpi (answer h hp x) := by
  have : IsSplitEpi ((family C t).lowerF V) :=
    ⟨⟨⟨_, (family C t).lift_lower V⟩⟩⟩
  have : IsSplitEpi (ascend (master C) t V) := by unfold ascend; infer_instance
  have := jump_iso (master C) V h
  let k := Reach.fixed (S := master C) hp.nominal
  have := k.cut_split t hq (masterFrame hp)
  let a := k.response h (masterFrame hp)
  have : IsSplitEpi a := by unfold a Reach.response; infer_instance
  exact inferInstanceAs (IsSplitEpi ((VP.eval x).map a))

lemma answer_rise (hp : Low C s V P) (le : P ≤ Q) (x) :
    (pageGo (s.on C x) V hp le).rational ≫ answer h (hp.trans le) x = answer h hp x :=
  congrArg (VP.eval x).map
    ((Reach.fixed hp.nominal).response_rise h (.fixed (hp.nominal.trans le))
      ((master C).twist_mono le) (r := masterFrame hp) (u := masterFrame (hp.trans le))
      ((primaryBook C s V).rel_go hp le))

lemma Reach.text_answer (hp : Low C s V P) (k : Reach (S.twist P)) (j) :
    (k.response h (textFrame S hp)).raw j = answer h hp (S.x j) := by
  have hr : k.response h (textFrame S hp) = (S.fromMaster.step.pullG (gq C)).map
      ((Reach.fixed hp.nominal).response h (masterFrame hp)) :=
    (Reach.fixed hp.nominal).response_batch h (masterFrame hp)
      S.fromMaster (step_twist S.fromMaster.step P) k
  rw [hr]; rfl

lemma Reach.point_answer (k : Reach a) (r : Frame V s.lo a X)
    {j} (eq : Finds a j P) (hp : Low C s V P) :
    (k.response h r).raw j = (r.point eq hp).inv.rational ≫ answer h hp (S.x j) := by
  let f := S.pick j
  let l : Reach (f.dst.twist P) := .fixed hp.nominal
  have rel := RepBy.Rel.symm (e := Iso.refl _) (i := r.compare f eq hp) (r.compare_rel f eq hp)
  simp only [Iso.refl_inv] at rel
  have a := l.response_rise h l le_rfl (by rw [Functor.go_refl]; exact rel)
  rw [k.response_batch h r f eq l] at a
  exact (congrArg (VP.eval ()).map a.symm).trans
    (congrArg (_ ≫ ·) (l.text_answer h hp ()))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Peel
