module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Triad
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Lower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Square.Places
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Trim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sash.Sash
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.WildAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Kernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Loss
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Bands
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.PolyBasic


@[expose] public noncomputable section

/-! ## From sufficient duration to guard cost -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2

namespace Tape

open Guard H _root_.CategoryTheory CategoryTheory Rx

universe u
variable {A : Arith.{u}} {X : A.C}

section

open Wild.Local

private lemma project {ι : Type} [Finite ι] (v : Shift A)
    (K : Set ι → Subobject X) (meet : ∀ a b, Disjoint a b → K (a ∪ b) = K a ⊓ K b)
    {a S} (span : Spans S a) (P : Subobject X)
    (base : Incl v P (K ∅)) (ok : ∀ b ∈ S, Incl v P (K b ⊔ K bᶜ)) :
    Incl v P (K a ⊔ K aᶜ) := by
  have build {T} (fin : Set.Finite T) : T ⊆ S →
      ∃ H, Incl v P H ∧ H ≤ K ∅ ∧ ∀ b ∈ T, H ≤ K b ⊔ K bᶜ := by
    induction T,fin using Set.Finite.induction_on with
    | empty => exact fun _ => ⟨_,base,le_rfl,by simp⟩
    | @insert b T n _ ih =>
      rintro sub
      obtain ⟨H,h,i,j⟩ := ih (Set.subset_insert b T |>.trans sub)
      refine ⟨_, h.inf (ok b (sub (by simp))), inf_le_left.trans i, ?_⟩
      rintro x (rfl|hx)
      · exact inf_le_right
      exact inf_le_left.trans (j x hx)
  obtain ⟨_,h,i,j⟩ := build S.toFinite le_rfl
  exact h.trans (Incl.of_le (span.project K meet i j))

end

variable [Shifts A] [H.Good A] (T : Tape A) [T.Good] [T.Detection]
variable {F : Level} {v : Place F} {D P Q : Rx} {w s : ℝ}

section

open Wild.Sash Wild.Local

private lemma mask_paid (sq : Square F w D P Q)
    (h : Marked F (Funded v (ENNReal.ofReal s)) P Q) :
    Paid T v w D P Q s := by
  obtain ⟨_,_,ink,a,m,rfl,rfl,span⟩ := h
  have k b c (d : Disjoint b c) : Square F w D (ink b) (ink c) := by
    refine ⟨sq.prior,(m.input b).regular,(m.input c).regular,m.apart _ _ d,
      (mu_mono ?_).trans_lt sq.wide⟩
    rw [add_assoc,← m.union _ _ d,add_assoc,m.total,← m.total (b ∪ c)]
    exact add_le_add le_rfl (le_add_of_nonneg_right (m.input _).nonneg)
  rw [paid_iff sq]
  refine (project _ (fun b => T.lat w (D + ink b)) ?_ span _ ?_ ?_).zero
  · intro b c d; rw [(k _ _ d).meet T,m.union _ _ d,add_assoc]
  · rw [m.empty,add_zero]; exact Incl.of_le (Depth.onSub_le ..)
  · rintro b ⟨x,y,ch,le⟩
    have t := k b _ disjoint_compl_right
    exact ⟨by rw [Depth.liftCut_onSub]; exact t.full T,
      t.budget T (ch.budget le)⟩

private lemma fills {p} (h : P.Riser F p) : Fills F P p := by
  refine ⟨h.reg,h.le, ?_, fun i => congrArg Prod.fst (h.pins i)⟩
  rw [← F.ae_resTime]
  simp only [fun i => (h.reg i).reg.atLevel.down_resTime, h.limit.reg.atLevel.down_resTime]
  exact h.tendsto

lemma Square.cost_bound (sq : Square F w D P Q)
    (p : P.seam.Stepped) (q : Q.seam.Stepped)
    (h : cost F v P Q ≤ ENNReal.ofReal s) :
    (A.shiftAt F v).localGap ((A.shiftAt F v s).onSub (T.lat w D))
      (T.sumKernel w D P Q) = 0 := by
  obtain ⟨_,_,x,y,m⟩ := trim_steps ⟨sq.left,p⟩ ⟨sq.right,q⟩ sq.apart {v} (fun _ => ENNReal.ofReal s)
    (by simpa using h)
  exact (paid_iff sq).mp ((fills x).paid (fills y) sq
    (.of_forall fun i k => mask_paid T k ((m i).2.2 v (by simp))))

end

variable {U : Pole}

/-- Summing place vanishing: one can directly compare the
length of the contact and its simultaneous reduction, which
coincide place by place. -/
lemma Square.unobstructed (sq : Square F w D P Q)
    (p : P.seam.Stepped) (q : Q.seam.Stepped) (g : GuardsAt F P Q U) :
    T.obstruction D (ofY U) P Q w = 0 := by
  have eq := sq.exhausted T
  simp_rw [fun v => (Shift.localGap_annihilated _ (sq.full T) _).mp
    (sq.cost_bound T p q (g.bound v))] at eq
  have e := eq.unique (Arith.hasSum_redGap g.nonneg g.pin g.level _ _)
  rw [dgap_of_le (sq.sum_le T),Depth.redGap,
    dgap_of_le (sup_le (sq.sum_le T) (Depth.onSub_le ..)), sup_comm] at e
  rw [obstruction, T.lat_add_ofY sq.prior.mixed g.nonneg g.pin,dgap,
    ← sumKernel]
  linarith only [e]

open Filter

lemma unobstructed (d : D.Mixed F) (p : P.Steps F) (q : Q.Steps F)
    (disj : P ⊓ Q = 0) (g : Guards P Q U) (wide : (D + P + Q).mu < w) :
    T.obstruction D (ofY U) P Q w = 0 := by
  -- Choose high enough level, erase the vertical part of the prior.
  obtain ⟨G,c,le,l⟩ := (g.eventually.and
    ((eventually_ge_atTop F).and D.x.eventually_atLevel)).exists
  let B := ofSeam D.seam + ofX D.x
  have b : B.Reg G := (Reg.ofSeam (d.reg.mono le)).add (Reg.ofX d.x d.pinned.x l)
  have e : B + ofY D.y = D := by ext <;> simp [B]
  have sq : Square G w B P Q := by
    refine ⟨b,p.toReg.mono le,q.toReg.mono le,disj,?_⟩
    rw [← e] at wide
    simpa using wide
  have k : Triangle G B (ofY U) P Q :=
    ⟨b.mixed,.ofY g.nonneg g.pin,sq.left.mixed,sq.right.mixed,disj⟩
  have ha : bar B (ofY U) P Q < w :=
    max_lt sq.wide (by simpa using sq.wide_prior)
  rw [← e,k.add_ofY T ha d.y d.pinned.y]
  exact sq.unobstructed T p.stepped q.stepped c

/-- Prior triangle with vertical guard and extra prescription. -/
lemma guard_triples (d : D.Mixed F) (p : P.Steps F) (q : Q.Steps F)
    (disj : P ⊓ Q = 0) (g : Guards P Q U)
    {L : Rx} (l : L.Mixed F) (wide : (D + (P + Q + ofY U + L)).mu < w)
    (b : ℝ) :
    (D + ofY U).predLen w b + (D + (P + Q)).predLen w b
      - (D + P).predLen w b + (D + (P + L)).predLen w b ≤
      T.triples w b (D + ofY U) (D + (P + L)) (D + Q) := by
  have hp := p.mu_nonneg
  have hq := q.mu_nonneg
  have hl := mu_nonneg l.nonneg
  have k : Triangle F D (ofY U) P Q :=
    ⟨d,.ofY g.nonneg g.pin,p.mixed,q.mixed,disj⟩
  simp only [mu_add,mu_ofY] at wide
  have a : bar D (ofY U) P Q < w := by
    rw [bar,max_lt_iff]
    simp only [mu_add,mu_ofY]; constructor <;> linarith
  have h := k.extra T a (p.mixed.add l) (le_add_of_nonneg_right l.nonneg)
    (by simp only [mu_add]; linarith) (mu_ofY _) b
  rw [T.unobstructed d p q disj g (max_lt_iff.mp a).1,sub_zero,add_assoc D P Q] at h
  exact h

end Tape

end BSD.P2

/-! ## Inner spaces on a rectangle board -/

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2
open SharedCat H

variable {A : Arith}


namespace Tape

variable (T : Tape A)
variable {D E R : Pole × Pole} {P Q : Rx} {V : Pole} {p : Profile}

private theorem interchange {L : Type*} [Lattice L] [IsModularLattice L] (X Y Z : L)
    (h : Y ⊓ (X ⊔ Z) = (Y ⊓ X) ⊔ (Y ⊓ Z)) :
    Z ⊓ (X ⊔ Y) = (Z ⊓ X) ⊔ (Z ⊓ Y) := by
  rw [show Z ⊓ (X ⊔ Y) = Z ⊓ ((X ⊔ Y) ⊓ (X ⊔ Z)) by
      rw [inf_comm (X ⊔ Y), ← inf_assoc, inf_eq_left.mpr (le_sup_right : Z ≤ X ⊔ Z)],
    sup_inf_assoc_of_le _ le_sup_left, h, ← sup_assoc, sup_eq_left.mpr (inf_le_right : Y ⊓ X ≤ X),
    inf_comm Y Z, inf_sup_assoc_of_le _ inf_le_left]

private theorem tensor_inter {X Y : A.C} (x m : Cut X) (y n : Cut Y) :
    (m ⊗ₖ n) ⊓ ((x ⊗ₖ ⊤) ⊔ (⊤ ⊗ₖ y)) = (m ⊗ₖ (n ⊓ y)) ⊔ ((m ⊓ x) ⊗ₖ n) := by
  have e : (m ⊗ₖ n) ⊓ (m ⊗ₖ ⊤) = m ⊗ₖ n :=
    inf_eq_left.mpr (tensorCut_mono le_rfl le_top)
  rw [← e, inf_assoc,
    interchange (x ⊗ₖ ⊤), sup_comm, interchange]
  all_goals simp only [← sup_tensorCut, ← tensorCut_sup, ← tensorCut_inf_inf, top_inf_eq,
    inf_top_eq]
  rw [inf_idem, ← inf_assoc, inf_idem]

-- The same anchor profile as in [Extend](Extend/Extend.lean).
private def prof (M : Pole) : Profile where
  toFun z := M (.inr z)
  level' := by obtain ⟨F,hF⟩ := M.exists_atLevel; exact ⟨F,hF.time⟩
  meas _ := M.measurable.comp (measurable_inr.comp (by fun_prop))
  tail := by
    obtain ⟨C,-,h⟩ := M.exists_timeBound
    obtain ⟨D,-,g⟩ := M.exists_bound
    exact Profile.Tail.of_compact ⟨C,fun z hz => (h z hz).le⟩ ⟨D,fun _ => g _⟩

private lemma basic {M : Pole} (h : 0 ≤ M) : (prof M).Basic := by
  obtain ⟨C,-,g⟩ := M.exists_timeBound
  exact ⟨fun _ => h _, C, fun z hz => (g z hz).le⟩

private lemma qual {x y : Tick} (h : p.Qual x y) :
    p.TestPair (prof y.pole) (prof x.pole) := by
  intro v u hv hu
  rw [add_comm, ← div_eq_mul_inv]
  exact h.covers.bound u v ((Pole.thick_pos ..).mpr hu) ((Pole.thick_pos ..).mpr hv)

section

variable [T.Base]

private lemma shadow (a : ℝ) {M : Pole} (h : 0 ≤ M) :
    T.cut a M ≤ T.kernel a (prof M) := by
  rw [T.kernel_eq_cut a (basic h).nonneg (Pole.anchor_nonneg h) M.isAnchor_anchor
    (.of_forall fun _ => rfl)]
  exact T.cut_antitone a (Pole.anchor_nonneg h) (Pole.anchor_le h)

private lemma recut (a : ℝ) {M : Pole} (h : 0 ≤ M) (x : Tick) :
    T.cut a M ⊓ T.kernel a (prof M + prof x.pole) = T.cut a (M + x.pole) := by
  have n := Pole.anchor_nonneg (add_nonneg h x.nonneg)
  have e : M ⊔ (M + x.pole).anchor = M + x.pole :=
    le_antisymm (sup_le (le_add_of_nonneg_right x.nonneg)
      (Pole.anchor_le (add_nonneg h x.nonneg))) (by
        rintro (w|z)
        · simp [x.isAnchor w]
        · exact le_sup_right)
  rw [T.kernel_eq_cut a (add_nonneg (basic h).nonneg (basic x.nonneg).nonneg) n
    (Pole.isAnchor_anchor _) (.of_forall fun _ => rfl), ← T.cut_sup a h n, e]

end

def board (E : Pole × Pole) :
    RectModel (Cut (T.obj E.2.width ⊗ T.obj E.1.width)) :=
  ⟨fun D => T.cut E.2.width (E.2 - D.2) ⊗ₖ T.cut E.1.width (E.1 - D.1)⟩

theorem boardLaw [T.Base] (E : Pole × Pole) : (T.board E).HasLawBelow 1 E where
  nonneg := zero_le_one
  lengths h := by
    dsimp only [board]
    rw [size_tensorCut, T.size_cut _ (sub_nonneg.mpr h.2), T.size_cut _ (sub_nonneg.mpr h.1)]
    simp [mul_comm]
  meet h k := by
    dsimp [board]
    rw [sub_inf, sub_inf, T.cut_sup _ (sub_nonneg.mpr h.1) (sub_nonneg.mpr k.1),
      T.cut_sup _ (sub_nonneg.mpr h.2) (sub_nonneg.mpr k.2), tensorCut_inf_inf]

variable [Shifts A] [H.Good A] [T.Good]

/-- Inner space for a seam satisfies all rectangle tests after any priors. -/
private theorem restrict_vanish (de : D ≤ E) (hp : p.Lsc) :
    T.diag E.2.width E.1.width p ⊓ T.board E D ≤ (T.board E).vanish D p := by
  refine RectModel.le_vanish.mpr ⟨inf_le_right, fun x y h => ?_⟩
  have hx := sub_nonneg.mpr de.1
  have hy := sub_nonneg.mpr de.2
  have z := T.diag_prior_le_rect E.2.width E.1.width hp (basic hy) (basic hx)
    (basic y.nonneg) (basic x.nonneg) (qual h)
  refine (le_inf inf_le_right ((inf_le_inf le_rfl
    (tensorCut_mono (T.shadow _ hy) (T.shadow _ hx))).trans z)).trans ?_
  simp only [board, RectModel.test, RectModel.testOn, rect, Prod.fst_sub, Prod.snd_sub,
    sub_zero, sub_sub_eq_add_sub]
  rw [cylL, cylR, tensor_inter, T.recut _ hy, T.recut _ hx,
    add_sub_right_comm _ x.pole, add_sub_right_comm _ y.pole]

/-- Factor any prior restriction: first pins, then anchors. -/
private theorem stage {d e : Pole} (h : d ≤ e) :
    ∃ u, d ≤ u ∧ (u - d).IsAnchor ∧ u ≤ e ∧ (e - u).IsPin := by
  let u := (e - d).anchor + d
  have a : u - d = (e - d).anchor := add_sub_cancel_right ..
  have b : e - u = (e - d).pin := by
    unfold u
    rw [Pole.anchor_eq]
    abel
  exact ⟨u, le_add_of_nonneg_left (Pole.anchor_nonneg (sub_nonneg.mpr h)), by rw [a]; exact Pole.isAnchor_anchor _,
    by rw [← sub_nonneg,b]; exact Pole.pin_nonneg (sub_nonneg.mpr h),
    by rw [b]; exact Pole.isPin_pin _⟩

open Rx
variable {F : Level}

private lemma density (h : P.Steps F) : P.seam.Density := by
  obtain ⟨f,x,s⟩ := h.soft
  intro ε he
  obtain ⟨n,h1,h2⟩ := ((x.mu.eventually (le_mem_nhds (sub_lt_self _ he))).and
    (x.nu.eventually (le_mem_nhds (sub_lt_self _ he)))).exists
  refine ⟨_,(x.reg n).reg.nonneg,(s n).1,(x.le n).1, ?_,?_⟩
  · rw [Rx.mu,Rx.mu,show (f n).x = P.x from congrArg Prod.fst (x.pins n)] at h1
    linarith
  · rw [Rx.nu,Rx.nu,show (f n).y = P.y from congrArg Prod.snd (x.pins n)] at h2
    linarith

variable {H : Pole × Pole}

/-- Inner space. -/
def boxInner (H D : Pole × Pole) (P : Rx) :=
  T.diag H.2.width H.1.width P.seam ⊓ T.board H (D - P.pins)

lemma boxInner_kernel (h : D ≤ H) (r : P.Mixed F) :
    T.boxInner H D P ≤ (T.board H).kernel D P :=
  le_inf ((inf_le_inf le_rfl ((T.boardLaw H).mono (sub_le_self _ r.nonneg.2) h)).trans
    (T.restrict_vanish h r.reg.lsc)) inf_le_right

lemma boxInner_anti (h : D ≤ H) (hn : 0 ≤ P) (le : P ≤ Q) :
    T.boxInner H D Q ≤ T.boxInner H D P :=
  inf_le_inf (T.diag_antitone _ _ hn.1 le.1) ((T.boardLaw H).mono
    (sub_le_sub_left le.2 D) ((sub_le_self D hn.2).trans h))

omit [P2.H.Good A] in
lemma boxInner_anchor (a : AnchorRise D E) (h : E ≤ H) (r : P.Mixed F) :
    T.boxInner H E P ⊓ T.board H D = T.boxInner H D P := by
  have nn : 0 ≤ P.pins := r.nonneg.2
  rw [boxInner,inf_assoc,(T.boardLaw H).meet ((sub_le_self E nn).trans h)
    (a.le.trans h), a.sub_pin_inf nn r.pinned.x r.pinned.y]
  rfl

omit [P2.H.Good A] in
lemma boxInner_seam (le : D ≤ E) (h : E ≤ H) (p : Profile) :
    T.boxInner H E (ofSeam p) ⊓ T.board H D = T.boxInner H D (ofSeam p) := by
  simp [boxInner,inf_assoc,inf_eq_right.mpr ((T.boardLaw H).mono le h)]

omit [Shifts A] [P2.H.Good A] [T.Good] in
private lemma pin_prior (H D : Pole × Pole) (P : Rx) :
    T.pairCut H.1.width H.2.width (ofPins (H-D) + P) = T.boxInner H D P := by
  have : H - (D - P.pins) = H-D + P.pins := by abel
  have x := congrArg Prod.fst this
  have y := congrArg Prod.snd this
  simp at x y
  simp [pairCut,boxInner,board,x,y]

private lemma pins_eval (H D : Pole × Pole) (P : Rx) :
    (ofPins (H-D) + P).predLen H.1.width H.2.width = P.B D := by
  rw [add_comm]
  simpa [Rx.B] using B_add_pins P H (H-D)

private lemma pins_mu (H : Pole × Pole) (h : P.Wide D) :
    (ofPins (H-D) + P).mu < H.1.width := by
  simp; linarith [h.1]

private lemma fork (le : D ≤ H) (F : Level) :
    ∃ E, AnchorRise D E ∧ E ≤ H ∧ (ofPins (H-E)).Mixed F := by
  obtain ⟨x,dx,ax,hx,px⟩ := stage le.1
  obtain ⟨y,dy,ay,hy,py⟩ := stage le.2
  exact ⟨(x,y), ⟨⟨dx,dy⟩,ax,ay⟩,⟨hx,hy⟩,
    ⟨le_rfl,sub_nonneg.mpr (show (x,y) ≤ H from ⟨hx,hy⟩)⟩,⟨px,py⟩,.zero⟩

private lemma shore (le : E ≤ H) (r : P.Mixed F) {D} (a : AnchorRise D E)
    (B) (l : D ≤ B) (h : B ≤ E) :
    T.boxInner H E P ⊓ T.board H B ≤ (T.board H).kernel B P := by
  rw [T.boxInner_anchor (a.right l h) le r]
  exact T.boxInner_kernel (h.trans le) r

lemma boxInner_le (le : D ≤ H) (r : P.Mixed F) : T.boxInner H D P ≤ T.board H D :=
  (T.boxInner_kernel le r).trans (RectModel.kernel_le ..)

variable [T.Detection]

theorem boxInner_lower (le : D ≤ H) (r : (ofSeam p).Steps F) (hw : (ofSeam p).Wide D) :
    (ofSeam p).B D ≤ size (T.boxInner H D (ofSeam p)) := by
  obtain ⟨E,a,h,m⟩ := fork le F
  have rr := T.lower_pairCut (m.add r.mixed) (pins_mu H (hw.mono a.le)) H.2.width
  rw [pin_prior,pins_eval] at rr
  have u := ((T.boardLaw H).smaller h).single_gain a
    (T.boxInner_le h r.mixed) (p := p) r.nonneg.1 (density r)
    (fun B l k => (T.shore h r.mixed a B l k).trans inf_le_left) hw
  rw [T.boxInner_anchor a h r.mixed,one_mul,one_mul] at u
  exact sub_nonneg.mp ((sub_nonneg.mpr rr).trans u)

theorem boxInner_triple (le : D ≤ H)
    (r : P.Steps F) (s : Q.Steps F) (apart : P ⊓ Q = 0) (g : Guards P Q V)
    (l : (ofSeam p).Steps F) (sep : Q.seam ⊓ p = 0)
    (hw : (P + Q + ofY V + ofSeam p).Wide D) :
    P.tripleB Q V (ofSeam p) D ≤ tripleSize
      (T.board H (D - (0,V))) (T.boxInner H D (P + ofSeam p)) (T.boxInner H D Q) := by
  obtain ⟨E,a,h,m⟩ := fork le F
  have rr := T.guard_triples m r s apart g l.mixed (pins_mu H (hw.mono a.le)) H.2.width
  have top : T.boxInner H E (ofY V) = T.board H (E - (0,V)) := by simp [boxInner,T.diag_zero]
  simp only [pins_eval,triples,pin_prior,top] at rr
  have k := r.mixed.add l.mixed
  have u := ((T.boardLaw H).smaller h).triple_gain a
    r.nonneg r.mixed.pinned (density r) s.nonneg s.mixed.pinned (density s)
    g.nonneg g.pin apart (l := p) l.nonneg.1 (density l) sep hw
    (T.boxInner_le h k) (T.boxInner_le h s.mixed)
    (T.shore h k a) (T.shore h s.mixed a)
  rw [T.boxInner_anchor a h k,T.boxInner_anchor a h s.mixed,one_mul,one_mul] at u
  exact sub_nonneg.mp ((sub_nonneg.mpr rr).trans u)

end Tape

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
