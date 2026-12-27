module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Purity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Broad.Broad
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MoveBounds

/-!
# Marker detector

On a wire of width W at x, detect sections by reading into a marker of
duration at least W + margin. Also on a pair of such markers (null twist).

At wide twists these are split monos.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 Log SharedCat Short
open _root_.CategoryTheory CategoryTheory Limits Filter

variable {α β I : Type} [Finite I] [LinearOrder I] {b : Budget α}
    {D : OTb b I} {x : I} {m : Profile b.u I}
    {y : I}

namespace Short.Panel

/-- Add a marker. -/
abbrev flag (P : Panel b I) (x : I) (s : Span b.u) :=
  P.cons (iarch x s)

variable {P : Panel b I} {V : Set I}

lemma armed_flag (P : Panel b I) (x : I) (s : Span b.u) :
    (P.flag x s).Armed {x} :=
  (armed_beacon x s).subset (by
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact List.mem_cons_self)

/-- Geometry sufficient for concentration of a panel. -/
def Toast (P : Panel b I) (D : OTb b I) (m : Profile b.u I) : Prop :=
  ∃ V, P.Armed V ∧ Hot b.u V D m P.cuts

lemma Toast.flag (h : P.Toast D m) (x : I) (s : Span b.u) :
    (P.flag x s).Toast D m := by
  obtain ⟨V,a,k⟩ := h
  refine ⟨V ∪ {x}, (a.subset (List.subset_cons_of_subset _ (List.Subset.refl _))).union
    (armed_flag P x s), ?_⟩
  rw [Panel.flag, cuts_cons, iarch_eq]
  exact (k.enlarge Set.subset_union_left).mark (show x ∈ V ∪ {x} from .inr rfl) (.refl _)

lemma toast_nil (hw : D.WideWith m) :
    (nil : Panel b I).Toast D m :=
  ⟨∅, armed_empty _, Hot.nil.mpr ((Air.of_wide hw).room _)⟩

/-- Pair of markers. -/
abbrev windows (x y : I) (s t : Span b.u) : Panel b I :=
  (beacon x s).flag y t

lemma safe_windows (ne : x ≠ y) (s t : Span b.u) :
    (windows (b := b) x y s t).Safe :=
  safe_contact (by rw [iarch_eq,iarch_eq,archMark_eq,archMark_eq]; exact .unary ne.symm _ _)

open Twist

omit [LinearOrder I] [Finite I] in
lemma marker_null (x : I) (s : Span b.u) :
    (iarch x s).val.Null := by
  simp [iarch_eq,archMark_eq]

attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [Abelian C] {X : Sh I (OTb b I) C}
    (f : IsFrame m m FrameRule (RΓ X))
include f

lemma zero_nil (r : QSlot.Regular X [])
    (hw : m x + D.width x ≤ 0) :
    IsZero (QSlot.seat X D []) := by
  refine r.Γ_zero (f.toInertia.lower_move (U := {x})
    (f.cr.grid_move 0 (fun _ => .inl le_rfl)) ?_) (by simp)
  rw [Corners.nil, SeamTuple.Fits.singleton]
  simp only [Pi.sub_apply, Pi.zero_apply, zero_add, le_sub_iff_add_le]
  exact hw

lemma zero_beacon {s : Span b.u} (r : QSlot.Regular X [iarch x s])
    (ne : x ≠ y) (hn : D.Null) (hw : m y + D.width y ≤ 0) :
    IsZero (QSlot.seat X D [iarch x s]) := by
  classical
  let δ : Profile b.u I := fun i => if i = x then m x + D.width x else 0
  have h (T : OTb b I) (n : T.Null) (le : T ≤ D) :
      T.seam.Fits {x,y} (δ - T.width - m) := by
    refine .of_null (fun i _ j _ => n i j) ?_
    intro i hi
    rw [Pi.sub_apply, Pi.sub_apply, sub_nonneg, le_sub_iff_add_le]
    apply (add_le_add le_rfl (width_mono le i)).trans
    rcases hi with rfl|h
    · simp [δ]
    · obtain rfl : i = y := h
      simpa [δ, ne.symm]
  refine r.Γ_zero (f.toInertia.lower_move (U := {x,y})
    (f.cr.grid_move δ ?_) ?_) (by simp [ne])
  · intro i
    by_cases hi : i = x
    · subst i; rw [iarch_eq,archMark_eq]; exact .inr ⟨_,List.mem_singleton.mpr rfl⟩
    · exact .inl (ite_eq_right hi).le
  · rw [Corners.cons,Corners.nil,Corners.nil]
    exact ⟨h D hn le_rfl,h _ (hn.sub (marker_null _ _)) (sub_le_self _ (iarch x s).2)⟩

end Short.Panel

variable {R : Realization} [R.World]
    {B : α → AxBlock ℝ I} {w : α → Wrd I}
    {P Q U : Panel b I} {A : OTb b I}


lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Step.arrow_peek
    {I T C : Type*} [Finite I] [Category* C] [Abelian C]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {X : Sh I T C} {x : T} {ps} (s : QSlot.Step X x [] x ps) :
    s.arrow = (Γmap (QSlot.π X ps)).app x := by
  have e := s.π_hom
  have k : s.hom = (QSlot.π X ps).app x := by
    change 𝟙 _ ≫ s.hom = _ ≫ (QSlot X ps).map (𝟙 _) at e
    simpa using e
  exact congrArg (sections I C).map k

namespace Short

omit [Finite I] [LinearOrder I] in
lemma Stripe.flag (P : Panel b I) (D : OTb b I) (x : I) (s : Span b.u) :
    Stripe (D - (iarch x s).val) D P P (P.flag x s) :=
  QSlot.Stripe.cut (sub_add_cancel _ _)

variable (R B w)

/-- Reading to a panel. -/
abbrev peek (D : OTb b I) (P : Panel b I) : seat R B w D .nil ⟶ seat R B w D P :=
  (Step.sub (List.nil_subset _)).arrow w

end Short

namespace Urn

variable (u : Urn R b B w)

/-- Seat concentration. -/
abbrev Warm (P : Panel b I) (D : OTb b I) :=
  Concentrated (QSlot u.X P.cuts) D

private lemma cuts_arena :
    P.cuts = P.cuts.map (cutMap u.arena.k) :=
  (List.map_id _).symm

variable {u}

lemma Frame.conc (f : u.Frame m) (hw : D.WideWith m) : Concentrated u.X D :=
  f.toInertia.inZero hw

lemma Frame.warm (f : u.Frame m) (hp : P.Safe) (ht : P.Toast D m) :
    u.Warm P D := by
  obtain ⟨_,a,h⟩ := ht
  have c : u.arena.Centered m := fun _ hw => f.conc hw
  unfold Warm
  rw [cuts_arena u]
  exact c.concentrated hp a h

lemma Warm.hotSeat (h : u.Warm P D) (hp : P.Safe) :
    u.station.HotSeat w D P :=
  ⟨u.slot hp,h⟩

lemma Warm.repr (h : u.Warm P D) (hp : P.Safe) :
    (u.rig hp D).Represented :=
  (h.hotSeat hp).represented

lemma Warm.stripe (h : u.Warm P A) (hp : P.Safe) (hq : Q.Safe) (hu : U.Safe)
    (s : Stripe A D P Q U) :
    (u.rig hp A).LSM (u.rig hq D) ((s.fst R B).arrow w) ∧
    (u.rig hq D).LSE (u.rig hu D) ((s.snd R B).arrow w) :=
  s.rig_split (h.hotSeat hp) (u.slot hq) (u.slot hu)

lemma Warm.read (h : u.Warm Q D) (hq : Q.Safe) (hu : U.Safe)
    (s : Stripe A D P Q U) (z : IsZero (QSlot.seat u.X A P.cuts)) :
    (u.rig hq D).LSM (u.rig hu D) ((s.snd R B).arrow w) := by
  have m : Mono (((s.snd R B).model (u.slot hu)).arrow) :=
    (QSlot.Stripe.arrow_exact s (u.reg hu).reg).mono_iff.mpr (z.eq_of_src ..)
  have ms := (s.snd R B).model_splitMono (h.hotSeat hq) (u.slot hu) m
  rw [← (s.snd R B).ap (u.slot hq) (u.slot hu)]
  exact @Rig.lsm_ap _ _ _ _ _ _ _ _ _ _ ms

lemma Frame.detect (f : u.Frame m) (hw : D.WideWith m)
    {s : Span b.u} (hs : m x + D.width x ≤ s.val) :
    (u.rig Panel.safe_nil D).LSM (u.rig (Panel.safe_beacon x s) D)
      (peek R B w D (Panel.beacon x s)) :=
  (f.warm Panel.safe_nil (Panel.toast_nil hw)).read _ _ (Stripe.flag .nil D x s)
    (Panel.zero_nil (x := x) f (u.reg Panel.safe_nil).reg (by simpa [iarch_eq, ← add_sub_assoc]))

lemma Frame.detect_two (f : u.Frame m) (ne : x ≠ y) (hn : D.Null) (hw : D.WideWith m)
    {s t : Span b.u} (hs : m x + D.width x ≤ s.val) (ht : m y + D.width y ≤ t.val) :
    (u.rig Panel.safe_nil D).LSM (u.rig (Panel.safe_windows ne s t) D)
      (peek R B w D (Panel.windows x y s t)) := by
  have h := (f.detect hw hs).comp
    ((f.warm (Panel.safe_beacon _ _) ((Panel.toast_nil hw).flag x s)).read _ (Panel.safe_windows ne s t)
      (Stripe.flag _ D y t) (Panel.zero_beacon f (u.reg (Panel.safe_beacon x s)).reg ne
        (hn.sub (Panel.marker_null _ _)) (by simpa [iarch_eq, ← add_sub_assoc])))
  rw [peek, Step.arrow_trans] at h
  exact h

variable (u)

lemma lIso_clears {p : Cut (OTb b I)} (hp : P.Safe) (k : P.Clears p)
    (s : Step R B A P D P) (he : D = A + p.val) :
    (u.rig hp A).LIso (u.rig hp D) (k.iso s he w) := by
  have hi : IsIso ((QSlot u.X P.cuts).map (homOfLE s.le)) := by
    rw [cuts_arena u]
    exact k.isIso u.arena s.le he
  have : IsIso (s.model (u.slot hp)).hom := by
    rw [QSlot.Step.hom_eq_map]; exact hi
  have : IsIso (s.model (u.slot hp)).arrow :=
    inferInstanceAs (IsIso ((sections I _).map _))
  exact .of_iso (without_expected_type asIso (s.model (u.slot hp)).arrow) (s.ap (u.slot hp) (u.slot hp))

def Open (hp : P.Safe) (D : OTb b I) : Prop :=
  (u.rig Panel.safe_nil D).LSE (u.rig hp D) (peek R B w D P)

lemma conc_high :
    ∀ᶠ D in (Dial.ord b I).rays.high, Concentrated u.X D := by
  obtain ⟨m,f⟩ := u.framed
  exact (Broad.wide_high m).mono fun _ => Frame.conc f

end Urn

omit [LinearOrder I]
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Twist

/-- Covering a null twist by an axis-narrow fan, controlling marker costs. -/
lemma Fringe.narrow (hn : D.Null) (hw : D.WideWith m)
    (x : I) {c : α → ℝ} (hc : Lin b.u c) :
    ∃ e : Fringe b, ∃ A N, e.Fan x A N D ∧ A.WideWith m ∧ N.Null ∧
      N.width x ≤ e.dup (m x + hc.mult 1) := by
  have wide := hn.wideWith_iff.mp hw
  obtain ⟨e,A,N,f,w,h⟩ := Fringe.exists_fan (wide x) hc
  have ha : A.Null := by
    rw [show A = D - Twist.unary x e.total by rw [f.large]; simp]
    exact hn.sub (by simp)
  refine ⟨e,A,N,f,ha.wideWith_iff.mpr ?_,?_,?_⟩
  · intro i
    by_cases l : i = x
    · rw [l,w]
    · simpa [f.large,width_unary,l] using wide i
  · rw [f.small]
    exact (ha.reindex e.drop e.lin).add (by
      change (0 : SeamTuple I (Ctrl e.top.u Seam)).Null
      exact .zero)
  · rw [f.widthN,w]
    apply e.dup.monotone'
    refine add_le_add le_rfl (fun i => by simpa using h i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
