module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Bound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd.Sat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Channel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Sharp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Color
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.ResultsImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot

/-!
# From shifted commutation to centrality and wide diagram control
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

namespace BSD.P3.Refinement.APD

open _root_.CategoryTheory CategoryTheory Limits SharedCat QSlot P2 P4 Filter

variable {I T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {P : Type*} [Category.{0} P] [Preadditive P]
variable {X : Sh I T (Obj P)}
variable {P' : Type*} [Category.{0} P'] [Preadditive P']
variable {X' : Sh I T (Obj P')}

def shift (d x y : T) : Prop := x + d ≤ y

lemma shift_corners (ps : List (Cut T)) {d x y : T} (h : shift d x y) :
    Corners (shift d) ps ps x y where
  top := h
  side p hp := ⟨p, hp, by
    unfold shift
    rw [sub_add_eq_add_sub]
    exact sub_le_sub_right h _⟩

variable (r : TestAb P) (r' : TestAb P')

local notation "G" => Across.charts I (Obj.eval r)
local notation "G'" => Across.charts I (Obj.eval r')

variable {ps : List (Cut T)} (a : TowerEnd X ps) (a' : TowerEnd X' ps) {d : T}

def Comm (f : Across G G' X X' (shift d)) (qs) (hq : Live X ps qs) (hq' : Live X' ps qs) : Prop :=
  ∀ x y h,
    (G).map (TowerEnd.app qs hq x a) ≫ (f.qslot qs qs).app x y h =
      (f.qslot qs qs).app x y h ≫ (G').map (TowerEnd.app qs hq' y a')

set_option backward.isDefEq.respectTransparency false in
def commRing (f : Across G G' X X' (shift d)) (qs) (hq : Live X ps qs) (hq' : Live X' ps qs)
    {R : Type*} [Ring R] (π : R →+* TowerEnd X ps) (π' : R →+* TowerEnd X' ps) :
    Subring R where
  carrier := {c | Comm r r' (π c) (π' c) f qs hq hq'}
  zero_mem' := by
    intro x y h
    rw [_root_.map_zero, _root_.map_zero, _root_.map_zero,
      _root_.map_zero, Functor.map_zero, Functor.map_zero, zero_comp, comp_zero]
  one_mem' := by
    intro x y h
    rw [map_one, map_one, map_one, map_one, End.one_def, End.one_def, (G).map_id, (G').map_id,
      Category.id_comp, Category.comp_id]
  add_mem' ha hb x y h := by
    rw [map_add, map_add, map_add, map_add,
      Functor.map_add, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, ha, hb]
  neg_mem' ha x y h := by
    rw [map_neg, map_neg, map_neg, map_neg,
      Functor.map_neg, Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, ha]
  mul_mem' ha hb x y h := by
    rw [map_mul, map_mul, map_mul,
      map_mul, End.mul_def, End.mul_def, Functor.map_comp, Functor.map_comp,
      Category.assoc, ha, ← Category.assoc, hb, Category.assoc]

variable {a r a' r'} in
lemma Comm.of_slot {bs} {b : TowerEnd X bs} {b' : TowerEnd X' bs} {f : Across G G' X X' (shift d)}
    {qs} {hq : Live X ps qs} {hq' : Live X' ps qs} {hk : Live X bs qs} {hk' : Live X' bs qs}
    (h : Comm r r' b b' f qs hk hk')
    (e : TowerEnd.slot qs hq a = TowerEnd.slot qs hk b)
    (e' : TowerEnd.slot qs hq' a' = TowerEnd.slot qs hk' b') :
    Comm r r' a a' f qs hq hq' := by
  intro x y k
  rw [← TowerEnd.slot_app, ← TowerEnd.slot_app, e, e']
  exact h x y k

variable {a r a' r'} in
lemma Comm.res {f : Across G G' X X' (shift d)}
    {qs rs} {hq : Live X ps qs} {hq' : Live X' ps qs} (c : Comm r r' a a' f qs hq hq')
    (e : Restr X qs rs) (e' : Restr X' qs rs) :
    Comm r r' a a' f rs (hq.res e) (hq'.res e') := by
  intro x y h
  rw [← cancel_epi ((G).map ((QSlot.res X _ _ e).app x)), ← Functor.map_comp_assoc,
    TowerEnd.res_app _ _ _ hq, Functor.map_comp_assoc,
    ← f.qslot_res qs qs _ _ e e' _ _ (shift_corners qs h.top),
    ← f.qslot_res_assoc qs qs _ _ e e' _ _ (shift_corners qs h.top),
    ← Category.assoc, c, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    TowerEnd.res_app _ _ _ hq']

/-- Compatibility even between arbitrary systems, against every
shifted arrow of charts with additive evaluation. -/
def Shifted : Prop :=
  ∀ (r : TestAb P) (r' : TestAb P') (d)
    (f : Across (Across.charts I (Obj.eval r)) (Across.charts I (Obj.eval r')) X X' (shift d))
    qs hq hq', Comm r r' a a' f qs hq hq'

def ofSat (f : Sat X X d) : Across G G X X (shift d) where
  app x y h := (G).map (f.app x y h)
  naturality i j h k := by rw [← Functor.map_comp, ← Functor.map_comp, f.pre, f.post]

lemma ofSat_qslot (f : Sat X X d) (qs x y h) :
    ((ofSat r f).qslot qs qs).app x y h = (G).map ((f.qslot qs).app x y h.top) := by
  rw [← cancel_epi ((G).map ((π X qs).app x)), Across.π_qslot, ← Functor.map_comp,
    f.π_qslot, Functor.map_comp]
  rfl

variable {a a'}

lemma Shifted.central (c : Shifted a a) (f : Sat X X d) : TowerEnd.CommSat a f := by
  intro qs hq
  ext x y h u r : 6
  have k := (c r r d (ofSat r f) qs hq hq x y (shift_corners qs h)).symm
  rw [ofSat_qslot, ← Functor.map_comp, ← Functor.map_comp] at k
  exact NatTrans.congr_app k u

variable [Finite I] {A : RayData I ℝ T} {w : T → Prop}

private abbrev diagram (X : Sh I T (Obj P)) (w : T → Prop) :=
  (Subtype.mono_coe w).functor ⋙ Γ X

set_option backward.isDefEq.respectTransparency false in
private def onWide (g : diagram X w ⋙ Obj.eval r ⟶ diagram X' w ⋙ Obj.eval r') :
    Across (Obj.eval r) (Obj.eval r') (Γ X) (Γ X') (fun x y => w x ∧ x ≤ y) where
  app x _ h := g.app ⟨x, h.1⟩ ≫ (Obj.eval r').map ((Γ X').map (homOfLE h.2))
  naturality {x x' _ _} i j h h' := by
    have e := g.naturality (homOfLE (show (⟨x, h.1⟩ : {x // w x}) ≤ ⟨x', h'.1⟩ from i))
    change (Obj.eval r).map ((Γ X).map (homOfLE i)) ≫ _ =
      _ ≫ (Obj.eval r').map ((Γ X').map (homOfLE i)) at e
    rw [← Category.assoc, e]
    simp only [Category.assoc, ← Functor.map_comp, homOfLE_comp]

private lemma lift (hx : A.IsSheaf X) (hx' : A.IsSheaf X') (hw : ∀ᶠ x in A.high, w x)
    (g : diagram X w ⋙ Obj.eval r ⟶ diagram X' w ⋙ Obj.eval r') (x) (h : w x) :
    ∃ f : Across G G' X X' (shift 0),
      f.Γ.app x x (by simp [shift]) = g.app ⟨x, h⟩ := by
  have hp := densePath hx
  have hs : ∀ x y, shift 0 x y → ∀ c, ∀ᶠ t : Cut ℝ in atTop,
      w (x + A.bump c t) ∧ x + A.bump c t ≤ y + A.bump c t := by
    intro x y h c
    simp [shift] at h
    filter_upwards [A.path_eventually hw x c] with _ hw'
    exact ⟨hw', add_le_add_left h _⟩
  obtain ⟨f, hf⟩ := Across.lift_high hp (densePath hx').op hs (onWide r r' g)
  refine ⟨f, ?_⟩
  rw [hf x x _ ⟨h, le_rfl⟩]
  change g.app ⟨x, h⟩ ≫ (Obj.eval r').map ((Γ X').map (𝟙 x)) = _
  erw [(Γ X').map_id x, (Obj.eval r').map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
lemma Shifted.bound (c : Shifted a a') (hx : A.IsSheaf X) (hx' : A.IsSheaf X')
    (hw : ∀ᶠ x in A.high, w x) (x) (h : w x) (qs)
    (he : Epi ((Γmap (π X qs)).app x)) (hl : Live X ps qs) (hl' : Live X' ps qs) :
    CompareAfter (Obj.eval r) (Obj.eval r')
      ((Subtype.mono_coe w).functor ⋙ Γ X) ((Subtype.mono_coe w).functor ⋙ Γ X') ⟨x, h⟩
      ((Γmap (π X qs)).app x) ((Γmap (π X' qs)).app x)
      ((Γmap (TowerEnd.slot qs hl a)).app x) ((Γmap (TowerEnd.slot qs hl' a')).app x) := by
  intro g t sq
  obtain ⟨f, hf⟩ := lift r r' hx hx' hw g x h
  have k : Corners (shift 0) qs qs x x := shift_corners qs (by simp [shift])
  have e : (f.qslot qs qs).Γ.app x x k = t := by
    rw [← cancel_epi ((Obj.eval r).map ((Γmap (π X qs)).app x)), Across.π_qslot_Γ,
      hf, sq]
  rw [← e]
  exact Across.onSections_square _ _ _ _ _ _ (c r r' 0 f qs hl hl' x x k)

end BSD.P3.Refinement.APD

end

namespace BSD.P3.Refinement.APD

open _root_.CategoryTheory CategoryTheory Limits SharedCat QSlot P2 P4 Filter
open Log Common.Hodge Timepiece.Two
open scoped NNReal

section

open Rigid Set

variable {p : Nat.Primes}

lemma cert {a b : ℝ} (h : b - a < Phase.period p) :
    Certified p 1 (closure (Ico a b)) (closure (Ico a b)) (some 0) := by
  rintro g ⟨θ, hθ, t, ht, s, hs, e⟩
  rw [Slope.mem_one.mp hθ, Real.log_one] at e
  have k : closure (Ico a b) ⊆ Icc a b :=
    closure_minimal Ico_subset_Icc_self isClosed_Icc
  obtain ⟨_, _⟩ := k ht
  obtain ⟨_, _⟩ := k hs
  have h₁ : (-1 : ℝ) < g := by
    apply lt_of_mul_lt_mul_right _ (Phase.period_pos p).le
    linarith
  have h₂ : (g : ℝ) < 1 := by
    apply lt_of_mul_lt_mul_right _ (Phase.period_pos p).le
    linarith
  norm_cast at h₁ h₂
  rw [show g = 0 by omega]

variable {C : Type*} [Category* C] [Preadditive C]
  {X Y : C} {A : WindowActions p (End X)} {B : WindowActions p (End Y)}

lemma full_t {f : X ⟶ Y} (sh : Sharp closure 1 A B f) (la : A.Laws)
    (tm : ∀ s, MeasurableSet s → (A.time s).coeHom ≫ f = f ≫ (B.time s).coeHom)
    (z : AInf p) :
    (A.t z).coeHom ≫ f = f ≫ (B.t z).coeHom := by
  have obey (a b) (h : b - a < Phase.period p) :
      Obeys A B (some 0) ((A.time (Ico a b)).coeHom ≫ f) := by
    have k := sh.obeys (Metric.isBounded_Ico _ _) (Metric.isBounded_Ico _ _)
      measurableSet_Ico measurableSet_Ico (cert h)
    have e : (A.time (Ico a b)).coeHom ≫ (A.time (Ico a b)).coeHom = _ :=
      A.time.mul_self _
    rwa [block, ← tm _ measurableSet_Ico, ← Category.assoc, e] at k
  let m := Phase.period p / 2
  have hm₁ : 0 < m := half_pos (Phase.period_pos p)
  have hm₂ : m < Phase.period p := half_lt_self (Phase.period_pos p)
  have k := (obey 0 m (by simpa)).add (obey m (Phase.period p) (by linarith))
  have dj : Disjoint (Ico 0 m) (Ico m (Phase.period p)) :=
    Set.disjoint_left.mpr (fun _ h k => h.2.not_ge k.1)
  have add : A.time (Ico 0 m) + A.time (Ico m (Phase.period p)) = 1 := by
    rw [← A.time.union_of_disjoint measurableSet_Ico measurableSet_Ico dj,
      Ico_union_Ico_eq_Ico hm₁.le hm₂.le, la.time_range]
  have ae : (A.time (Ico 0 m)).coeHom + (A.time (Ico m (Phase.period p))).coeHom = 𝟙 _ := add
  rw [← Preadditive.add_comp, ae, Category.id_comp] at k
  simpa using k.some z

end

variable {R R' : Realization} [R.World] [R'.World] {z z' : ℝ} {p : Nat.Primes}
    (M : Refinement R z p p) (M' : Refinement R' z' p p) (n : ℕ)
    {I : Type} [Finite I] [LinearOrder I] (B : AxBlock (Axis z) I) (B' : AxBlock (Axis z') I)
    (i : I) (w : ℝ≥0)

set_option quotPrecheck false in
local notation "X" => (M.fplus n).mat B
local notation "A" => M.phaseActions n B
local notation "W" => M.windowActs n B i
set_option quotPrecheck false in
local notation "X'" => (M'.fplus n).mat B'
local notation "A'" => M'.phaseActions n B'
local notation "W'" => M'.windowActs n B' i
local notation "qs" => [window p i w]

omit [LinearOrder I] in
lemma liveWin : Live X [window p i 1] qs := window_live_iff.mpr ⟨w, killed _ (by simp)⟩
omit [LinearOrder I] in
lemma live : Live X [expPin p i 1] qs := live_expPin_iff.mpr (liveWin M n B i w)

section

variable (r : TestAb (RawOver (M.palettePlus n B.s)))
    (r' : TestAb (RawOver (M'.palettePlus n B'.s))) {d}
    (f : Timepiece.Two.Motion M M' n B B' (Obj.eval r) (Obj.eval r') (shift d))

local notation "liv" => live M n B i w
local notation "liv'" => live M' n B' i w

lemma event {s} (hs : MeasurableSet s) :
    Comm r r' ((A).event i s) ((A').event i s) f qs liv liv' := by
  intro x y h
  apply Timepiece.Two.event f h liv liv' _ hs
  · intro x y h t
    unfold shift; rw [add_right_comm]; exact add_le_add_left h _
  · exact ((M'.fplus n).frame B').regular_single ((M'.fplus n).isSheaf B') _

variable [Nontrivial I]

lemma t_scalar (v) :
    Comm r r' ((W).t v) ((W').t v) f qs (liveWin M n B i w) (liveWin M' n B' i w) := by
  intro x y h
  have rf : Refinable 1 f := by
    refine Refinable.one f ⟨le_rfl, ?_⟩
    intro a b hab s t k
    have sx : s ≤ t := by simpa using k 1 (by simp)
    unfold shift; rw [add_right_comm]
    exact add_le_add hab ((refineTw p).monotone' sx)
  refine full_t (sharp_chart h f rf) ((M.broadcast n B i rfl).laws.map _) ?_ v
  intro s hs
  have tm : Comm r r' ((W).time s) ((W').time s) f qs (liveWin M n B i w) (liveWin M' n B' i w) := by
    apply (event M M' n B B' i w r r' f (hs.preimage Phase.measurable_time)).of_slot
    · rw [(M.phase_fits n B).time _ _ hs]
      rfl
    · rw [(M'.phase_fits n B').time _ _ hs]
      rfl
  exact tm x y h

lemma actC_scalar (b) : Comm r r' ((A).actC i b) ((A').actC i b) f qs liv liv' := by
  obtain ⟨k, hk⟩ := PhaseActions.exists_exp _ _ liv
  obtain ⟨k', hk'⟩ := PhaseActions.exists_exp _ _ liv'
  let E := commRing r r' f qs liv liv' ((A).actC i) ((A').actC i)
  have mc a : a ∈ E ↔ Comm r r' ((A).actC i a) ((A').actC i a) f qs liv liv' := Iff.rfl
  obtain ⟨b', mb, div⟩ := CA.dense_place E (by
    intro z
    rw [mc, (M.phase_rephased n B).place_eq, (M'.phase_rephased n B').place_eq]
    exact (t_scalar M M' n B B' i w r r' f z).of_slot rfl rfl) (by
    intro s hs
    rw [mc, (A).actC_indicator i hs, (A').actC_indicator i hs]
    exact event M M' n B B' i w r r' f hs) b (max k k')
  exact ((mc _).mp mb).of_slot
    ((A).actC_congr i qs liv k hk ((pow_dvd_pow _ (le_max_left ..)).trans div))
    ((A').actC_congr i qs liv' k' hk' ((pow_dvd_pow _ (le_max_right ..)).trans div))

end

variable [Nontrivial I]

public lemma shiftedPhase (b) : Shifted ((A).act i b) ((A').act i b) := by
  intro r r' d f ps hl hl'
  obtain ⟨u, hu⟩ := window_live_iff.mp (live_expPin_iff.mp hl)
  obtain ⟨u', hu'⟩ := window_live_iff.mp (live_expPin_iff.mp hl')
  rw [← (A).actC_simple, ← (A').actC_simple]
  apply (actC_scalar M M' n B B' i (max u u') r r' f _).res
  · simp only [Restr, List.mem_singleton, forall_eq]
    exact hu.mono ((window p i).monotone' (le_max_left ..))
  · simp only [Restr, List.mem_singleton, forall_eq]
    exact hu'.mono ((window p i).monotone' (le_max_right ..))

end BSD.P3.Refinement.APD

end OAI.NumberTheory.BirchSwinnertonDyer
