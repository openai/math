module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Platform.Pass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Quiet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Station
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Broad
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Solid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardCalc

/-!
# Pin regularity

These layouts are rooted forests. All off-face axes are quiet
by nominal widths and absence of insertions, so we are in the
concentrated case of the forest test.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Delta
noncomputable section
open _root_.CategoryTheory CategoryTheory P2 P4 SharedCat
namespace Platform
variable {s : Setting} {J K : Finset ℝ} (P : Platform s)

lemma light : P.W.b.Light := Log.Budget.light_finite _

lemma valid (w : P.Word) : P.W.Valid (fun _ => w) :=
  s.C.model.valid P.light P.W.allows (.const ..)

/-- A rooted forest on the axes of J, with plain cuts only. -/
structure Outfit (J : Finset ℝ) (ps : P.Cuts) : Prop where
  has : P.Has J
  rooted : ∃ vs, P.W.Rooted false ps vs ∧ ∀ x, x ∈ vs ↔ P.k x ∈ J
  away (x) : P.k x ∉ J → LegTwist.Away ps x
  bare (p) : p ∈ ps → p.val.leg = 0

variable {P} {ps : P.Cuts}

section
variable (P)

def len (t : ℝ) : Cut P.W.P := ⟨(P.v.single (P.num t ⊔ 0)).uniform,
  by rw [← Ctrl.uniform_zero,Ctrl.uniform_le_uniform]; simp⟩

lemma pin_eq (x t) : P.pin x t = LegTwist.pinCut (P.a x) (P.len t) := rfl

lemma mark (x t) : LegTwist.Mark false (P.a x) (P.pin x t) := .pin (P.len t)

lemma len_val (t i) : (P.len t).val i = max t 0 • Pole.atBase s.v := by
  simp [len,v,num]

end

namespace Outfit

lemma empty (P : Platform s) : P.Outfit ∅ [] where
  has := by simp [Has]
  rooted := ⟨[],.nil, by simp⟩
  away _ _ := .nil
  bare := by simp

lemma pin (g : P.Outfit J ps) {i} (hi : i ∉ J)
    (h : P.Has (insert i J)) (t) :
    P.Outfit (insert i J) (P.pin i t :: ps) := by
  have e := h.ka (Finset.mem_insert_self i _)
  refine ⟨h,?_,?_,?_⟩
  · obtain ⟨vs,r,m⟩ := g.rooted
    exact ⟨P.a i :: vs,r.cons_mark (P.mark i t) (by rw [m,e]; exact hi),
      fun _ => by rw [List.mem_cons,m,Finset.mem_insert,← e]; simp⟩
  · intro x hx
    rw [Finset.mem_insert,not_or] at hx
    rw [P.pin_eq]
    exact (g.away _ hx.2).pin (fun n => hx.1 (by rw [n,e])) _
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | h'
    · rfl
    · exact g.bare p h'

lemma solid (g : P.Outfit J ps) (w) :
    (P.cell w ps).Solid :=
  (P.W.loose_ord _).solid (P.valid w) g.rooted.choose_spec.1.forest

end Outfit

/-- Word placed within a face. -/
def Places (P : Platform s) (J : Finset ℝ) (w : P.Word) : Prop :=
  ∀ x ∈ w.axes, P.k x ∈ J

lemma places_one (P : Platform s) (J) : P.Places J 1 := by simp [Places]

lemma Has.places (h : P.Has J) {x} (hx : x ∈ J) (c) : P.Places J (P.ink x c) := by
  simp [Places,ink,Setting.ink,h.ka hx,hx]

variable {w : P.Word}

lemma Places.mono (f : P.Places J w) (l : J ⊆ K) : P.Places K w := fun _ x => l (f _ x)

lemma Places.margin (f : P.Places J w) {x} (hx : P.k x ∉ J) :
    w.margin s.C.model.cost x = 0 :=
  WW.margin_of_notMem _ _ _ (fun m => hx (f x m))

lemma width (P : Platform s) (i) : mass P.W.ref i = s.R.b := s.R.width_ref

lemma Outfit.quiet (g : P.Outfit J ps) (f : P.Places J w)
    {x} (hx : P.k x ∉ J) : (P.cell w ps).Quiet x :=
  ⟨g.away _ hx,fun _ => rfl,rfl,fun i =>
    ((f.margin hx).le.trans s.R.b_pos.le).trans (P.width i).ge⟩

/-- With any twist, subject only to quiet spectators. In particular
the forest test on the active block gives regularity and concentration
at `every` twist. -/
lemma Outfit.sound_at (g : P.Outfit J ps) (d)
    (q : ∀ x, P.k x ∉ J → ((P.cell w ps).toTray.box d).Quiet x) :
    ((P.cell w ps).toTray.box d).Sound :=
  let ⟨_,r,m⟩ := g.rooted
  WX.Box.sound_quiet (P.valid _) r (fun _ hx => q _ ((m _).not.mp hx))

lemma Outfit.sound (g : P.Outfit J ps) (f : P.Places J w) : (P.cell w ps).Sound :=
  g.sound_at _ (fun _ => g.quiet f)

namespace Outfit

variable {i : ℝ}

/-- Adding the critical pin is harmless: its kernel is again sound
and has sections zero (one quiet axis of width zero). -/
lemma add_iso (g : P.Outfit J ps) (f : P.Places J w)
    (hi : i ∉ J) (h : P.Has (insert i J)) :
    IsIso ((Γmap (QSlot.π (P.cell w ps).slot [P.pin i s.R.b])).app P.d) := by
  let y := P.a i
  let x : P.W.Box := { P.cell w ps with d := P.d - (P.pin i s.R.b).val }
  have sw (a) : mass ((P.len s.R.b).val) a = s.R.b := by
    change ((P.len s.R.b).val a).width = _
    simp [P.len_val,s.R.b_pos.le]
  have wz : x.d.twist.width y = 0 := by
    ext a
    simp [x,y,d,P.pin_eq,Twist.width_sub,P.width,sw]
  have quiet (z) (hz : P.k z ∉ J) : x.Quiet z := by
    refine ⟨g.away z hz, fun _ => ?_, ?_, ?_⟩
    · simp [x,d,P.pin_eq]
    · simp [x,d,P.pin_eq]
    · intro a
      rw [show x.w a = w from rfl,f.margin hz]
      by_cases e : z = y
      · subst z
        simp [x,y,d,P.pin_eq,P.width,sw]
      · simp [x,d,P.pin_eq,show z ≠ P.a i from e,P.width,s.R.b_pos.le]
  obtain ⟨vs,r,m⟩ := g.rooted
  have v : P.W.Valid x.w := P.valid _
  have snd : x.Sound := g.sound_at _ quiet
  have hy : P.k y ∉ J := (h.ka (Finset.mem_insert_self i _)).symm ▸ hi
  have q := quiet y hy
  have z : Limits.IsZero x.sec := by
    apply snd.blank.regular.Γ_zero_iff.mpr
    refine (P.W.flex_ord _ v).positive_away r _ ((m _).not.mpr hy) q.away
      (fun _ _ => q.seam _) ?_
    intro l hl
    exact (q.margin v l hl).trans (by rw [wz,neg_zero])
  exact ((g.pin hi h s.R.b).solid w).reg.head.iso_sections z
    (snd.conc.isZero 1 one_ne_zero)

end Outfit
end Platform

end
end BSD.P5.Delta

/-!
# Critical activations

Activating critical pins yields isomorphisms, by one-axis iteration.
-/

namespace BSD.P5.Delta
noncomputable section
open _root_.CategoryTheory CategoryTheory P2 P4 SharedCat
namespace Platform
variable {s : Setting} {J K : Finset ℝ} (P : Platform s)

variable {P} {ps qs : P.Cuts} {w : P.Word}

lemma grows (a : P.Regular w qs) (h : P.Has K) (L : Finset ℝ)
    (g : P.Outfit J ps) (f : P.Places J w) (k : P.Restr ps qs)
    (union : J ∪ L ⊆ K) (dis : Disjoint J L)
    (mem : ∀ i ∈ L, P.pin i s.R.b ∈ qs)
    (all : ∀ q ∈ qs, q ∈ ps ∨ ∃ i ∈ L, P.pin i s.R.b = q) :
    IsIso (pass a k) := by
  induction L using Finset.induction_on generalizing J ps with
  | empty =>
    refine pass_iso (g.solid _) a k (P.W.station.restr ?_)
    intro q m
    simpa using all q m
  | @insert i L hi ih =>
    obtain ⟨ne,dis'⟩ := Finset.disjoint_insert_right.mp dis
    have e : insert i J ∪ L ⊆ K := by simpa using union
    have e₁ := h.mono (Finset.subset_union_left.trans e)
    have d := (g.pin ne e₁ s.R.b).solid w
    have m := P.W.station.restr (List.subset_cons_of_subset (P.pin i s.R.b)
      (show ps ⊆ ps from fun _ => id))
    have l : P.Restr (P.pin i s.R.b :: ps) qs :=
      Station.restr_cons.mpr ⟨P.W.station.kills (mem i (by simp)),k⟩
    rw [← pass_pass d m a l]
    have : IsIso (pass d m) := by rw [pass_cons]; exact g.add_iso f ne e₁
    suffices IsIso (pass a l) by infer_instance
    refine ih (g.pin ne e₁ _) (f.mono (Finset.subset_insert ..)) l e
      (Finset.disjoint_insert_left.mpr ⟨hi,dis'⟩)
      (fun _ m => mem _ (Finset.mem_insert_of_mem m)) ?_
    intro q mq
    rcases all q mq with m|⟨j,n,rfl⟩
    · exact .inl (List.mem_cons_of_mem _ m)
    · rcases Finset.mem_insert.mp n with rfl|n
      · exact .inl List.mem_cons_self
      · exact .inr ⟨_,n,rfl⟩

end Platform

end
end BSD.P5.Delta

/-!
# Split epimorphisms between pinned cells

In an exact-axes platform, bumps along the infinity rays
are invisible for safely pinned slots. Thus restriction
is split on sections as can be seen at high twists. We may
do this on a tight platform in order to conclude for the
arithmetic arrow; over a larger platform we can transfer
those splittings as needed.
-/

namespace BSD.P5.Delta
noncomputable section
open _root_.CategoryTheory CategoryTheory P2 P4 SharedCat
namespace Platform
variable {s : Setting} {J K : Finset ℝ} (P : Platform s)

open Filter

private def sky (a : Cut P.W.Depth) : Cut P.W.P :=
  ⟨(atlas P.W.P).ray false a.val,map_nonneg _ a.property⟩

private lemma away (t : ℝ) (a : Cut P.W.Depth) :
    apart (P.len t).val (sky P a).val := by
  intro j
  rw [P.len_val]
  change apart _ (a.val j • Pole.atBase (RefinesPole.place false))
  rintro (x|z)
  · by_cases e : x.base = s.v
    · have n : x.base ≠ RefinesPole.place false := by
        rw [e]; intro h; cases h
      exact .inr (by simp [Pole.atBase_inl,n])
    · exact .inl (by simp [Pole.atBase_inl,e])
  · simp

variable {P} {ps qs : P.Cuts} {w : P.Word}

/-- Every axis pinned. -/
def Ahead (P : Platform s) (ps : P.Cuts) : Prop :=
  ∀ x, ∃ t, P.W.station.Kills ps (P.pin (P.k x) t)

lemma Safe.ahead {z} (u : P.Safe J ps z) (h : P.Tight J) : P.Ahead ps :=
  fun x => ⟨_,u.kills _ (h.mem x)⟩

namespace Ahead

variable (u : P.Ahead ps)
include u

lemma res (k : P.Restr ps qs) : P.Ahead qs :=
  fun i => let ⟨_,h⟩ := u i; ⟨_, h.res k⟩

abbrev base (P : Platform s) (w : P.Word) := P.W.station.X (fun _ => w)

omit u in
private lemma mat (P : Platform s) (w) : IsPMat P.W.rays (base P w) :=
  P.W.isPMatG _ (P.valid w)

lemma ray (r : P.Regular w ps) (a : Cut P.W.Depth) (x)
    {d e : P.W.T} (h : d + P.W.rays.ray x false a.val = e)
    (m : d ⟶ e) : IsIso ((P.Y w ps).map m) := by
  obtain ⟨t,k⟩ := u x
  rw [P.pin_eq,P.left] at k
  let q := P.W.rays.rayCut x false a
  have cr := (P.W.frameG (.clear _) (P.valid w)).sliced.cr x (p:=P.len t) (q:=sky P a) (away P t a)
  have cr' : SlotAcyclic (RΓ (base P w)) [LegTwist.pinCut x (P.len t),q] := cr
  have crt : CartSq (P.Y w ps) (LegTwist.pinCut x (P.len t)) q := (r.reg.crt (mat P w).toIsSheaf cr').1
  have ee : d = e - q.val := eq_sub_of_add_eq h
  clear h
  subst d
  exact crt.iso_of_killed_left (r.killed k) e

private lemma rays (r : P.Regular w ps) (a : Cut P.W.Depth) (l : Finset P.W.I)
    {d e : P.W.T} (h : d + ∑ x ∈ l, P.W.rays.ray x false a.val = e)
    (m : d ⟶ e) : IsIso ((P.Y w ps).map m) := by
  induction l using Finset.induction_on generalizing d with
  | empty =>
    simp only [Finset.sum_empty,add_zero] at h
    subst e
    rw [show m = 𝟙 d from Subsingleton.elim ..,(P.Y w ps).map_id]
    infer_instance
  | @insert x l n ih =>
    rw [Finset.sum_insert n,← add_assoc] at h
    let i : d ⟶ d + P.W.rays.ray x false a.val :=
      homOfLE (le_add_of_nonneg_right (map_nonneg _ a.property))
    let j := homOfLE ((le_add_of_nonneg_right (Finset.sum_nonneg
      (fun _ _ => map_nonneg _ a.property))).trans_eq h)
    rw [show m = i ≫ j from Subsingleton.elim ..,Functor.map_comp]
    have := ih h j
    have := u.ray r a x rfl i
    infer_instance

omit u in
def skyChart (P : Platform s) : Chart P.W.I := ⟨fun _ => Patch.left⟩

lemma bump (r : P.Regular w ps) (a : Cut P.W.Depth)
    {d e : P.W.T} (h : d + P.W.rays.bump (skyChart P) a.val = e)
    (m : d ⟶ e) : IsIso ((Γ (P.Y w ps)).map m) := by
  have y (i) : (skyChart P i).toFinset = {false} := by
    change Patch.left.toFinset = _
    ext; simp [Patch.left]
  rw [RayData.bump_eq] at h
  simp only [y,Finset.sum_singleton] at h
  have := u.rays r a _ h m
  rw [Γ,Functor.comp_map]
  exact (sections _ _).map_isIso ((P.Y w ps).map m)

omit u in
private lemma drop {C : Type*} [Category* C] {X Y Z : C} (f : X ⟶ Y) {g : Y ⟶ Z}
    (h : IsSplitEpi (f ≫ g)) : IsSplitEpi g :=
  .mk' ⟨section_ (f ≫ g) ≫ f, by rw [Category.assoc,IsSplitEpi.id]⟩

/-- At high twists we have the wide finite presentation. -/
structure Office (w : P.Word) (ps : P.Cuts) (d : P.W.T) : Prop where
  wide : Corners ps d (fun e => e.twist.WideWith (P.W.margins (P.valid w) e.leg))
  proj : QSlot.IsProjection (Γ (base P w)) ps
    ((Γmap (QSlot.π (base P w) ps)).app d)
  split : IsSplitEpi ((Γmap (QSlot.π (base P w) ps)).app d)

omit u in
lemma office (r : P.Regular w ps) :
    ∀ᶠ d in P.W.rays.high, Office w ps d := by
  let wide (e : P.W.T) := e.twist.WideWith (P.W.margins (P.valid w) e.leg)
  have hi : ∀ᶠ e in P.W.rays.high, wide e :=
    (LegTwist.high_iff _).mpr (fun l => Atlas.wideWith_high _ (P.W.margins (P.valid w) l))
  filter_upwards [RayData.corners_high ps hi] with d hd
  have hc : Corners ps d (Concentrated (base P w)) :=
    hd.mono (fun _ => P.W.broad_conc _ (P.valid w))
  exact ⟨hd, r.reg.isProjection hc, (mat P w).splitEpi r.reg hc⟩

omit u in
/-- Take common increase to wide twists on both slots. -/
lemma offices (r : P.Regular w ps) (r' : P.Regular w qs) :
    ∃ x, 0 ≤ x ∧
      let d := P.d + P.W.rays.bump (skyChart P) x
      Office w ps d ∧ Office w qs d := by
  exact ((eventually_ge_atTop 0).and
    (P.W.rays.eventually_high.mp ((office r).and (office r')) _ _)).exists

omit u in
/-- Read by any common increase, also when activating spectators in
the source (only the target needs to be pinned throughout the platform). -/
lemma reading (v : P.Ahead qs) (r' : P.Regular w qs) (k : P.Restr ps qs)
    (a : Cut P.W.Depth) {e} (h : P.d + P.W.rays.bump (skyChart P) a.val = e)
    (m : P.d ⟶ e) :
    letI := v.bump r' a h m
    pass r' k = ((Γ (P.Y w ps)).map m ≫ (Γmap (r'.res k)).app e) ≫
      inv ((Γ (P.Y w qs)).map m) := by
  let := v.bump r' a h m
  exact ((IsIso.comp_inv_eq _).mpr ((Γmap (r'.res k)).naturality m)).symm

lemma split (r : P.Regular w ps) (r' : P.Regular w qs) (k : P.Restr ps qs) :
    IsSplitEpi (pass r' k) := by
  obtain ⟨x,hx,_,q⟩ := offices r r'
  let f : Γ (P.Y w ps) ⟶ Γ (P.Y w qs) := Γmap (r'.res k)
  let d := P.d + P.W.rays.bump (skyChart P) x
  have : IsSplitEpi (f.app d) := by
    apply drop ((Γmap (QSlot.π (base P w) ps)).app d)
    unfold f Station.Slot.res
    rw [← NatTrans.comp_app,← Γmap_comp,QSlot.π_res]
    exact q.split
  let m : P.d ⟶ _ :=
    homOfLE (le_add_of_nonneg_right (map_nonneg (P.W.rays.bump (skyChart P)) hx))
  have := u.bump r ⟨x,hx⟩ rfl m
  have := (u.res k).bump r' ⟨x,hx⟩ rfl m
  rw [(u.res k).reading r' k ⟨x,hx⟩ rfl m]
  infer_instance

end Ahead

end Platform

end
end BSD.P5.Delta

end OAI.NumberTheory.BirchSwinnertonDyer
