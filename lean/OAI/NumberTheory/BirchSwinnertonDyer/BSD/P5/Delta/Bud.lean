module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Platform.Outfit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Blank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.SpokeOps

/-!
# Forest edges on a platform
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
open _root_.CategoryTheory CategoryTheory P2 P4 SharedCat
open P3.Stars

namespace Platform
variable {s : Setting} (P : Platform s)
variable {i j : ℝ}

lemma edge_ctrl (w : Window) : Spoke.Ctrl P.W.b.u (fun _ _ => w) :=
  .const _ (.const _)

lemma edge_good (i j w) :
    LegTwist.Edge P.W.edgeRule (P.a i) (P.a j) (P.edge i j w) :=
  .seam _ (Ctrl.Capped.of_edge (P.edge_ctrl w).short)

lemma grows_edge {w : Window} (ne : P.a i ≠ P.a j)
    {ps : P.Cuts} (hw : P.edge i j w ∈ ps)
    {t} (k : P.W.station.Kills ps (P.pin j t)) {u}
    (pay : Spoke.Buys (fun _ => w) s.v (-u) (-t)) :
    P.W.station.Kills ps (P.pin i u) := by
  have h (x) (v) :
      Spoke.Buys (fun _ => w) v ((-P.v.single (P.num u)) x v)
        ((-P.v.single (P.num t)) x v) := by
    by_cases e : v = s.v
    · subst v; simpa using pay
    · simp [e]
  have r := P.W.station_rule (WX.rule_neg (P.edge_ctrl w) ne h)
  rw [neg_neg, neg_neg, WX.leg_batchCut, WX.leg_batchCut,
    WX.single_poleCut, WX.single_poleCut] at r
  exact r.res (Station.restr_cons.mpr ⟨P.W.station.kills hw,
    Station.restr_singleton.mpr k⟩)

lemma edge_flip (i j) (w : Window) :
    P.edge i j w.transpose = P.edge j i w := by
  change LegTwist.edgeCut (P:=P.W.P) (L:=P.W.L) (P.a i) (P.a j) (P.edge_ctrl w.transpose).seamCut =
    LegTwist.edgeCut _ _ (P.edge_ctrl w).seamCut
  rw [← LegTwist.edgeCut_rev (P.a i) (P.a j) (P.edge_ctrl w).seamCut]
  refine congrArg _ (Subtype.ext (Ctrl.ext (funext fun x => ?_)))
  let q : Spoke := fun _ => w
  change q.transpose.seam = q.seam.transpose
  ext t
  simp only [q, Seam.toProfile_transpose, Spoke.seam_toProfile,
    Spoke.profile_transpose (Spoke.Valid.const w)]

lemma spoke_edge (S : Venue s.k) (h : P.Has S.face) (hi : S.Leaf i) :
    P.spoke S (P.a i) = P.edge i S.root (S.wind i ()) := by
  refine congrArg (LegTwist.edgeCut _ _) (Subtype.ext (Ctrl.ext (funext fun x => ?_)))
  change (S.base.edge (P.W.k x (P.a i))).seam = _
  rw [P.eq x,h.ka hi.1,S.base.edge_of_mem (S.base.mem_leaves.mpr hi)]
  rfl

lemma rails_edge (S : Venue s.k) (h : P.Has S.face) :
    P.rails S = P.pin S.root S.rim ::
      (S.face.erase S.root).toList.reverse.map (fun i => P.edge i S.root (S.wind i ())) := by
  rw [P.rails_eq, leaves, P.pose_nodes S h, List.map_map]
  congr 1
  exact List.map_congr_left fun _ m =>
    P.spoke_edge S h (Finset.mem_erase.mp (Finset.mem_toList.mp (List.mem_reverse.mp m))).symm

end Platform

variable {s : Setting} {P : Platform s}

/-- Growing end. -/
def SpanCut.child : SpanCut → ℝ
  | .pin i _ => i
  | .edge i _ _ => i

namespace Planted

variable {I : Finset ℝ} {l : List SpanCut}

lemma mem_children (p : Planted I l) (i : ℝ) :
    i ∈ l.map SpanCut.child ↔ i ∈ I := by
  induction p with
  | nil => simp
  | pin _ _ _ ih | edge _ _ _ ih =>
    rw [List.map_cons,List.mem_cons,ih,Finset.mem_insert]
    rfl

lemma nodup (p : Planted I l) : (l.map SpanCut.child).Nodup := by
  induction p with
  | nil => simp
  | pin p n _ ih | edge p n _ ih =>
    rw [List.map_cons,List.nodup_cons,p.mem_children]
    exact ⟨n,ih⟩

lemma ranked (p : Planted I l) :
    ∃ r : ℝ → ℕ, ∀ {i j w}, SpanCut.edge i j w ∈ l → r j < r i := by
  induction p with
  | nil => exact ⟨0, fun m => by cases m⟩
  | pin _ _ _ ih =>
    exact ih.imp fun r f _ _ _ m => f (by simpa using m)
  | @edge i j _ _ _ p n b ih =>
    obtain ⟨r,f⟩ := ih
    refine ⟨fun x => if x = i then r j + 1 else r x, fun {i' j' w} m => ?_⟩
    rcases List.mem_cons.mp m with e|e
    · cases e
      simp [ne_of_mem_of_not_mem b n]
    obtain ⟨a,c,_⟩ := p.edge_mem e
    simpa [ne_of_mem_of_not_mem a n,ne_of_mem_of_not_mem c n] using f e

end Planted

namespace Platform

lemma Has.places_word {I} {q : Motif} (h : P.Has I) (f : q.Fits I) :
    P.Places I (P.word q) := by
  cases q
  · exact P.places_one _
  · exact h.places f _

lemma Has.stamp_word {I} {q : Motif} (h : P.Has I) (f : q.Fits I) :
    (P.word q).reaxis P.k = s.word q := by
  cases q
  · simp [word,Setting.word]
  · simp [word,Setting.word,ink,Setting.ink,h.ka f]

lemma stamp_edge (P : Platform s) {i j} (hi : i ∈ Set.range P.k) (hj : j ∈ Set.range P.k) (w) :
    (P.W.stamp P.i).cut (P.edge i j w) = s.stroke (.edge i j w) := by
  obtain ⟨i,rfl⟩ := hi
  obtain ⟨j,rfl⟩ := hj
  apply Subtype.ext
  simp [edge,k,Setting.stroke]


lemma mem_cuts (P : Platform s) (X : Scene s) {q} :
    q ∈ P.cuts X ↔ ∃ c ∈ X.cuts, P.stroke c = q := by
  simp only [cuts,List.mem_map,List.mem_reverse]

lemma addr_cuts {X : Scene s} {q : Motif} (h : P.Has X.face) (f : q.Fits X.face) :
    (P.cell (P.word q) (P.cuts X)).addr P.i = X.cell q := by
  refine TCell.ext (h.stamp_word f) ?_ P.stamp_d
  apply Multiset.coe_eq_coe.mpr
  rw [cuts,List.map_map]
  apply List.Perm.trans ((List.reverse_perm _).map _)
  apply List.Perm.of_eq
  apply List.map_congr_left
  rintro (_|_) m
  · exact P.stamp_pin (h (X.planted.pin_mem m).1) _
  · obtain ⟨a,b,_⟩ := X.planted.edge_mem m
    exact P.stamp_edge (h a) (h b) _

end Platform

variable {q : Motif} {i : ℝ}

namespace Scene

variable (X : Scene s)

lemma outfit (h : P.Has X.face) : P.Outfit X.face (P.cuts X) := by
  refine ⟨h, ?_, ?_, ?_⟩
  · obtain ⟨r,e⟩ := X.planted.ranked
    have n : (X.cuts.reverse.map (P.a ∘ SpanCut.child)).Nodup := by
      rw [List.map_reverse, List.nodup_reverse, ← List.map_map]
      apply X.planted.nodup.map_on
      intro i hi j hj
      exact h.inj ((X.planted.mem_children _).mp hi) ((X.planted.mem_children _).mp hj)
    refine ⟨_,⟨r ∘ P.k,.of_map _ _ _ n ?_⟩, ?_⟩
    · rintro (_|_) m
      · exact .mark (P.mark _ _)
      · rw [List.mem_reverse] at m
        obtain ⟨a,b,_⟩ := X.planted.edge_mem m
        refine .edge _ ?_ (P.edge_good _ _ _)
        simp only [Function.comp_apply,SpanCut.child,h.ka a,h.ka b]
        exact e m
    · intro x
      rw [List.map_reverse,List.mem_reverse,← List.map_map,List.mem_map]
      simp only [X.planted.mem_children]
      constructor
      · rintro ⟨y,m,rfl⟩
        rw [h.ka m]
        exact m
      · exact fun m => ⟨_,m,P.left x⟩
  · intro x hx p m
    have ne {i} (a : i ∈ X.face) : x ≠ P.a i :=
      fun e => hx (by rw [e,h.ka a]; exact a)
    have nil : LegTwist.Away ([] : P.Cuts) x := by intro _ h; cases h
    obtain ⟨(⟨i,t⟩|_),h',rfl⟩ := (P.mem_cuts X).mp m
    · exact nil.pin (ne (X.planted.pin_mem h').1) (P.len t) _ List.mem_cons_self
    · obtain ⟨a,b,_⟩ := X.planted.edge_mem h'
      exact nil.edge (ne a) (ne b) _ _ List.mem_cons_self
  · intro p m
    obtain ⟨(_|_),m,rfl⟩ := (P.mem_cuts X).mp m <;> rfl


/-- Redundancy in station semantics on every test platform. -/
def Drops (c : SpanCut) : Prop :=
  ∀ ⦃P : Platform s⦄, P.Has X.face → P.W.station.Kills (P.cuts X) (P.stroke c)

variable {X} {j t u : ℝ} {w : Window}

lemma drops {c : SpanCut} (m : c ∈ X.cuts) : X.Drops c :=
  fun P _ => P.W.station.kills ((P.mem_cuts X).mpr ⟨_,m,rfl⟩)

namespace Drops

lemma pin_mono (d : X.Drops (.pin i t)) (le : t ≤ u) :
    X.Drops (.pin i u) :=
  fun P h => (d h).mono (P.pin_mono i le)

/-- Propagate redundancy up an edge, paying the spoke fee. -/
lemma next (d : X.Drops (.pin j t)) (e : X.Edge i j w)
    (pay : (monochrome w).Buys s.v (-u) (-t)) :
    X.Drops (.pin i u) :=
  fun P h => P.grows_edge (fun a => e.ne (h.inj e.left e.right a))
    (P.edge_cuts e) (d h) pay

end Drops

private lemma drops_plant {I l} (p : Planted I l) (f : l ⊆ X.cuts)
    (m : i ∈ I) : ∃ t, X.Drops (.pin i t) := by
  induction p generalizing i with
  | nil => simp at m
  | pin _ _ _ ih =>
    rw [List.cons_subset] at f
    rcases Finset.mem_insert.mp m with rfl|m
    · exact ⟨_,drops f.1⟩
    · exact ih f.2 m
  | @edge _ _ w _ _ _ _ n ih =>
    rw [List.cons_subset] at f
    rcases Finset.mem_insert.mp m with rfl|m
    · obtain ⟨t,d⟩ := ih f.2 n
      obtain ⟨x,h⟩ := ((monochrome w).shiftFee s.v).low (-t)
      exact ⟨-x,d.next f.1 (by rw [neg_neg]; exact Spoke.Buys.shift h)⟩
    · exact ih f.2 m

open Filter in
lemma safe_exists (X : Scene s) : ∃ n : ℕ, 0 < n ∧
    ∀ P : Platform s, P.Has X.face → P.Safe X.face (P.cuts X) (fun _ => n) := by
  have d : ∀ᶠ n : ℕ in atTop, ∀ i ∈ X.face, X.Drops (.pin i n) := by
    refine (eventually_all_finset _).mpr (fun i hi => ?_)
    obtain ⟨t,d⟩ := drops_plant (X:=X) X.planted (fun _ => id) hi
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)] with n hn
    exact d.pin_mono hn
  obtain ⟨n,p,r⟩ := ((eventually_gt_atTop 0).and d).exists
  refine ⟨n,p,fun _ h => ?_⟩
  have o := X.outfit h
  exact ⟨h,o.solid,o.bare,fun i hi => r i hi h⟩

variable (X)

def depth : ℕ := X.safe_exists.choose

lemma depth_pos : 0 < X.depth := X.safe_exists.choose_spec.1

lemma safe (h : P.Has X.face) : P.Safe X.face (P.cuts X) (fun _ => X.depth) :=
  X.safe_exists.choose_spec.2 _ h

lemma good (f : q.Fits X.face) : (X.cell q).Good s.C X.face :=
  (Platform.of_all_platforms X.block X.nonempty (fun _ h =>
    ⟨_,Platform.addr_cuts h f,(X.outfit h).sound (h.places_word f)⟩)).good

@[instance_reducible] def pick (q : Motif) (h : q.Fits X.face) : Blank X q :=
  ⟨h,(X.cell q).dress s.C X.face,(X.good h).valid,rfl,rfl⟩

abbrev stripe := X.pick .stripe True.intro
abbrev lead (hi : i ∈ X.face) (c : ℝ) := X.pick (.lead i c) hi

/-- Tight testing platform. -/
abbrev table := Platform.basis X.block X.nonempty

lemma tight : X.table.Tight X.face := Platform.tight_basis ..

end Scene

lemma Blank.medal {X : Scene s} (A : Blank X q) (h : P.Has X.face) :
    P.Medal (P.word q) (P.cuts X) A.dress :=
  Platform.show_film ((X.outfit h).solid _) A.valid
    (A.support.le.trans h) ((Platform.addr_cuts h A.fits).trans A.cell.symm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
