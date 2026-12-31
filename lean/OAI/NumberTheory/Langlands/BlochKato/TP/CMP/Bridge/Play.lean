module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Bridge.Gaps
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Brittle
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.SysAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Album.Library
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact

/-!
# Raw readings on sibling-glued compact sys
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC


namespace Bridge

open Function
open Cello
open scoped Classical

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {E : Point} {W : Nominal E.R} {B : Album W} {F : Coef → Fabric E.R (Paint K)}
variable {A : Affix F B} {M : Coef} {α : Dye M}
variable {b : ℕ → ℝ} {S : Finset VPlace} {h : ℝ}

section Welding
variable (g : A.Credible) (l : Lights (F M)) (L : B.Library) (s : Scene S h) (ha : α.Good S)
include g l

lemma compact_local : (L.compact s ha).Local where
  horizon := s.pos
  cut _ sh c := by
    obtain ⟨_,here,j⟩ := l.matchstick s c sh
    exact (g.fuse_parts j s ha L.toOperates sh here).patch!

include s in
lemma laurent_local (v) : (L.laurent h ha.toAction v).Local where
  horizon := s.pos
  cut _ sh c := by
    obtain ⟨_,-,j⟩ := l.matchstick s c sh
    exact ((g.fuse_switch j L.toBasic ha.toAction).laurent v).patch!

lemma disk_local {v} (hv : v ∉ S) : (L.disk s ha hv).Local where
  horizon := s.pos
  cut _ sh c x y e := by
    obtain ⟨d,here,j⟩ := l.matchstick s c sh
    have r := g.fuse_switch j L.toBasic ha.toAction
    obtain ⟨z,hx,hy⟩ := (r.laurent v).patch x.val y.val (congrArg Subtype.val e)
    have hz := r.tail v z (t := 0) (by rw [hx]; exact x.prop) (by rw [hy]; exact y.prop)
    rw [here v hv, sub_zero] at hz
    refine ⟨⟨z,hz⟩, ⟨Subtype.ext hx,Subtype.ext hy⟩, fun u hu => Subtype.ext ?_⟩
    exact (r.laurent v).unique ((congrArg Subtype.val hu.1).trans hx.symm)
      ((congrArg Subtype.val hu.2).trans hy.symm)

end Welding

structure Play (A : Affix F B) (α : Dye M) (b : ℕ → ℝ) (S : Finset VPlace) (h : ℝ) where
  L : B.Library
  s : Scene S h
  ha : α.Good S
  cred : A.Credible
  book : L.Book
  palm : (L.compact s ha).extend.Palm b h
  dp : ℝ → Holes
  here (d) : Here S (dp d)
  at_s (d) (v) : v ∈ S → dp d v = d

namespace Play

variable (p : Play A α b S h)
variable {X Y : Fan}


include p in
lemma nonempty : S.Nonempty := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace ℚ))
  exact ⟨_,p.s.arch v⟩

lemma mono : Monotone p.dp := by
  intro d e le v
  by_cases hv : v ∈ S
  · rw [p.at_s d v hv,p.at_s e v hv]
    exact le
  rw [p.here d v hv,p.here e v hv]

abbrev sys := (p.L.compact p.s p.ha).extend

def peek (X : Fan) : p.sys.val X.area →ₗ[E.R] B.p S M X :=
  if h : X.Short h then (p.L.compact p.s p.ha).counit.app ⟨X,h⟩ else 0

lemma peek_bij (sh : X.Short h) : Bijective (p.peek X) := by
  rw [peek,dite_eq_left sh]
  exact Sys.counit_bijective _ ⟨X,sh⟩

lemma send_peek (l : X ≤ Y) (sh : X.Short h) (su : Y.Short h) (x) :
    B.send S α l (p.peek Y x) = p.peek X (p.sys.res (Fan.area_mono l) x) := by
  rw [peek,peek,dite_eq_left sh,dite_eq_left su]
  exact (p.L.compact p.s p.ha).counit.map_res
    (show (⟨X,sh⟩ : ShortFan h) ≤ ⟨Y,su⟩ from l) x |>.symm

abbrev scope : Scope p.sys :=
  ⟨fun X d => (B.pour S M X (p.dp d)).range.comap (p.peek X)⟩

lemma stone (sh : X.Short h) : E.Stone (p.sys.val X.area) :=
  (p.book.p_stone S M X).of_bijective (E.equivar_linearMap _) (p.peek_bij sh)

private lemma compact (sh : X.Short h) (d) :
    E.Compact (p.scope.ear X d : Set (p.sys.val X.area)) := by
  apply (p.stone sh).comap (p.book.p_stone ..)
    (B := (B.pour S M X (p.dp d)).range)
  apply Point.Stone.linear_range
  exact Point.Stone.pi (fun v => p.book.tailStone ..)

private lemma pour_anti {d e} (le : d ≤ e) :
    (B.pour S M X e).range ≤ (B.pour S M X d).range := by
  rintro _ ⟨y,rfl⟩
  exact ⟨fun v => ⟨_,(B.fil M X.test).anti v (le v) (y v).prop⟩,rfl⟩

private lemma pour_sep (x : B.p S M X)
    (hx : ∀ d, x ∈ (B.pour S M X (p.dp d)).range) : x = 0 := by
  obtain ⟨v,hv⟩ := p.nonempty
  obtain ⟨c,r⟩ := (p.L.good M X.test).rates
  have s : Here S (Finsupp.single v c) := by
    intro w hw
    simp [show v ≠ w by rintro rfl; contradiction]
  refine (p.L.good M X.test).stack_sep (r.cold _ ?_) s x ?_
  · simp [charge_single]
  intro d _ hd
  obtain ⟨D,hD⟩ := (S.finite_toSet.image d).bddAbove
  refine pour_anti (e:=p.dp D) (fun w => ?_) (hx D)
  by_cases hw : w ∈ S
  · rw [p.at_s D w hw]
    exact hD ⟨_,hw,rfl⟩
  rw [hd w hw,p.here D w hw]

include p in
private lemma dark_cut (e : X.mask = ∅) (d) :
    ((F M).slot (X.cut K) d).Van 1 := by
  have m : X.leaves.Nonempty := by
    by_contra hn
    let b : Box := ⟨0,1,fun _ => zero_lt_one⟩
    have : b ∈ X.mask := fun i hi => (hn ⟨i,hi⟩).elim
    simp [e] at this
  obtain ⟨i,hi⟩ := m
  let Y := { X with win := fun _ => 0 }
  have hzero : 0 ∈ Y.cut K := ⟨i,hi,by simp [Y]⟩
  have l : X ≤ Y := ⟨by rfl, by rw [e]; exact Set.empty_subset _⟩
  have h0 := (F M).le_den hzero le_rfl d
  rw [sub_zero] at h0
  have hden := h0.trans (p.cred.toAt (A.uncoloredAt X) (A.uncoloredAt Y) M l d).den
  apply DC.van_of
  intro z
  obtain ⟨y,hy⟩ := (F M).rf_surj _ _ (((F M).slot (X.cut K) d).p 1 z)
  exact hy.symm.trans (((F M).rf_zero _ _ y).mpr (hden y.prop))

lemma vacant (sh : X.Short h) (e : X.mask = ∅) :
    Subsingleton (p.sys.val X.area) := by
  refine ⟨fun x y => (p.peek_bij sh).1 (sub_eq_zero.mp (p.pour_sep _ fun d => ?_))⟩
  exact (p.cred.top_exact (A.uncoloredAt X) M (p.here d) _).mp ((p.dark_cut e _).elim ..)

lemma clear : p.scope.Clear h where
  stone _ sh := p.stone sh
  compact _ sh := p.compact sh
  anti _ _ _ _ le := Submodule.comap_mono (pour_anti (p.mono le))
  vacant _ := p.vacant
  separated X sh := by
    apply bot_unique
    intro x hx
    exact (p.peek_bij sh).1 (by
      rw [map_zero]
      exact p.pour_sep _ (fun d => (iInf_le (p.scope.ear X) d) hx))
  fixed {Y X} l root su sh d := by
    intro x hx
    obtain ⟨y,hy⟩ := hx
    change p.peek X _ ∈ (B.pour S M X (p.dp d)).range
    change (B.curve M Y.test).mkP S _ _ = _ at hy
    rw [← p.send_peek l sh su, ←hy, p.L.send_mk p.s p.ha sh,
      p.L.switch_same p.ha.toAction _ root]
    exact ⟨fun v => ⟨_, p.L.plain_tail M (Fan.test_mono l) v _ (.inl root) (y v).prop⟩, rfl⟩

def snap (X : Fan) := p.peek X ∘ₗ sample p.sys X

abbrev zone (X : Fan) (d) := Hold (F M) (X.cut K) X.root (p.dp d)

def read (X : Fan) (d) : ambient p.sys X.face →ₗ[E.R] (p.zone X d).H 1 :=
  ((A.uncoloredAt X).top S M (p.dp d)) ∘ₗ p.snap X

lemma send_snap (l : X ≤ Y) (sh : X.Short h) (su : Y.Short h) (x) :
    B.send S α l (p.snap Y x) = p.snap X (rp p.sys l.1 x) := by
  rw [snap,snap,LinearMap.comp_apply, LinearMap.comp_apply, p.send_peek l sh su]
  unfold sample rp
  rw [Sys.res_res, Sys.res_res]

lemma read_surj [SysAPI] (sh : X.Short h) (d) :
    Surjective (p.read X d) :=
  (p.cred.top_surj (A.uncoloredAt X) M p.nonempty (p.here d)).comp
    ((p.peek_bij sh).2.comp (SysAPI.surj p.sys p.palm.sheaf p.palm.shrinks X))

lemma ky {I r} (hr : r ∈ I) (w : Windows) (d : ℝ) (x) :
    x ∈ p.scope.ky hr w d ↔ p.read (fan hr w) d x = 0 :=
  (p.cred.top_exact (A.uncoloredAt (fan hr w)) M (p.here d) (p.snap _ x)).symm

variable (A M) in
abbrev port (X : Fan) := (A.uncoloredAt X).port M

lemma read_map {d e} (l : X ≤ Y) (sh : X.Short h) (su : Y.Short h)
    (z : A.Z M Y.test ⟶d A.Z M X.test) (f : p.zone Y d ⟶d p.zone X e)
    (sync : Raft.Sync (B.fil M Y.test) (B.fil M X.test) (A.stamp M Y.test) (A.stamp M X.test)
      z (B.switch α (Fan.test_mono l)))
    (fit : (port A M Y).Fits (port A M X) z f)
    (move : ∀ v, (port A M Y).raft.Moves (port A M X).raft z v (p.dp d v) (p.dp e v))
    (x) :
    f.H 1 (p.read Y d x) = p.read X e (rp p.sys l.1 x) := by
  have ok : (B.fil M Y.test).mer S ≤
      ((B.fil M X.test).mer S).comap (B.switch α (Fan.test_mono l)).glob := by
    intro y hy
    refine Curve.Fil.mem_mer _ |>.mpr fun v hv => ?_
    rw [← Curve.Hom.comm]
    exact p.L.sw_disk p.s p.ha hv sh su l ((Curve.Fil.mem_mer _).mp hy v hv)
  simp only [read, LinearMap.comp_apply]
  rw [← p.send_snap l sh su,
    Album.send, Curve.Fil.proj, dite_eq_left ok]
  exact sync.onPrefix ((A.uncoloredAt Y).on p.cred M) ((A.uncoloredAt X).on p.cred M)
    ⟨fit⟩ move (p.here d) (p.here e) ok _

abbrev pitch (X : Fan) (d) := -drip K X.root (p.dp d)

lemma active (X : Fan) (d) : Pegs K X.face (p.pitch X d) :=
  (Pegs.drip X.rooted _).neg

lemma pitch_le (root : X.root = Y.root) {d e} (le : e ≤ d) :
    p.pitch Y d ≤ p.pitch X e := by
  simpa only [pitch, root] using neg_le_neg (drip_mono K Y.root (p.mono le))

lemma step (l : X ≤ Y) (root : X.root = Y.root) {d e} (le : e ≤ d) :
    (F M).To (Y.cut K) (p.pitch Y d) (X.cut K) (p.pitch X e) :=
  (p.cred.place_to M (A.uncolored _) (A.uncolored _) (Fan.test_mono l) _).trans
    ((F M).to_up _ (p.pitch_le root le))

lemma read_step (l : X ≤ Y) (root : X.root = Y.root) {d e} (le : e ≤ d)
    (sh : X.Short h) (su : Y.Short h) (x) :
    (p.step l root le).map.H 1 (p.read Y d x) = p.read X e (rp p.sys l.1 x) := by
  refine p.read_map l sh su (A.plain M (Fan.test_mono l)) _ ?_ ?_ ?_ x
  · rw [p.L.switch_same p.ha.toAction _ root]
    exact p.cred.plain_sync ..
  · intro v
    let f := p.cred.place_to M (A.uncolored Y) (A.uncolored X) (Fan.test_mono l) (p.pitch Y d)
    refine (p.cred.place_fits M (A.uncolored Y) (A.uncolored X) _ (p.active Y d) v).trans ?_
    rw [← f.map_trans ((F M).to_up _ (p.pitch_le root le))]
    exact ((port A M X).up ((p.active Y d).widen l.1) (p.active X e)
      (p.pitch_le root le) _).symm
  · intro v x hx
    apply (port A M X).raft.line_anti _ (p.mono le v)
    exact (p.cred.place_fare M (A.uncolored Y) (A.uncolored X) (Fan.test_mono l)).same
      (p.cred.place_joined M _ _) rfl root.symm _ _ hx

end Play
end Bridge

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
