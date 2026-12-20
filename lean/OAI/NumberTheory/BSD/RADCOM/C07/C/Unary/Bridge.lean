module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LinearDefs
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.ReturnTheory
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Remote
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralLinear
import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Neutral
import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Transfer
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Linear
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.DiagNeutral
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Replace
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Transfer
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.Pencil.Pull

/-!
# Returning Remote actions

Conjugate the generic limit functor on constants so that it
becomes a crossing from the UP diagonal to the strong constant
extension. Its action respects especially the neutral lifts by
the neutral link compatibility.

Then we use a return through a trim, with fullness on neutrals,
to get an equivalent pose at the roundtrip strong map. Doing this
near the identity gives the required filter: eventually each law
is transported, simultaneously for all Remotes with that law,
since the parameters of the law are pinned.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Sheet Pen Filter Topology
open scoped Quaternion

set_option maxHeartbeats 60000

namespace Bridge

variable [UPTheory] {u : Ultrafilter ℕ} {W V : Coh} [W.Core] [V.Core]
  {L : Coh.Limit u (fun _ => W) V} (D : L.Const)

private lemma section_exists :
    ∃ s : L.g.Section, ∀ X, s.l ((UP.diag u W.G).ob X) = (D.link X).toLink := by
  let l := Function.extend (UP.diag u W.G).ob (fun X => (D.link X).toLink) L.g.link
  have e (X) : l ((UP.diag u W.G).ob X) = (D.link X).toLink :=
    (UP.injective_diag_ob u).extend_apply ..
  refine ⟨⟨l, fun {A} _ => ?_⟩, e⟩
  by_cases h : ∃ X, (UP.diag u W.G).ob X = A
  · obtain ⟨X,rfl⟩ := h
    rw [e]; rfl
  · rw [show l A = L.g.link A from dite_eq_right h]
    wt

section
variable (s : L.g.Section) (hs : ∀ X, s.l ((UP.diag u W.G).ob X) = (D.link X).toLink)
include hs

private lemma cross : Cross (UP.diag u W.G) D.g s.replace := by
  have ob X : s.replace.ob ((UP.diag u W.G).ob X) = D.g.ob X := by
    rw [s.ob_replace, hs]; rfl
  have arr f : s.replace.arr ((UP.diag u W.G).arr f) = D.g.arr f := by
    rwₒ [s.replace_arr ((UP.diag u W.G).arr_on ⟨rfl,rfl⟩), hs, hs]
    exact (D.const_arr (f := f) ⟨rfl,rfl⟩).eq
  refine ⟨ob, arr, Map.cut_eq_of_arr (F := s.replace.comp (UP.diag u W.G)) arr, ?_⟩
  intro X Y
  rwₒ [s.replace_split, ← (UP.diag u W.G).ob_mulT, hs, hs, hs,
    D.link_mul, Map.UPLink.toLink_mul, Map.Link.cmp_self, Map.Link.tgt_mul, ob, ob]
  rfl

private lemma lifts ⦃X Y a⦄
    (ha : a :ₒ (UP.diag u W.N).ob X ⟶ (UP.diag u W.N).ob Y) :
    ∃ b, (b :ₒ D.n.ob X ⟶ D.n.ob Y) ∧
      V.νη.arr b = s.replace.arr ((UP.map u (fun _ => W.νη)).arr a) := by
  refine ⟨(D.nlink X).toLink.arr (D.nlink Y).toLink a, ?_, ?_⟩
  · exact ⟨Map.Link.src_arr .., Map.Link.tgt_arr ..⟩
  have eq A : (UP.map u (fun _ => W.νη)).ob ((UP.diag u W.N).ob A) =
      (UP.diag u W.G).ob (W.νη.ob A) := UP.map_ob _ (.const ..)
  have on := (UP.map u (fun _ => W.νη)).arr_on ha
  rw [eq, eq] at on
  have ha' : a :ₒ (D.nlink X).toLink.src ⟶ (D.nlink Y).toLink.src := ha
  rwₒ [s.replace_arr on, hs, hs, ← D.nSquare_nlink X, ← D.nSquare_nlink Y,
    Map.Link.arr, Map.Link.arr, V.νη.arr_compT, V.νη.arr_compT, V.νη.arr_inv,
    L.neutral_arr]
  rfl

end

lemma liftRemote [W.Linear KB] [V.Linear KB] [L.Linear KB]
    {T : Tower} [T.Laws] [Laws] {Y : Tests T W.G} (hy : Y.Valid)
    {r : Recipe} {U : W.N.Ob} (R : Remote W.νη u T r U) :
    ∃ S : Pose W.νη D.g T r U, R.pose.Same S Y ∧ S.Lifts V.νη D.n := by
  obtain ⟨s, hs⟩ := section_exists D
  have lp : s.replace.LengthPreserving := by
    apply Map.LengthPreserving.of_rk
    intro X hx
    have e := (s.isIso_compare X hx).rk_eq
    rwₒ [Map.Trans.src_app, Map.Trans.tgt_app, L.g.rk_ob] at e
    exact e.symm
  exact ⟨_, (cross D s hs).same hy R.pose, R.lifts.push (cross D s hs) (lifts D s hs)⟩

end Bridge

namespace ToPortal

variable {W V Z : Coh} [W.Core] [V.Core] [Z.Core]
variable {T : Tower} {r : Recipe} {U : W.N.Ob}

section
variable {D : W.Strong V} {E : W.Strong Z} {F : V.Strong Z}
  (e : F.CompEq D E)
include e

lemma cross : Cross D.g E.g F.g :=
  ⟨e.g_ob, e.g_arr, e.g_cut, fun _ _ => F.g.split_idT _ _⟩

lemma ob (X) : F.n.ob (D.n.ob X) = E.n.ob X :=
  Ob.widen_injective (e.c_ob _)

lemma push {S : Pose W.νη D.g T r U} (h : S.Lifts V.νη D.n) :
    ((cross e).push S).Lifts Z.νη E.n := by
  apply h.push
  intro X Y a ha
  rw [← ob e X, ← ob e Y]
  exact ⟨_, F.n.arr_on ha, F.νη_arr _⟩

lemma of_push [F.n.Full] {S' : Pose W.νη E.g T r U} (h : S'.Lifts Z.νη E.n) :
    ∃ S : Pose W.νη D.g T r U, (cross e).push S = S' ∧ S.Lifts V.νη D.n := by
  apply h.of_push _ D.νη_ob
  intro X Y b hb
  rw [← ob e X, ← ob e Y] at hb
  obtain ⟨a, ha, rfl⟩ := F.n.arr_surj (F.n.dom_all _) (F.n.dom_all _) hb
  exact ⟨a, ha, (F.νη_arr _).symm⟩

end

variable [UPTheory] {u : Ultrafilter ℕ}
variable [W.Linear KB] {Y : Tests T W.G}

/-- A trip through an endomap. -/
structure Trip (u : Ultrafilter ℕ) (Y : Tests T W.G) (r : Recipe) (U : W.N.Ob) where
  D : W.Strong W
  pose : Remote W.νη u T r U → Pose W.νη D.g T r U
  same (R) : (Remote.pose R).Same (pose R) Y
  lifts (R) : (pose R).Lifts W.νη D.n

lemma trip [T.Laws] [Laws]
    [V.Linear KB] {L : Coh.Limit u (fun _ => W) V} [L.Linear KB] (D : L.Const)
    (hy : Y.Valid) [Z.Dense] [Z.Trimmed] (t : Coh.Return D.toStrong Z) [t.roundtrip.Linear KB] :
    ∃ tr : Trip u Y r U, tr.D = t.roundtrip := by
  obtain ⟨_,_,_,_⟩ := t.exists_linear KB
  have ex (R : Remote W.νη u T r U) :
      ∃ S : Pose W.νη t.roundtrip.g T r U,
        R.pose.Same S Y ∧ S.Lifts W.νη t.roundtrip.n := by
    obtain ⟨_, h, hl⟩ := Bridge.liftRemote D hy R
    obtain ⟨S, rfl, lift⟩ := of_push t.out hl
    exact ⟨_, (h.trans ((cross t.out).same hy S).symm).trans
      ((cross t.roundtrip_eq).same hy S), push t.roundtrip_eq lift⟩
  choose pose hsame hlifts using ex
  exact ⟨⟨_, pose, hsame, hlifts⟩, rfl⟩

def voyages (u : Ultrafilter ℕ) (Y : Tests T W.G) (r : Recipe) (U : W.N.Ob) :
    Filter (Trip u Y r U) :=
  comap Trip.D W.near

lemma nonempty [T.Laws] [Laws] [FreeUl u] [W.Monster]
    [Coh.Limit.Theory.{0}] [Coh.Limit.DiagTheory.{0}] [Coh.ReturnTheory.{0}]
    (hy : Y.Valid) :
    (voyages u Y r U).NeBot := by
  obtain ⟨V, _, ⟨L⟩⟩ := Coh.Limit.Theory.exists_limit u (fun _ => W)
  obtain ⟨_, _⟩ := L.exists_linear KB
  apply comap_neBot_iff.mpr
  intro t ht
  obtain ⟨Z, _, _, _, j, hj, lin⟩ := Coh.ReturnTheory.returns L L.const
    ((eventually_mem_set.mpr ht).and (W.near_linear KB))
  obtain ⟨tr,e⟩ := trip (r := r) (U := U) L.const hy j
  exact ⟨tr, e.symm ▸ hj⟩

lemma simultaneous {I : Type*} [Small.{0} I] {P : Trip u Y r U → I → Prop}
    (h : ∀ i, ∀ᶠ t in voyages u Y r U, P t i) : ∀ᶠ t in voyages u Y r U, ∀ i, P t i :=
  eventually_comap.mpr ((W.near_forall (fun i => eventually_comap.mp (h i))).mono
    fun _ hg t e i => hg i t e)

lemma eventually {P : W.Strong W → Prop} (h : ∀ᶠ g in W.near, P g) :
    ∀ᶠ t in voyages u Y r U, P t.D :=
  tendsto_comap.eventually h

def Pinned (t : Trip u Y r U) (v : Voter T W.N r) : Prop :=
  ∀ d, t.D.n.ob (v.pen.obj d * U) = v.pen.obj d * U

lemma pinned (v : Voter T W.N r) : ∀ᶠ t in voyages u Y r U, Pinned t v :=
  simultaneous (fun _ => eventually (W.near_n_ob _))

lemma returns (t : Trip u Y r U) (R : Remote W.νη u T r U) :
    ∃ S : Reset T r U, ∀ v, Pinned t v → (t.pose R).pen v = S.g W.νη v := by
  choose a ha he using show ∀ (v : Voter T W.N r) d d' s,
      ∃ a, (a :ₒ (v.pen.obj d * U) ⟶ (v.pen.obj d' * U)) ∧
        (Pinned t v → ((t.pose R).pen v).map d d' s = W.νη.arr a) from by
    intro v d d' s
    by_cases pin : Pinned t v
    · obtain ⟨a,ha,he⟩ := t.lifts R v d d' s
      rw [pin, pin] at ha
      exact ⟨a, ha, fun _ => he.symm⟩
    · exact ⟨Ob.zero (v.pen.obj d * U) (v.pen.obj d' * U), by wt, fun p => (pin p).elim⟩
  refine ⟨⟨fun v => ⟨v.pen.supp, v.pen.dom, _, a v, ha v⟩,
    fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩, fun v pin => ?_⟩
  exact Pen.ext ((t.pose R).supp v) ((t.pose R).dom v)
    (fun d => by rw [Pose.obj, ← t.D.νη_ob, pin]; rfl)
    (fun _ _ _ => he _ _ _ _ pin)

lemma fix_pen (F : Pen T W.G) :
    ∀ᶠ t in voyages u Y r U, F.push t.D.g = F := by
  filter_upwards [
    simultaneous (fun d => eventually (W.near_g_ob (F.obj d))),
    simultaneous (fun d => simultaneous (fun d' =>
      simultaneous (fun s => eventually (W.near_g_arr (F.map d d' s)))))
  ] with t ho hm using Pen.ext rfl rfl ho hm

lemma fix_coupon (c : Coupon T W.G) :
    ∀ᶠ t in voyages u Y r U, c.push t.D.g = c := by
  filter_upwards [fix_pen c.Z,
    simultaneous (fun d => eventually (W.near_g_cut (c.cut d)))] with t hz hd
  dsimp [Coupon.push]
  rw [hz, funext hd]

lemma fix_tests : ∀ᶠ t in voyages u Y r U, Y.push t.D.g = Y := by
  filter_upwards [simultaneous (fun s => fix_pen (Y s))] with t h using funext h

end ToPortal

open ToPortal

public theorem exists_portal [UPTheory] [Coh.ReturnTheory.{0}]
    [Coh.Limit.Theory.{0}] [Coh.Limit.DiagTheory.{0}]
    {W : Coh} [W.Core] [W.Monster] [W.Linear KB]
    {T : Tower} [T.Laws] [Laws]
    (u : Ultrafilter ℕ) [FreeUl u] {Y : Tests T W.G} (hy : Y.Valid)
    (r : Recipe) (U : W.N.Ob) :
    ∃ l : Filter (Remote W.νη u T r U → Reset T r U), Portal W.νη u Y l := by
  choose p hp using (returns (Y := Y) (u := u) (r := r) (U := U))
  refine ⟨(voyages u Y r U).map p, (ToPortal.nonempty hy).map _,
    fun h => eventually_map.mpr (simultaneous (fun i => eventually_map.mp (h i))),
    ?_, ?_, ?_⟩
  · intro v
    apply eventually_map.mpr
    filter_upwards [pinned v] with t pin R hv
    apply (pushT_fine W.νη).mp
    change ((p t R).g W.νη v).Fine
    exact hp t R v pin ▸ ((t.same R).fine v).mp hv
  · intro v w f hf
    apply eventually_map.mpr
    filter_upwards [pinned v, pinned w,
      simultaneous (fun d => ToPortal.eventually (W.near_g_arr (f d * (W.νη.ob U).id)))]
      with t hv hw fix R h
    have h' := ((t.same R).natural hf).mp h
    rw [Pose.Natural, hp t R v hv, hp t R w hw, funext fix] at h'
    exact h'
  · intro v c hc
    apply eventually_map.mpr
    filter_upwards [pinned v, fix_coupon (c.spect (W.νη.ob U)), fix_tests]
      with t pin fix fy R price hv h
    have h' := ((t.same R).owns hv hc).mp h
    rw [Pose.Owns, hp t R v pin, fix, fy] at h'
    exact h'

end OAI.NumberTheory.BSD.RADCOM.Rot
