module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Sync
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Patches
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Toll.API

/-! # Sectors, joint comparison, and reassembly -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits
open MeasureTheory Filter

namespace BSD.P3.Timepiece.Escapement

open SharedCat P2
open scoped Cut
variable {p : Nat.Primes} {I : Type}

/-- A slot supported in two given sectors. -/
structure Scene (s : State p I) (i j : I) (U V : Set (Phase p)) : Prop where
  ne : i ≠ j
  live : s.AllLive
  mx : MeasurableSet U
  my : MeasurableSet V
  left : (s.rim i).depth.Supported U
  right : (s.rim j).depth.Supported V

variable {U V : Set (Phase p)}

namespace State
variable [DecidableEq I] (s : State p I) (i j : I) (U V : Set (Phase p))

def pane : State p I := (s.shade i U).shade j V

lemma pane_le : s.pane i j U V ≤ s := (shade_le ..).trans (shade_le ..)

lemma depth_pane_le (k) : ((s.pane i j U V).rim k).depth ≤ (s.rim k).depth :=
  (depth_shade_le ..).trans (depth_shade_le ..)

@[simp] lemma allLive_pane : (s.pane i j U V).AllLive ↔ s.AllLive := by simp [pane]
@[simp] lemma seam_pane : (s.pane i j U V).seam = s.seam := rfl

lemma rim_pane {k} (hi : k ≠ i) (hj : k ≠ j) : (s.pane i j U V).rim k = s.rim k := by
  simp [pane,hi,hj]

lemma bend_pane (E) :
    (s.pane i j U V).bend i j E = (s.bend i j E).pane i j U V := by
  rw [pane,pane,bend_shade,bend_shade]

variable {i j}

lemma depth_pane_left (hij : i ≠ j) (hl : s.AllLive) :
    ((s.pane i j U V).rim i).depth = Duration.cut U (s.rim i).depth := by
  simp [pane,hij,Rim.depth_shade _ _ (hl i)]

lemma depth_pane_right (hij : i ≠ j) (hl : s.AllLive) :
    ((s.pane i j U V).rim j).depth = Duration.cut V (s.rim j).depth := by
  simp [pane,hij.symm,Rim.depth_shade _ _ (hl j)]

variable {U V}

lemma pane_mono {s t : State p I} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (h : s ≤ t) (hl : s.AllLive) :
    s.pane i j U V ≤ t.pane i j U V :=
  shade_mono hV (by simpa using hl j) (shade_mono hU (hl i) h)

lemma scene (hij : i ≠ j) (hl : s.AllLive) (hU : MeasurableSet U) (hV : MeasurableSet V) :
    Scene (s.pane i j U V) i j U V where
  ne := hij
  live := by simpa
  mx := hU
  my := hV
  left := by rw [depth_pane_left _ _ _ hij hl]; apply Duration.supported_cut
  right := by rw [depth_pane_right _ _ _ hij hl]; apply Duration.supported_cut

end State

namespace Scene

variable {s : State p I} {i j : I}

lemma bend (h : Scene s i j U V) (E) : Scene (s.bend i j E) i j U V :=
  ⟨h.ne,h.live,h.mx,h.my,h.left,h.right⟩

lemma smaller {t : State p I} (h : Scene s i j U V) (hl : t.AllLive)
    (hd : ∀ k, (t.rim k).depth ≤ (s.rim k).depth) :
    Scene t i j U V :=
  ⟨h.ne,hl,h.mx,h.my,
   Absolute.On.smaller (f := s.box.d i) (g := t.box.d i) h.left (hd i),
   Absolute.On.smaller (f := s.box.d j) (g := t.box.d j) h.right (hd j)⟩

lemma inter (h : Scene s i j U V) {U' V'} (h' : Scene s i j U' V') :
    Scene s i j (U ∩ U') (V ∩ V') :=
  ⟨h.ne,h.live,h.mx.inter h'.mx,h.my.inter h'.my,
   Absolute.On.inter (f := s.box.d i) h.left h'.left,
   Absolute.On.inter (f := s.box.d j) h.right h'.right⟩

end Scene

/-- Finite phase partition. -/
structure Curtain {J : Type} (U : J → Set (Phase p)) : Prop where
  measurable (j) : MeasurableSet (U j)
  disjoint : Pairwise (Function.onFun Disjoint U)
  cover : (⋃ j, U j) = univ

namespace Drama

variable {R : Realization} [R.World] {z : ℝ} {c : Nat.Primes} {n : ℕ}
variable [Fintype I] [LinearOrder I]
variable (A : Drama R z c p n) (B : Block z I)
variable {s : State p I} {i j : I} {X Y : Fob p} {f : Prof p}

lemma sync_of_high (hs : Scene s i j U V) {E : Cut Seam} (hE : E.val.Compact)
    (hi : ∀ φ ∈ U, ∀ ψ ∈ V, ∀ w, outProf f w ≤ strength X Y E.val φ ψ w) :
    A.spec B i j E s ≤ A.sync B i j X Y f s := by
  let q : Print X Y f := ⟨U,V,E,hs.mx,hs.my,hE,hi⟩
  have h : q.light i j s = s.bend i j (-E.val) := by
    simp [q,Print.light,s.shade_self i hs.mx hs.left,s.shade_self j hs.my hs.right]
  exact (A.ran_mono B _ (q.beam i j s) h.ge).trans (A.beam_le_sync ..)

attribute [local instance_reducible] Drama.obj

lemma spec_le (hs : Scene s i j U V) {E F : Cut Seam} (hF : F.val.Compact)
    (hi : ∀ φ ∈ U, ∀ ψ ∈ V, ∀ w, strength X Y F.val φ ψ w ≤ strength X Y E.val φ ψ w) :
    A.spec B i j E s ≤ A.spec B i j F s := by
  have focus : Toll.Focus s.box i j U V :=
    ⟨eq_univ_of_forall hs.live,hs.ne,hs.mx,hs.my,hs.left,hs.right⟩
  rw [← Subobject.ambient_le_ambient, A.spec_ambient B _ (hs.live i) (hs.live j),
    A.spec_ambient B _ (hs.live i) (hs.live j)]
  exact Toll.ideal_le (A.eco B) focus hF fun ψ hψ z hz =>
    (strength_le_iff ..).mp (hi _ hz _ hψ) _ rfl

lemma sync_of_low (hs : Scene s i j U V) {E : Cut Seam} (hE : E.val.Compact)
    (hi : ∀ φ ∈ U, ∀ ψ ∈ V, ∀ w, strength X Y E.val φ ψ w ≤ outProf f w) :
    A.sync B i j X Y f s ≤ A.spec B i j E s := by
  apply A.sync_le B
  intro q
  let t := s.pane i j q.lx q.ly
  have ts : t ≤ s := s.pane_le ..
  have hq : Scene t i j q.lx q.ly := s.scene hs.ne hs.live q.mx q.my
  have h := (hs.smaller hq.live (s.depth_pane_le i j q.lx q.ly)).inter hq
  have k : A.spec B i j q.ink t ≤ A.spec B i j E t :=
    A.spec_le B h hE fun _ a _ b w =>
      (hi _ a.1 _ b.1 w).trans (q.high _ a.2 _ b.2 w)
  rw [← image_beam]
  refine le_trans ?_ ((Subobject.push_mono _ k).trans
    (A.spec_push B ts (h.live i) (h.live j) E))
  exact (A.ran_push B (t.bend_le ..) ts).ge

lemma spec_triangle {k : I} (hl : s.AllLive) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {E F G : Cut Seam} (hE : E.val.Compact) (hF : F.val.Compact) (hG : G.val.Compact)
    (ht : Profile.Triangle E.val.transpose F.val G.val) :
    A.spec B i k G s ≤ A.spec B i j E s ⊔ A.spec B j k F s := by
  rw [← Subobject.ambient_le_ambient, Subobject.ambient_sup,
    A.spec_ambient B _ (hl i) (hl k), A.spec_ambient B _ (hl i) (hl j),
    A.spec_ambient B _ (hl j) (hl k), ← seamCut_rev _ _ F]
  exact (A.sound B).edge (P := s.box) hik hij hjk.symm (hl i) (hl k) (hl j)
    hG hE hF.transpose (by simpa) s.tw_good

private lemma cover_one (hi : s.Live i) {M : Subobject (A.obj B s)}
    {J : Type} [Fintype J] {U : J → Set (Phase p)} (hU : Curtain U)
    (h : ∀ a, imageSubobject (A.arr B (s.shade_le i (U a))) ≤ M) :
    (⊤ : Subobject (A.obj B s)) ≤ M := by
  have eq (a : J) :
      s.tw - (s.shade i (U a)).tw = (Absolute.off s.box i (U a)).val := by
    refine Twist.ext (funext fun k => ?_) (by simp [Absolute.off])
    by_cases e : k = i
    · subst k
      simp [Rim.pole_shade _ _ hi, Rim.lower, Absolute.off, Absolute.portion]
      rw [← sub_sub,sub_sub_cancel,← map_sub,
        sub_eq_of_eq_add' (Duration.cut_add_cut_compl (hU.measurable a) _).symm]
    · simp [e,Absolute.off]
  have t (S : Finset J) : MeasurableSet (⋃ a ∈ S, U a) ∧
      (A.ledger B).ideal s.box s.tw (Absolute.off s.box i (⋃ a ∈ S, U a)) ≤ M.ambient := by
    classical
    induction S using Finset.induction with
    | empty =>
      constructor
      · simp
      · rw [show (⋃ a ∈ (∅ : Finset J), U a) = ∅ by simp, Absolute.off_empty, (A.sound B).hit s.tw_good hi]
        exact bot_le
    | @insert a S _ ih =>
      rw [Finset.set_biUnion_insert]
      refine ⟨(hU.measurable a).union ih.1,?_⟩
      have hsplit := (A.sound B).off_union s.tw_good hi .zero (hU.measurable a) ih.1
      simp only [zero_add] at hsplit
      refine hsplit.trans (sup_le ?_ ih.2)
      rw [← A.image_arr B (s.shade_le i (U a)) (fun _ => State.live_shade ..) _ (eq a),
        Subobject.ambient_le_ambient]
      exact h a
  rw [← Subobject.ambient_le_ambient,Subobject.ambient_top]
  simpa [hU.cover] using (t Finset.univ).2

variable {J K : Type} [Fintype J] [Fintype K]
variable {us : J → Set (Phase p)} {vs : K → Set (Phase p)}

lemma pane_cover (hi : s.Live i) (hj : s.Live j) (hu : Curtain us) (hv : Curtain vs)
    {M : Subobject (A.obj B s)}
    (h : ∀ a b, imageSubobject (A.arr B (s.pane_le i j (us a) (vs b))) ≤ M) :
    ⊤ ≤ M := by
  apply A.cover_one B hi hu
  intro a
  rw [← Subobject.push_top,Subobject.push_le_iff_le_pull]
  apply A.cover_one B (show (s.shade i _).Live j by simpa) hv
  intro b
  rw [← Subobject.push_le_iff_le_pull,ran_push]
  exact h a b

lemma shade_sync {k : I} (hk : s.Live k) (hu : Curtain us)
    {M : Subobject (A.obj B s)}
    (h : ∀ a, (A.sync B i j X Y f (s.shade k (us a))).push (A.arr B (s.shade_le ..)) ≤ M) :
    A.sync B i j X Y f s ≤ M := by
  apply A.sync_le B
  intro q
  rw [← image_beam,← Subobject.push_top,Subobject.push_le_iff_le_pull]
  apply A.cover_one B (show (q.light i j s).Live k by simpa) hu
  intro a
  rw [← Subobject.push_le_iff_le_pull,ran_push]
  refine le_trans ?_ ((Subobject.push_mono _ (A.beam_le_sync B i j q _)).trans (h a))
  rw [ran_push]
  exact A.ran_mono B _ _ (q.shade_light _ _ _ _ (hu.measurable a)).le

lemma pane_sync (hi : s.Live i) (hj : s.Live j) (hu : Curtain us) (hv : Curtain vs)
    {M : Subobject (A.obj B s)}
    (h : ∀ a b,
      (A.sync B i j X Y f (s.pane i j (us a) (vs b))).push (A.arr B (s.pane_le ..)) ≤ M) :
    A.sync B i j X Y f s ≤ M := by
  apply A.shade_sync B hi hu
  intro a
  rw [Subobject.push_le_iff_le_pull]
  apply A.shade_sync B (show (s.shade i _).Live j by simpa) hv
  intro b
  rw [← Subobject.push_le_iff_le_pull, ← Subobject.push_comp, arr_comp]
  exact h a b

end Drama

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
