module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Spine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingCover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian
public import OAI.NumberTheory.BirchSwinnertonDyer.Pro


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Stars P2 P4 SharedCat FM QSlot
open _root_.CategoryTheory CategoryTheory Limits

abbrev Grade (I : Type) := Twist I Pole Seam

variable {C : Type*} [Category* C] [Abelian C] {I : Type} [Finite I] [LinearOrder I]
variable {X : Sh I (Grade I) C} {D : Grade I}

abbrev projo (X : Sh I (Grade I) C) (p : Cut (Grade I)) :=
  Γmap (π X [p])

/-- Consequences of being a frame on a chart sheaf, used in this calculation. -/
structure Room (X : Sh I (Grade I) C) : Prop where
  inertia : Inertia 0 0 (RΓ X)
  single {p} (h : OneCut p) : Reg (Γ X) p
  double {p q} (h : P2.Contact p q) : Reg (Γ (QSlot X [p])) q
  exact {p} (h : OneCut p) (D) :
    ExactPair ((Γ X).map (homOfLE (le_add_of_nonneg_right p.2))) ((projo X p).app (D+p))
  mono {p D} (h : OneCut p) (h0 : ((RΓ X).obj (D-p.val)).ExactAt 0) :
    Mono ((projo X p).app D)
  epi {p D} (h : OneCut p) (h1 : ((RΓ X).obj (D-p.val)).ExactAt 1) :
    Epi ((projo X p).app D)

/-! ## The slot vanishing -/

variable {i j : I} {b : ℝ}

private theorem pair_big (ij : i ≠ j) {x y : ℝ}
    (hx : x ≤ D.width i) (hy : y ≤ D.width j)
    (a : Allowance (D.seam i j) x y) :
    D.BigOn {i,j} 0 := by
  let c := fun k l => if k = l then 0 else if k = i then x else y
  rw [Twist.bigOn_iff]
  refine ⟨c, ⟨?_, fun _ _ => Set.toFinite _⟩, ?_⟩
  · simp [c,ij,ij.symm,a]
    simpa using a.rev
  · rw [show ({i,j} : Set I) = (({i,j} : Finset I) : Set I) by simp]
    simp only [SeamTuple.due_finset]
    simp [c,ij,ij.symm,hx,hy]

private theorem Powerful.big (ij : i ≠ j) (hD : D.seam = 0)
    (hi : D.width i ≤ b) (hj : D.width j ≤ b)
    {s : Seam} (h : Powerful b s) :
    (-(D - Twist.pair i j s)).BigOn {i,j} 0 := by
  obtain ⟨x,y,a,hx,hy⟩ := h
  rw [neg_sub]
  refine pair_big ij (x:=x) (y:=y) ?_ ?_ ?_
  · simpa [ij,Seam.mass_eq] using (show x ≤ s.mu - D.width i by linarith)
  · simpa [ij,Seam.mass_rev] using (show y ≤ s.nu - D.width j by linarith)
  · simpa [hD,ij]

private theorem Room.seam_powerful' (h : Room X) (ij : i ≠ j)
    (hD : D.seam = 0) (hi : D.width i ≤ b) (hj : D.width j ≤ b)
    {p : Cut Seam} {s : Seam} (hp : Powerful b s)
    {D' : Grade I} (he : D' - Twist.pair i j p.val = D - Twist.pair i j s) :
    IsIso ((projo X (seamCut i j p)).app D') := by
  have ge : ((RΓ X).obj (D' - (seamCut i j p).val)).IsGE 2 := by
    simpa [he,ij] using h.inertia.lower (hp.big ij hD hi hj)
  rw [isIso_iff_mono_and_epi]
  exact ⟨h.mono (.seam ij _) ((CochainComplex.isGE_iff ..).mp ge _ (by decide)),
     h.epi (.seam ij _) ((CochainComplex.isGE_iff ..).mp ge _ (by decide))⟩

/-- An edge with two powerful ends allows unique lifting to the uncut rectangle. -/
theorem Room.seam_powerful (h : Room X) (ij : i ≠ j)
    (hD : D.seam = 0) (hi : D.width i ≤ b) (hj : D.width j ≤ b)
    {p : Cut Seam} (hp : Powerful b p.val) :
    IsIso ((projo X (seamCut i j p)).app D) :=
  h.seam_powerful' ij hD hi hj hp rfl

/-! ## Arbitrary temporary poles

Hold the pair fixed. Use windows as temporary poles and
test agreement of sections after common pole increase. -/

structure Strip (X : Sh I (Grade I) C) (D : Grade I) (F : Level) (γ : F.G) (b : ℝ) where
  i : I
  j : I
  ij : i ≠ j
  hi : D.width i ≤ b
  hj : D.width j ≤ b
  hd : D.seam = 0
  room : Room X

variable {F : Level} {γ : F.G}

namespace Strip

variable (K : Strip X D F γ b) {p q r s w : Window}

def cut (p : Window) : Cut (Grade I) :=
  seamCut K.i K.j ⟨ink γ p, ink_nonneg⟩

theorem one : OneCut (K.cut p) := .seam K.ij _

theorem cut_mono (h : p ≤ q) : K.cut p ≤ K.cut q :=
  Twist.pair_mono K.i K.j (ink_mono h)

private theorem two (h : ∀ t, p t = 0 ∨ q t = 0) : P2.Contact (K.cut p) (K.cut q) :=
  .separated K.ij (Seam.separated_of_compact ink_compact ink_compact (ink_apart h))

def atPole (p : Window) : Grade I := D + (K.cut p).val

theorem up : D ≤ K.atPole p := le_add_of_nonneg_right (K.cut p).2

theorem le (h : p ≤ q) : K.atPole p ≤ K.atPole q :=
  add_le_add_right (show (K.cut p).val ≤ _ from K.cut_mono h) D

theorem pole_add : K.atPole (p+q) = K.atPole p + (K.cut q).val := by
  simp [atPole,cut,add_assoc]

theorem pole_sub : K.atPole q - (K.cut p).val =
    D - Twist.pair K.i K.j (ink γ p - ink γ q) := by
  simp [atPole,cut]; abel

theorem mono_proj (h : b ≤ (ink γ p - ink γ q).mu) :
    Mono ((projo X (K.cut p)).app (K.atPole q)) := by
  refine K.room.mono K.one ?_
  rw [K.pole_sub]
  refine (CochainComplex.isGE_iff ..).mp (K.room.inertia.ge_one_of_width (i:=K.i) ?_) _ (by decide)
  simpa only [Twist.width_sub,Pi.sub_apply,Twist.width_pair_left K.ij,Seam.mass_eq,
    Pi.zero_apply,neg_zero,sub_nonpos] using K.hi.trans h

theorem iso_proj (h : Powerful b (ink γ p - ink γ q)) :
    IsIso ((projo X (K.cut p)).app (K.atPole q)) :=
  K.room.seam_powerful' K.ij K.hd K.hi K.hj h K.pole_sub

abbrev Elm (p : Window) := PEl ((Γ X).obj (K.atPole p))

def raise (h : p ≤ q) (x : K.Elm p) : K.Elm q :=
  pap ((Γ X).map (homOfLE (K.le h))) x

theorem raise_injective (h : p ≤ q) : Function.Injective (K.raise h) :=
  (mono_iff_pel _).mp ((K.room.single (K.one (p:=q))).mono_map _ (add_le_add_left K.up _))

theorem raise_raise (h : p ≤ q) (g : q ≤ r) (x : K.Elm p) :
    K.raise g (K.raise h x) = K.raise (h.trans g) x := by
  unfold raise
  rw [← pap_comp,← Functor.map_comp]; rfl

def Agree (x : K.Elm p) (y : K.Elm q) : Prop :=
  ∃ (s : Window) (hp : p ≤ s) (hq : q ≤ s), K.raise hp x = K.raise hq y

variable {K} {x : K.Elm p} {y : K.Elm q} {z : K.Elm r}

theorem Agree.refl : K.Agree x x := ⟨_,le_rfl,le_rfl,rfl⟩

theorem Agree.raise_eq (h : K.Agree x y) (hp : p ≤ r) (hq : q ≤ r) :
    K.raise hp x = K.raise hq y := by
  obtain ⟨s,px,qy,e⟩ := h
  apply K.raise_injective (le_add_of_nonneg_right s.zero_le)
  rw [K.raise_raise,K.raise_raise]
  rw [← K.raise_raise px (le_add_of_nonneg_left r.zero_le), e, K.raise_raise]

theorem Agree.symm (h : K.Agree x y) : K.Agree y x :=
  let ⟨s,px,qy,e⟩ := h
  ⟨s,qy,px,e.symm⟩

theorem Agree.trans (h : K.Agree x y) (g : K.Agree y z) :
    K.Agree x z := by
  obtain ⟨s,px,qy,_⟩ := id h
  exact ⟨s+r,px.trans (le_add_of_nonneg_right r.zero_le),le_add_of_nonneg_left s.zero_le,
    (h.raise_eq _ (qy.trans (le_add_of_nonneg_right r.zero_le))).trans (g.raise_eq ..)⟩

private theorem inc_pi {p : Cut (Grade I)} (h : Room X) (hp : OneCut p)
    {D' : Grade I} (g : D ≤ D') (e : D' = D + p.val) (x) :
    pap ((projo X p).app D') (pap ((Γ X).map (homOfLE g)) x) = 0 := by
  subst D'
  rw [← pap_comp,(h.exact hp D).zero,pap_zero]

theorem Agree.descend (h : K.Agree x y) (sep : ∀ t, p t = 0 ∨ q t = 0) :
    ∃ a, pap ((Γ X).map (homOfLE K.up)) a = x := by
  apply ((K.room.exact K.one D).pel x).mp
  change pap ((projo _ _).app (K.atPole p)) x = 0
  let hp := le_add_of_nonneg_right (a := p) q.zero_le
  have mono := (K.room.double (K.two sep)).mono_map (homOfLE (K.le hp)) K.pole_add.le
  apply ((mono_iff_pel _).mp mono)
  rw [LinearMap.map_zero]
  rw [← pap_comp,← NatTrans.naturality,pap_comp]
  change pap _ (K.raise hp x) = 0
  rw [h.raise_eq hp (le_add_of_nonneg_left p.zero_le)]
  exact inc_pi K.room K.one _ (by rw [add_comm,K.pole_add]) y

/-! ## A trace on short cuts -/

variable (K)
abbrev span (h : q ≤ p) :=
  Γmap (shrink X (K.cut_mono h))

theorem proj_span (h : q ≤ p) (D' : Grade I) :
    (projo X (K.cut p)).app D' ≫ (K.span h).app D' =
    (projo X (K.cut q)).app D' := by
  unfold projo span Γmap
  erw [← NatTrans.comp_app, ← Functor.map_comp, π_res]

structure Trace (L : ℝ) where
  val (p : Window) (hp : ShortWind L (Spoke.single F γ p)) :
    PEl ((Γ (QSlot X [K.cut p])).obj D)
  restriction {p q : Window} (h : q ≤ p) (hp : ShortWind L (Spoke.single F γ p)) :
    pap ((K.span h).app D) (val p hp) = val q (hp.of_le (Spoke.single_mono h))

variable {K} {L : ℝ}
namespace Trace
variable (t : K.Trace L)

def Lift (y : K.Elm q) (hp : ShortWind L (Spoke.single F γ p)) : Prop :=
  pap ((projo X (K.cut p)).app _) y =
    pap ((Γ _).map (homOfLE K.up)) (t.val p hp)

theorem lift (hp : ShortWind L (Spoke.single F γ p))
    (pow : Powerful b (ink γ p - ink γ q)) :
    ∃ y : K.Elm q, t.Lift y hp := by
  have := K.iso_proj pow
  exact surjective_pap ((projo X (K.cut p)).app (K.atPole q)) _

variable {t} {hp : ShortWind L (Spoke.single F γ p)}

theorem Lift.restrict (e : t.Lift y hp) (h : r ≤ p) :
    t.Lift y (hp.of_le (Spoke.single_mono h)) := by
  unfold Lift at *
  rw [← K.proj_span h,pap_comp,e,← pap_comp,NatTrans.naturality,pap_comp,t.restriction]

theorem Lift.raise (e : t.Lift y hp) (h : q ≤ r) :
    t.Lift (K.raise h y) hp := by
  unfold Lift Strip.raise
  rw [← pap_comp,NatTrans.naturality,pap_comp,e,← pap_comp,← Functor.map_comp]
  rfl

theorem Lift.agree {hs : ShortWind L (Spoke.single F γ s)}
    (e : t.Lift y hp) (f : t.Lift z hs)
    (link : ∃ u v : Window, (u ≤ p ∧ u ≤ s) ∧ (q ≤ v ∧ r ≤ v) ∧ b ≤ (ink γ u - ink γ v).mu) :
    K.Agree y z := by
  obtain ⟨u,v,⟨up,us⟩,⟨qv,rv⟩,a⟩ := link
  exact ⟨v,qv,rv,(mono_iff_pel _).mp (K.mono_proj a)
    (Eq.trans ((e.restrict up).raise qv) ((f.restrict us).raise rv).symm)⟩

variable (t)

open Filter Set
open scoped Topology

theorem realized (a : Spine γ b L) :
    ∃ x, ∀ (w : Window) (hw : ShortWind L (Spoke.single F γ w)), a.Holds w →
      pap ((projo X (K.cut w)).app D) x = t.val w hw := by
  let S := Icc a.l a.r
  have : PreconnectedSpace S := Subtype.preconnectedSpace isPreconnected_Icc
  choose y hy using fun u : S => t.lift (a.short _ u.2) (a.power _ u.2)
  let l : S := ⟨a.l, left_mem_Icc.mpr a.le⟩
  let r : S := ⟨a.r, right_mem_Icc.mpr a.le⟩
  have loc : IsLocallyConstant (fun u : S => K.Agree (y l) (y u)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    filter_upwards [(continuous_subtype_val.tendsto u).eventually (a.link _ u.2)] with v link
    have h := (hy u).agree (hy v) link
    exact propext ⟨(·.trans h.symm), (·.trans h)⟩
  have chain (u) : K.Agree (y l) (y u) :=
    (loc.apply_eq_of_preconnectedSpace _ _).mp (Agree.refl (x := y l))
  obtain ⟨x,hx⟩ := (chain r).descend a.ends
  have e (u : S) : pap ((Γ X).map (homOfLE K.up)) x = y u := by
    obtain ⟨s,p,q,h⟩ := chain u
    apply K.raise_injective q
    rw [← h, ← hx]
    simp_rw [Strip.raise, ← pap_comp, ← Functor.map_comp]
    rfl
  refine ⟨x, fun w _ ⟨u,hu,p,d⟩ => ?_⟩
  have mono := (K.room.double (K.two d)).mono_map (homOfLE K.up) le_rfl
  apply (mono_iff_pel _).mp mono
  rw [← pap_comp, ← NatTrans.naturality, pap_comp, e ⟨u,hu⟩]
  exact (hy ⟨u,hu⟩).restrict p

/-- Stabilize with one detecting arc. -/
theorem realized_all {δ : ℝ} (hδ : 0 < δ) (le : δ ≤ L) (h : Sweeps γ b L δ) :
    ∃ x, ∀ (w : Window) (hw : ShortWind δ (Spoke.single F γ w)),
      pap ((projo X (K.cut w)).app D) x = t.val w (hw.mono le) := by
  obtain ⟨f,hf,event⟩ := h
  obtain ⟨p,n,m⟩ := exists_near (show 0 < δ/3 by positivity) F b
  have hp : ShortWind δ (Spoke.single F γ p) := n.short (by linarith)
  have mono : Mono ((projo X (K.cut p)).app D) := by
    refine K.room.mono K.one ((CochainComplex.isGE_iff ..).mp
      (K.room.inertia.ge_one_of_width (i:=K.i) ?_) _ (by decide))
    simpa [cut,K.ij,Seam.mass_eq,mu_ink] using K.hi.trans (m γ).le
  obtain ⟨a,ha⟩ := (event p hp).exists
  obtain ⟨x,hx⟩ := t.realized a
  refine ⟨x, fun w hw => ?_⟩
  obtain ⟨a',hp',hw'⟩ := ((event p hp).and (event w hw)).exists
  obtain ⟨y,hy⟩ := t.realized a'
  have e : x = y :=
    (mono_iff_pel _).mp mono ((hx _ (hp.mono le) ha).trans (hy _ (hp.mono le) hp').symm)
  exact e.symm ▸ hy w (hw.mono le) hw'

end Trace
end Strip

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
