module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Urn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpsPatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Purity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.UrnOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Assembly
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Descent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProjectiveOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SlotSh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Build
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Additive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic

/-!
# Patching urns

Given urns on a finite partition, framed at the corresponding
restrictions of a profile, construct a single urn pulling to each
of them and framed with the original profile.

Glue wide values by VP locality; invoke joint frame reflection.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD
open P2 SharedCat Log _root_.CategoryTheory CategoryTheory Limits Filter

namespace Log.VP

variable {A : Type*} [Ring A] {α : Type}
variable {L : Plot A} {S : α → Subring A} {a : Budget α}
    {κ : Type*} (t : α → κ)

private lemma byPieces {X Y : VP L a S} {f g : X ⟶ Y}
    (h : ∀ j, (reindex (fiberIn t j)).map f = (reindex (fiberIn t j)).map g) :
    f = g :=
  Hom.ext fun i => congrArg (fun z => Hom.raw z ⟨i,rfl⟩) (h _)

private lemma testsZero :
    TestsZero (fun j => reindex (L := L) (b := a) (S := S) (fiberIn t j) ⋙ reps _) := by
  intro X Y f hf
  refine byPieces t fun j => ?_
  rw [Functor.map_zero]
  exact (reps _).map_eq_zero_iff.mp (hf j)

private lemma testsSplit [Finite κ] :
    TestsSplit (fun j => reindex (L := L) (b := a) (S := S) (fiberIn t j) ⋙ reps _) := by
  constructor
  · intro X Y f hf
    have h (j) : IsSplitMono ((reindex (fiberIn t j)).map f) :=
      (mono_reps_iff _).mp (hf j)
    obtain ⟨g,hg⟩ := patch_maps t (fun j => retraction ((reindex (fiberIn t j)).map f))
    refine .mk' ⟨g, byPieces t (fun j => ?_)⟩
    rw [Functor.map_comp, hg, IsSplitMono.id, CategoryTheory.Functor.map_id]
  · intro X Y f hf
    have h (j) : IsSplitEpi ((reindex (fiberIn t j)).map f) :=
      (epi_reps_iff _).mp (hf j)
    obtain ⟨g,hg⟩ := patch_maps t (fun j => section_ ((reindex (fiberIn t j)).map f))
    refine .mk' ⟨g, byPieces t (fun j => ?_)⟩
    rw [Functor.map_comp, hg, IsSplitEpi.id, CategoryTheory.Functor.map_id]

end Log.VP

namespace P4
open Short

variable {R : Realization} [R.World]
variable {α β I : Type} [Finite I] [LinearOrder I]
    {a : Budget α} {A : α → AxBlock ℝ I} {w : α → Wrd I}
variable {X : Room R A (.ord a I)}
variable {κ : Type*} [Finite κ]

namespace Scan

variable {Y : ∀ s : Sonde R a A, s.Room}
variable {m : Profile a.u I} {N : Net (Twist.WideWith m) Y}

section Local
variable {r : β → α} {b : Budget β} {le : (a.comp r).LinLe b}
variable {Z : Room R (A ∘ r) (.ord b I)}
variable {H : Scan (.ord b I) Z (fun t => Y (t.over a A r))}

/-- A local witness for frame descent. -/
private lemma Net.Meets.calculates (q : N.Meets le H)
    (f : let m' := fun i => Ctrl.reindex r le.lin (m i)
      IsFrame m' m' FrameRule (RΓ Z)) :
    ∃ U, IsFrame (P := Ctrl a.u Pole) (S := Ctrl a.u Seam) m m FrameRule U ∧
      Calculates (N.ground ⋙ House.pull (R := R) (b := a) A r le.le ⋙ reps _) U := by
  let e := GeoMap.reindex (u := a.u) Pole Seam r le.lin
  have fr : IsFrame m m FrameRule ((Twist.reindexMap (u := a.u) r le.lin).functor ⋙ RΓ Z) :=
    f.precomp e (GeoMap.preservesApart_reindex ..)
      (e.preservesFrameRule (PreservesSite.reindex Pole r le.lin)) rfl rfl
  let F := House.pull (R := R) A r le.le
  exact ⟨_, fr,
    (fr.calculates.of_iso
      (Functor.isoWhiskerLeft
        (includePred (Twist.WideWith m) ⋙ (Twist.reindexMap (u := a.u) r le.lin).functor)
        (ΓzeroIso Z))).of_iso
          ((q.iso.some).symm ≪≫
            Functor.isoWhiskerRight N.groundIso.symm (Obj.change F))⟩
end Local

private lemma Net.byPieces (t : α → κ)
    (witness : ∀ j, ∃ U, IsFrame (P := Ctrl a.u Pole) (S := Ctrl a.u Seam) m m FrameRule U ∧
      Calculates (N.ground ⋙ House.pull (R := R) (b := a) A (fiberIn t j) .rfl ⋙ reps _) U) :
    ∃ X, ∃ S : Scan (.ord a I) X Y, N.Exhibits S ∧ IsFrame m m FrameRule (RΓ X) := by
  let F (j) := (House.pull (R := R) (b := a) A (fiberIn t j) .rfl) ⋙ reps _
  let L := atlas (Ctrl a.u Pole)
  have : Nonempty (Atlas (Ctrl a.u Pole)) := ⟨L⟩
  have ts : TestsSplit F := VP.testsSplit t
  have tz : TestsZero F := VP.testsZero t
  have sq : CRSquares (N.ground ⋙ reps _) :=
    .of_test ts (fun j => by
      obtain ⟨U,_,c⟩ := witness j
      exact c.crSquares)
  obtain ⟨X,S,ex⟩ := Net.construct (L.tail (S := Ctrl a.u Seam) m)
    ((sq.squares L).of_iso N.groundIso)
  have c := sq.calculates (ex.outputs.of_iso N.groundIso.symm)
    (A := L) S.pm.toIsWeak.recovers
  exact ⟨X, S, ex, c.test_frame F ts tz witness⟩

end Scan

public lemma Scan.Pulls.red {Y : ∀ s : Sonde R a A, s.Room}
    {S : Scan (.ord a I) X Y}
    {r : β → α} {b : Budget β} {le : (a.comp r).LinLe b}
    {Z : Room R (A ∘ r) (.ord b I)}
    {H : Scan (.ord b I) Z (fun t => Y (t.over a A r))}
    (h : S.Pulls r le H) (t : Sonde R b (A ∘ r)) {n} (hn : n ≤ t.n) (g)
    (k : H.Red t hn g) :
    S.Red (t.over a A r) hn g :=
  ⟨fun x => (h.fits (t.power n) x).symm.trans
    ((k.pt (h.txn.pt x)).trans (congrArg _ (h.fits t x)))⟩

namespace Scan

variable {Y : ∀ s : Sonde R a A, s.Room} {p : OTb a I → Prop}
variable (t : α → κ)
variable {Z : ∀ j, Room R (A ∘ fiberIn t j) (.ord (a.comp (fiberIn t j)) I)}

private lemma net_pieces
    (H : ∀ j, Scan _ (Z j) (fun s => Y (s.over a A (fiberIn t j))))
    (hc : ∀ j d, p d → Concentrated (Z j)
      (Twist.reindexMap (fiberIn t j) (Budget.LinLe.refl (a.comp (fiberIn t j))).lin d)) :
    ∃ N : Net p Y, ∀ j, N.Meets .rfl (H j) := by
  let τ (j) : TMap (OTb a I) (OTb (a.comp (fiberIn t j)) I) :=
    Twist.reindexMap (I := I) (fiberIn t j) (Budget.LinLe.refl (a.comp _)).lin
  choose rig hr hm using fun d (hd : p d) =>
    Rig.patch (X := shelf (.ord a I) Y d) t (fun j => (H j).rig (τ j d))
      (fun j => (H j).repr (hc j d hd))
  let peel (s : Sonde R a A) : Sonde R (a.comp (fiberIn t (t s.i))) (A ∘ fiberIn t (t s.i)) :=
    (⟨s.i,rfl⟩,s.p,s.n)
  refine ⟨⟨rig,hr,?_,fun s => (H (t s.i)).pmSense (peel s),?_⟩,
    fun j => ⟨hc j,fun d hd => hm d hd j⟩⟩
  · intro s d h
    exact (without_expected_type ((H (t s.i)).test (peel s)).conc (hc (t s.i) d h))
  · intro d e hd he l
    exact Rig.lift_patch t (hr d hd) (hr e he) fun j =>
      ((H j).lift_up ((τ j).monotone l)).replace (hm d hd j).symm (hm e he j).symm
end Scan

namespace Urn

/-- Patch urns. -/
public lemma patch (t : α → κ) (m : Profile a.u I)
    (u : ∀ j, Urn R (a.comp (fiberIn t j)) (A ∘ fiberIn t j) (w ∘ fiberIn t j))
    (fr : ∀ j, (u j).Frame
      (fun i => Ctrl.reindex (fiberIn t j) (Budget.LinLe.refl _).lin (m i))) :
    ∃ v : Urn R a A w, v.Frame m ∧ ∀ j, v.Pulls (fiberIn t j) .rfl (u j) := by
  let Y (s : Sonde R a A) := s.sense.X (w s.i)
  obtain ⟨N,h⟩ := Scan.net_pieces (Y := Y) (p := Twist.WideWith m) t
    (fun j => (u j).scan)
    (fun j d hd => (fr j).toInertia.inZero (hd.reindex ..))
  obtain ⟨X,S,ex,f⟩ := Scan.Net.byPieces (N := N) t (fun j => (h j).calculates (fr j))
  have k (j) := (h j).pulls ((atlas _).wideWith_high m) ex
  refine ⟨⟨X,S,⟨_,f⟩, fun s n hn => ?_⟩, f, k⟩
  exact (k (t s.i)).red (⟨s.i,rfl⟩,s.p,s.n) hn _ ((u (t s.i)).red _ hn)

end Urn
end P4
end BSD

/-!
# Gluing and purity
-/

public section

namespace BSD.P4.Urn
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory Short _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {R : Realization} [R.World] {α β I : Type} [Finite I] [LinearOrder I]
    {b : Budget α} {A : α → AxBlock ℝ I} {w : α → Wrd I}

variable {v : α → Wrd I} {P : Panel b I}
variable {u : Urn R b A w} {t : Urn R b A v} {k : Letter → ℝ}
variable {κ : Type*} [Finite κ]

/-- Paints can be tested after finite partition. -/
lemma Paints.of_patch_impl {V : Set I} {hp : P.Safe} {f : BrushAll V w v}
    (a : OpenOn R A P V) (col : α → κ)
    (h : ∀ j, ∃ u' t' hp', u.Pulls (fiberIn col j) .rfl u' ∧
      t.Pulls (fiberIn col j) .rfl t' ∧
      u'.Paints t' (P := P.pull (fiberIn col j) .rfl) hp' (fun i => f i.val)) :
    u.Paints t hp f := by
  apply of_high a
  filter_upwards [(u.panel hp).represented_high, (t.panel hp).represented_high]
    with x hu ht
  refine Rig.lift_patch col hu ht (fun j => ?_)
  obtain ⟨u',t',hp',p,q,g⟩ := h j
  exact (without_expected_type
    (g.run _).replace (p.atSeat hp hp' x).symm (q.atSeat hp hp' x).symm)

omit [Finite I] [LinearOrder I] in
private lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rig.same_patch {X : Seen R b A}
    {u v : Rig (saw R b A) X} (col : α → κ)
    (hu : u.Represented) (hv : v.Represented)
    (h : ∀ j, (u.slice col j).Same (v.slice col j)) :
    u.Same v :=
  ⟨Rig.lift_patch col hu hv (fun j => (h j).hom),
    Rig.lift_patch col hv hu (fun j => (h j).inv)⟩

private lemma Pulls.patch (r : β → α) {t : Urn R (b.comp r) (A ∘ r) (w ∘ r)}
    (m : Profile b.u I)
    (hf : t.Frame (fun i => Ctrl.reindex r (Budget.LinLe.refl (b.comp r)).lin (m i)))
    (col : β → κ)
    (h : ∀ j, ∃ t', t.Pulls (fiberIn col j) .rfl t' ∧
      u.Pulls (r ∘ fiberIn col j) .rfl t') :
    u.Pulls r .rfl t := by
  let le := Budget.LinLe.refl (b.comp r)
  let τ : TMap (OTb b I) (OTb (b.comp r) I) := Twist.reindexMap r le.lin
  open Filter in
  have hc : ∀ᶠ x in (Dial.ord b I).rays.high, Concentrated t.X (τ x) := by
    filter_upwards [((atlas (Ctrl b.u Pole)).wideWith_high (S := Ctrl b.u Seam) m)] with x hx
    exact hf.toInertia.inZero (hx.reindex r le.lin)
  apply Scan.Pulls.of_high hc
  filter_upwards [u.scan.represented_high, hc] with x hu ht
  refine Rig.same_patch col (hu.pull _ _) (t.scan.repr ht) (fun j => ?_)
  obtain ⟨_,kt,ku⟩ := h j
  unfold Rig.slice Rig.reindex
  rw [← Rig.pull_comp (d := (b.comp r).comp (fiberIn col j)) (u.scan.rig x) r .rfl (fiberIn col j) .rfl .rfl]
  exact (without_expected_type (ku.lIso x).same_trans (kt.lIso (τ x)).symm)

/-- Test Bleaches after partition. -/
private lemma Bleaches.patch {x : I} {c : α → ℝ} {s : Cut (Ctrl b.u ℝ)}
    {t : Urn R b A (fun i => (w i).bleach x (c i))} (col : α → κ)
    (h : ∀ j, ∃ u' t', u.Pulls (fiberIn col j) .rfl u' ∧ t.Pulls (fiberIn col j) .rfl t' ∧
      u'.Bleaches x (c ∘ fiberIn col j)
        (s.onIndex (fiberIn col j) (Budget.LinLe.refl _).lin) t') :
    u.Bleaches x c s t := by
  have a := (Panel.armed_beacon x s).openOn R A
  apply Tints.of_both
  · apply Paints.of_patch_impl a col
    intro j
    obtain ⟨_,_,p,q,k⟩ := h j
    exact ⟨_,_,_,p,q,k.hom⟩
  · apply Paints.of_patch_impl a col
    intro j
    obtain ⟨_,_,p,q,k⟩ := h j
    exact ⟨_,_,_,q,p,k.inv⟩

private lemma Uniform.patch (col : α → κ)
    (h : ∀ j, ∃ u' t', u.Pulls (fiberIn col j) .rfl u' ∧ t.Pulls (fiberIn col j) .rfl t' ∧
      u'.Uniform t') : u.Uniform t := by
  intro f hu hb
  apply Paints.of_patch_impl (openOn_empty _ _ _) col
  intro j
  obtain ⟨_,_,p,q,k⟩ := h j
  exact ⟨_,_,Panel.safe_nil,p,q,k _ (fun i => hu i.val) (hb.reindex _)⟩

section

/-- Coinduction: an urn framed correctly and pulling to pure urns
on a finite partition. -/
private def Patched (κ : Type*) (k : Letter → ℝ) : Pred R I :=
  fun α b _ w u =>
    ∃ hw : WrdCtrl b.u w, u.Frame (hw.tab k) ∧
      ∃ col : α → κ, ∀ j, ∃ t, u.Pulls (fiberIn col j) .rfl t ∧ t.Pure k

private lemma patch_pure (hw : WrdCtrl b.u w) (col : α → κ)
    (u' : ∀ j, Urn R (b.comp (fiberIn col j)) (A ∘ fiberIn col j) (w ∘ fiberIn col j))
    (h : ∀ j, (u' j).Pure k) :
    ∃ u : Urn R b A w, Patched κ k u ∧ u.Frame (hw.tab k) ∧
      ∀ j, u.Pulls (fiberIn col j) .rfl (u' j) := by
  obtain ⟨u,f,g⟩ := Urn.patch col (hw.tab k) u' (fun j => (h j).frame)
  exact ⟨u, ⟨hw, f, col, fun j => ⟨_,g j,h j⟩⟩, f, g⟩

private lemma patched_post : (Patched κ k : Pred R I).Post k := by
  rintro α b A w u ⟨hw,f,col,h⟩
  choose u' p g using h
  refine ⟨hw,f,fun l => ?_, fun {β} r => ?_, fun x {c} hc hh {s} hs => ?_⟩
  · exact ⟨Uniform.patch col (fun j =>
      ⟨_,_,p j,Plain.urn_pulls R A _ _,((g j).scalar (fun i => l i.val)).1⟩),
      Uniform.patch col (fun j =>
      ⟨_,_,Plain.urn_pulls R A _ _,p j,((g j).scalar (fun i => l i.val)).2⟩)⟩
  · let lift (j) (i : {i // (col ∘ r) i = j}) : {i // col i = j} := ⟨r i, i.property⟩
    choose t' k' q using fun j => (g j).pull (lift j)
    obtain ⟨t,ht,fr,pt⟩ := patch_pure (b := b.comp r) (A := A ∘ r) (hw.comp r)
      (col ∘ r) t' k'
    exact ⟨t, ht, Pulls.patch r (hw.tab k) fr (col ∘ r)
      (fun j => ⟨_,pt j,(without_expected_type (p j).trans (q := lift j) (q j))⟩)⟩
  · choose t' k' bl using fun j => (g j).bleachHit x (hc.comp (fiberIn col j))
      (fun i => hh i.val) (s := s.onIndex _ (Budget.LinLe.refl _).lin) (hs.reindex ..)
    obtain ⟨t,ht,_,pt⟩ := patch_pure (b := b) (A := A) (hw.erase (fun i => WW.Bleaching x (c i))) col t' k'
    exact ⟨t, ht, Bleaches.patch col (fun j => ⟨_,_,p j,pt j,bl j⟩)⟩

end

lemma Pure.patch_impl (hw : WrdCtrl b.u w) (col : α → κ)
    (u' : ∀ j, Urn R (b.comp (fiberIn col j)) (A ∘ fiberIn col j) (w ∘ fiberIn col j))
    (h : ∀ j, (u' j).Pure k) :
    ∃ x : Urn R b A w, x.Pure k ∧ ∀ j, x.Pulls (fiberIn col j) .rfl (u' j) := by
  obtain ⟨u,g,_,p⟩ := patch_pure hw col u' h
  exact ⟨u, ⟨Patched κ k, patched_post, g⟩, p⟩

lemma Pure.of_cover_impl (R : Realization) [R.World] (hw : WrdCtrl b.u w)
    (g : κ → Set α) (cov : ∀ i, ∃ j, i ∈ g j)
    (h : ∀ j, ∃ x : Urn R (b.comp (Subtype.val : g j → α))
      (A ∘ Subtype.val) (w ∘ Subtype.val), x.Pure k) :
    ∃ x : Urn R b A w, x.Pure k := by
  choose col hc using cov
  choose u hu using h
  let r (j) (i : {i // col i = j}) : g j := ⟨i.val, by simpa [i.property] using hc i.val⟩
  choose u' hu' _ using fun j => (hu j).pull (r j)
  obtain ⟨x,hx,_⟩ := Pure.patch_impl (b := b) (A := A) hw col u' hu'
  exact ⟨x,hx⟩

private lemma tint_id {V : Set I} (h : u.Pure k) (e : WashAll V w v)
    (he : v = w)
    (hm : ∀ i (p : Nat.Primes) g, HEq ((e i).hom.op.mat p g)
      (1 : Matrix (w i).ι (w i).ι ℤ_[p]))
    (hp : P.Safe) (a : OpenOn R A P V) :
    ∃ t, Urn.Pure t k ∧ u.Tints t hp e := by
  subst v
  exact ⟨u,h,(Tints.refl u hp a).congr (fun i p g => (eq_of_heq (hm i p g)).symm)⟩

private lemma bleach_miss (h : u.Pure k) (x : I) (c) (s : Cut (Ctrl b.u ℝ))
    (hh : ∀ i, ¬ (w i).Hit x (c i)) :
    ∃ t, Urn.Pure t k ∧ u.Bleaches x c s t :=
  tint_id h _ (funext fun i => WW.bleach_self (hh i))
    (fun i _ _ => heq_of_eq ((Wash.bleach_hom_mat ..).trans
      (WW.bleachMat_no _ _ _ _ _ (hh i))))
    _ ((Panel.armed_beacon x s).openOn R A)

lemma Pure.bleach_impl (h : u.Pure k) (x : I) {c} (hc : Lin b.u c)
    {s : Cut (Ctrl b.u ℝ)} (hs : Slate c s.val) :
    ∃ t, Urn.Pure t k ∧ u.Bleaches x c s t := by
  classical
  let col i := decide ((w i).Hit x (c i))
  choose u' g p using fun j => h.pull (fiberIn col j)
  let short j := s.onIndex (fiberIn col j) (Budget.LinLe.refl (b.comp (fiberIn col j))).lin

  have loc (j) : ∃ t, Urn.Pure t k ∧
      (u' j).Bleaches x (c ∘ fiberIn col j) (short j) t := by
    cases j with
    | false =>
      exact bleach_miss (g _) x _ _ (fun i => of_decide_eq_false i.property)
    | true =>
      exact (g _).bleachHit x (hc.comp _) (fun i => of_decide_eq_true i.property)
        (hs.reindex ..)
  choose t k' bl using loc
  obtain ⟨v,hv,q⟩ := patch_impl (b := b) (A := A)
    (h.ctrl.erase (fun i => WW.Bleaching x (c i))) col t k'
  exact ⟨v,hv,Bleaches.patch col (fun j => ⟨_,_,p j,q j,bl j⟩)⟩

end BSD.P4.Urn

end
end OAI.NumberTheory.BirchSwinnertonDyer
