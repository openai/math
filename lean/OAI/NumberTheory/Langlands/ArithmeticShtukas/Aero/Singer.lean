module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Feed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Mast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Warm
import OAI.NumberTheory.Langlands.Active.ActiveMore

/-!
# Singing through a bare year slot

At any mast, every phrase supported at the passive unit
can be spelled in the annual alphabet of the speech object.
Construct a legal annual note for its playback on each wire.
Equality in the album is detected on eyes; there, the foil
ink is by the corresponding scalar (apron law).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

/-! ## Uniqueness by detection -/

section

open LatticeModifications Pair Pocket ActionA
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
    {F : AF S E} {A : Active F}
    {B : Store.{0}} {d : Stored B A} {r : B.Region}
    {C : TriCat.{0}} {L : Type*} {y : ActionA E S}
    {v : Album F C L} {z : (regular S).ModData y F}
    (s : v.SetUp z d r)

set_option backward.isDefEq.respectTransparency.types false in
include s in
lemma heard_eq {f g : Mor v.seed v.seed}
    (h : ∀ i, (v.view i).map f = (v.view i).map g) : f = g := by
  suffices e : (s.chair.hom ≫ₐ f) ≫ₐ s.chair.inv = (s.chair.hom ≫ₐ g) ≫ₐ s.chair.inv by
    exact s.chair.hom_isIso.cancel_left.mp (s.chair.inv_isIso.cancel_right.mp e)
  refine s.ok.detects (a := tUnit S) (b := tUnit S) ?_
  intro i
  change (v.view i).map ((s.chair.hom ≫ₐ f) ≫ₐ _) =
    (v.view i).map ((s.chair.hom ≫ₐ g) ≫ₐ _)
  simp only [AF.map_seq,h]

lemma lyric {f : Mor v.seed v.seed} (t : Mor (unit d r) (unit d r))
    (h : ∀ i,
      (v.view i).map f ≫ₐ (v.read i).inv =
      (v.read i).inv ≫ₐ (spool d r (v.wire i)).play t) :
    f = s.player.play t := by
  apply heard_eq s
  intro i
  apply (v.read i).hom_isIso.cancel_left.mp
  refine Eq.trans ?_ ((s.eye i).fb.play t).symm
  apply (v.read i).inv_isIso.cancel_right.mp
  change ((v.read i).hom ≫ₐ _) ≫ₐ _ = (_ ≫ₐ (v.read i).hom) ≫ₐ _
  rw [Mor.seq_assoc,h,Mor.seq_assoc,(v.read i).hom_inv_seq,(v.read i).hom_inv,Mor.seq_aid]

end

/-! ## Spelling criterion -/

section

open LatticeModifications Pair Illum Pocket PIT Supply Emission
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {f : Starlight} {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {F : Face} {m : f.records I} {c : Seal.Mode} {e : Spool f U}
variable [DG.Db.Law]

local notation "O" => f.bare U F m c

/-- The bare chant edge. -/
abbrev chantEdge (n : Arch.Note (f.years I)) :
    (O).fol.seeds.edge (O).root (O).root :=
  (((f.years I).lot U F m).take F.plainHead.eff).map
    (Arch.strokeEdge (f.years I) U F m n.voice (n.close U))

local notation "u!" => unit e.d (f.zone U)

def Choral {d : ℕ} {p : Plate d 0} (x : Mast e m F c p) : Prop :=
  ∀ (t : Mor (u!) (u!)), ∃ n : Arch.Note (f.years I),
    ∀ i : x.scope.Eye,
      x.finder.focus.l.read i.live i.live ((O).fol.stroke (chantEdge n) i.p) =
        (spool e.d (f.zone U) (x.lens.wire i)).play t

lemma Choral.spoken {d : ℕ} {p : Plate d 0} {x : Mast e m F c p} (h : Choral x) :
    Spoken x.setup (Arch.chant (f.years I) U c F m) := by
  intro t
  obtain ⟨n,reads⟩ := h t
  refine ⟨n, lyric x.setup t ?_⟩
  intro i
  have eq := x.finder.focus.stroke x.finder.sharp (chantEdge n) i.p i.live i.live
  rw [reads i] at eq
  exact eq

end

/-! ## Whiskering playback -/

section

open LatticeModifications Pair Pocket
open scoped Ac

variable {S E : Ac.{0}} [Tensor S] {F : AF S E} {A : Active F}
variable {T : Store.{0}} {d : Stored T A} {r : T.Region}
variable (X Y : S) (t : Mor (unit d r) (unit d r))

abbrev playsAt (X : S) (t : Mor (unit d r) (unit d r)) : Mor (F X) (F X) :=
  (spool d r X).play t

lemma plays_supports : d.Supports r (playsAt X t) :=
  (d.supports_passive _ _).seq
    (((t.property : d.Supports r t.val).wl X).seq (d.supports_passive _ _))

lemma plays_along :
    F.map (tRUnit X).hom ≫ₐ playsAt X t =
    A.wl X t.val ≫ₐ F.map (tRUnit X).hom :=
  (F.iso (tRUnit X)).hom_inv_seq _

lemma plays_natural (f : Mor X Y) :
    F.map f ≫ₐ playsAt Y t = playsAt X t ≫ₐ F.map f :=
  play_nat d r f t

lemma plays_stop :
    A.wl X t.val = playsAt (X ⊗ₒ tUnit S) t := by
  apply (F.iso (tRUnit X)).hom_isIso.cancel_right.mp
  erw [AF.iso_hom,← plays_along X t,plays_natural]
  rfl

lemma plays_wl :
    A.wl X (playsAt Y t) = playsAt (X ⊗ₒ Y) t := by
  have e := A.wl_assoc X Y (t.val : Mor (F (tUnit S)) (F (tUnit S)))
  erw [plays_stop (X ⊗ₒ Y) t, plays_stop Y t, ← plays_natural] at e
  have k := (F.iso (tAssoc X Y (tUnit S))).hom_isIso.cancel_left.mp e.symm
  have e' := congrArg (A.wl X) (plays_natural _ _ t (tRUnit Y).hom)
  rw [A.wl_seq,A.wl_seq,A.wl_passive] at e'
  erw [k, ← plays_natural] at e'
  exact (F.iso ((tLeft X).iso (tRUnit Y))).hom_isIso.cancel_left.mp e'

end

/-! ## Constructing annual notes -/

section

open LatticeModifications Pair Illum Pocket PIT Supply Emission
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {f : Starlight} {I : Type} {U : UFrame I}
variable {F : Face} {m : f.records I} {c : Seal.Mode}

local notation "O" => f.bare U F m c

variable (f) in
abbrev lyrics (I : Type) := Socket.Yearwords (I := I) f.W.stored f.regionSeed

variable (t : lyrics f I) (i : I)

abbrev sing (t : lyrics f I) (i : I) (X : f.B.N) : f.B.Arr X X :=
  playsAt (f.t.contract X) (t i)

lemma sing_wl (X Y : f.B.N) :
    f.B.A.wl X (sing t i Y) = sing t i (X ⊗ₒ Y) := by
  have k := f.W.pull_wl f.t.contract (playsAt (f.t.contract Y) (t i)) X
  rw [plays_wl,← plays_natural] at k
  exact (f.W.F.iso _).hom_isIso.cancel_left.mp k.symm

lemma sing_supports (X : f.B.N) : f.B.s.Supports f.regionSeed (sing t i X) := by
  intro m n h
  refine (f.W.pull_move f.t.contract (playsAt (f.t.contract X) (t i)) m).trans ?_
  refine Eq.trans (plays_supports _ _ h) ?_
  exact (f.W.pull_move f.t.contract (playsAt (f.t.contract X) (t i)) n).symm

abbrev song (t : lyrics f I) : Arch.Note (f.years I) where
  voice i := sing t i _
  supported i := sing_supports t i _


lemma sing_natural (X Y : f.B.N) (k : Mor X Y) :
    f.B.F.map k ≫ₐ sing t i Y = sing t i X ≫ₐ f.B.F.map k :=
  plays_natural _ _ _ (f.t.contract.map k)

lemma sing_sees (X : f.B.N) (P : Apron f.B.N) {k}
    (h : P.Sees f.B.A (sing t i X) k) :
    k = sing t i (P.plug X) := by
  unfold Apron.Sees at h
  rw [sing_wl, ← sing_natural] at h
  exact (f.B.F.iso _).hom_isIso.cancel_left.mp h.symm

variable [Rollout.Tools] [Serre.Available.{0}]

local notation "M" => Years.machine (f.years I) m

lemma sing_fire (p : (O).Token) :
    ((O).fol.stroke (chantEdge (song t)) p).fire i () = sing t i _ := by
  exact sing_sees t i _ _ (Rollout.sees_add (M) i _ _ _ _)

variable {e : Spool f U} [DG.Db.Law] {d : ℕ} {p : Plate d 0} (x : Mast e m F c p)

theorem Mast.choral : Choral x := by
  intro k
  have h : f.T.Bank f.regionSeed :=
    ((U.store_bank (fun _ => f.T) (fun _ => f.regionSeed)).mp e.shared.bank).exists.choose_spec
  obtain ⟨t,rfl⟩ := e.surj _ h (tUnit _) (tUnit _) k
  refine ⟨song t,fun j => ?_⟩
  refine Eq.trans ?_ (e.play _ (x.lens.wire j) t).symm
  exact (U.ranked (fun _ => f.W.C)).map_congr _ _ (fun i => sing_fire t i j.p)

theorem Mast.speaks :
    Spoken x.setup (Arch.chant (f.years I) U c F m) :=
  x.choral.spoken

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
