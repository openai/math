module

public import OAI.NumberTheory.Langlands.EN.GridActor
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Run.Film
public import OAI.NumberTheory.Langlands.Cabinet
public import OAI.NumberTheory.Langlands.Well
public import OAI.NumberTheory.Langlands.EN.Patchbay.Head

/-! # Width stations

For W/E conflict over a Run, abstracting from arithmetic.

* `Crew`: width-independent data. Cabinets, active and passive systems,
  markers and layouts.
* `Crew.Station`: at width sequence `w`, choose Tank (macro socket, horizontal),
  Head (macro passive Gaussian screen + passage to passive flags),
  and patches to assemble into active flags.
* Matrix actors: `C.mic` micro; `S.actor` macro; `S.cast` marker.
  Ring coefficients `S.R₀`, `S.R` for scalar horizontal endomorphisms and
  marker families.

Further modules: the station gives a Board.
-/

@[expose] public section
noncomputable section

lemma OAI.NumberTheory.Langlands.SplitBook.precomp_pt {R T F S : Type*} [NonUnitalRing R] [NonUnitalRing T]
    [FunLike F T R] [NonUnitalRingHomClass F T R] [Dist S] [Zero S]
    (P : SplitBook R S) (f : F) (a x) :
    (P.precomp f).pt a x = P.pt a (f x) := by cases a <;> rfl

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

open EN Sight _root_.Filter
open scoped Ac _root_.Topology

variable [Env] {p : ℕ} [Fact p.Prime]

instance (k : ℕ) : PPow p (ReelDigit p k) :=
  PPow.of_injective (reelMod : ReelDigit p k ≃+* _).toAddMonoidHom reelMod.injective

structure Crew (B : Blocks p) (t : Run) (J : ℕ) where
  ε : ℕ → ℝ
  small : Tendsto ε t.u.f (𝓝 0)
  skins (n) : B.Skins (t.s n) (ε n)
  energy : ℕ → PosReal
  cab (n) : Cabinet (B.Tape (t.s n) J) p ((t.s n).rate p)
  active : GradeSeq.{0,0} t.u
  plain : (BTProb.windows t.u (fun n => (cab n).X)).Hom active
  batch : Batch.{0,0} t.u
  label : ∀ n, batch.shares n → AbsGal ℚ
  L : Type
  [layouts : Nonempty L]
  shift : L → ℕ → AbsGal ℚ

namespace Crew

attribute [instance] layouts

variable {B : Blocks p} {t : Run} {J : ℕ} (C : Crew B t J)

abbrev passive := BTProb.windows t.u (fun n => (C.cab n).X)

abbrev M (n : ℕ) : Type := C.batch.shares n

@[implicit_reducible] def reel : Reel :=
  ⟨C.M, C.label, C.L, C.shift⟩

abbrev level (n) := WChip.start p (C.energy n)

@[implicit_reducible] def well : Well (t.film p) p C.energy where
  geo n := (C.cab n).G
  rates n A := by rw [(C.cab n).rate, mul_comm]; exact (div_eq_mul_inv ..).symm
  chip n := (C.cab n).chip (C.level n)

abbrev socket (n) := (C.cab n).G.socket

abbrev coeff (n) := (C.socket n).cell (t.UnitCell p n)

abbrev Co (n) := Mor (C.coeff n) (C.coeff n)

def ink (n) : AinfC p →+* C.Co n :=
  (C.well.chip n).act _

section

variable (I : Type) [Fintype I]

abbrev array (n) := (C.socket n).cell (t.Grid p I n)

def mic [DecidableEq I] (n) :
    Matrix I I (C.Co n) ≃+* Mor (C.array I n) (C.array I n) :=
  ((C.socket n).grid _ _).actor

end

abbrev Deck := C.L → GradeSeq.Patch C.plain C.batch

structure Station (w : ℕ → PosReal) where
  tank : C.well.Tank w
  head : tank.patchbay.Head (tank.patchbay.cable (t.gridLab p (B.Ax J))) w
    (fun n => (C.cab n).screen)
  patch : C.Deck

namespace Station

variable {C} {w : ℕ → PosReal} (S : C.Station w)

abbrev bay := S.tank.patchbay

abbrev scalar := S.bay.cable (t.unitLab p)

variable (I : Type) [Fintype I]

abbrev grid := S.bay.cable (t.gridLab p I)

abbrev page := S.grid (B.Ax J)

abbrev R₀ := Mor (S.bay.tgt S.scalar) (S.bay.tgt S.scalar)

variable [DecidableEq I] [PatchTheorem]

def gridOn : BiproData.On (fun _ : I => S.bay.tgt S.scalar) (S.bay.tgt (S.grid I)) :=
  S.bay.liftOn _ _ (fun n => (C.socket n).grid _ _)

def actor : Matrix I I S.R₀ ≃+* Mor (S.bay.tgt (S.grid I)) (S.bay.tgt (S.grid I)) :=
  (S.gridOn I).actor

lemma actor_lift (a : ∀ n, Matrix I I (C.Co n)) {m}
    (h : ∀ j i, S.bay.lift S.scalar S.scalar (fun n => a n j i) = m j i) :
    S.actor I m = S.bay.lift (S.grid I) (S.grid I) (fun n => C.mic I n (a n)) :=
  S.bay.liftOn_actor S.scalar (S.grid I) (fun n => (C.socket n).grid (t.UnitCell p n) I)
    (m := m) a h

def dab : (ℕ → AinfC p) →+* S.R₀ :=
  (S.bay.liftEnd S.scalar).comp (RingHom.pi fun n => (C.ink n).comp (Pi.evalRingHom _ n))

lemma dab_apply (a) :
    S.dab a = S.bay.lift S.scalar S.scalar (fun n => C.ink n (a n)) := rfl

lemma dab_congr {a b} (h : ∀ᶠ n in t.u.f, a n = b n) : S.dab a = S.dab b := by
  rw [dab_apply, dab_apply]
  exact S.bay.lift_congr _ _ (h.mono fun n hn => congrArg _ hn)

variable [SortTheorem] [UltraResults]

abbrev R := Mor (S.bay.port C.M S.scalar) (S.bay.port C.M S.scalar)

def embed : S.R₀ →+* S.R := (S.bay.const C.M).endHom _

def path (e : C.batch.Path) : S.R →+* S.R₀ := (S.bay.path C.M e).endHom _

omit [PatchTheorem] in
lemma path_embed (e x) : S.path e (S.embed x) = x :=
  S.bay.path_map_const C.M e x

omit [PatchTheorem] in
lemma extR {x y} (h : ∀ e, S.path e x = S.path e y) : x = y :=
  S.bay.path_ext C.M h

def paint : C.reel.Series (AinfC p) →+* S.R :=
  (S.bay.loadEnd C.M S.scalar).comp (RingHom.pi fun n =>
    (RingHom.pi fun m => (C.ink n).comp (Pi.evalRingHom _ m)).comp (Pi.evalRingHom _ n))

lemma paint_apply (a) :
    S.paint a = S.bay.load C.M S.scalar S.scalar (fun n m => C.ink n (a n m)) := rfl

lemma path_paint (e a) : S.path e (S.paint a) = S.dab (fun n => a n (e n)) := by
  rw [paint_apply, dab_apply]
  exact S.bay.path_load C.M S.scalar S.scalar e (fun n m => C.ink n (a n m))

lemma paint_congr {a b} (h : ∀ᶠ n in t.u.f, a n = b n) : S.paint a = S.paint b := by
  apply S.extR
  intro e
  rw [path_paint, path_paint]
  exact S.dab_congr (h.mono fun n hn => congrFun hn _)

lemma paint_const (a : ℕ → AinfC p) : S.paint (fun n _ => a n) = S.embed (S.dab a) := by
  apply S.extR
  intro e
  rw [path_paint, path_embed]


def cast : Matrix I I S.R ≃+* Mor (S.bay.port C.M (S.grid I)) (S.bay.port C.M (S.grid I)) :=
  ((S.gridOn I).conduct (S.bay.const C.M)).actor

lemma cast_embed (m) :
    S.cast I (m.map S.embed) = (S.bay.const C.M).map (S.actor I m) :=
  (S.gridOn I).conduct_actor (S.bay.const C.M) m

lemma path_cast (e m) :
    (S.bay.path C.M e).map (S.cast I m) = S.actor I (m.map (S.path e)) :=
  S.bay.actor_path C.M S.scalar (S.grid I) (S.gridOn I) e m

end Station

namespace Station

variable {C} {w : ℕ → PosReal} (S : C.Station w) [PatchTheorem]

def book : SplitBook (B.Sq J S.R₀) (C.passive.win w).Flags :=
  (S.head.book .one).precomp (S.actor (B.Ax J))

lemma book_pt (a f) :
    S.book.pt a f = (S.head.book .one).pt a (S.actor _ f) :=
  (S.head.book .one).precomp_pt (S.actor _) a f

lemma book_rk (f) :
    S.book.rk f = (S.head.book .one).rk (S.actor _ f) := rfl

variable [SortTheorem] [UltraResults] [CutRepAPI]

def read (l : C.L) : SplitBook (B.Sq J S.R) (C.active.win w).Flags :=
  (S.head.render .one (S.patch l)).precomp (S.cast (B.Ax J))

lemma read_pt (l a f) :
    (S.read l).pt a f =
      (S.patch l).render w (fun e => S.book.pt a (f.map (S.path e))) := by
  rw [read, SplitBook.precomp_pt, Patchbay.Head.render_pt]
  apply congrArg
  funext e
  rw [S.book_pt, S.path_cast]

lemma read_rk (l f) :
    (S.read l).rk f =
      (S.patch l).observe w (fun e => S.book.rk (f.map (S.path e))) := by
  rw [read, SplitBook.precomp_rk, Patchbay.Head.render_rk]
  apply congrArg
  funext e
  rw [S.book_rk, S.path_cast]

lemma internal (a) {f : B.Sq J S.R} (hf : VReg f) :
    (C.passive.win w).Internal (fun e => S.book.pt a (f.map (S.path e))) := by
  simp_rw [S.book_pt, ← S.path_cast]
  exact S.head.internal .one a (hf.map (S.cast _))

lemma read_plain (l a) {f : B.Sq J S.R} {g} (h : ∀ e, f.map (S.path e) = g) :
    (S.read l).pt a f = C.plain.copyFlag w (S.book.pt a g) := by
  simp_rw [S.read_pt, h, GradeSeq.Patch.render_const]

lemma read_plain_rk (l) {f : B.Sq J S.R} {g} (h : ∀ e, f.map (S.path e) = g) :
    (S.read l).rk f = S.book.rk g := by
  simp_rw [S.read_rk, h, GradeSeq.Patch.observe_const]

end Station

namespace Station

variable {C} {w : ℕ → PosReal} (S : C.Station w)
variable [SortTheorem] [UltraResults]

def plain : Subring S.R := S.embed.range

lemma embed_mem (x) : S.embed x ∈ S.plain := ⟨x, rfl⟩

lemma path_plain {x} (h : x ∈ S.plain) (e e') : S.path e x = S.path e' x := by
  obtain ⟨y, rfl⟩ := h
  rw [path_embed, path_embed]

lemma path_plain_matrix {I J : Type} {m : Matrix I J S.R}
    (h : ∀ j i, m j i ∈ S.plain) (e e') :
    m.map (S.path e) = m.map (S.path e') := by
  ext j i
  exact S.path_plain (h j i) e e'

variable [PatchTheorem] [CutRepAPI]

lemma read_change (l l' a) {f : B.Sq J S.R} (h : ∀ j i, f j i ∈ S.plain) :
    (S.read l).pt a f = (S.read l').pt a f := by
  have eqn := fun e => S.path_plain_matrix h e (Classical.ofNonempty)
  rw [S.read_plain l a eqn, S.read_plain l' a eqn]

end Station

end Crew

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

