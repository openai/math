module

public import OAI.NumberTheory.Langlands.EN.Screen.Limit.GateTurn
public import OAI.NumberTheory.Langlands.EN.Stream
public import OAI.NumberTheory.Langlands.EN.Patchbay.PatchTracks

/-!
# Reading from a patchbay

Integration API (horizontal → passive → assembled).
With a Cable and Screens on source alphabets, package remaining
macro data, BT limit and limit Screen, into a Head. Read a horizontal
macro endomorphism at any fixed width multiplier (`Focus`, e.g. `.one`).
An assembled render gives a SplitBook on PC endomorphisms. On arrows
evaluating to the same thing on all paths, it agrees with the HC
reading by the constant embed `copyFlag`.

Used by P7 Hodge & Period throughout.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN.Patchbay

open BTProb _root_.Filter
open scoped _root_.Topology

variable {I : Type} {F : LabelFamily I} {s : ULScale I}

structure Focus (D w : I → PosReal) where
  factor : PosReal
  eqn : w = fun i => factor * D i

def Focus.one {D : I → PosReal} : Focus D D := ⟨1, funext fun _ => (one_mul _).symm⟩

def Focus.mul {D : I → PosReal} (u : PosReal) : Focus D (fun i => u * D i) := ⟨u, rfl⟩

structure Head (B : Patchbay F s) (A : B.C) (D : I → PosReal) {X : I → BTProb}
    (S : ∀ i, Screen (B.Gs i) (A.rep.seq i).lab (X i)) where
  Y : BTProb
  L : Limit F.U D X Y
  screen : Screen B.G A.rep.obj.lab Y
  guard : screen.Guard A.rep.obj
  compat : Screen.Limit B.L L S screen
  sm : SmoothingAPI.{0}

namespace Head

variable {B : Patchbay F s} {A : B.C} {D w : I → PosReal} {X : I → BTProb}
variable {S : ∀ i, Screen (B.Gs i) (A.rep.seq i).lab (X i)}
variable (H : B.Head A D S) (u : Focus D w)

local notation "Psv" => windows F.U X
local notation "win" => GradeSeq.win Psv w

lemma nonempty [F.U.CI] [HasLimits] [Screen.LimitTheory] (sm : SmoothingAPI.{0})
    (scale : ∀ i, s.D i = (D i).val)
    (h : ∀ i, (S i).Guard (A.rep.seq i)) :
    Nonempty (B.Head A D S) := by
  obtain ⟨Y, L⟩ := HasLimits.hasLimit F.U D X
  obtain ⟨L⟩ := L
  obtain ⟨T, g, c⟩ := Screen.LimitTheory.replica B.L L scale A.rep S h
  exact ⟨Y, L, T, g, c, sm⟩
def winFlag : Score2 (BTWin (0 : H.Y) u.factor) → (win).Flags := fun f =>
  Eq.mp (congrArg (fun w' => ((Psv).win w').Flags) u.eqn.symm) (H.L.winFlag _ f)

lemma isometry_winFlag : Isometry (H.winFlag u) := by
  rcases u with ⟨_, rfl⟩
  exact H.L.isometry_winFlag _

lemma winFlag_zero : H.winFlag u 0 = 0 := by
  rcases u with ⟨_, rfl⟩
  exact H.L.winFlag_zero _

variable [Env]
local notation "R" => Mor (B.tgt A) (B.tgt A)
local notation "pole" => B.S.poles A.tgt

def rays : SplitRay R H.Y :=
  (pole).map H.screen.view

lemma rays_valid : H.rays.Valid :=
  B.S.poles_view A.tgt H.guard

def data : SplitData R (win).Flags where
  pt a f := H.winFlag u (rayFlag 0 _ (H.rays.pt a f))
  rk := (pole).weight

lemma data_valid : (H.data u).Valid := by
  rcases u with ⟨v, rfl⟩
  exact H.L.flagData_valid H.sm v H.rays_valid

def book : SplitBook R (win).Flags :=
  (H.data_valid u).book

lemma book_pt (a f) :
    (H.book u).pt a f = H.winFlag u (rayFlag 0 _ (H.rays.pt a f)) :=
  (H.data_valid u).pt_book a f

lemma book_rk (f) : (H.book u).rk f = (pole).weight f := rfl

lemma vertical (a) {f : R} (hf : VReg f) :
    pairing ((Psv).vertical w) ((H.book u).pt a f) = 0 := by
  rw [book_pt]
  rcases u with ⟨v, rfl⟩
  exact H.L.vertical_flag H.sm v (H.rays_valid.isBTRay a hf)

lemma smth_ray (a) {f : R} (hf : VReg f) {t : ℝ} (ht : 0 ≤ t) :
    H.winFlag u (smth 0 _ (H.rays.pt a f t)) =
      coneAdd (dilate u.factor.val ((Psv).vertical w)) (dilate t ((H.book u).pt a f)) := by
  rw [book_pt]
  rcases u with ⟨v, rfl⟩
  exact H.L.smth_flag H.sm v (H.rays_valid.isBTRay a hf) ht

lemma rep_smth (a f) {xs t} (h : B.L.Rep xs ((pole).pt a f t)) :
    (win).Rep (fun i => dilate (D i).val⁻¹ (smth 0 (w i) ((S i).view (xs i))))
      (H.winFlag u (smth 0 _ (H.rays.pt a f t))) := by
  rcases u with ⟨v, rfl⟩
  exact H.L.rep_smth H.sm v
    (H.compat.strong h (B.S.poles_tight A.tgt H.guard a f t))

lemma cuts_push (key : ∀ i, (S i).Keys)
    {e : Lab.Gate A.rep.obj.lab A.rep.obj.lab}
    {g : ∀ i, Lab.Gate (A.rep.seq i).lab (A.rep.seq i).lab}
    (he : (F.lens.base _).Reps (F.lens.base _) e (fun i => g i))
    {a f f'} (hf : VReg f) (hf' : VReg f')
    (eqn : ∀ t : ℝ, 0 ≤ t → push e ((pole).pt a f t) = (pole).pt a f' t)
    {c} (hc : (win).Cuts c ((H.book u).pt a f)) :
    (win).Cuts (fun i t => (key i).win (g i) (w i) (c i t)) ((H.book u).pt a f') := by
  rw [book_pt] at hc ⊢
  rcases u with ⟨v, rfl⟩
  exact H.compat.cuts_push H.sm key v he (H.rays_valid.isBTRay a hf)
    (H.rays_valid.isBTRay a hf') eqn hc

variable [F.U.CI] [CutRepAPI]

lemma rep (a) {f : R} (hf : VReg f)
    (x : ∀ i, ℝ → State (B.Gs i) (A.rep.seq i).lab)
    (hx : ∀ᶠ i in F.U.f, IsBTRay 0 (fun t => (S i).view (x i t)))
    (hr : ∀ t : ℝ, 0 ≤ t → B.L.Rep (fun i => x i (t * (D i).val)) ((pole).pt a f t)) :
    (win).Rep (fun i => rayFlag 0 (w i) (fun t => (S i).view (x i t)))
      ((H.book u).pt a f) := by
  rw [book_pt]
  rcases u with ⟨v, rfl⟩
  refine H.L.rep_flag H.sm v (H.rays_valid.isBTRay a hf) hx (fun t ht => ?_)
  exact H.compat.strong (hr t ht) (B.S.poles_tight _ H.guard ..)

/-! ## Assembled book -/

variable [UltraResults] [SortTheorem]

lemma internal {M : I → Type} (a)
    {f : Mor (B.port M A) (B.port M A)} (hf : VReg f) :
    (win).Internal (fun p => (H.book u).pt a ((B.path M p).map f)) := by
  simp only [book_pt]
  rcases u with ⟨v, rfl⟩
  refine H.L.internal_flag H.sm v (fun p => H.rays_valid.isBTRay a
    (hf.map ((B.path M p).endHom _))) (fun t _ => ?_)
  exact H.compat.tracks_poles _ _ _ H.guard f a t

variable {Q : Batch.{0,0} F.U} {Z : GradeSeq.{0,0} F.U}
variable {ι : (windows F.U X).Hom Z} (P : GradeSeq.Patch ι Q)
local notation "M" => fun i => (Q.shares i : Type)
local notation "R₁" => Mor (B.port (M) A) (B.port (M) A)

def render : SplitBook R₁ (Z.win w).Flags :=
  (P.renderData_valid (w := w)
    (fun p => (H.book u).data_valid.pre ((B.path _ p).endHom (B.port _ A)))
    (fun a _ hf => H.internal u a hf)).book

lemma render_pt (a f) :
    (H.render u P).pt a f = P.render w (fun p => (H.book u).pt a ((B.path _ p).map f)) := by
  cases a <;> rfl

lemma render_rk (f) :
    (H.render u P).rk f = P.observe w (fun p => (H.book u).rk ((B.path _ p).map f)) := rfl

lemma vertical_render (a) {f} (hf : VReg f) :
    pairing (Z.vertical w) ((H.render u P).pt a f) = 0 := by
  rw [render_pt]
  exact P.vertical_render (H.internal u a hf) fun p =>
    H.vertical u a (hf.map ((B.path _ p).endHom _))

lemma render_plain (a) {f : R₁} {g : R} (hg : ∀ p, (B.path _ p).map f = g) :
    (H.render u P).pt a f = ι.copyFlag w ((H.book u).pt a g) := by
  rw [render_pt]
  simp only [hg, P.render_const]

lemma render_plain_rk {f : R₁} {g : R} (hg : ∀ p, (B.path _ p).map f = g) :
    (H.render u P).rk f = (H.book u).rk g := by
  rw [render_rk]
  simp only [hg, P.observe_const]

end Head

end OAI.NumberTheory.Langlands.EN.Patchbay
