module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Flight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Echo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Algebra
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Triangle
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Torsion under analytic graph cancellation

A `Flight` over Banach lanes first stabilizes by identity pairs, then
cancels the pairs spanned by graph heads and their differentials.
A ghost change of coordinates (Fast deviation, log determinant zero)
displays this as removal of a reference pair in the new coordinates
(the reduced differential on the quotient).

`Flight.motion`: if the auxiliary graph pivot has determinant one,
then graph reduction does not change torsion.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P4.Graph

open P3.Paired

/-! ## The algebraic change of coordinates -/

variable {C : Type*} [Category* C] [Preadditive C]
  {I : Type*} [AddCommGroup I] [One I] {D N S : I → C}

def oldNew (s : Sums S) (i : I) :
    SumFrame (S i) (S (i+1)) (s (i+1)).pt where
  inl := echo s i
  inr := (s _).inr
  fst := πecho s i
  snd := (s _).snd
  inl_fst := echo_πecho s i
  inl_snd := echo_snd s i
  inr_fst := inr_πecho s i
  inr_snd := (s _).inr_snd
  total := echo_total s i

/-- The cancellation stage of a graph reduction. -/
structure Gate (D N S : I → C) where
  both : ∀ i, SumFrame (D i) (N i) (S i)
  dn : ∀ i, D i ⟶ N i
  nd : ∀ i, N i ⟶ D i
  A : ∀ i, D i ≅ D i

namespace Gate

variable (g : Gate D N S) (x : Blocks S) (s : Sums S)

def H (i : I) : SumFrame (D i) (N i) (S i) :=
  ((g.both i).swap.shear (g.dn i)).swap

def E (i : I) : SumFrame (D i) (N i) (S i) :=
  (g.both i).shear (g.nd i)

def OK : Prop := ∀ i, (g.H i).inl ≫ x.p i ≫ (g.E i).fst = (g.A i).hom

def schur : Schur S N := ⟨fun i => .ofFrame (g.H i) (g.E i) (g.A i)⟩

lemma fits (h : g.OK x) : g.schur.Fits x :=
  fun i => LaneCut.ofFrame_fit _ _ _ _ (h i)

def tail (i) := (g.H i).inl ≫ x.p i ≫ (g.E i).snd

def liftH (i) := (g.both i).bin.mat (g.both i).bin (𝟙 _) 0 (g.dn i) (𝟙 _)

def liftE (i) :=
  (g.both i).bin.mat (g.both i).bin (g.A i).hom 0 (g.tail x i) (𝟙 _) ≫
  (g.both i).bin.mat (g.both i).bin (𝟙 _) (g.nd i) 0 (𝟙 _)

def tilt (i) := (g.both i).fst ≫ (g.H i).inl ≫ x.c i

def liftDisplay (i) : (s (i+1)).pt ⟶ (s (i+1)).pt :=
  (oldNew s i).bin.mat (oldNew s i).bin (g.liftE x i) 0 (g.tilt x i) (g.liftH (i+1))

def setAtNext {Z : I → Sort*} (f : ∀ i, Z (i+1)) (j) : Z j :=
  cast (congrArg Z (sub_add_cancel j 1)) (f (j-1))

private lemma set_next {Z : I → Sort*} (f : ∀ i, Z (i+1)) (i) :
    setAtNext f (i+1) = f i := by
  have e (j) (h : j = i) : cast (congrArg Z (congrArg (· + 1) h)) (f j) = f i := by cases h; rfl
  exact e _ (add_sub_cancel_right ..)

def wire : ∀ i, (s i).pt ⟶ (s i).pt :=
  setAtNext (g.liftDisplay x s)

lemma wire_next (i) : g.wire x s (i+1) = g.liftDisplay x s i :=
  set_next (Z := fun i => (s i).pt ⟶ (s i).pt) _ i

instance (i) : IsIso (g.liftH i) :=
  BinSum.isIso_mat_lower ..

instance (i) : IsIso (g.liftE x i) :=
  let b := (g.both i).bin
  have := b.isIso_mat_lower b (g.A i).hom (g.tail x i) (𝟙 _)
  have := b.isIso_mat_upper b (𝟙 _) (g.nd i) (𝟙 _)
  by unfold liftE; infer_instance

private lemma next_case {m : I → Prop} (w : ∀ i, m (i+1)) (j : I) : m j :=
  sub_add_cancel j 1 ▸ w (j-1)

instance (i) : IsIso (g.wire x s i) := by
  induction i using next_case
  rw [wire_next]
  exact BinSum.isIso_mat_lower ..

omit [AddCommGroup I] [One I] in
lemma liftH_D (i) : (g.both i).inl ≫ g.liftH i = (g.H i).inl := by
  change _ = (g.both i).inl + g.dn i ≫ (g.both i).inr
  apply (g.both i).hom_ext <;> simp [liftH]

omit [AddCommGroup I] [One I] in
lemma liftH_N (i) : (g.both i).inr ≫ g.liftH i = (g.H i).inr := by
  change _ = (g.both i).inr
  apply (g.both i).hom_ext <;> simp [liftH]

lemma liftE_N (i) : (g.both i).inr ≫ g.liftE x i = (g.E i).inr := by
  change _ = (g.both i).inr + g.nd i ≫ (g.both i).inl
  apply (g.both i).hom_ext <;> simp [liftE, BinSum.mat_mat]

lemma liftE_D (h : g.OK x) (i) : (g.both i).inl ≫ g.liftE x i = (g.H i).inl ≫ x.p i := by
  apply (g.E i).hom_ext
  · rw [Category.assoc, Category.assoc, h i]
    change _ ≫ _ ≫ ((g.both i).fst - (g.both i).snd ≫ g.nd i) = _
    simp [liftE, BinSum.mat_mat]
  · change _ ≫ (g.both i).snd = _ ≫ (g.E i).snd
    simp [liftE, BinSum.mat_mat, tail]

lemma wire_inr (i) : (s i).inr ≫ g.wire x s i = g.liftH i ≫ (s i).inr := by
  induction i using next_case with
  | w i =>
    rw [wire_next]
    change (oldNew s i).inr ≫ _ = _ ≫ (oldNew s i).inr
    apply (oldNew s i).hom_ext <;> simp [liftDisplay]

lemma wire_echo_fst (i) :
    echo s i ≫ g.wire x s (i+1) ≫ πecho s i = g.liftE x i := by
  rw [wire_next]
  change (oldNew s i).inl ≫ _ ≫ (oldNew s i).fst = _
  simp [liftDisplay]

lemma wire_echo_snd (i) :
    echo s i ≫ g.wire x s (i+1) ≫ (s (i+1)).snd = g.tilt x i := by
  rw [wire_next]
  change (oldNew s i).inl ≫ _ ≫ (oldNew s i).snd = _
  simp [liftDisplay]

@[reassoc]
lemma wire_hd (i) : (g.both i).inl ≫ (s i).inr ≫ g.wire x s i =
    (g.H i).inl ≫ (s i).inr := by
  rw [wire_inr, ← Category.assoc, liftH_D]

@[reassoc]
lemma wire_hn (i) : (g.both i).inr ≫ (s i).inr ≫ g.wire x s i =
    (g.H i).inr ≫ (s i).inr := by
  rw [wire_inr, ← Category.assoc, liftH_N]

@[reassoc]
lemma wire_en (i) : (g.both i).inr ≫ echo s i ≫ g.wire x s (i+1) =
    (g.E i).inr ≫ echo s i := by
  apply echo_ext s
  · simp [wire_echo_fst, liftE_N]
  · simp [wire_echo_snd, tilt]

@[reassoc]
lemma wire_ed (h : g.OK x) (i) : (g.both i).inl ≫ echo s i ≫ g.wire x s (i+1) =
    (g.H i).inl ≫ (s i).inr ≫ x.d s i := by
  apply echo_ext s
  · simp [wire_echo_fst, g.liftE_D x h, Blocks.inr_d_πecho]
  · simp [wire_echo_snd, tilt, Blocks.inr_d_snd]

/-- New differential in the displayed coordinates. -/
def screen : Blocks S :=
  .ofD s (fun i => g.wire x s i ≫ x.d s i ≫ inv (g.wire x s (i+1)))

lemma screen_isDiff (hx : IsDiff x) : IsDiff (g.screen x s) :=
  Blocks.isDiff_ofD _ _ (fun i => by simp [hx.d_sq_assoc])

@[reassoc]
lemma slide (i) :
    (g.screen x s).d s i ≫ g.wire x s (i+1) =
      g.wire x s i ≫ x.d s i := by
  simp [screen]

@[reassoc]
lemma screen_HD (h : g.OK x) (i) :
    (g.both i).inl ≫ (s i).inr ≫ (g.screen x s).d s i =
      (g.both i).inl ≫ echo s i := by
  rw [← cancel_mono (g.wire x s _)]
  simp only [Category.assoc, slide, wire_hd_assoc, g.wire_ed x s h]

@[reassoc]
lemma screen_ED (h : g.OK x) (hx : IsDiff x) (i) :
    (g.both i).inl ≫ echo s i ≫ (g.screen x s).d s (i+1) = 0 := by
  rw [← Category.assoc, ← g.screen_HD x s h]
  simp [ (g.screen_isDiff x s hx).d_sq ]

lemma left (h : g.OK x) (hx : IsDiff x) :
    Inter (.basic D) (g.screen x s) (fun i => (g.both i).inl) := by
  constructor <;> intro i
  · rw [← Blocks.echo_d_πecho s]
    simp [g.screen_ED_assoc x s h hx]
  · rw [← Blocks.echo_d_snd s]
    simp [g.screen_ED_assoc x s h hx]
  · rw [← Blocks.inr_d_snd s]
    simp [g.screen_HD_assoc x s h]
  · rw [← Blocks.inr_d_πecho s]
    simp [g.screen_HD_assoc x s h]

variable (n : Sums N) (h : g.OK x) (hx : IsDiff x)

abbrev bounce :=
  g.schur.retract x s n hx (g.fits x h)

lemma null_q (i) :
    g.schur.h s i ≫ (g.bounce x s n h hx).q i = 0 :=
  (g.schur.cuts x s n hx (g.fits x h)).hq i

lemma in_q (i) :
    (g.H i).inl ≫ (s i).inr ≫ (g.bounce x s n h hx).q i = 0 := by
  have e : g.schur.h s i = πecho s i ≫ (g.E i).fst ≫ (g.A i).inv ≫
      (g.H i).inl ≫ (s i).inr := by
    simp [Schur.h, schur, LaneCut.ofFrame, πecho]
  have z := ((g.A i).hom ≫ (g.E i).inl ≫ echo s i) ≫= g.null_q x s n h hx i
  simpa [e] using z

lemma head_q (i) :
    (g.H i).inr ≫ (s i).inr ≫ (g.bounce x s n h hx).q i = (n i).inr := by
  have z := (n i).inr ≫= g.schur.e_q x s n hx (g.fits x h) i
  rw [Category.comp_id, Schur.e, BinSum.inr_map_assoc] at z
  exact z

lemma echo_q (i) :
    (g.E i).inr ≫ echo s i ≫ (g.bounce x s n h hx).q (i+1) = echo n i := by
  have z := echo n i ≫= g.schur.e_q x s n hx (g.fits x h) (i+1)
  rw [Category.comp_id, Schur.e, echo, Category.assoc, BinSum.inl_map_assoc,
    shift_cast_assoc (fun i => (g.schur.lane i).eEcho) (add_sub_cancel_right i 1).symm] at z
  simp only [echo, Category.assoc]
  exact z

lemma wire_q (j) :
    (s j).map (n j) (g.both (j-1)).snd (g.both j).snd =
      g.wire x s j ≫ (g.bounce x s n h hx).q j := by
  induction j using next_case with
  | w i =>
    apply echo_ext' s
    · rw [echo_map s n (fun j => (g.both j).snd)]
      apply (g.both i).hom_ext'
      · rw [g.wire_ed_assoc x s h, (g.bounce x s n h hx).commute_q]
        rw [← Category.assoc _ _ ((g.schur.out x).d n i),
          ← Category.assoc _ _ ((g.schur.out x).d n i), in_q]
        simp
      · simp [wire_en_assoc, echo_q]
    · rw [BinSum.inr_map]
      apply (g.both _).hom_ext'
      · simp [wire_hd_assoc, in_q]
      · simp [wire_hn_assoc, head_q]

include n h hx in
lemma right : Inter (g.screen x s) (g.schur.out x) (fun i => (g.both i).snd) := by
  rw [inter_iff _ _ _ s n]
  intro i
  rw [g.wire_q x s n h hx, g.wire_q x s n h hx, Category.assoc, slide_assoc,
    (g.bounce x s n h hx).commute_q]

end Gate
end BSD.P4.Graph

/-! ## Dyadic application -/

namespace BSD.P4.Graph

open P3 Vol Dyad Paired

variable {P : Probe} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]

/-- A perturbation of the identity with no volume effect. -/
structure Ghost {A : Ban 𝕜 P} (f : A ⟶ A) : Prop where
  iso : IsIso f
  fast : Fast (f - 𝟙 _)
  zero : L f = 0

namespace Ghost

variable {A B : Ban 𝕜 P} {f g : A ⟶ A} {d : B ⟶ B}

lemma id (A : Ban 𝕜 P) : Ghost (𝟙 A) :=
  ⟨inferInstance, Fast.refl _, L_id _⟩

lemma comp (hf : Ghost f) (hg : Ghost g) : Ghost (f ≫ g) :=
  letI := hf.iso; letI := hg.iso
  ⟨inferInstance, hf.fast.comp_sub_id hg.fast,
    by rw [L_comp hf.fast hg.fast, hf.zero, hg.zero, add_zero]⟩

lemma lower {c : A ⟶ B} (s : BinSum A B)
    (hf : Ghost f) (hd : Ghost d) (hc : Fast c) :
    Ghost (s.mat s f 0 c d) :=
  letI := hf.iso; letI := hd.iso
  let h := (fast_mat_sub_id_iff s).mpr ⟨hf.fast,Fast.zero,hc,hd.fast⟩
  ⟨s.isIso_mat_lower .., h, by rw [L_mat_lower _ _ _ _ h, hf.zero, hd.zero, add_zero]⟩

lemma upper {c : B ⟶ A} (s : BinSum A B)
    (hf : Ghost f) (hd : Ghost d) (hc : Fast c) :
    Ghost (s.mat s f c 0 d) :=
  letI := hf.iso; letI := hd.iso
  let h := (fast_mat_sub_id_iff s).mpr ⟨hf.fast,hc,Fast.zero,hd.fast⟩
  ⟨s.isIso_mat_upper .., h, by rw [L_mat_upper _ _ _ _ h, hf.zero, hd.zero, add_zero]⟩

end Ghost

local notation "Plane" => Pair (Ban 𝕜 P) (ZMod 2)

/-- Acyclic with the given torsion. -/
def Volume (X : Plane) (c : ℝ) : Prop :=
  Acyclic X ∧ τ X = c

variable {X Y Z : Pair (Ban 𝕜 P) (ZMod 2)} {c : ℝ} {D S N : ZMod 2 → Ban 𝕜 P}

lemma Volume.acyclic (h : Volume X c) : Acyclic X := h.1

lemma volume_iso (e : X ≅ Y) : Volume X c ↔ Volume Y c :=
  and_congr (acyclic_iso e) (by rw [τ_iso e])

lemma volume_reference (D : ZMod 2 → Ban 𝕜 P) : Volume (reference D) 0 :=
  ⟨acyclic_reference _, τ_reference _⟩

section
variable (f : ∀ i, SumFrame (X.R i) (Z.R i) (Y.R i))
  (l : Inter X.blocks Y.blocks (fun i => (f i).inl))
  (r : Inter Y.blocks Z.blocks (fun i => (f i).snd))
  (y : FastPair Y)
include l r y

lemma volume_iff_quot {a : ℝ} (h : Volume X a) :
    Volume Y c ↔ Volume Z (c - a) := by
  constructor
  · intro k
    have hz : Acyclic Z := (acyclic_triangular_iff f l r k.1).mp h.1
    exact ⟨hz, by rw [← k.2, ← h.2, τ_triangular f l r y h.1 hz]; abel⟩
  · intro k
    exact ⟨acyclic_triangular f l r h.1 k.1,
      by rw [τ_triangular f l r y h.1 k.1, k.2, h.2]; abel⟩

lemma volume_iff_sub {a : ℝ} (h : Volume Z a) :
    Volume Y c ↔ Volume X (c - a) := by
  constructor
  · intro k
    have hx : Acyclic X := (acyclic_triangular_iff f l r k.1).mpr h.1
    exact ⟨hx, by rw [← k.2, ← h.2, τ_triangular f l r y hx h.1]; abel⟩
  · intro k
    exact ⟨acyclic_triangular f l r k.1 h.1,
      by rw [τ_triangular f l r y k.1 h.1, k.2, h.2]; abel⟩

end

abbrev pairOf (x : Blocks S) (hx : IsDiff x) : Plane := ⟨_, x, hx⟩

lemma volume_change {x y : Blocks S} {hx : IsDiff x} {hy : IsDiff y}
    (s : Sums S) (u : ∀ i, (s i).pt ⟶ (s i).pt)
    (hu : ∀ i, Ghost (u i))
    (e : ∀ i, u i ≫ y.d s i = x.d s i ≫ u (i+1))
    (h : FastPair (pairOf x hx)) :
    Volume (pairOf x hx) c ↔ Volume (pairOf y hy) c := by
  have a : Acyclic (pairOf x hx) ↔ Acyclic (pairOf y hy) :=
    acyclic_coord u (fun i => (hu i).iso) e
  rw [Volume, Volume, ← a]
  refine and_congr_right (fun k => ?_)
  have w := τ_change (hy := hy) s u (fun i => (hu i).iso) (fun i => (hu i).fast) e h k
  rw [(hu 0).zero, (hu 1).zero, sub_zero, sub_eq_zero] at w
  exact iff_of_eq (congrArg (· = c) w.symm)

namespace Gate

variable (g : Gate D N S) {x : Blocks S} (s : Sums S)

lemma wire_ghost {hx : IsDiff x} (h : FastPair (pairOf x hx))
    (n : ∀ i, (N i).Finite) (a : ∀ i, Ghost (g.A i).hom)
    (i) : Ghost (g.wire x s i) := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨_, (sub_add_cancel i 1).symm⟩
  rw [wire_next]
  exact Ghost.lower _
    (.comp (.lower _ (a _) (.id _) (.finite_target (n _)))
      (.upper _ (.id _) (.id _) (.finite_source (n _))))
    (.lower _ (.id _) (.id _) (.finite_target (n _)))
    (((h.c j).comp_left _).comp_left _)
lemma motion (r : Sums N) (hx : IsDiff x) (h : FastPair (pairOf x hx))
    (n : ∀ i, (N i).Finite) (a : ∀ i, Ghost (g.A i).hom) (ok : g.OK x) :
    Volume (pairOf x hx) c ↔
    Volume (pairOf (g.schur.out x) (g.schur.isDiff x s r hx (g.fits x ok))) c := by
  let y := pairOf (g.screen x s) (g.screen_isDiff x s hx)
  have slide := fun i => (g.slide x s i).symm
  have ghost := g.wire_ghost s h n a
  have fy : FastPair y :=
    (fastPair_coord s _ (fun i => (ghost i).fast) slide).mpr h
  have change : Volume y c ↔ Volume (pairOf x hx) c :=
    volume_change s _ ghost slide fy
  rw [← change, volume_iff_quot (Z := pairOf _ (g.schur.isDiff x s r hx (g.fits x ok)))
    g.both (g.left x s ok hx)
    (g.right x s r ok hx) fy (volume_reference _), sub_zero]

end Gate

namespace Flight

variable {R : ZMod 2 → Ban 𝕜 P} (G : Flight R S N) (x : Blocks R)

@[instance_reducible]
def gate : Gate G.D N S :=
  ⟨G.both,G.lower,G.upper,G.A⟩

omit [P.Saturated] in
lemma gate_ok (f : G.Fits x) : G.gate.OK (G.stable x) :=
  G.pivot x f

omit [P.Saturated] in
lemma gate_out : G.gate.schur.out (G.stable x) = G.red x := rfl

omit [P.Saturated] in
lemma stable_right : Inter (G.stable x) (.basic _) (fun i => (G.plus i).snd) := by
  constructor <;> simp [stable]

lemma stable_fast (hx : IsDiff x) (h : FastPair (pairOf x hx)) :
    FastPair (pairOf _ (G.stable_isDiff x hx)) :=
  fastPair_iff.mpr (fun i =>
    ⟨(fast_mat_iff _ _).mpr ⟨h.a i, .zero, .zero, .zero⟩,
     (fast_mat_iff _ _).mpr ⟨h.b i, .zero, .zero, .zero⟩,
     (fast_mat_iff _ _).mpr ⟨h.c i, .zero, .zero, .zero⟩,
     (fast_mat_sub_id_iff _).mpr ⟨h.p i, .zero, .zero, Fast.refl _⟩⟩)

/-- Analytic graph cancellation. -/
theorem motion (s : Sums S) (r : Sums N)
    (hx : IsDiff x) (f : G.Fits x) (h : FastPair (pairOf x hx))
    (n : ∀ i, (N i).Finite) (a : ∀ i, Ghost (G.A i).hom) :
    Volume (pairOf x hx) c ↔ Volume (pairOf _ (G.isDiff x s r hx f)) c := by
  have fy := G.stable_fast x hx h
  have u := volume_iff_sub (X := pairOf x hx) (c := c) G.plus (G.stable_inl x)
    (G.stable_right x) fy (volume_reference _)
  rw [sub_zero] at u
  exact u.symm.trans (G.gate.motion s r _ fy n a (G.gate_ok x f))

end Flight
end BSD.P4.Graph

/-! ## Sheared triangularity -/

namespace BSD.P4.Graph

open P3 Vol Dyad Paired

section
variable {C : Type*} [Category* C] [Preadditive C]
  {I : Type*} [AddCommGroup I] [One I] {D F X : I → C}
  (f : ∀ i, SumFrame (D i) (F i) (X i))
  (r : Sums D) (t : Sums F) (s : Sums X)

/-- A decomposition of lanes induces one of slots. -/
def chair (i) : SumFrame (r i).pt (t i).pt (s i).pt :=
  { (s i).fixed.interchange (f _) (f _) (r i).fixed (t i).fixed with
    fst := (s i).map (r i) (f _).fst (f _).fst
    snd := (s i).map (t i) (f _).snd (f _).snd
    inl := (r i).map (s i) (f _).inl (f _).inl
    inr := (t i).map (s i) (f _).inr (f _).inr }

variable {A B T : C} (k : SumFrame A B T) (m : A ⟶ B)

abbrev steer : SumFrame A B T :=
  (k.swap.shear m).swap

def helm : T ⟶ T := k.bin.mat k.bin (𝟙 _) 0 m (𝟙 _)

instance : IsIso (helm k m) :=
  BinSum.isIso_mat_lower ..

@[reassoc]
lemma inl_helm : k.inl ≫ helm k m = (steer k m).inl := by
  change _ = k.inl + m ≫ k.inr
  apply k.hom_ext <;> simp [helm]

@[reassoc]
lemma helm_snd : helm k m ≫ (steer k m).snd = k.snd := by
  change _ ≫ (k.snd - k.fst ≫ m) = _
  apply k.hom_ext' <;> simp [helm]

end

variable {P : Probe} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]
  {D R X : ZMod 2 → Ban 𝕜 P} {d : Blocks D} {z : Blocks R} {x : Blocks X}
  {hd : IsDiff d} {hz : IsDiff z} {hx : IsDiff x} {a c : ℝ}

/-- Slot-shear comparison. -/
theorem shear_volume
    (f : ∀ i, SumFrame (D i) (R i) (X i))
    (r : Sums D) (t : Sums R) (s : Sums X)
    (m : ∀ i, (r i).pt ⟶ (t i).pt)
    (kernel : ∀ i,
      (steer (chair f r t s i) (m i)).inl ≫ x.d s i =
        d.d r i ≫ (steer (chair f r t s (i+1)) (m (i+1))).inl)
    (proj : ∀ i,
      x.d s i ≫ (steer (chair f r t s (i+1)) (m (i+1))).snd =
        (steer (chair f r t s i) (m i)).snd ≫ z.d t i)
    (h : FastPair (pairOf x hx)) (hm : ∀ i, Fast (m i))
    (hv : Volume (pairOf z hz) a) :
    Volume (pairOf x hx) c ↔ Volume (pairOf d hd) (c - a) := by
  let u := fun i => helm (chair f r t s i) (m i)
  have hg (i) : Ghost (u i) := .lower _ (.id _) (.id _) (hm i)
  let y : Blocks X := .ofD s (fun i => u i ≫ x.d s i ≫ inv (u (i+1)))
  let Y := pairOf y (Blocks.isDiff_ofD _ _ (fun i => by simp [hx.d_sq_assoc]))
  have e (i) : u i ≫ x.d s i = y.d s i ≫ u (i+1) := by simp [y]
  have hy : FastPair Y := (fastPair_coord s u (fun i => (hg i).fast) e).mpr h
  have l : Inter d y (fun i => (f i).inl) := by
    rw [inter_iff _ _ _ r s]
    intro i
    change (chair f r t s i).inl ≫ _ = _ ≫ (chair f r t s (i+1)).inl
    rw [← cancel_mono (u (i+1)), Category.assoc, ← e, Category.assoc]
    dsimp only [u]
    rw [inl_helm_assoc, inl_helm, kernel]
  have b : Inter y z (fun i => (f i).snd) := by
    rw [inter_iff _ _ _ s t]
    intro i
    change (chair f r t s i).snd ≫ _ = _ ≫ (chair f r t s (i+1)).snd
    rw [← helm_snd _ (m i), ← helm_snd _ (m (i+1)), Category.assoc,
      ← proj, ← Category.assoc]
    rw [show helm _ _ = u i from rfl, e, Category.assoc]
  have change : Volume Y c ↔ Volume (pairOf x hx) c := volume_change s u hg e hy
  exact change.symm.trans (volume_iff_sub (Y := Y) f l b hy hv)

end BSD.P4.Graph

/-! ## A distinguished pivot summand

The residue comparison has uniformly unipotent pivots away from
one summand. We record a version avoiding a choice of complement.
-/

namespace BSD.P4.Graph

open P3 Vol Dyad Paired

variable {P : Probe} [P.Saturated] {𝕜 : Type} [RCLike 𝕜] {X Y : Ban 𝕜 P}

def spot (j : X ⟶ Y) (p : Y ⟶ X) (f : X ⟶ X) : Y ⟶ Y :=
  𝟙 Y + p ≫ (f - 𝟙 _) ≫ j

lemma spot_fast (j : X ⟶ Y) (p : Y ⟶ X) {f : X ⟶ X} (h : Fast (f - 𝟙 _)) :
    Fast (spot j p f - 𝟙 _) := by
  rw [spot, add_sub_cancel_left]
  exact (h.comp_right j).comp_left p

variable (j : X ⟶ Y) (p : Y ⟶ X) (e : j ≫ p = 𝟙 _)
include e

omit [P.Saturated] in
lemma spot_comp (f g : X ⟶ X) :
    spot j p f ≫ spot j p g = spot j p (f ≫ g) := by
  simp [spot, show ∀ z : X ⟶ Y, j ≫ p ≫ z = z from fun z =>
    by rw [← Category.assoc, e, Category.id_comp]]
  abel

omit [P.Saturated] in
lemma spot_iso (f : X ⟶ X) [IsIso f] : IsIso (spot j p f) :=
  ⟨spot j p (inv f), by rw [spot_comp _ _ e]; simp [spot],
   by rw [spot_comp _ _ e]; simp [spot]⟩

lemma L_spot (f : X ⟶ X) [IsIso f] (h : Fast (f - 𝟙 _)) :
    L (spot j p f) = L f := by
  obtain ⟨s⟩ := exists_bin X Y
  let u := s.mat s 0 p j (𝟙 _ - p ≫ j)
  have ep (z : X ⟶ Y) : j ≫ p ≫ z = z := by rw [← Category.assoc, e, Category.id_comp]
  have uu : u ≫ u = 𝟙 _ := by
    simp [u, BinSum.mat_mat, e, ep]
  have : IsIso u := ⟨u,uu,uu⟩
  have : IsIso (spot j p f) := spot_iso j p e f
  have w : u ≫ s.map s (𝟙 _) (spot j p f) = s.map s f (𝟙 _) ≫ u := by
    simp [u, spot, BinSum.mat_map, BinSum.map_mat, ep]
  have v := L_iso _ w
  rw [L_map _ h (Fast.refl _), L_map _ (Fast.refl _) (spot_fast _ _ h),
    L_id, L_id, add_zero, zero_add] at v
  exact v.symm

omit e

lemma Ghost.unipotent {f : Y ⟶ Y} (h : Fast (f - 𝟙 _))
    (hn : IsNilpotent (show End Y from f - 𝟙 _)) :
    Ghost f := by
  refine ⟨?_, h, L_nilpotent h hn⟩
  rw [← isUnit_iff_isIso]
  have g : 𝟙 Y + (f - 𝟙 Y) = f := by abel
  exact (congrArg (fun z : End Y => IsUnit z) g).mp hn.isUnit_one_add

theorem spot_volume (R : Pair (Ban 𝕜 P) (ZMod 2))
    (j : X ⟶ R.R 0) (p : R.R 0 ⟶ X) (e : j ≫ p = 𝟙 _)
    (f : X ⟶ X) [IsIso f] (hf : Fast (f - 𝟙 _))
    (h : FastPair R)
    (even : IsNilpotent
      (show End (R.R 0) from R.blocks.p 0 ≫ spot j p (inv f) - 𝟙 _))
    (odd : IsNilpotent (show End (R.R 1) from R.blocks.p 1 - 𝟙 _)) :
    Volume R (-L f) := by
  have sf := spot_fast j p hf.inv_sub_id
  have ge := Ghost.unipotent ((h.p 0).comp_sub_id sf) even
  have go := Ghost.unipotent (h.p 1) odd
  have i_ge := ge.iso
  have i_spot := spot_iso j p e (inv f)
  have iso (i) : IsIso (R.blocks.p i) := by
    fin_cases i
    · exact IsIso.of_isIso_comp_right (R.blocks.p 0) (spot j p (inv f))
    · exact go.iso
  have z := ge.zero
  rw [L_comp (h.p 0) sf, L_spot _ _ e _ hf.inv_sub_id, L_inv hf] at z
  refine ⟨acyclic_pivot iso, ?_⟩
  rw [τ_pivot R h iso, go.zero]
  linarith

end BSD.P4.Graph

end OAI.NumberTheory.BirchSwinnertonDyer
