module

public import OAI.NumberTheory.BSD.C13.Change.Wave
public import OAI.NumberTheory.BSD.C13.Change.Track
public import OAI.NumberTheory.BSD.C13.Change.Follows
public import OAI.NumberTheory.BSD.Cat.Form.PoleDefs
import OAI.NumberTheory.BSD.C13.Frame.Good
import OAI.NumberTheory.BSD.Cat.Form.Pole
import OAI.NumberTheory.BSD.C03.Sat
import OAI.NumberTheory.BSD.AG.Widths.Add
import OAI.NumberTheory.BSD.AG.Widths.Scale
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A frame setting for change of center

An intermediate abstraction in the proof of Motion and CenterLaw.
The dancers will be all Weighed modules on a fixed scope; they respond
to width changes together. A flow will be a natural transformation at
any point. A cut will be given by a compatible cut system.

Also, geometry of the burst (single frame) widths.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.C13

variable {J : Scope} {S : Split J}

namespace Track

variable (T : Track S) {a : ℚ} {p : MarkRow} {R : Width}

theorem step_e (ha : 0 < a) (hp : GoodRowIn S.u .E p) : EStep J (T.step a p) :=
  ⟨_, _, (S.good_axis (S.m_sub T.mem)).sub (hp.mono S.u_sub), ha, rfl⟩

theorem pos (ha : 0 < a) (hp : GoodRowIn S.u .E p) (hR : GoodWidthIn S.u R) :
    S.pos (T.val a p R) :=
  ((T.positive ha).pos_center (T.valid hp)).add_u hR

theorem mm (a : ℚ) (hp : GoodRowIn S.u .E p) (hR : GoodWidthIn S.u R) :
    S.mm (T.val a p R) = S.diag (T.coeffAt a) := by
  rw [val, map_add, (T.valid hp).mm, S.mm_of_u hR.2, add_zero]

theorem good_adjust (hp : GoodRowIn S.u .E p) (hR : GoodWidthIn S.u R) (r : ℚ) :
    GoodWidthIn S.u (R - r • FMat.outer p) :=
  hR.sub (hp.smul_outer r)

/-- A burst uses n+2 pieces. a is the width we are trying to move. -/
structure Burst (S : Split J) where
  T : Track S
  a : ℚ
  c : MarkRow
  δ : MarkRow
  R : Width
  ha : 0 < a
  hc : GoodRowIn S.u .E c
  hδ : GoodRowIn S.u .E δ
  hR : GoodWidthIn S.u R

namespace Burst

def N (n : ℕ) : ℚ := n+2

variable (B : Burst S) (n : ℕ)

def b : ℚ := B.a / N n
def other : MarkRow := B.c + (N n * (2 - N n)) • B.δ
def rest : Width := B.R - ((N n - 1) * B.a) • FMat.outer B.δ
def rest' : Width := B.R - ((N n - 1)^3 * B.a) • FMat.outer B.δ

/-- Output, input1, input2, boundary. -/
def U : Width := B.T.val B.a (B.c + B.δ) B.R
def X : Width := B.T.val (B.a - B.b n) B.c (B.rest n)
def Y : Width := B.T.val (B.b n) (B.other n) (B.rest' n)
def Z : Width := B.X n + B.Y n - B.U

theorem Npos : 0 < N n := by unfold N; positivity

theorem bpos : 0 < B.b n :=
  div_pos B.ha (Npos _)

theorem subpos : 0 < B.a - B.b n :=
  sub_pos.mpr (div_lt_self B.ha (by unfold N; linarith only [Nat.cast_nonneg (α := ℚ) n]))

theorem other_good : GoodRowIn S.u .E (B.other n) :=
  B.hc.add (B.hδ.qsmul _)

theorem rest_good : GoodWidthIn S.u (B.rest n) :=
  good_adjust B.hδ B.hR _

theorem rest'_good : GoodWidthIn S.u (B.rest' n) :=
  good_adjust B.hδ B.hR _

theorem posU : S.pos B.U :=
  B.T.pos B.ha (B.hc.add B.hδ) B.hR

theorem posX : S.pos (B.X n) :=
  B.T.pos (B.subpos n) B.hc (B.rest_good n)

theorem posY : S.pos (B.Y n) :=
  B.T.pos (B.bpos n) (B.other_good n) (B.rest'_good n)

theorem mmU : S.mm B.U = S.diag (B.T.coeffAt B.a) :=
  B.T.mm _ (B.hc.add B.hδ) B.hR

theorem mmX : S.mm (B.X n) = S.diag (B.T.coeffAt (B.a - B.b n)) :=
  B.T.mm _ B.hc (B.rest_good n)

theorem mmY : S.mm (B.Y n) = S.diag (B.T.coeffAt (B.b n)) :=
  B.T.mm _ (B.other_good n) (B.rest'_good n)

theorem goodZ : GoodWidthIn J (B.Z n) :=
  ((B.posX n).good.add (B.posY n).good).sub B.posU.good

/-- Open up the boundary along an arbitrarily small square.
Used to see that the module has zero rank there. -/
theorem opening {q : ℚ} (hq : 0 < q) :
    ∃ L, EStep J L ∧ S.pos (B.Z n + L) ∧
      S.mm (B.Z n + L) = S.diag (B.T.coeffAt q) := by
  let L := B.T.step q B.c
  have hL : EStep J L := B.T.step_e hq B.hc

  have e : S.mm (B.Z n) = S.mm (B.T.val 0 B.c B.R) := by
    rw [Z, map_sub, map_add, mmX, mmY, mmU, B.T.mm 0 B.hc B.hR, ← S.diag_add, ← S.diag_sub]
    congr 1
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, coeffAt]
    by_cases h : i = B.T.i
    · subst i
      rw [Function.update_self, Function.update_self, Function.update_self, Function.update_self]
      exact sub_eq_zero.mpr (sub_add_cancel _ _)
    · simp [Function.update_of_ne h]
  have m : S.mm (B.Z n + L) = S.diag (B.T.coeffAt q) := by
    rw [map_add, e, ← map_add, ← B.T.val_add, zero_add]
    exact B.T.mm q B.hc B.hR
  refine ⟨L, hL, S.pos_iff.mpr ⟨(B.goodZ n).add hL.good, ?_⟩, m⟩
  rw [m]
  exact (B.T.positive hq).pd

theorem increments :
    EStep J (B.U - B.X n) ∧ B.U - B.Y n = (n+1 : ℕ) • (B.U - B.X n) := by
  have e : N n * B.b n = B.a := by
    rw [b, mul_comm]
    exact div_mul_cancel₀ _ (Npos _).ne'
  have x := B.T.val_prev (N n) (B.b n) B.c B.δ B.R
  have y := B.T.val_small (N n) (B.b n) B.c B.δ B.R
  rw [e, sub_mul _ _ (B.b n), e, one_mul] at x
  rw [e] at y
  rw [X, U, rest, ← x, sub_sub_cancel]

  refine ⟨B.T.step_e (B.bpos n) (B.hc.add (B.hδ.qsmul _)), ?_⟩
  rw [Y, other, rest', ← y, sub_sub_cancel,
    show N n - 1 = ((n+1 : ℕ) : ℚ) by unfold N; push_cast; ring, Nat.cast_smul_eq_nsmul]

theorem half :
    B.X 0 = B.T.val (B.a/2) B.c (B.R - B.a • FMat.outer B.δ) ∧
      B.Y 0 = B.T.val (B.a/2) B.c (B.R - B.a • FMat.outer B.δ) := by
  norm_num [X, Y, b, N, other, rest, rest', sub_half]

def flip : Burst S := { B with δ := -B.δ, hδ := by exact B.hδ.neg }

theorem flip_X : B.flip.X n = B.X n := by
  unfold X rest flip
  simp only [outer_neg]
  rfl

theorem flip_Y : B.flip.Y n = B.T.val (B.b n) (B.flip.other n) (B.rest' n) := by
  unfold Y rest' flip
  simp only [outer_neg]
  rfl

end Burst
end Track

open Track

structure Dance (S : Split J) (A : AC) [A.Tensor] where
  Index : Type*
  obj : Index → Width → A.Bundle
  charge : Index → (Width →ₗ[ℝ] ℝ)
  Flow (F G : Index) (P : A.Point) : (∀ U, P.obj (obj F U) ⟶ₒ P.obj (obj G U)) → Prop
  Compatible (F : Index) : (∀ U, (obj F U).Cut) → Prop

namespace Dance

variable {A : AC} [A.Tensor] (D : Dance S A)

/-- Frame: a Deck on each dancer, compatible with flows,
taking compatible cuts forward along the first leg. -/
structure Frame (X Y U : Width) where
  deck (F : D.Index) : Deck (D.obj F X) (D.obj F Y) (D.obj F U)
  sq {F G : D.Index} {P} {f} (hf : D.Flow F G P f) :
    Sq (f X) (f U) (P.map (deck F).s) (P.map (deck G).s) ∧
    Sq (f Y) (f U) (P.map (deck F).t) (P.map (deck G).t)
  cut {F x} (hx : D.Compatible F x) :
    (deck F).s.fiber.map (x X) ≤ x U ∧ qlen (x X) ≤ qlen (x U)

def k (F : D.Index) : ℝ := (D.obj F (S.diag 1)).rank
def d (F : D.Index) : ℝ := (D.obj F (S.diag 1)).mass

structure Ready : Prop where
  frame (B : Burst S) (n : ℕ) : Nonempty (D.Frame (B.X n) (B.Y n) B.U)
  rank (F : D.Index) {a p R} :
    S.Positive a → S.Centers p → GoodWidthIn S.u R →
    (D.obj F (S.center a p + R)).rank = D.k F * S.vol a
  mass (F : D.Index) {a R} :
    S.Positive a → GoodWidthIn S.u R →
    (D.obj F (S.diag a + R)).mass = (D.d F + D.k F * D.charge F R) * S.vol a
  aff (F : D.Index) {U L} :
    S.pos U → EStep J L →
    2 * (D.obj F (U + L)).mass = (D.obj F U).mass + (D.obj F (U + L + L)).mass

/-- A family of changes in sync on all dancers
and all flows between them. -/
structure Shift (U V : Width) where
  wave (F : D.Index) : PWave (D.obj F U) (D.obj F V)
  sq {F G : D.Index} {P} {f} (hf : D.Flow F G P f) :
    Sq ((wave F).map P).hom ((wave G).map P).hom (f U) (f V)

/-- A shift with low pole. -/
def Cheap (U V L : Width) : Prop :=
  ∃ t : D.Shift U V, ∀ F,
    (D.obj F U).Paid (D.obj F V) (t.wave F).gen.hom ((D.obj F U).rank * D.charge F L)

/-- A sequence of shifts matching all compatible cuts. -/
def Matches (U V : Width) : Prop :=
  ∃ t : ℕ → D.Shift U V, ∀ F ⦃x⦄, D.Compatible F x →
    Follows (fun n => ((t n).wave F).gen) (x U) (x V)


variable {D} {U V W X Y : Width}

namespace Shift

def refl (D : Dance S A) (U : Width) : D.Shift U U where
  wave _ := .refl _
  sq _ := Sq.vid _

def symm (t : D.Shift U V) : D.Shift V U where
  wave F := (t.wave F).symm
  sq h := (t.sq h).vinv

def trans (t : D.Shift U V) (t' : D.Shift V W) : D.Shift U W where
  wave F := (t.wave F).trans (t'.wave F)
  sq h := (t.sq h).vert (t'.sq h)

end Shift

theorem Matches.refl (D : Dance S A) (U : Width) : D.Matches U U :=
  ⟨fun _ => .refl _ _, fun _ _ _ => follows_refl _⟩

theorem Matches.symm (h : D.Matches U V) : D.Matches V U := by
  obtain ⟨t, ht⟩ := h
  exact ⟨fun n => (t n).symm, fun F _ hx => (ht F hx).symm⟩

theorem Matches.trans (h : D.Matches U V) (h' : D.Matches V W) : D.Matches U W := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨t', ht'⟩ := h'
  exact ⟨fun n => (t n).trans (t' n), fun F _ hx => (ht F hx).trans (ht' F hx)⟩

namespace Frame

theorem mass (r : D.Frame X Y U) (F : D.Index) :
    (D.obj F X).mass + (D.obj F Y).mass ≤ (D.obj F U).mass := by
  rw [← AC.Bundle.mass_prod]
  exact (r.deck F).row.mass_le ((r.deck F).rowIso A.genPoint).bijective

def shift (r : D.Frame X Y U) (r' : D.Frame X W V) (t : D.Shift Y W) :
    D.Shift U V where
  wave F := (r.deck F).glue (r'.deck F) (.refl _) (t.wave F)
  sq h := Deck.move_sq (r.sq h).1 (r.sq h).2 (r'.sq h).1 (r'.sq h).2 (.vid _) (t.sq h)

theorem cheap (r : D.Frame X Y U) (r' : D.Frame X Y V)
    {L} (h : ∀ F, (D.obj F U).mass - (D.obj F U).rank * D.charge F L ≤
      (D.obj F X).mass + (D.obj F Y).mass) :
    D.Cheap U V L :=
  ⟨r.shift r' (.refl _ _), fun F =>
    AC.Bundle.paid_of_span (r.deck F).row (r'.deck F).row
      ((r.deck F).rowIso A.genPoint).bijective
      ((r.deck F).move_id _ _) ((h F).trans_eq (AC.Bundle.mass_prod ..).symm)⟩

theorem distance (r : D.Frame X Y U) (r' : D.Frame X W V) (t : D.Shift Y W)
    {F x} (hx : D.Compatible F x) :
    dist (((r.shift r' t).wave F).gen.hom.map (x U)) (x V) ≤
      2 * ((D.obj F U).rank - (D.obj F X).rank) :=
  overlap _ ((r.deck F).move_s _ (.refl _) ((t.wave F).map A.genPoint))
    ((r'.deck F).inj A.genPoint) (r.cut hx).1 (r'.cut hx).1 (r.cut hx).2 (r'.cut hx).2

end Frame

namespace Ready

variable (h : D.Ready) (T : Track S)
variable {a b : ℚ} {p c δ : MarkRow} {R : Width}
include h

/-- The two inputs coincide when n=0. -/
theorem half (ha : 0 < a) (hc : GoodRowIn S.u .E c) (hδ : GoodRowIn S.u .E δ)
    (hR : GoodWidthIn S.u R) :
    let X := T.val (a/2) c (R - a • FMat.outer δ)
    Nonempty (D.Frame X X (T.val a (c+δ) R)) := by
  let B : Burst S := ⟨T, a, c, δ, R, ha, hc, hδ, hR⟩
  have := h.frame B 0
  rw [B.half.1, B.half.2] at this
  exact this

theorem mass_center (F : D.Index) {a p} (ha : S.Positive a) (hp : S.Centers p)
    (hR : GoodWidthIn S.u R) :
    (D.obj F (S.center a p + R)).mass = (D.d F + D.k F * D.charge F R) * S.vol a := by
  refine Track.mass (fun U => (D.obj F U).mass) _ _ _ (fun _ _ => h.mass _) ?_ ?_ ha hp hR
  · intro T a c δ R ha hc hδ hR
    obtain ⟨r⟩ := h.half T ha hc hδ hR
    rw [two_mul]
    exact r.mass F
  · intro T a b p R ha hb hp hR
    rw [T.val_add (a+b) b, T.val_add a b]
    exact h.aff F (T.pos ha hp hR) (T.step_e hb hp)

theorem mass_track (F : D.Index) (ha : 0 < a) (hp : GoodRowIn S.u .E p)
    (hR : GoodWidthIn S.u R) :
    (D.obj F (T.val a p R)).mass = (D.d F + D.k F * D.charge F R) * (T.baseVol * a) := by
  rw [val, h.mass_center F (T.positive ha) (T.valid hp) hR, Track.vol]

theorem rank_track (F : D.Index) (ha : 0 < a) (hp : GoodRowIn S.u .E p)
    (hR : GoodWidthIn S.u R) :
    (D.obj F (T.val a p R)).rank = D.k F * (T.baseVol * a) := by
  rw [val, h.rank F (T.positive ha) (T.valid hp) hR, Track.vol]

/-- Mirror a half burst. -/
theorem cheap (ha : 0 < a) (hc : GoodRowIn S.u .E c) (hδ : GoodRowIn S.u .E δ)
    (hR : GoodWidthIn S.u R) :
    D.Cheap (T.val a (c+δ) R) (T.val a (c + -δ) R) (a • FMat.outer δ) := by
  obtain ⟨r⟩ := h.half T ha hc hδ hR
  have hm := h.half T ha hc hδ.neg hR
  rw [Track.outer_neg] at hm
  obtain ⟨r'⟩ := hm
  apply r.cheap r'
  intro F
  rw [h.rank_track T F ha (hc.add hδ) hR,
    h.mass_track T F ha (hc.add hδ) hR,
    h.mass_track T F (half_pos ha) hc (good_adjust hδ hR _), map_sub]
  push_cast
  exact le_of_eq (by ring)

omit h in
private theorem by_mirror (P : MarkRow → MarkRow → Prop)
    (step : ∀ c δ, GoodRowIn S.u .E c → GoodRowIn S.u .E δ → P (c+δ) (c + -δ))
    {p q} (hp : GoodRowIn S.u .E p) (hq : GoodRowIn S.u .E q) :
    P p q := by
  convert step _ _ ((hp.add hq).qsmul (1/2)) ((hp.sub hq).qsmul (1/2)) using 1 <;> module

theorem exists_shift (ha : 0 < a) (hc : GoodRowIn S.u .E c) (hp : GoodRowIn S.u .E p)
    (hR : GoodWidthIn S.u R) :
    Nonempty (D.Shift (T.val a c R) (T.val a p R)) := by
  refine by_mirror (fun c p => Nonempty (D.Shift (T.val a c R) (T.val a p R))) ?_ hc hp
  intro c δ hc hδ
  obtain ⟨t, _⟩ := h.cheap T ha hc hδ hR
  exact ⟨t⟩

/-- Mirror an arbitrary burst. -/
theorem approximately (B : Burst S) (n : ℕ) :
    ∃ t : D.Shift B.U B.flip.U,
      ∀ F ⦃x⦄, D.Compatible F x →
        dist ((t.wave F).gen.hom.map (x B.U)) (x B.flip.U) ≤
          2 * D.k F * B.T.baseVol * B.b n := by
  obtain ⟨r⟩ := h.frame B n
  have hm := h.frame B.flip n
  rw [B.flip_X] at hm
  obtain ⟨r'⟩ := hm

  obtain ⟨t⟩ : Nonempty (D.Shift (B.Y n) (B.flip.Y n)) := by
    rw [B.flip_Y]
    exact h.exists_shift B.T (B.bpos n) (B.other_good n) (B.flip.other_good n) (B.rest'_good n)
  refine ⟨r.shift r' t, fun F _ hx => (r.distance r' t hx).trans_eq ?_⟩
  rw [Burst.U, Burst.X, h.rank_track B.T F B.ha (B.hc.add B.hδ) B.hR,
    h.rank_track B.T F (B.subpos n) B.hc (B.rest_good n), Rat.cast_sub]
  ring

open Filter Topology in
theorem mirror_match (B : Burst S) : D.Matches B.U B.flip.U := by
  choose t ht using h.approximately B
  refine ⟨t, fun F _ hx => follows_of_bound ?_ (fun n => ht n F hx)⟩
  have dn : Tendsto (fun n => (Burst.N n : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro n
    unfold Burst.N
    push_cast
    exact le_add_of_nonneg_right (by norm_num)
  simpa only [Burst.b, Rat.cast_div, mul_zero] using
    ((tendsto_const_nhds (x := (B.a : ℝ))).div_atTop dn).const_mul (2 * D.k F * B.T.baseVol)

theorem forward {a p} (ha : S.Positive a) (hp : S.Centers p) :
    D.Matches (S.diag a) (S.center a p) := by
  rw [← add_zero (S.diag a), ← add_zero (S.center a p)]
  refine Matches.symm (sweep (fun U V (_ : ℝ) => D.Matches U V)
    (Matches.refl _) (fun h h' => Matches.trans h h') 0 (fun _ _ => 0) (fun _ => rfl)
    ?_ ha hp)
  intro T a p ha hp
  exact by_mirror (fun p q => D.Matches (T.val a p 0) (T.val a q 0))
    (fun c δ hc hδ => h.mirror_match ⟨T, a, c, δ, 0, ha, hc, hδ, .zero⟩) hp .zero

end Ready

theorem Cheap.refl (D : Dance S A) (U : Width) : D.Cheap U U 0 := by
  refine ⟨.refl _ _, fun F => ?_⟩
  rw [map_zero, mul_zero]
  exact (D.obj F U).id.integral.paid

theorem Cheap.trans {L M} (h : D.Cheap U V L) (h' : D.Cheap V W M) :
    D.Cheap U W (L+M) := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨t', ht'⟩ := h'
  refine ⟨t.trans t', fun F => ?_⟩
  have e : (D.obj F U).rank = (D.obj F V).rank := (t.wave F).gen.vol_eq
  have b := ht' F
  rw [← e] at b
  rw [map_add, mul_add, add_comm]
  exact b.comp (ht F)

theorem Ready.subdivide (h : D.Ready) {a p R}
    (ha : S.Positive a) (hp : S.Centers p) (hR : GoodWidthIn S.u R)
    (N : ℕ) (hN : 0 < N) :
    D.Cheap (S.center a p + R) (S.diag a + R) ((4 * (N : ℚ))⁻¹ • budget S a p) :=
  Track.subdivide D.Cheap (Cheap.refl _) Cheap.trans R
    (fun T _ _ _ ha hc hδ => h.cheap T ha hc hδ hR) ha hp N hN

theorem Ready.back (h : D.Ready) {a p}
    (ha : S.Positive a) (hp : S.Centers p)
    (N : ℕ) (hN : 0 < N) :
    D.Cheap (S.center a p) (S.diag a) ((4 * (N : ℚ))⁻¹ • budget S a p) := by
  simpa only [add_zero] using h.subdivide ha hp .zero N hN

open Filter Topology in
omit [A.Tensor] in
private theorem by_pole (B C : A.Bundle) (r : ℝ)
    (uniform : ∀ N : ℕ, 0 < N → ∃ e : B.fiber ≅ₒ C.fiber, B.Paid C e.hom (r / N))
    (g : ℝ → ℝ)
    (h : ∀ x, C.deg x ≤ ↑(g (len x))) (x) :
    B.deg x ≤ ↑(g (len x)) := by
  refine B.deg_le_coe.mpr fun hx => ?_
  have lim : Tendsto (fun N : ℕ => g (len x) + r / N) atTop (𝓝 (g (len x))) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := r)).div_atTop tendsto_natCast_atTop_atTop).const_add (g (len x))
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop 0] with N hN
  obtain ⟨e, he⟩ := uniform N hN
  have b := C.deg_le_coe.mp (h _) (he.good_map hx)
  rw [Hom.len_map_of_injective e.injective] at b
  exact (he.price_le_map_of_injective e.injective x).trans (add_le_add_left b _)

theorem Ready.bound (h : D.Ready) (F : D.Index) {a p R}
    (ha : S.Positive a) (hp : S.Centers p) (hR : GoodWidthIn S.u R) (g : ℝ → ℝ)
    (b : ∀ x, (D.obj F (S.diag a + R)).deg x ≤ ↑(g (len x))) (x) :
    (D.obj F (S.center a p + R)).deg x ≤ ↑(g (len x)) := by
  refine by_pole _ _ ((D.obj F (S.center a p + R)).rank * D.charge F (budget S a p) / 4) ?_ g b x
  intro N hN
  obtain ⟨t, ht⟩ := h.subdivide ha hp hR N hN
  refine ⟨(t.wave F).gen, (ht F).mono (le_of_eq ?_)⟩
  rw [map_rat_smul, Rat.smul_def, Rat.cast_inv, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
  ring

end Dance

end OAI.NumberTheory.BSD.C13
