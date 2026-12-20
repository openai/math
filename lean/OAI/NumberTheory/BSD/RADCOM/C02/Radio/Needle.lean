module
public import OAI.NumberTheory.BSD.RADCOM.C02.Radio.Universal
public import OAI.NumberTheory.BSD.RADCOM.C02.Radio.Turntable
public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Sane
public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Bare
import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Fair
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Basic
import OAI.NumberTheory.BSD.RADCOM.C02.Window.Duality

/-!
# Calibration closure

`Pinpoint` strengthens a note by specifying the partner.
Preservation uses:
* compatibility of bare point operations on aligned inputs;
* exponential moments for convolutions and averages;
* exact algebra of contraction prices, in particular exact formula at origins.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.CT.Band

open Print Printer Stamp
open OAI.NumberTheory.HeckeWeil G AR Moment
open MeasureTheory

variable {K τ : Type} [Field K] [CharZero K] {S : Setup K Coord} {D : Decor τ}
    {F : Printer S D} {A B : Rows Coord}


structure Pinpoint (F : Printer S D) {A : Rows Coord}
    (x y : F.X A) (z : Mark.base F.W A) : Prop where
  align : (F.bare A).Align x y
  eq : F.point y = z
  exact (J : ℝ) (hJ : 0 < J) :
    (F.bare A).R x (F.X A).o J = ∫ s, Real.exp (s / J) ∂(displ z 0)

variable {x y : F.X A} {z : Mark.base F.W A}

lemma Pinpoint.note (h : Pinpoint F x y z) : Note F A x z :=
  ⟨⟨_, h.align, h.eq⟩, h.exact⟩

lemma Note.pinpoint (h : Note F A x z) : ∃ y, Pinpoint F x y z :=
  let ⟨_, a, e⟩ := h.align
  ⟨_, a, e, h.exact⟩


variable [F.Ink] [F.Core]

lemma lit_align (h : (F.bare A).Align x y) : F.Lit y :=
  ⟨h.rev.good, ((F.bare_match A).exact (Desk.align_o _) h.rev).isBoundedUnder_le⟩

lemma Pinpoint.lit (h : Pinpoint F x y z) : F.Lit y := lit_align h.align

lemma Pinpoint.integrable (h : Pinpoint F x y z) {J : ℝ} (hJ : 0 < J) :
    Integrable (fun s => Real.exp (s / J)) (displ z 0) := by
  rw [← h.eq, ← F.point_o]
  exact ((F.bare_match A).mgf h.align.rev (F.lit_o A) hJ).1

variable [DisplAPI.{1}]

lemma Pinpoint.scalar (F : Printer S D) [F.Ink] [F.Core] (A : Rows Coord) (t : ℝ) :
    Pinpoint F ((F.X A).lift (F.X A).o (-t)) ((F.X A).lift (F.X A).o t) (anchor t) where
  align := by simpa using (F.bare A).align_o.lift (-t)
  eq := by rw [anchor, F.point_shift (F.lit_o _), F.point_o]
  exact J hJ := by
    rw [Desk.R, Desk.Laws.lift_left hJ, Desk.Laws.origin hJ, mul_one,
      ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ← displ_rev, anchor, displ_shift_right, displ_self, Lat.rate_one,
      ENNReal.ofReal_one, one_smul, Measure.map_dirac, Measure.map_dirac,
      zero_add, integral_dirac]


variable [F.Sane]

lemma Pinpoint.tensor [ProductDisplAPI.{1}] (h : Pinpoint F x y z)
    {x' y' : F.X B} {z' : Mark.base F.W B} (k : Pinpoint F x' y' z') :
    Pinpoint F (F.prod x x') (F.prod y y') (z ⊗ᵍ z') where
  align := F.bare_align_prod h.align k.align
  eq := by rw [F.point_prod h.lit k.lit, h.eq, k.eq]
  exact J hJ := by
    rw [Desk.R, ← F.prod_o, Sane.Q_prod hJ (h.align.left hJ) (k.align.left hJ),
      ENNReal.toReal_mul, ← Web.ten_zero, displ_ten_pair, Measure.conv,
      integral_map (by fun_prop) (by fun_prop),
      ← Desk.R, ← Desk.R, h.exact J hJ, k.exact J hJ, ← integral_prod_mul]
    simp [add_div, Real.exp_add]

variable [StrikeAPI]

lemma Pinpoint.perm (h : Pinpoint F x y z) (g : A.Gate B) :
    Pinpoint F (F.perm g x) (F.perm g y) ((Mark.base F.W).act g z) where
  align := F.bare_align_perm g h.align
  eq := by rw [F.point_perm g h.lit, h.eq]
  exact J hJ := by
    rw [Desk.R, ← F.perm_o g, Sane.Q_perm hJ, ← Web.act_zero _ g, act_displ]
    exact h.exact J hJ


lemma Pinpoint.stack (P : Slots) (x y : P → F.X A) (z : P → Mark.base F.W A)
    (h : ∀ i, Pinpoint F (x i) (y i) (z i)) :
    Pinpoint F (F.stk P x) (F.stk P y) (G.stack P z) where
  align := F.bare_align_stk P _ _ fun i => (h i).align
  eq := by
    rw [F.point_stk P _ (fun i => (h i).lit)]
    exact congrArg _ (funext fun i => (h i).eq)
  exact J hJ := by
    rw [Desk.R, ← F.stk_o, Sane.Q_stk _ hJ, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_sum (fun i _ => (h i).align.left hJ),
      ← stack_zero, integral_displ_stack _ _ _ _ (fun i => (h i).integrable hJ),
      Finset.expect_eq_sum_div_card, Finset.card_univ]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (h i).exact J hJ

lemma Pinpoint.mix (P : Slots)
    {x y : F.X (copies P A)} {z : Mark.base F.W (copies P A)}
    (h : Pinpoint F x y z) (f g : P.GLQ)
    (tr : ∀ i j, entry P f i j = entry P g.symm j i) :
    Pinpoint F (F.mix P f x) (F.mix P g y) (G.mix P (W := Mark.base F.W) (A := A) g z) where
  align := by
    constructor
    · intro J hJ
      rw [← F.mix_o P g, Sane.Q_mix P hJ g f tr]
      exact h.align.left hJ
    · intro J hJ
      rw [Desk.rev_Q, ← F.mix_o P f, Sane.Q_mix P hJ g f tr]
      exact h.align.right hJ
    · intro J hJ
      rw [Sane.Q_mix P hJ g f tr, h.align.eq_one hJ]
  eq := by rw [F.point_mix P g h.lit, h.eq]
  exact J hJ := by
    rw [Desk.R, ← F.mix_o P g, Sane.Q_mix P hJ g f tr,
      ← mix_zero (W := Mark.base F.W) (A := A) P g, displ_mix]
    exact h.exact J hJ


lemma Note.perm (h : Note F A x z) (g : A.Gate B) :
    Note F B (F.perm g x) ((Mark.base F.W).act g z) :=
  let ⟨_, h⟩ := h.pinpoint
  (h.perm g).note

omit [StrikeAPI] in
lemma Note.tensor [ProductDisplAPI.{1}] (h : Note F A x z)
    {x' : F.X B} {z' : Mark.base F.W B} (k : Note F B x' z') :
    Note F _ (F.prod x x') (z ⊗ᵍ z') :=
  let ⟨_, h⟩ := h.pinpoint
  let ⟨_, k⟩ := k.pinpoint
  (h.tensor k).note

end OAI.NumberTheory.BSD.RADCOM.CT.Band

namespace OAI.NumberTheory.BSD.RADCOM.CT.Band

open Print Printer Stamp C02 Spin
open OAI.NumberTheory.HeckeWeil G AR

variable {P τ : Type} {ν : P → ℝ}
  {R : Rhythm ν} {w : ℕ → P → World Coord} {D : Decor τ}
  {U : Band R w D} {G : Grammar w} {A B : frame}

variable [DisplAPI.{1}]

lemma Surf.accel (C : G.Closed) {x : U.Song A} {f r} (hx : U.Surf G f x r)
    {d : ℝ} (hd : 0 < d) :
    U.Surf G (d * f) (fun a t => x a (t*d)) (Route.dilate r d) where
  tone := hx.tone.accel hd.le
  ok := C.dilate hd hx.ok
  near i v _ ht := hx.near i v (mul_pos ht hd)
  live i v _ ht := hx.live i v (mul_pos ht hd)
  note a _ ht := hx.note a (mul_pos ht hd)


variable [∀ a, (U a).Ink] [∀ a, (U a).Core] [∀ a, (U a).Sane]

lemma Surf.perm [StrikeAPI] (C : G.Closed)
    {x : U.Song A} {f r} (hx : U.Surf G f x r) (g : A ⟶ᵍ B) :
    U.Surf G f (fun a t => g ▷ᵍ x a t) (Route.act g r) where
  tone := hx.tone.act g
  ok := C.act g hx.ok
  near i v _ ht := hx.near i v ht
  live i v _ ht := (hx.live i v ht).mono fun j =>
    (T.Gen.rows_T_ne_iff _ (inputGate g j).symm.surjective).mpr
  note a _ ht := by
    unfold Route.act
    rw [Ink.deck_perm (inputGate g) (hx.near _ _ ht)]
    exact (hx.note a ht).perm _

variable [ProductDisplAPI.{1}]

lemma Surf.tensor (C : G.Closed)
    {x : U.Song A} {f r} (hx : U.Surf G f x r)
    {y : U.Song B} {g s} (hy : U.Surf G g y s) :
    U.Surf G (f+g) (fun a t => x a t ⊗ᵍ y a t) (Route.tensor r s) where
  tone := hx.tone.ten hy.tone
  ok := C.tensor hx.ok hy.ok
  near i v _ ht := (hx.near i v ht).prod (hy.near i v ht)
  live i v _ ht := live_prod_iff.mpr ⟨hx.live i v ht, hy.live i v ht⟩
  note a _ ht := by
    unfold Route.tensor
    erw [Ink.deck_prod (hx.near _ _ ht) (hy.near _ _ ht)]
    exact (hx.note a ht).tensor (hy.note a ht)

variable [StrikeAPI] (U)

/-- Compile a cue simultaneously on both sides. -/
lemma cue_tracks (m : Cue A) :
    ∃ x y : Blend A, x.Light ∧ y.Light ∧
      ∀ t a, Pinpoint (U a) (tracks _ (x.dilate t)) (tracks _ (y.dilate t))
        (m.run (U.base a) t) := by
  induction m with
  | anchor A s =>
    refine ⟨scalar A (-s), scalar A s, light_scalar .., light_scalar .., fun t a => ?_⟩
    rw [dilate_scalar, dilate_scalar, mul_neg, tracks_scalar, tracks_scalar]
    exact Pinpoint.scalar ..
  | act g _ ih =>
    obtain ⟨x, y, hx, hy, k⟩ := ih
    refine ⟨_, _, hx.perm g, hy.perm g, fun t a => ?_⟩
    rw [dilate_perm, dilate_perm, tracks_perm, tracks_perm]
    exact (k t a).perm (inputGate g)
  | ten _ _ ih jh =>
    obtain ⟨x, y, hx, hy, k⟩ := ih
    obtain ⟨x', y', hx', hy', k'⟩ := jh
    refine ⟨_, _, hx.tensor hx', hy.tensor hy', fun t a => ?_⟩
    rw [dilate_tensor, dilate_tensor, tracks_tensor, tracks_tensor]
    exact (k t a).tensor (k' t a)
  | @stack A I m ih =>
    choose x y hx hy k using ih
    refine ⟨_, _, .stack I hx, .stack I hy, fun t a => ?_⟩
    rw [dilate_stack, dilate_stack, tracks_stack, tracks_stack]
    exact Pinpoint.stack I _ _ (fun i => (m i).run (U.base a) t) (fun i => k i t a)
  | @mix A I g m ih =>
    obtain ⟨x, y, hx, hy, k⟩ := ih
    refine ⟨_, _, hx.mix I (I.dual g), hy.mix I g, fun t a => ?_⟩
    rw [dilate_mix, dilate_mix, tracks_mix, tracks_mix]
    refine Pinpoint.mix (A := input A) I (k t a) _ _ (fun i j => ?_)
    classical
    simpa [entry, LinearMap.toMatrix'_apply] using
      congrArg (fun f => f i j) (I.toMatrix'_dual g)

lemma cue_surf (C : G.Closed) (m : Cue A) :
    ∃ r, U.Surf G 0 (fun a => m.run (U.base a)) r := by
  obtain ⟨x, _, hx, _, k⟩ := U.cue_tracks m
  refine ⟨_, m.tone _, C.blend hx, fun i v t _ => near_lane (x.dilate t) _,
    fun i v t _ => .of_forall ?_, fun a t _ => (k t a).note⟩
  exact fun _ => lane_ne (hx.dilate t).toValid _ _


/-- All broadcasts in the universal palette are qualified. -/
lemma sponsor (C : G.Closed) (z : Broadcast (U.signals G) A) :
    ∃ r, U.Surf G z.cost (fun a => z.run (U.meter G a).play) r := by
  induction z with
  | var x s hs =>
    obtain ⟨_, h⟩ := Wave.surf x
    exact ⟨_, h.accel C hs⟩
  | cue m =>
    exact U.cue_surf C m
  | ten _ _ ih jh =>
    obtain ⟨_, h⟩ := ih
    obtain ⟨_, k⟩ := jh
    exact ⟨_, h.tensor C k⟩

end OAI.NumberTheory.BSD.RADCOM.CT.Band
