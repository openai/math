module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Seam

/-!
# Playing the resonant fields

The profile iteration uses two kinds of slots, for the helicity tilt
and the sources in the linearized equations.

Here we play out the fields from those slots, and also give the update
of the source slots. In particular we show that a fixed point for this
update reduces the response entirely to *finite-dimensional* errors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Band Tempo

open ZoomCalc
open scoped Matrix ComplexConjugate
open Filter

open R Poem

lemma tail_m : ∀ᶠ m : ℕ+ in cofinite, m ≠ 1 := by simp [Filter.eventually_cofinite]

variable [Request] [Design] [Block]

/-- Target powers for a given center are near the nominal ones. -/
def Nearby [Ridge] (j : Center) (P : Fin 2 → K) : Prop := Price (s 275) (P - Round.S j)

abbrev wordVal : ℝ := s 270
abbrev inkVal : ℝ := wordVal - s 260

variable [Radii.Spec]

abbrev TextPage := Fin 2 → Fin 2 → R
abbrev Letters := (Fin 2 → KC) × TextPage

variable [Arts]

namespace Tune
variable [Vortex.Book]

def refrain (i : Fin 2) (a : Fin 2) := if a = 0 then seed i else 0

@[simp] lemma r0 (i) : refrain i 0 = seed i := ite_eq_left rfl
@[simp] lemma r1 (i) : refrain i 1 = 0 := ite_eq_right (by decide)

@[tune_rule] lemma price_refrain (i) : Price (-τVal) (refrain i) :=
  fun a => by unfold refrain; split <;> tune_play []

@[tune_rule] lemma chord_refrain (i a) : Chord (solo i 1) (refrain i a) := by
  unfold refrain; split <;> tune_play []

@[tune_rule] lemma echo_refrain (i a) : Echo true false (refrain i a) := by
  unfold refrain; split <;> tune_play []

variable [FourierTheory]

structure Full (M : Tune) (P : Power) : Prop extends M.Good where
  hit (i) : mass (M.shape i) = KC.ofK (P i)
  close (i) : Price inkVal (M.voice i 1 - refrain i)

/-- What remains of the response after the linearized update. -/
def Defective (y : Song) : Prop :=
  (∀ i m, m ≠ 1 → y i m = 0) ∧
  ∃ (α : Fin 2 → K) (t : KV 2),
    (∀ i, y i 1 0 = (R.c (α i • KC.I) + if i = 0 then slant t else 0) * seed i) ∧
    (∀ i, ∃ z, y i 1 1 = R.c z * seed i)

end Tune

namespace Letters

def Size (w : Letters) := Price 0 w

def Clear (x : TextPage) := ∀ i a, Echo true false (x i a)
def Rev (w : Letters) := (∀ i, Flag false (w.1 i)) ∧ Clear w.2

lemma choir : Choir Rev :=
  .prod (.pi fun _ => Flag.choir _) (.pi fun _ => .pi fun _ => Echo.choir _ _)

def tilt (w : Letters) (i : Fin 2) := mon tiltVal • w.1 i

variable {w : Letters}

omit [Arts] in
@[tune_rule] lemma Size.slight (h : Size w) : Price tiltVal (tilt w) :=
  fun i => by
    unfold tilt; unfold Size at h; tune_price [h]; tune_time

omit [Arts] in
@[tune_rule] lemma Rev.flag (h : Rev w) (i) : Flag false (tilt w i) := (h.1 i).smul _

omit [Arts] in
@[tune_rule] lemma tilt_move {v} (h : Arc v) : Arc (fun t => tilt (v t)) :=
  fun _ => by unfold tilt; tune_play [h]

def word (m : ℕ+) : ℝ := if m = 1 then wordVal else 1.8*hVal

def channel (i : Fin 2) : Bass ℕ+ where
  mode := solo i
  inj := solo_inj _
  root := word
  floor := ⟨wordVal,fun m => by unfold word; split <;> tune_time⟩
  cap := ⟨1.8*hVal,fun m => by unfold word; split <;> tune_time⟩

variable [FourierTheory]

def source (w : Letters) : Song :=
  fun i m a => (channel i).read (w.2 i a) m

@[tune_rule] lemma Size.source_weight (h : Size w) (i m) :
    Price (word m) (source w i m) := fun a => (channel i).price_read (h.2 i a) m

@[tune_rule] lemma chord_source (w i m a) : Chord (solo i m) (source w i m a) :=
  (channel i).chord_read _ m

@[tune_rule] lemma Rev.echo_source (h : Rev w) (i m a) :
    Echo true false (source w i m a) :=
  (channel i).echo_read (h.2 i a) m

lemma fades_source [IntegrationTheory] (w i) : Fades (source w i) :=
  Fades.pi fun _ => (channel i).fade _

@[tune_rule] lemma source_move {v} (h : Arc v) : Arc (fun t => source (v t)) :=
  fun _ _ _ => by unfold source; tune_play [h]

/-- Coupled source components. -/
def pair (w : Letters) (i : Fin 2) := source w i 1 0

@[tune_rule] lemma Size.key (h : Size w) : Price wordVal (pair w) :=
  fun i => h.source_weight i 1 0

@[tune_rule] lemma Rev.echo_pair (h : Rev w) (i) : Echo true false (pair w i) :=
  h.echo_source i 1 0

@[tune_rule] lemma pair_move {v} (h : Arc v) : Arc (fun t => pair (v t)) :=
  fun i => source_move h i 1 0

variable [Vortex.Book]

/-- Linear response. -/
def ink (w : Letters) : Song :=
  fun i m a => if m = 1 ∧ a = 0 then span (pair w) i else Poem.line i m (source w i m a)

@[simp] lemma ink_span (w i) : ink w i 1 0 = span (pair w) i := ite_eq_left ⟨rfl,rfl⟩

@[tune_rule] lemma chord_ink (w i m a) : Chord (solo i m) (ink w i m a) := by
  unfold ink; split
  · next h => rw [h.1]; tune_play []
  · tune_play []

@[tune_rule] lemma thin_ink (w i m a) : Thin (ink w i m a) :=
  (chord_ink w i m a).thin (solo_ne _ _)

@[tune_rule] lemma Rev.echo_ink (g : Rev w) (i m a) : Echo true false (ink w i m a) := by
  unfold ink; split <;> tune_play [g]

@[tune_rule] lemma Size.ink_price (h : Size w) (i m) :
    Price (word m - s 260) (ink w i m) := by
  intro a; unfold ink; split
  · next e =>
    rw [e.1]
    change Price (wordVal - s 260) _
    tune_play [h]
  · tune_play [h]

@[tune_rule 1100] lemma Size.ink_main (h : Size w) (i) : Price inkVal (ink w i 1) :=
  h.ink_price i 1

@[tune_rule] lemma ink_move [ArcTheory] {v} (h : Arc v) : Arc (fun t => ink (v t)) :=
  fun _ _ _ => by unfold ink; tune_play [h]

lemma fades_ink [IntegrationTheory] (w i) : Fades (ink w i) := by
  intro p
  filter_upwards [fades_source w i (p+s 260), tail_m] with m h hm
  intro a; rw [ink,ite_eq_right (fun e => hm e.1)]
  simpa using price_line (h a) i m

def lead (i : Fin 2) (m : ℕ+) := if m = 1 then Tune.refrain i else 0

def chant (w : Letters) : Song := fun i m a => lead i m a + ink w i m a

section
omit [FourierTheory]

@[simp] lemma lead_one (i) : lead i 1 = Tune.refrain i := ite_eq_left rfl

@[tune_rule] lemma chord_lead (i m a) : Chord (solo i m) (lead i m a) := by
  unfold lead; split
  · subst m; tune_play []
  · exact .zero

@[tune_rule] lemma echo_lead (i m a) : Echo true false (lead i m a) := by
  unfold lead; split
  · tune_play []
  · exact .zero

@[tune_rule] lemma lead_price (i m) : Price (verse m) (lead i m) := by
  unfold lead; split
  · subst m; exact Tune.price_refrain i
  · exact .zero

end

@[tune_rule] lemma Size.chant_price (h : Size w) (i m) : Price (verse m) (chant w i m) := by
  intro a; unfold chant; tune_price [h]
  unfold verse word; split <;> tune_time

@[tune_rule] lemma chord_chant (w i m a) : Chord (solo i m) (chant w i m a) := by
  unfold chant; tune_play []

@[tune_rule] lemma thin_chant (w i m a) : Thin (chant w i m a) :=
  (chord_chant w i m a).thin (solo_ne _ _)

lemma sung_chant [IntegrationTheory] (w) : Song.Sung (chant w) := by
  refine ⟨chord_chant w,fun i p => ?_⟩
  filter_upwards [fades_ink w i p, tail_m] with m h hm
  intro a; simpa [chant,lead,hm] using h a

lemma Rev.answer (g : Rev w) : Song.Rev (chant w) := by
  intro i m a; unfold chant; tune_play [g]

@[tune_rule] lemma chant_move [ArcTheory] {v} (h : Arc v) : Arc (fun t => chant (v t)) :=
  fun _ _ _ => by unfold chant; tune_play [h]

/-! ## Power normalization -/

def weaveLine (w : Letters) (i : Fin 2) := weave (seed i) (ink w i 1 0)

lemma expand (w i) :
    (chant w).crowd i = grain (seed i) + weaveLine w i + ∑ a, grain (ink w i 1 a) := by
  simp only [Song.crowd, chant, lead_one, Fin.sum_univ_two, Tune.r0, Tune.r1, zero_add]
  rw [grain_add, ← add_assoc]; rfl

@[tune_rule] lemma chord_weaveLine (w i) : Chord 0 (weaveLine w i) := by
  unfold weaveLine; tune_play []

@[tune_rule] lemma thin_weaveLine (w i) : Thin (weaveLine w i) := by
  unfold weaveLine; tune_play []

@[tune_rule] lemma Rev.echo_weaveLine (h : Rev w) (i) : Echo true false (weaveLine w i) := by
  unfold weaveLine; tune_play [h]

@[tune_rule] lemma Size.weight_weave (h : Size w) (i) :
    Price (-τVal + inkVal) (weaveLine w i) := by unfold weaveLine; tune_play [h]

variable [ArcTheory]

@[tune_rule] lemma weaveLine_move {v} (h : Arc v) (i) : Arc (fun t => weaveLine (v t) i) := by
  unfold weaveLine; tune_play [h]

def weight (w : Letters) (i : Fin 2) := (mass ((chant w).crowd i)).re

variable [IntegrationTheory]

@[tune_rule] lemma weight_move {v} (h : Arc v) (i) : Arc (fun t => weight (v t) i) := by
  unfold weight; tune_play [h]

variable [Soft.LogTheory]

section
omit [ArcTheory]

lemma weight_real (w i) : mass ((chant w).crowd i) = KC.ofK (weight w i) := by
  have h := (Song.real_crowd (chant w) i).mass.plus
  ext
  · simp [weight]
  · rw [KC.ofK_im]; apply neg_eq_self.mp
    simpa using congrArg KC.im h

lemma Size.tangent (h : Size w) (i) : Price (1.9*wordVal) (weight w i - 1) := by
  rw [weight,expand,map_add,map_add,mass_seed,weaveLine,ink_span,Poem.tangent,add_zero,
    KC.add_re, KC.one_re,add_sub_cancel_left]
  tune_price [h]
  tune_time

@[tune_rule] lemma Size.weight_exact (h : Size w) (i) : ExactPrice 0 (weight w i) :=
  (Scale.lift .one ((h.tangent i).high (by tune_time))).exactPrice one_ne_zero

variable [Ridge]

def play (j : Center) (P : Power) (w : Letters) : Tune where
  voice := chant w
  tilt := tilt w
  scale i := P i / weight w i.rev
  level i := Round.S j i * (Vortex.Book.E i + shift (pair w) i)

variable {j : Center} {P : Power}

lemma Size.hit (h : Size w) (j P i) :
    mass ((play j P w).shape i) = KC.ofK (P i) := by
  unfold Tune.shape play
  rw [mass.map_smul_of_tower,weight_real,KC.smul_def,← KC.ofK_mul,
    div_mul_cancel₀ _ (h.weight_exact _).ne_zero]

lemma Size.scale_near (h : Size w) (g : Nearby j P) (i) :
    Price (1.9*wordVal) ((play j P w).scale i - Round.S j i) := by
  change Price _ (_ / _ - _)
  rw [div_sub' (h.weight_exact _).ne_zero, ← sub_sub_sub_cancel_right (P i) _ (Round.S j i),
    ← sub_one_mul]
  have d : Price (s 275) (P i - Round.S j i) := g i
  tune_price [d,h.tangent,h]
  tune_time

variable [Ridge.Valid]

lemma Size.full (h : Size w) (g : Nearby j P) : (play j P w).Full P := by
  have sh i := Scale.lift (Round.S_sh j i) ((h.scale_near g i).high (by tune_time))
  refine {
    toSung := sung_chant w
    weight := h.chant_price
    slight := h.slight
    bright := fun i => (sh i).exactPrice (Ridge.Valid.power_pos j i).ne'
    positive := fun i => (sh i).pos (Ridge.Valid.power_pos j i)
    volume := ?_
    hit := h.hit j P
    close := ?_ }
  · simp only [play]
    tune_price [Vortex.Book.model.level, h]
    tune_time
  · intro i a
    simp only [play,Pi.sub_apply,chant,lead_one,add_sub_cancel_left]
    exact h.ink_main i a

omit [Ridge.Valid] [IntegrationTheory] [Soft.LogTheory] in
lemma Rev.play_rev (f : Rev w) (j P) : (play j P w).Rev :=
  ⟨f.answer,f.flag⟩

end
variable [Ridge] [Ridge.Valid] {j : Center}

lemma play_moves {v U} (a : Arc v) (b : Arc U)
    (h : ∀ t ∈ delta, Size (v t)) (g : ∀ t ∈ delta, Nearby j (U t)) :
    Tune.Moving (fun t => play j (U t) (v t)) where
  good t ht := ((h t ht).full (g t ht)).toGood
  voice := chant_move a
  tilt := tilt_move a
  scale := by simp only [play]; tune_play [a,b,h]; assumption
  level := by simp only [play]; tune_play [a]

end Letters

/-! ## Source update -/

namespace Letters
open scoped Scale
variable [Vortex.Book] [FourierTheory]

def offset (w : Letters) (i : Fin 2) :=
  fog (weaveLine w i.rev) - r (shift (pair w) i)

variable [ElemTheory] [IntegrationTheory] [ArcTheory]

/-- Linearization. -/
def lin (w : Letters) : Song :=
  fun i m a => sch ((m : ℕ)*Round.kap i) (tree i) (ink w i m a)
    + offset w i * lead i m a

variable [Soft.LogTheory] {w : Letters}

@[tune_rule] lemma Size.price_offset (h : Size w) (i) : Price inkVal (offset w i) := by
  unfold offset; tune_price [h]; tune_time

@[tune_rule] lemma chord_offset (w i) : Chord 0 (offset w i) := by unfold offset; tune_play []

@[tune_rule] lemma Rev.echo_offset (f : Rev w) (i) : Echo true false (offset w i) := by
  unfold offset; tune_play [f]

@[tune_rule] lemma offset_move {v} (a : Arc v) (i) : Arc (fun t => offset (v t) i) := by
  unfold offset; tune_play [a]

@[tune_rule] lemma chord_lin (w i m a) : Chord (solo i m) (lin w i m a) := by
  unfold lin; tune_play []

@[tune_rule] lemma Rev.echo_lin (f : Rev w) (i m a) : Echo true false (lin w i m a) := by
  unfold lin; tune_play [f]

@[tune_rule] lemma lin_move {v} (a : Arc v) : Arc (fun t => lin (v t)) :=
  fun _ _ _ => by unfold lin; tune_play [a]

lemma fade_lin (w i) : Fades (lin w i) := by
  intro p
  filter_upwards [fades_ink w i p, tail_m] with m h hm
  intro a
  simp [lin,lead,hm]
  exact price_sch (by tune_exact []; tune_time) (price_tree _) (h a)

variable [Ridge]

/-- Update the physical sources. -/
def revise (j : Center) (w : Letters) (y : Song) : Song :=
  fun i m a => lin w i m a - (Round.S j i)⁻¹ • y i m a

/-- Update the corresponding unit-slot. -/
def page (j : Center) (w : Letters) (y : Song) : TextPage :=
  fun i a => (channel i).pack (fun m => revise j w y i m a)

variable [Ridge.Valid] {j : Center} {y : Song}

lemma sung_revise (f : Song.Sung y) (j w) : Song.Sung (revise j w y) where
  chord := by unfold revise; tune_play [f.chord]
  fade i p := by
    filter_upwards [fade_lin w i p, f.fade i p] with m h g
    intro a; unfold revise; tune_price [h,g]; price []

lemma Rev.page_clear (g : Rev w) (f : Song.Sung y) (r : Song.Rev y) (j) : Clear (page j w y) :=
  fun i a => (channel i).echo_pack (((sung_revise f j w).fade i).eval a) (by
    unfold Song.Rev at r; unfold revise; tune_play [g,r])

omit [Ridge.Valid] in
@[tune_rule] lemma revise_move {v Y} (a : Arc v) (b : Arc Y) (j) :
    Arc (fun t => revise j (v t) (Y t)) :=
  fun _ _ _ => by unfold revise; tune_play [a,b]

lemma page_move {v Y} (a : Arc v) (b : Arc Y) (f : ∀ t ∈ delta, Song.Sung (Y t)) (j) :
    Arc (fun t => page j (v t) (Y t)) :=
  fun i c => (channel i).arc_pack (by tune_play [a,b]) (fun t ht =>
    ((sung_revise (f t ht) j _).fade i).eval c)

/-- At fixed point only the linear defects remain. -/
lemma y_eq (f : Song.Sung y) (fp : page j w y = w.2) (i m a) :
    y i m a = Round.S j i • (lin w i m a - source w i m a) := by
  have r := sung_revise f j w
  have h : source w i m a = revise j w y i m a := by
    rw [source,← fp,page]
    exact (channel i).get ((r.fade i).eval a) (fun n => r.chord i n a) _
  rw [h,revise,sub_sub_cancel,smul_smul,mul_inv_cancel₀ (Scale.exact_S j i).ne_zero,one_smul]

lemma page_fp (f : Song.Sung y) (fp : page j w y = w.2) : Tune.Defective y := by
  obtain ⟨α,t,h⟩ := pair_solves (pair w)
  refine ⟨?_,(fun i => Round.S j i * α i),Round.S j 0 • t,?_,?_⟩
  · intro i m hm
    funext a
    obtain ⟨z,g⟩ := line_solves i m (source w i m a)
    rw [y_eq f fp,lin,ink,ite_eq_right (fun e => hm e.1),g,(chord_source w i m a).self]
    simp [lead,hm]
  · intro i
    rw [y_eq f fp,lin,ink_span,lead_one,Tune.r0,offset,weaveLine,ink_span, PNat.one_coe,
      Nat.cast_one,one_mul,h]
    have p : note (solo i 1) (pair w i) = source w i 1 0 := (chord_source w i 1 0).self
    rw [p,add_sub_cancel_left, ← smul_mul_assoc]
    congr 1
    rw [smul_add]
    congr 1
    · rw [← smul_smul]; simp only [KC.smul_def,map_mul,c_ofK]; rfl
    · split
      · subst i
        simp only [slant, Finset.smul_sum, Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc]
        rfl
      · exact smul_zero _
  · intro i
    obtain ⟨z,g⟩ := line_solves i 1 (source w i 1 1)
    refine ⟨Round.S j i • z, ?_⟩
    rw [y_eq f fp,lin,ink,ite_eq_right (by decide),g,(chord_source w i 1 1).self,lead_one,Tune.r1]
    simp only [ite_true,mul_zero,add_zero,add_sub_cancel_left,KC.smul_def,map_mul,c_ofK,mul_assoc]
    rfl

/-! ## Gain in this update -/

namespace Size

variable {P : Power} {g : Pitch} (h : Size w) (p : Nearby j P) (pg : Price 0 g)
include h p pg

lemma potential (i) :
    Price (1.8*wordVal) ((play j P w).potential g i - Round.S j i • (tree i + offset w i)) := by
  let z := grain (seed i.rev) + weaveLine w i.rev
  have thin : Thin z := by unfold z; tune_play []
  have rhs : Round.S j i • (tree i + offset w i) =
      fog (Round.S j i • z) - r ((play j P w).level i) := by
    rw [tree,offset,fog_smulK thin]
    unfold z
    rw [fog_add (by tune_play []) (by tune_play []),sub_add_sub_comm,smul_sub]
    simp only [play,map_mul,map_add]
    rfl
  rw [rhs,Tune.potential,sub_sub_sub_cancel_right,add_sub_right_comm]
  have hg := (h.full p).toGood
  have e : Price (inkVal+inkVal) ((play j P w).voice.crowd i.rev - z) := by
    simp only [play,expand,z,add_sub_cancel_left]
    tune_play [h]
  unfold Tune.shape
  tune_price +contrast [hg,h.scale_near p,e,thin,pg]
  tune_time

section
omit h p pg

omit [Vortex.Book] [Soft.LogTheory] in
lemma scale (j i) (m : ℕ) (V x : R) :
    sch (m*Round.k j i) (Round.S j i • V) x = Round.S j i • sch (m*Round.kap i) V x := by
  rw [sch_eq,sch_eq,smul_add,smul_mul_assoc]
  congr 1
  rw [← smul_mul_assoc]
  congr 1
  change _ = r _ * _
  rw [← map_mul]; congr 1
  rw [mul_pow,mul_pow,← Round.k_sq j i]
  simp only [mul_inv_rev]
  linear_combination ((m:K)^2)⁻¹ * (Round.k j i ^ 2)⁻¹ * 2⁻¹ *
    (mul_inv_cancel₀ (Scale.exact_S j i).ne_zero)

omit [Ridge] [Ridge.Valid] in
lemma lin_scale (w i m a) :
    sch (((m : ℕ+) : ℕ)*Round.kap i) (tree i + offset w i) (chant w i m a) =
      lin w i m a + offset w i * ink w i m a := by
  have e : sch ((m:ℕ)*Round.kap i) (tree i) (lead i m a) = 0 := by
    unfold lead
    split
    · subst m; simp [Tune.refrain]; split
      · exact eigen i
      · exact map_zero _
    · exact map_zero _
  rw [sch_eq] at e
  rw [lin,chant,sch_eq,sch_eq,map_add]
  linear_combination e

end

lemma model (i m a) :
    Price (1 + word m) ((play j P w).model j g i m a - Round.S j i • lin w i m a) := by
  apply Price.sub_trans (b := sch ((m:ℕ)*Round.k j i) (Round.S j i • (tree i + offset w i))
    ((play j P w).voice i m a))
  · rw [Tune.model,sch_eq,sch_eq]
    tune_price +contrast [(h.full p).toGood,h.potential p pg,Round.kAct_error]
    unfold word verse; split <;> tune_time
  · rw [scale,← smul_sub]
    simp only [play, lin_scale, add_sub_cancel_left]
    tune_price [h]
    unfold word; split <;> tune_time

lemma page_gain (f : (play j P w).Fidelity j g y) : Price 1 (page j w y) := by
  intro i a
  apply (channel i).price_pack (((sung_revise f.toSung j w).fade i).eval a)
  intro m
  change Price (1 + word m) _
  have d : Price (1 + word m) (y i m a - Round.S j i • lin w i m a) := by
    apply Price.sub_trans _ (h.model p pg i m a)
    apply (f.leading i m a).mono
    unfold word verse; split <;> tune_time
  rw [revise,← inv_smul_smul₀ (Scale.exact_S j i).ne_zero (lin w i m a), ← smul_sub]
  tune_price [d.sub_symm]
  price []

end Size
end Letters

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac
