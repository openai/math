module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Rhyme

/-!
# Balancing by force and polarization tests

The remaining profile updates, and recovery of the response from
phase information.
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

lemma boostPrice {A : Type} [Prices A] {x : A} {p q : ℝ} (h : Price q x)
    (step : ∀ r, r ≤ p → Price (r - 1) x → Price r x) : Price p x := by
  have aux (n : ℕ) (r) (hr : r ≤ p) (hle : r - q ≤ n) : Price r x := by
    induction n generalizing r with
    | zero => exact h.mono (by price [show r - q ≤ 0 by simpa using hle])
    | succ n ih =>
      rw [Nat.cast_succ] at hle
      exact step r hr (ih _ (by price [hr]) (by price [hle]))
  obtain ⟨n,hn⟩ := exists_nat_gt (p-q)
  exact aux n _ le_rfl hn.le

lemma nearPrice {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A] {x y : A} {p : ℝ}
    (h : Price p x) (d : Price p (y-x)) : Price p y := by
  simpa using d.add h

variable [Request] [Design] [Block]

/-- Balancing condition: the (scaled) negative force due to pitch
if the effective equations were exact, with the sign as defined below. -/
def load (P : Power) (g : Pitch) : KV 2 := -(∑ i, P i.rev • g i)

variable [Radii.Spec] [Arts] [FourierTheory] [Vortex.Book]

namespace Tune

variable {P : Power} {M : Tune} {y : Song} {g : Pitch}

variable [ElemTheory] [IntegrationTheory] [ArcTheory] [Soft.LogTheory]

/-! ## Force on the ring -/

section
variable [Ridge]

lemma Full.load (s : M.Full P) (j g) :
    M.pull (M.model j g) = εZ • RawVac.load P g := by
  funext a
  have single (i) :
      M.scale i.rev *
        (mass (∑ b, weave (M.model j g i 1 b) (dz a (M.voice i 1 b)))).re =
      -(mass (dz a (fog (M.shape i)) * M.shape i.rev)).re - εZ * g i a * P i.rev := by
    have d : dz a (M.potential g i) = dz a (fog (M.shape i)) + r (εZ * g i a) := by
      rw [potential,map_sub,map_add,dz_r,sub_zero,(dz a).map_smul_of_tower,dz_slant,map_mul]
      rfl
    have e : mass (∑ b, weave (M.model j g i 1 b) (dz a (M.voice i 1 b))) =
        -mass (dz a (M.potential g i) * M.voice.crowd i) := by
      rw [Song.crowd,Finset.mul_sum,map_sum,map_sum,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => force (s.thin i 1 b) (real_potential M g i) a _
    have rev : M.scale i.rev • M.voice.crowd i = M.shape i.rev := by rw [shape,Fin.rev_rev]
    rw [e,← KC.smul_re, smul_neg, ← mass.map_smul_of_tower,
      ← mul_smul_comm,rev,d,add_mul,map_add, ← c_ofK,mass_c_mul,s.hit,
      ← KC.ofK_mul,KC.neg_re,KC.add_re,KC.ofK_re]
    ring
  have pair : mass (dz a (fog (M.shape 0)) * M.shape 1) =
      -mass (dz a (fog (M.shape 1)) * M.shape 0) :=
    fog_exchange (s.thin_shape _) (s.thin_shape _) a
  simp only [pull,single]
  simp only [RawVac.load,Fin.sum_univ_two, Pi.neg_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul, show (0 : Fin 2).rev = 1 from rfl, show (1 : Fin 2).rev = 0 from rfl,pair,KC.neg_re]
  ring

lemma Full.pull_price {j} (s : M.Full P) (d : M.Fidelity j g y) :
    Price (1.7*εVal) (M.pull y - εZ • RawVac.load P g) := by
  have e i : Price (-τVal + 1.8*εVal) (y i 1 - M.model j g i 1) := d.leading i 1
  rw [← s.load j]
  intro a
  rw [Pi.sub_apply]
  unfold pull weave
  tune_price +contrast [e,s.toGood]
  tune_time

end

/-! ## Spin test -/

section
variable [Ridge]

def handle (M : Tune) (j : Center) (i : Fin 2) :=
  M.scale i * (Round.wind i.rev / Round.kAct j i.rev)

def latch (M : Tune) (j : Center) (i : Fin 2) :=
  M.handle j i * (Round.wind i.rev / Round.kap i.rev)^2

/-- Leading coefficient in the polarization test. -/
def key (M : Tune) (j : Center) (i : Fin 2) :=
  2 * (2*hZ^2/Round.kAct j i) * M.latch j i

variable [Ridge.Valid]

section
open scoped Scale
omit [ElemTheory] [IntegrationTheory] [ArcTheory] [Soft.LogTheory] [Vortex.Book] [FourierTheory] [Arts]

@[tune_rule] lemma Good.handle (s : M.Good) (j i) : ExactPrice 0 (M.handle j i) := by
  unfold Tune.handle; tune_exact [s]; tune_time

@[tune_rule] lemma Good.latch (s : M.Good) (j i) : ExactPrice 0 (M.latch j i) := by
  unfold Tune.latch; tune_exact [s]; tune_time

@[tune_rule] lemma Good.key (s : M.Good) (j i) :
    ExactPrice (2*hVal + 3*τVal) (M.key j i) := by
  unfold Tune.key; tune_exact [s]; tune_time

omit [Ridge.Valid] in
@[tune_rule] lemma Moving.key {X} (s : Moving X) (j i) :
    Arc (fun t => (X t).key j i) := by unfold Tune.key latch handle; tune_play [s]

end

omit [Vortex.Book] [Ridge.Valid] in
lemma Good.curl_handle (s : M.Good) (j i) :
    M.curl j i =
      M.handle j i • ∑ a, dz a (fog (coord a * M.voice.crowd i.rev)) := by
  have e a : M.current j i a =
      M.handle j i • (rim a * M.voice.crowd i.rev) := by
    simp only [current,shape,tiltField,Tune.handle,map_mul,Algebra.smul_def,
      show algebraMap K R = r from rfl]
    ring
  have thin a := (s.thin_crowd i.rev).mul_left (coord a)
  rw [curl,e,e]
  simp only [rim, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul]
  rw [smul_neg, ← neg_smul]
  rw [fog_smulK (thin _),fog_smulK (thin _),
    Derivation.map_smul_of_tower,Derivation.map_smul_of_tower,
    Fin.sum_univ_two,smul_add,neg_smul,sub_neg_eq_add]

omit [ElemTheory] [IntegrationTheory] [ArcTheory] [Soft.LogTheory] [Ridge] [Ridge.Valid] in
lemma Full.crowd (s : M.Full P) (i) :
    Price (inkVal - τVal) (M.voice.crowd i - grain (seed i)) := by
  have e : grain (seed i) = ∑ a, grain (refrain i a) := by simp [grain]
  rw [e,Song.crowd]
  tune_price +contrast [s.close,s.toGood]
  tune_time

lemma Full.latch (s : M.Full P) (j i) :
    Price (0.99*τVal) (mass (M.curl j i * grain (seed i)) + KC.ofK (M.latch j i)) := by
  rw [s.curl_handle,smul_mul_assoc,mass.map_smul_of_tower,KC.smul_def,
    Tune.latch,KC.ofK_mul,← mul_add]
  rw [← zero_add (0.99*τVal)]
  apply (s.handle j i).price.ofK.mul
  have v := spin_virial i.rev
  rw [Fin.rev_rev] at v
  apply nearPrice v
  rw [add_sub_add_right_eq_sub]
  tune_price +contrast [@Thin.mul_left, s.crowd, s.toGood]
  tune_time

omit [Soft.LogTheory] [Ridge.Valid] in
lemma off (M : Tune) (j i) :
    wr (refrain i) (kick (M.tilt i) (M.spin j i) (refrain i)) =
      (-2 * KC.ofK (wide (M.tilt i)) * M.tilt i) * KC.ofK (2*hZ^2/Round.kAct j i) *
        mass (M.curl j i * grain (seed i)) := by
  rw [wr,r1,mul_zero,sub_zero,kick_off _ _ _ (r1 i),r0,spin, ← mass_c_mul,
      map_mul R.c (_ * _) (KC.ofK _),c_ofK,grain]
  simp only [Algebra.smul_def,show algebraMap K R = r from rfl]
  congr 1
  ring

/-- Leading polarization test. -/
lemma Full.tilt {j} (s : M.Full P) (d : M.Fidelity j g y) (i) :
    Price (2*hVal + 3.2*τVal) (M.wronskian y i - M.key j i • M.tilt i) := by
  apply ((d.fine i).mono (by tune_time)).sub_trans
  apply Price.sub_trans (b := wr (refrain i) (kick (M.tilt i) (M.spin j i) (refrain i)))
  · unfold wr
    tune_price +contrast [s.close,s.toGood]
    tune_time
  rw [off]

  have k : M.key j i • M.tilt i =
      (-2 * KC.ofK 1 * M.tilt i) * KC.ofK (2*hZ^2/Round.kAct j i) *
        (-KC.ofK (M.latch j i)) := by
    rw [KC.smul_def,key,KC.ofK_mul,KC.ofK_mul 2,KC.ofK_ofNat,KC.ofK_one]
    ring
  have a := s.latch j i
  rw [← sub_neg_eq_add] at a
  rw [k]
  tune_price +contrast [a,wide_diff (s.slight i),s.toGood]
  tune_time

end

/-! ## Recovery from tests -/

namespace Full

variable {p : ℝ}
variable (s : M.Full P) (u : Price (p-1) y)
include s u

section
omit [ElemTheory] [ArcTheory]

lemma hear_minus (hw : M.wronskian y = 0) (i) (hz : ∃ z, y i 1 1 = R.c z * seed i) :
    Price p (y i 1 1) := by
  have near : Price (p + τVal) (wr (refrain i) (y i 1)) := by
    have d : Price (p+τVal) (M.wronskian y i - wr (refrain i) (y i 1)) := by
      unfold wronskian wr
      tune_price +contrast [s.close,u]
      price []
    simpa [hw] using d.sub_symm
  obtain ⟨z,hz⟩ := hz
  have e : wr (refrain i) (y i 1) = z := by
    rw [wr,r1,mul_zero,sub_zero,r0,hz,mul_left_comm,mass_c_mul, ← grain,mass_seed,mul_one]
  rw [e] at near
  rw [hz]; tune_price [near]; price []

lemma hear_phase (h : Price (p + 10*τVal) (M.phase y)) (i) {α : K} {w : R}
    (r : conj w = w) (hz : y i 1 0 = (R.c (α • KC.I) + w) * seed i) :
    Price (p + 10*τVal) α := by
  have near : Price (p + 10*τVal) (mass (∑ a, conj (refrain i a) * y i 1 a)).im := by
    apply nearPrice (h i)
    apply Price.sub_symm
    unfold phase
    tune_price +contrast [s.close,u]
    price []

  have e : (mass (w * grain (seed i))).im = 0 := by
    apply neg_eq_self.mp
    rw [← KC.conj_im,← mass_cj,map_mul,r,cj_grain]
  rw [Fin.sum_univ_two,r0,r1,map_zero,zero_mul,add_zero,hz,mul_left_comm, ← grain,
    add_mul,map_add,mass_c_mul,mass_seed,mul_one,KC.add_im,e] at near
  simpa using near

end

lemma hear_pull (hp : M.pull y = 0) (a) :
    Price (p + 2*τVal)
      (∑ i, M.scale i.rev * (mass (weave (y i 1 0) (dz a (seed i)))).re) := by
  have d : Price (p + 2*τVal)
      (M.pull y a - ∑ i, M.scale i.rev *
        (mass (∑ b, weave (y i 1 b) (dz a (refrain i b)))).re) := by
    unfold pull weave
    tune_price +contrast [s.close,s.toGood,u]
    price []
  simpa only [hp,Pi.zero_apply,sub_zero,Fin.sum_univ_two,r0,r1,map_zero,weave,
    zero_mul,mul_zero,add_zero] using d.sub_symm

lemma hear_step (d : Defective y) (h : Price (p + 10*τVal) (M.phase y))
    (hw : M.wronskian y = 0) (hp : M.pull y = 0) : Price p y := by
  obtain ⟨high,α,t,hz,hm⟩ := d
  let b := fun i : Fin 2 => if i = 0 then slant t else 0
  have close i : Price (p+9*τVal) (y i 1 0 - b i * seed i) := by
    have a := s.hear_phase u h i (by split <;> simp) (hz i)
    rw [hz,add_mul,add_sub_cancel_right]
    tune_price [a]
    price []

  have ht : Price (p+2*τVal) t := by
    intro a
    have e : Price (p+2*τVal) (∑ i, M.scale i.rev *
        (mass (weave (b i * seed i) (dz a (seed i)))).re) := by
      apply nearPrice (s.hear_pull u hp a)
      apply Price.sub_symm
      unfold weave
      tune_price +contrast [close,s.toGood]
      price []
    have z : weave 0 (dz a (seed 1)) = 0 := by simp [weave]
    have r : Price (p+2*τVal) (M.scale 1 * t a) := by
      simpa [b,z,trans_seed] using e
    simpa [(s.bright 1).ne_zero] using r.div (s.bright 1).low
  intro i m
  by_cases hy : m = 1
  · subst m
    have ha : Price p (y i 1 0) := by
      apply nearPrice (x := b i * seed i)
      · unfold b; tune_price (cap := p+2*τVal) [ht]; price []
      · exact (close i).mono (by price [])
    intro a
    fin_cases a
    · exact ha
    · exact s.hear_minus u hw i (hm i)
  · rw [high i m hy]; exact .zero

end Full

lemma Full.audible (s : M.Full P) (d : Defective y)
    (hw : M.wronskian y = 0) (hp : M.pull y = 0) : M.Audible y := by
  refine ⟨d.1,fun p h => ?_⟩
  obtain ⟨q,hq⟩ := exists_price (fun i => y i 1)
  have u : Price q y := by
    intro i m
    by_cases z : m = 1
    · subst m; exact hq i
    · rw [d.1 i m z]; exact .zero
  exact boostPrice u (fun _ hr z => s.hear_step z d (h.mono (by price [hr])) hw hp)

end Tune

/-! ## Lyric slots and update theorem -/

abbrev loadVal : ℝ := s 290

abbrev Lyrics := KV 2 × Letters

namespace Lyrics

def trim (x : Lyrics) : KV 2 := mon loadVal • x.1

def Rev (x : Lyrics) := x.1 1 = 0 ∧ Letters.Rev x.2

variable {x : Lyrics}

section
omit [Vortex.Book] [FourierTheory]

lemma choir : Choir Rev :=
  .prod (S := fun z : KV 2 => z 1 = 0)
    ⟨rfl, fun h g _ => by simp [h,g],
      fun e h => ((e.limZ.apply 1).congr (Eventually.of_forall h)).uniq (.const _)⟩ Letters.choir

omit [Arts]

lemma price_trim (h : Price 0 x) : Price loadVal (trim x) := by
  unfold trim; tune_price [h]; tune_time

lemma Rev.trim (h : Rev x) : Lyrics.trim x 1 = 0 := by simp [Lyrics.trim,h.1]

@[tune_rule] lemma arc_trim {v} (h : Arc v) : Arc (fun t => trim (v t)) := by
  unfold trim; tune_play [h]

end

variable [Ridge]

def tune (j : Center) (P : Power) (x : Lyrics) := Letters.play j P x.2

lemma Rev.tune (h : Rev x) (j P) : (Lyrics.tune j P x).Rev := h.2.play_rev j P

variable [IntegrationTheory] [ArcTheory] [ElemTheory]

def step (j : Center) (P : Power) (x : Lyrics) (y : Song) : Lyrics :=
  let M := tune j P x
  (x.1 - (mon loadVal * εZ)⁻¹ • M.pull y,
   fun i => x.2.1 i - (mon tiltVal * M.key j i)⁻¹ • M.wronskian y i,
   Letters.page j x.2 y)

variable [Soft.LogTheory] [Ridge.Valid] {j : Center} {P : Power} {y : Song} {g : Pitch}

omit [ArcTheory] [ElemTheory] in
lemma full (p : Nearby j P) (h : Price 0 x) : (tune j P x).Full P :=
  Letters.Size.full h.2 p

lemma Rev.answer (r : Rev x) (s : Song.Sung y) (f : Song.Rev y) (j P) :
    Rev (step j P x y) := by
  have e := r.tune j P
  refine ⟨?_, fun i => (r.2.1 i).sub ((e.wronskian f i).smul _), r.2.page_clear s f j⟩
  simp [step,r.1,e.pull f]

/-- The Lyric update makes a uniform gain over all the assigned orders. -/
lemma gain (p : Nearby j P) (h : Price 0 x) (pg : Price 0 g)
    (e : load P g = trim x) (d : (tune j P x).Fidelity j g y) :
    Price 1 (step j P x y) := by
  have s := full p h
  unfold step; dsimp only
  refine ⟨?_,fun i => ?_, Letters.Size.page_gain h.2 p pg d⟩ <;> dsimp only
  · have a := (s.pull_price d).sub_symm
    rw [e,trim,smul_smul,mul_comm εZ] at a
    have ne := ((ExactPrice.mon loadVal).mul Scale.exact_ε).ne_zero
    rw [← inv_smul_smul₀ ne x.1, ← smul_sub]
    tune_price [a]; tune_time
  · have a := (s.tilt d i).sub_symm
    have t : (tune j P x).tilt i = mon tiltVal • x.2.1 i := rfl
    rw [t,smul_smul,mul_comm _ (mon _)] at a

    have ne := ((ExactPrice.mon tiltVal).mul (s.key j i)).ne_zero
    rw [← inv_smul_smul₀ ne (x.2.1 i), ← smul_sub]
    tune_price [a,s.toGood]; tune_time

lemma audible (p : Nearby j P) (h : Price 0 x) (s : Song.Sung y)
    (fp : step j P x y = x) : (tune j P x).Audible y := by
  have t := full p h
  apply t.audible (Letters.page_fp s (congrArg (fun z => z.2.2) fp))
  · funext i
    simpa [step,(mon_pos _).ne',(t.key j i).ne_zero] using congrArg (fun z => z.2.1 i) fp
  · simpa [step,(mon_pos _).ne',Scale.exact_ε.ne_zero] using congrArg Prod.fst fp

variable {v : K → Lyrics} {U : K → Power}

omit [ElemTheory] in
lemma moving (a : Arc U) (b : Arc v)
    (p : ∀ t ∈ delta, Nearby j (U t)) (h : ∀ t ∈ delta, Price 0 (v t)) :
    Tune.Moving (fun t => tune j (U t) (v t)) :=
  Letters.play_moves b.2 a (fun t ht => (h t ht).2) p

lemma step_moves {Y} (s : Tune.Moving (fun t => tune j (U t) (v t)))
    (a : Arc v) (b : Arc Y) (f : ∀ t ∈ delta, Song.Sung (Y t)) :
    Arc (fun t => step j (U t) (v t) (Y t)) := by
  unfold step
  have c : Arc (fun t => Letters.page j (v t).2 (Y t)) := Letters.page_move a.2 b f j
  tune_play [a,b,c,s,s.good]
  assumption

end Lyrics

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac
