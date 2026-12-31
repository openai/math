module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.Deck
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.Harvest
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.PulseOrder
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.IsSlots.SlotLattice
import OAI.NumberTheory.Langlands.StepInduction
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Residual lower bound: harvesting lemma
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

namespace Dub
open ArithmeticIntersections Arith Real Filter Topology
open scoped Ac

variable {B : Base} {E : GField}

namespace Bar
variable (b : Bar) (x : ℝ) (g : E.G)

def lands (f : Profile E.G) (v : FinPlace E) (d : ℝ) :=
  ∃ c : Bar, ∃ y h, c.tile y h ≤ f ∧ Contact v 1 b x g c y h d

variable {b x g} {f : Profile E.G} {v : FinPlace E} {d : ℝ}

lemma lands.positive (h : b.lands x g f v d) :
    0 < f (.ofAdd (x + logPrime v.p + b.len), g * v.arFrob ℚ) := by
  obtain ⟨c,y,r,h,a⟩ := h
  refine lt_of_lt_of_le ?_ (h _)
  have l := a.left
  have u := a.right
  simp only [Int.cast_one, one_mul] at l u
  rw [c.inside]
  swap
  · exact ⟨⟨l.trans_lt (lt_add_of_pos_right _ b.span),u⟩,
      show g * v.arFrob ℚ = r by rw [a.frob,zpow_one]⟩
  exact c.thick

lemma lands.mono (h : b.lands x g f v d) {f' : Profile E.G} (le : f ≤ f') :
    b.lands x g f' v d :=
  let ⟨_,_,_,p,t⟩ := h
  ⟨_,_,_,p.trans le,t⟩

lemma onset_aux [Source E] {s : ℝ} (hs : 0 < s) {bars : ℕ → Bar}
    (hl : Tendsto (fun n => (bars n).len) atTop (𝓝 0))
    (ha : Tendsto (fun n => (bars n).age) atTop (𝓝 0))
    (hf : f.Step) (g : E.G) :
    ∀ᶠ n in atTop, ∀ᶠ x in atBot,
      Harvest ((bars n).lands x g f) (f.moment / exp s) := by
  let P (f : Profile E.G) := ∀ᶠ n in atTop, ∀ᶠ x in atBot,
      Harvest ((bars n).lands x g f) (f.moment / exp s)
  have base : P 0 := Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Harvest.zero.mono (by simp)
  have little (c : Bar) (l : c.len < s) (y) (h : E.G) : P (c.tile y h) := by
    have t : Tendsto (fun n => yield E (bars n) c) atTop (𝓝 (c.mass E)) := by
      simpa [yield, mass] using (((tendsto_const_nhds (x := c.len)).sub hl).const_mul c.age
        |>.sub (ha.mul_const c.len)).div_const (voices E)
    have lt : (c.tile y h).moment / exp s < c.mass E * exp y :=
      (div_lt_iff₀ (exp_pos _)).mpr ((c.upper ..).trans_lt <|
        mul_lt_mul_of_pos_left (exp_lt_exp.mpr l) (mul_pos c.mass_pos (exp_pos y)))
    filter_upwards [(t.mul_const (exp y)).eventually (le_mem_nhds lt)] with n k
    obtain ⟨K,p⟩ := contacts_up (bars n) c g h
    filter_upwards [eventually_le_atBot (y-K)] with x hx
    exact ((p (show K ≤ y-x by linarith)).mono k).mp fun _ _ _ m => ⟨_,_,_,le_rfl,m⟩
  refine hf.induction P hs base ?_ ?_
  · intro y z u v h _
    let a := f (.ofAdd z,h)
    rcases (show 0 ≤ a from f.nonneg _).eq_or_lt with e | p
    · have k : Profile.colored y z {h} a = 0 := by
        ext
        simp [Profile.colored, Profile.coe_bar,← e]
      exact k.symm ▸ base
    · simpa [tile,a] using little ⟨_,_,sub_pos.mpr u,p⟩ v y h
  · intro y z _ _ _ _ disj p q
    filter_upwards [p,q] with n m k
    filter_upwards [m,k] with x m k
    rw [show (y ⊔ z).moment / _ = y.moment / exp s + z.moment / exp s by
      rw [Apart.sup_eq disj, Profile.moment_add, add_div]]
    refine (m.add k (fun v _ _ h h' =>
      (disj _).elim h.positive.ne' h'.positive.ne')).mp ?_
    exact fun _ _ _ => Or.rec (fun t => t.mono le_sup_left) (fun t => t.mono le_sup_right)

lemma onset [Source E] (hf : f.Step) {s : ℝ} (hs : 0 < s) (g : E.G) :
    ∃ b : Bar, b.mass E < 1 ∧ ∀ᶠ x in atBot,
      Harvest (b.lands x g f) (f.moment / exp s) := by
  let a (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
  let b n : Bar := ⟨a n,a n,by unfold a; positivity, by unfold a; positivity⟩
  have t : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have u : Tendsto (fun n => (b n).mass E) atTop (𝓝 0) := by
    simpa [b,mass] using (t.mul t).div_const (voices E)
  obtain ⟨n,m,k⟩ := ((u.eventually (gt_mem_nhds zero_lt_one)).and
    (onset_aux hs (bars := b) t t hf g)).exists
  exact ⟨_,m,k⟩

end Bar

end Dub
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Static slot arithmetic by harvest
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

namespace Dub
open ArithmeticIntersections Arith Real Filter Topology
open scoped Ac

variable {B : Base} {E : GField}

variable [B.Regular]

lemma weight_eq (v : FinPlace E) : (pl B v).weight = weight v := Base.Regular.weight ..

lemma coprime : Pairwise (fun v u : FinPlace E => (pl B v).Coprime (pl B u)) :=
  fun _ _ h => Base.Regular.coprime _ (fun e => h (Place.finite.inj e))

variable [Full B.R] [HaveCanSpec] [Excess B.R]

lemma Harvest.loss {A : B.R.Bundle} {P : FinPlace E → ℝ → Prop} {M} (h : Harvest P M)
    {X Y} (hx : A.Rational X) (hy : A.Rational Y)
    (local_le : ∀ v d, 0 < d → P v d → (spec B v).sp 0 d A X ≤ (spec B v).sp 0 d A Y) :
    M * gap X Y ≤ A.rd (X ⊔ Y) + A.rd (X ⊓ Y) - A.rd X - A.rd Y := by
  obtain ⟨s,d,k,l⟩ := h
  have p := Bundle.gap_charge coprime (spec B) s (fun _ => 0) d hx hy
  rw [Finset.sum_eq_zero (f := fun v => gap ((spec B v).sp 0 (d v) A X)
    ((spec B v).sp 0 (d v) A Y)) (fun v m => by
      rw [gap_eq,sup_eq_right.mpr (local_le v _ (k _ m).1 (k _ m).2),sub_self]), add_zero] at p
  refine (mul_le_mul_of_nonneg_right (l.trans ?_) (gap_nonneg _ _)).trans p
  exact Finset.sum_le_sum fun v m => by
    rw [weight_eq,width,sub_zero,max_eq_left (k _ m).1.le]

namespace Deck

variable {D : Deck B E} [D.Static]
variable {f : Profile E.G} {Y : D.X.Cut}

private lemma pull (fit : D.Fits f) (hy : D.X.Rational Y) (h : D.slot f ≤ Y)
    {b : Bar} {x : ℝ} {g : E.G} (mass : b.mass E < D.w)
    {t} (harvest : Harvest (b.lands x g f) t) :
    D.X.strike t (D.slot (b.tile x g) ⊔ Y) ≤ D.X.strike t Y - D.X.rd (D.slot (b.tile x g)) := by
  have p := fits_tile mass x g
  have reach v d (_ : 0 < d) (k : b.lands x g f v d) :
      (spec B v).sp 0 d D.X (D.slot (b.tile x g)) ≤ (spec B v).sp 0 d D.X Y := by
    obtain ⟨c,y,r,a,w⟩ := k
    refine le_trans ?_ ((spec B v).sp_mono _ _ _ ((D.mono a).trans h))
    simpa only [zero_add] using Static.aperture (D := D) (f := 0) w
      (by simpa using p.lt.le)
      (by simpa using (Profile.mass_le_mass a).trans fit.lt.le)
      (show d-0 ≤ d by simp)
  have r := harvest.loss p.rat hy reach
  have n : D.X.rd (D.slot (b.tile x g) ⊓ Y) ≤ 0 :=
    EReal.toReal_nonpos (D.neutral.nonpos _)
  rw [gap_eq] at r
  unfold Bundle.strike
  linarith only [r,n]

private lemma push_tail (fit : D.Fits f)
    {b : Bar} {g : E.G} (mass : b.mass E < D.w)
    {t} (lands : ∀ᶠ x in atBot, Harvest (b.lands x g f) t)
    (hy : D.X.Rational Y) (h : D.slot f ≤ Y) :
    D.X.strike t ⊤ ≤ D.X.strike t Y := by
  obtain ⟨n,hn⟩ := exists_nat_gt (D.w / b.mass E)
  suffices aux : ∀ m : ℕ, ∀ {Y}, D.X.Rational Y → D.slot f ≤ Y →
      ∀ u, D.slot u ≤ Y → D.w ≤ u.mass + m * b.mass E → D.X.strike t ⊤ ≤ D.X.strike t Y from
    aux n hy h 0 (by simp) (by simpa using ((div_lt_iff₀ b.mass_pos).mp hn).le)
  intro m
  induction m with
  | zero =>
    intro Y _ _ u k m
    rw [D.slots.slot_top (f := u) (by simpa using m)] at k
    exact le_of_eq (congrArg _ (top_unique k).symm)
  | succ m ih =>
    intro Y hy h u k plenty
    have lim : Tendsto (fun x => D.X.strike t Y +
        ((D.w - b.mass E) * (b.tile x g).moment + fee (b.tile x g))) atBot
        (𝓝 (D.X.strike t Y)) := by
      simpa using tendsto_const_nhds (x := D.X.strike t Y) |>.add
        (((b.moment_left g).const_mul (D.w - b.mass E)).add (b.fee_left g D.fees))
    refine ge_of_tendsto lim ?_
    filter_upwards [lands, Apart.left b g u] with x land apart
    have p := fits_tile mass x g
    refine (ih (p.rat.sup hy) (h.trans le_sup_right) (u + b.tile x g)
      (by rw [D.join_slot apart]; exact sup_le (k.trans le_sup_right) le_sup_left)
      (by rw [Profile.mass_add,b.scale]; push_cast at plenty; linarith)).trans ?_
    refine (pull fit hy h mass land).trans_eq ?_
    rw [sub_eq_add_neg, p.price, room, b.scale]

variable [Source E]

lemma strike_last (fit : D.Fits f) (hy : D.X.Rational Y) (h : D.slot f ≤ Y) :
    D.X.strike f.moment ⊤ ≤ D.X.strike f.moment Y := by
  have a (z : D.X.Cut) :
      Tendsto (fun s => D.X.strike (f.moment / exp s) z) (𝓝[>] 0)
        (𝓝 (D.X.strike f.moment z)) := by
    have t : Tendsto (fun s => f.moment / exp s) (𝓝[>] 0) (𝓝 f.moment) := by
      simpa using! (tendsto_const_nhds (x := f.moment)).div
        (continuous_exp.continuousWithinAt (x := 0) (s := Set.Ioi 0)) (exp_pos _).ne'
    exact (t.mul_const _).sub_const _
  refine le_of_tendsto_of_tendsto (a _) (a _) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  obtain ⟨b,m,L⟩ := Bar.onset fit.step hs 1
  exact push_tail fit (m.trans_le D.one) L hy h

lemma residual (fit : D.Fits f) :
    D.X.cc (D.slot f) ⊤ f.moment ≤ fee f := by
  refine Bundle.cc_le fit.rat D.X.rational_top le_top (fun Y hy h _ => ?_)
  have l := strike_last fit hy h
  rw [Bundle.strike, D.rank, Bundle.rd_top, D.neutral.deg, Bundle.strike] at l
  rw [fit.rank]
  have m := fit.price
  rw [room] at m
  linarith

private lemma carry (fit : D.Fits f)
    {u v : Profile E.G} (apart : Apart u v) (size : (f+u+v).mass ≤ D.w)
    (hv : D.Fits (f+v)) (hy : D.X.Rational Y)
    (lo : D.slot f ≤ Y) (hi : Y ≤ D.slot (f+u))
    (t : ℝ) (hits : Harvest (fun p : FinPlace E => fun d =>
      (spec B p).sp 0 d D.X (D.slot (f+u)) ≤ (spec B p).sp 0 d D.X (D.slot (f+v))) t) :
    D.X.rd Y - D.X.rd (D.slot f) - ((f+v).moment - t) * (rk Y - f.mass) ≤ fee (f+v) := by
  have inter : Y ⊓ D.slot (f+v) = D.slot f :=
    ((inf_le_inf hi le_rfl).trans (D.inf_slot apart size).le).antisymm (le_inf lo D.extends_slot)
  have l := hits.loss hy hv.rat fun p _ _ k => ((spec B p).sp_mono _ _ _ hi).trans k
  rw [gap, inter, fit.rank] at l
  have p := Bundle.le_cc hv.rat D.X.rational_top (hy.sup hv.rat)
    le_sup_right le_top (f+v).moment |>.trans (residual hv)
  rw [← gap_eq,gap,inter,fit.rank] at p
  linarith only [l,p]

variable {b : Bar} {x : ℝ} {g : E.G}

private lemma carry_left (fit : D.Fits f) (more : D.Fits (f+b.tile x g)) (hy : D.X.Rational Y)
    (lo : D.slot f ≤ Y) (hi : Y ≤ D.slot (f+b.tile x g))
    (c : Bar) (eq : c.mass E = D.room f - b.mass E) :
    D.X.rd Y - D.X.rd (D.slot f) - (f.moment - yield E b c * exp x) * (rk Y - f.mass) ≤
      2 * fee f := by
  obtain ⟨K,h⟩ := contacts_down b c g g
  let k := D.X.rd Y - D.X.rd (D.slot f)
  let t := yield E b c * exp x
  let n := rk Y - f.mass
  have a : Tendsto (fun y => k - ((f+c.tile y g).moment - t) * n) atBot
      (𝓝 (k - (f.moment - t) * n)) := by
    simpa [Profile.moment_add] using
      (((c.moment_left g).const_add f.moment).sub_const t).mul_const n |>.const_sub k
  have z : Tendsto (fun y => 2 * (fee f + fee (c.tile y g))) atBot (𝓝 (2*fee f)) := by
    simpa using ((c.fee_left g D.fees).const_add (fee f)).const_mul 2
  apply le_of_tendsto_of_tendsto a z
  filter_upwards [Apart.left c g (b.tile x g),eventually_le_atBot (x-K)] with y apart low
  have fits := fit.tile c y g (eq.trans_lt (sub_lt_self _ b.mass_pos))
  exact (carry fit apart (by rw [Profile.mass_add,Profile.mass_add,c.scale,b.scale,eq,room]; linarith)
    fits hy lo hi _ ((h (by linarith)).mp fun _ d _ touch => Static.aperture touch
      more.lt.le fits.lt.le (by simp))).trans (D.fees.add fit.step (c.step ..))

omit [D.Static] [B.Regular] [Full B.R] [HaveCanSpec] [Excess B.R] [Source E] in
private lemma filler (more : D.Fits (f+b.tile x g)) (l : b.len ≤ 1) :
    ∃ c : Bar, c.mass E = D.room f - b.mass E ∧
      D.room f - yield E b c ≤ D.w * b.len + 2 * b.age := by
  have a := more.room
  rw [room, Profile.mass_add, b.scale, ← sub_sub] at a
  let m := D.room f - b.mass E
  let c : Bar := ⟨1, voices E * m,one_pos,mul_pos voices_pos a⟩
  refine ⟨c,?_,?_⟩
  · change voices E * m * 1 / voices E = m
    field_simp [voices_pos.ne']
  have v : 0 < voices E := voices_pos
  have y : yield E b c = m * (1-b.len) - b.age / voices E := by
    simp only [yield,c]
    field_simp
  rw [y]
  have k : b.age / voices E ≤ b.age := div_le_self b.thick.le one_le_voices
  have q : b.mass E ≤ b.age :=
    le_trans (div_le_self (mul_pos b.thick b.span).le one_le_voices)
      (mul_le_of_le_one_right b.thick.le l)
  have t : m * b.len ≤ D.w * b.len := mul_le_mul_of_nonneg_right
    ((sub_le_self _ b.mass_pos.le).trans D.room_le) b.span.le
  dsimp only [m] at t ⊢
  linarith

private lemma call_tile (fit : D.Fits f) (more : D.Fits (f+b.tile x g)) (l : b.len ≤ 1) :
    D.X.cc (D.slot f) (D.slot (f + b.tile x g)) (D.anchor f x) ≤ 2*fee f +
      (D.w * b.len + 2 * b.age) * exp x * b.mass E := by
  apply Bundle.cc_le fit.rat more.rat D.extends_slot
  intro Y hy lo hi
  obtain ⟨c,eq,k⟩ := filler more l
  have a := carry_left fit more hy lo hi c eq
  have bound : (D.room f - yield E b c) * exp x * (rk Y - f.mass) ≤
      (D.w * b.len + 2 * b.age) * exp x * b.mass E := by
    have := b.span
    have := b.thick
    have := D.pos
    have n : 0 ≤ rk Y - f.mass := by rw [← fit.rank]; exact sub_nonneg.mpr (rk_mono lo)
    gcongr
    have p := rk_mono hi
    rw [more.rank,Profile.mass_add,b.scale] at p
    linarith only [p]
  rw [anchor,fit.rank]
  linarith only [bound,a]

theorem sound : D.Sound where
  residual := residual
  monoGrade := by
    intro b f x g fit more l
    have p := call_tile fit more l
    rw [Bundle.put, more.rank, fit.rank, Profile.mass_add, b.scale, smear]
    have d := more.price
    rw [show D.room (f+b.tile x g) = D.room f - b.mass E by
      rw [room,room,Profile.mass_add,b.scale,sub_sub],Profile.moment_add] at d
    have a : D.room f * (b.tile x g).moment ≤
        D.room f * (b.mass E * exp x) + D.w * (exp b.len - 1) * exp x * b.mass E := by
      have n := sub_nonneg.mpr (one_le_exp b.span.le)
      linarith only [mul_le_mul_of_nonneg_left (b.upper x g) fit.room.le,
        mul_le_mul_of_nonneg_right (show D.room f ≤ D.w from D.room_le)
          (mul_nonneg (mul_nonneg (b.mass_pos (E:=E)).le (exp_pos x).le) n)]
    rw [anchor] at p ⊢
    linarith only [a,fit.price,d,p,fee_nn f,
      mul_nonneg D.pos.le (mul_nonneg (mul_nonneg (b.mass_pos (E:=E)).le (exp_pos x).le)
        (sub_nonneg.mpr (one_le_exp b.span.le))),
      mul_nonneg (b.mass_pos (E:=E)).le (Profile.moment_nonneg (b.tile x g))]

end Deck

end Dub
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
