module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Rest.Sharp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith.ShiftAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Coprm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Good.GoodWalk

/-!
# Overlap of shifted stripes

The extra drop controls the whole intersection by charging the increments
along one triangle filtration to kernel length on the same increments.
Then cap area forces equality and spanning. A sufficiently large tape
width is used for these computations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open H SharedCat Film

namespace Rest
open _root_.CategoryTheory CategoryTheory Real Set OrderDual

variable {A : Arith} {T : Tape A}
variable {σ : Shift A} {D w : ℝ} {p : Nat.Primes} {F : Level}
variable {I J : Stripe F} {H a b η l t : ℝ}

open Filter
open scoped Topology

variable {q s u : ℝ}

/-- If the new intersection maps into the image of the old stage,
its growth can be charged to the kernel growth. -/
private lemma advance {U V B : Box T σ D u}
    (h : U ≤ V) (hb : φ p w (V ⊓ B) ≤ φ p w U)
    (old : size (U ⊓ B) ≤ size U - size (φ p w U)) :
    size (V ⊓ B) ≤ size V - size (φ p w V) := by
  have r := φ_loss_mono p w (sup_le h (inf_le_left (b := B)))
  have k : φ p w (U ⊔ (V ⊓ B)) = φ p w U :=
    φ_gc.l_sup.trans (sup_eq_left.mpr hb)
  rw [k] at r
  have m := size_inf_add_size_sup U (V ⊓ B)
  rw [← inf_assoc, inf_eq_left.mpr h] at m
  linarith only [m,r,old]

namespace Active
variable [Shifts A] [ChainComplete A] [T.Good]
variable [P2.H.Good A]
variable (h : Active T σ D w p F H)
include h

private lemma charge_intersection (hp : Sector σ p) (k : Paired σ p I J q)
    (ha : a ∈ Icc 0 H) (hb : b ∈ Icc 0 H)
    (hD : exp I.y * logPeriod p * H ≤ D) (e : Att p w u s)
    (hs : b < s) (hH : a ≤ H-s) :
    size (W T σ D u I (logPeriod p) H a ⊓ X T σ D u J b) ≤
      σ.weight * I.ικ * logPeriod p * a * s := by
  let U (t : ℝ) := W T σ D u I (logPeriod p) t a
  let B := X T σ D u J b
  let δ := (q-1)*(s-b)
  have hδ : 0 < δ := mul_pos (sub_pos.mpr k.gap) (sub_pos.mpr hs)
  have lp := logPeriod_pos p
  have g := h.larger e.le
  rw [← h.gap e ha hH hD, ← h.full hp e le_rfl ha hD]
  suffices ∀ n : ℕ, ∀ t ≤ H, t ≤ n*δ →
      size (U t ⊓ B) ≤ size (U t) - size (φ p w (U t)) by
    obtain ⟨n,hn⟩ := exists_nat_gt (H/δ)
    exact this n H le_rfl ((div_le_iff₀ hδ).mp hn.le)
  intro n
  induction n with
  | zero =>
    intro t _ ht
    rw [show U t = ⊥ from g.vanish lp ha (by simpa using ht),
      φ_gc.l_bot]
    simp
  | succ n ih =>
    intro t ht hr
    have step := sub_le_self t hδ.le
    have low := step.trans ht
    rw [Nat.cast_succ,add_mul,one_mul,← sub_le_iff_le_add] at hr
    refine advance (g.time_mono lp ha step) ?_ (ih (t-δ) low hr)
    rw [h.full hp e low ha
          ((mul_le_mul_of_nonneg_left low (by positivity)).trans hD),
      ← h.W_clip lp ha.1 ha.2 le_rfl]
    apply le_inf
    · rw [h.match_W k ((sub_le_self _ e.nonneg).trans low), sub_right_comm]
      refine le_trans ?_ (h.age_mono k.scale hb.1 hb.2 le_rfl)
      apply le_trans _ (h.extra e k.gap ht hb)
      apply φ_mono
      rw [← g.W_clip k.scale hb.1 hb.2 le_rfl, ← g.match_W k ht]
      exact inf_le_inf (g.age_mono lp ha.1 ha.2 le_rfl) le_rfl
    · exact (φ_mono (inf_le_left.trans (g.W_le ha))).trans (φ_packet e.le ha.1)

omit [P2.H.Good A] in
private lemma extend (ha : a ∈ Icc 0 H) {d} (hd : d ∈ Icc 0 D)
    (hi : a ≤ H - d/(exp I.x * logPeriod p)) :
    size (X T σ d w I a ⊓ X T σ d w J b) ≤
      size (W T σ D w I (logPeriod p) H a ⊓ X T σ D w J b) := by
  apply le_trans _ (size_mono (inf_le_inf
    (h.rect_le_W ha ha.1 le_rfl hd hi)
    (show X T σ D w J b ⊓ P T σ D w d ≤ _ from inf_le_left)))
  apply le_of_eq
  rw [X_prefix (σ.monotone hd.2),X_prefix (σ.monotone hd.2)]
  unfold X
  rw [← toDual_sup, ← toDual_sup, ← Subobject.pull_sup]
  simp only [size_toDual,← colen_eq,colen_pull]

end Active

section
variable [Shifts A] [ChainComplete A] [T.Good]
variable [P2.H.Good A]
variable (hp : Sector σ p) (hu : F.Unram p) (k : Paired σ p I J q)
  (ha : 0 ≤ a) (hb : 0 ≤ b)
include hp hu k ha hb

/-- Upper bound for overlap on *any* duration, in a sufficiently wide tape. -/
lemma overlap_upper (hD : 0 ≤ D) :
    ∀ᶠ u in atTop, size (X T σ D u I a ⊓ X T σ D u J b) ≤
      σ.weight * I.ικ * logPeriod p * a * b := by
  have lp := logPeriod_pos p
  let r := D/(exp I.x * logPeriod p)
  have hr : 0 ≤ r := by unfold r; positivity
  let K := a + b + r + 1
  have ha' : a ∈ Icc 0 K := ⟨ha, by unfold K; linarith only [hb,hr]⟩
  have hb' : b ∈ Icc 0 K := ⟨hb, by unfold K; linarith only [ha,hr]⟩
  let D' := max D (exp I.y * logPeriod p * K)
  filter_upwards [eventually_ge_atTop (K * logPeriod p + (b+1) * logPeriod p)] with u hu'
  apply ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds
    (s := Ioi b) (continuous_const.mul continuous_id').continuousAt)
  filter_upwards [Ioo_mem_nhdsGT (lt_add_one b)] with s hs
  let w := u - s * logPeriod p
  have h : Active T σ D' w p F K :=
    ⟨le_max_of_le_left hD,hp.le,hu,ha.trans ha'.2,
      le_sub_iff_add_le.mpr ((add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hs.2.le lp.le)).trans hu')⟩
  have e : Att p w u s := ⟨hb.trans hs.1.le, sub_sub_cancel ..⟩
  refine le_trans ?_ (h.charge_intersection hp k ha' hb' (le_max_right ..)
    e hs.1 (by unfold K; linarith only [hr,hs.2]))
  apply (h.larger e.le).extend ha' ⟨hD,le_max_left ..⟩
  change a ≤ a + b + r + 1 - r
  linarith only [hb]

/-- On long intervals the bound is attained and the triangle spanned. -/
lemma span (hD : exp I.y * logPeriod p * (a+b) ≤ D) :
    ∀ᶠ u in atTop, Active T σ D u p F (a+b) ∧
      size (X T σ D u I a ⊓ X T σ D u J b) =
        σ.weight * I.ικ * logPeriod p * a * b ∧
      W T σ D u I (logPeriod p) (a+b) (a+b) =
        W T σ D u I (logPeriod p) (a+b) a ⊔
        W T σ D u J (logPeriod p / q) (a+b) b := by
  have lp := logPeriod_pos p
  have hs := add_nonneg ha hb
  have ha' : a ∈ Icc 0 (a+b) := ⟨ha,le_add_of_nonneg_right hb⟩
  have hb' : b ∈ Icc 0 (a+b) := ⟨hb,le_add_of_nonneg_left ha⟩
  have hd := (mul_nonneg (mul_pos (exp_pos _) lp).le hs).trans hD
  filter_upwards [overlap_upper (T := T) hp hu k ha hb hd,
    eventually_ge_atTop ((a+b)*logPeriod p)] with u upper wide
  have h : Active T σ D u p F (a+b) := ⟨hd,hp.le,hu,hs,wide⟩
  let Z := W T σ D u I (logPeriod p) (a+b) (a+b)
  let U := W T σ D u I (logPeriod p) (a+b) a
  let V := W T σ D u J (logPeriod p / q) (a+b) b
  have sub : U ⊔ V ≤ Z :=
    sup_le (h.age_mono lp ha ha'.2 le_rfl)
      ((h.age_mono k.scale hb hb'.2 le_rfl).trans_eq (h.match_W k le_rfl).symm)
  have exact_area : size (U ⊓ V) + size (U ⊔ V) =
      σ.weight * I.ικ * logPeriod p * a * b + size Z := by
    rw [size_inf_add_size_sup]
    unfold U V Z
    rw [h.area lp ha' ha'.2 hD, h.area lp h.bound le_rfl hD,
      h.area k.scale hb' hb'.2 (by rwa [k.hi]), k.area_coeff]
    ring
  have le : size (U ⊓ V) ≤ size (X T σ D u I a ⊓ X T σ D u J b) :=
    size_mono (inf_le_inf (h.W_le ha') (h.W_le hb'))
  have balance {x y z r : ℝ} (hx : x ≤ z) (hy : y ≤ r) (e : x+y=z+r) :
      x = z ∧ y = r := by constructor <;> linarith only [hx,hy,e]
  obtain ⟨el,er⟩ := balance (le.trans upper) (size_mono sub) exact_area
  exact ⟨h,le_antisymm upper (el.symm.trans_le le),(eq_of_le_of_size_eq sub er).symm⟩

theorem interpolate {L : Stripe F} (hL : L = I ∨ L = J)
    {c d : ℝ} (hc : 0 ≤ c) (hc' : c ≤ a+b)
    (hD : exp I.y * logPeriod p * (a+b) ≤ D)
    (hd : d ≤ exp I.x * logPeriod p * (a+b-c))
    (hle : σ d ≤ σ D)
    (w : ℝ) :
    (T.muted (σ D) w (I.packet a) ⊓ T.muted (σ D) w (J.packet b)).push
        (Depth.proj hle _) ≤ T.muted (σ d) w (L.packet c) := by
  obtain ⟨u,⟨h,_,hspan⟩,hw⟩ := ((span (T := T) hp hu k ha hb hD).and (eventually_ge_atTop w)).exists
  have lp := logPeriod_pos p
  let d' := exp I.x * logPeriod p * (a+b-c)
  have m := mul_pos (exp_pos I.x) lp
  have hd' : d' ∈ Icc 0 D :=
    ⟨mul_nonneg m.le (sub_nonneg.mpr hc'),
      ((mul_le_mul_of_nonneg_left (sub_le_self _ hc) m.le).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr I.xy.le) lp.le) h.height)).trans hD⟩
  have et : c ≤ a+b - d' / (exp I.x * logPeriod p) :=
    le_sub_comm.mpr ((div_le_iff₀' m).mpr le_rfl)
  have ha' := le_add_of_nonneg_right (a := a) hb
  have hb' := le_add_of_nonneg_left (a := b) ha
  have high : T.muted (σ D) u (I.packet a) ⊓ T.muted (σ D) u (J.packet b) ≤
      (T.muted (σ d) u (L.packet c)).pull (Depth.proj hle _) := by
    rw [T.muted_packet _ ha (h.fits ha') (hp.le _), T.muted_packet _ hb (h.fits hb') (hp.le _),
      T.muted_packet _ hc (h.fits hc') (hp.le _)]
    suffices X T σ D u L c ⊓ P T σ D u d ≤ X T σ D u I a ⊔ X T σ D u J b by
      rw [X_prefix hle] at this
      exact this
    refine le_trans ?_ (hspan.trans_le
      (sup_le_sup (h.W_le ⟨ha,ha'⟩) (h.W_le ⟨hb,hb'⟩)))
    apply le_trans (inf_le_inf le_rfl (Pm T σ D u hd))
    rcases hL with rfl|rfl
    · exact h.rect_le_W h.bound hc hc' hd' et
    · rw [h.match_W k le_rfl]
      exact h.rect_le_W h.bound hc hc' hd' (by rwa [k.lo])
  obtain ⟨r,hr⟩ := exists_ne p
  have off y z := Depth.Coprm.of_le_left (A.shiftP_coprm hr.symm y z) (hp.le _)
  rw [Subobject.push_le_iff_le_pull,
    ← (T.spoken_packet _ ha).pull_radix_muted r hw (off D),
    ← (T.spoken_packet _ hb).pull_radix_muted r hw (off D),
    ← (T.spoken_packet _ hc).pull_radix_muted r hw (off d),
    ← Subobject.pull_inf, ← Subobject.pull_comp, ← Depth.proj_naturality, Subobject.pull_comp]
  exact Subobject.pull_mono _ high

end

end Rest

namespace Rest

-- Implementation of API.
variable {A : Arith} [Shifts A] [H.Good A] (T : Tape A) [T.Good] {F : Level}

theorem interpolate_muted
    {E : Level} {v : FPlace F} (v' : FPlace E)
    (hp : v'.p = v.p)
    (hve : ∀ s, A.shiftAt E (.finite v') s ≤ A.shiftAt F (.finite v) s)
    (hu : F.Unram v.p) {i : ℤ} (hi : 0 < i)
    {I J L : Stripe F}
    (hJ : I.shift (F.jump v i) = J)
    (hL : L = I ∨ L = J)
    {a b c D d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hc' : c ≤ a+b)
    (hD : Real.exp I.y * logPeriod v.p * (a+b) ≤ D)
    (hd : d ≤ Real.exp I.x * logPeriod v.p * (a+b-c))
    (hle : A.shiftAt E (.finite v') d ≤ A.shiftAt E (.finite v') D)
    (w : ℝ) :
    let s := A.shiftAt E (.finite v')
    (T.muted (s D) w (I.packet a) ⊓ T.muted (s D) w (J.packet b)).push (Depth.proj hle _) ≤
      T.muted (s d) w (L.packet c) := by
  let := H.Good.walk A
  apply interpolate (p := v.p) (q := (F.jump v i).R) (Or.inr ⟨E,v',hp,rfl⟩) hu
    _ ha hb hL hc hc' hD hd hle
  refine ⟨?_,v,i,rfl,hve,hJ,rfl⟩
  apply Real.one_lt_exp_iff.mpr
  rw [Level.jump_t]
  exact mul_pos (by exact_mod_cast hi) (logPeriod_pos _)

theorem packet_deficit (v : FPlace F)
    (hu : F.Unram v.p) (U : Stripe F)
    {ι : Type} (s : Finset ι) (k : ι → ℤ) (hk : ∀ i ∈ s, k i ≤ 0)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (w) (hw : (∑ i ∈ s, a i) * logPeriod v.p ≤ w) (D) :
    let η i := Real.exp U.x * (F.jump v (k i)).R * logPeriod v.p
    let d := A.shiftAt F (.finite v) D
    let X i := d.spec (T.K w (U.shift (F.jump v (k i))) (a i))
    ∑ i ∈ s, η i * a i ≤ D →
      F.mass (.finite v) * U.κ *
        (∑ i ∈ s, ∑ j ∈ s, if k i < k j then η i * a i * a j else 0) ≤
        (∑ i ∈ s, colen (X i)) - colen (s.inf X) := by
  let := H.Good.walk A
  exact deficit_many T v hu U s k hk a ha w hw D

end Rest
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape
