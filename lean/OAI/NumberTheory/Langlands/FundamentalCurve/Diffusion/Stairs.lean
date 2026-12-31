module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Room
public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.BySteps
import OAI.LieTheory.Langlands.Bump
import OAI.LieTheory.Langlands.Ops
import OAI.LieTheory.Langlands.SmoothBasic
import OAI.NumberTheory.Langlands.LieInstance

/-!
# Climbing the passive tower

Chain estimates for steps localized in profile space. From zero we
climb to one of the small-energy profiles supplied by the scalar wave
theorem. For thin fractional steps we use a smooth partition on the
region of interest to refine into localized steps. The incurred energy
errors are quadratic in the step size (plus o(1) for the sequence of
small-energy profiles).
-/

@[expose] public section

noncomputable section

open Set Function MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open LieTheory.Langlands

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

open scoped unitInterval

/-- Passive profiles majorizing a ceiling, with bounded mass and moment,
energy tending to zero, and common restriction to an open neighborhood. -/
structure Stairs (F : Frame G) (E : Profile G → ℝ≥0∞) (c : Profile G) where
  wave : WaveBounds F E
  U : Set (TimeGroup G)
  op : IsOpen U
  contains : tsupport c ⊆ U
  f : ℕ → Profile G
  small : Tendsto (fun m => E (f m)) atTop (𝓝 0)
  C : ℝ
  smooth (m) : Smooth (f m)
  mass (m) : (f m).mass ≤ C
  moment (m) : (f m).moment ≤ C
  dom (m) : c ≤ f m
  agree (m) : EqOn (f m) (f 0) U

variable {F : Frame G} {E : Profile G → ℝ≥0∞} {c : Profile G}

theorem WaveBounds.stairs (h : WaveBounds F E) (c : Profile G) : Nonempty (Stairs F E c) := by
  obtain ⟨U,o,b,f,C,s,g⟩ := h.small c
  exact ⟨⟨h,U,o,b,f,s,C,fun m => (g m).1,fun m => (g m).2.1,
    fun m => (g m).2.2.1,fun m => (g m).2.2.2.1,fun m => (g m).2.2.2.2⟩⟩

namespace Stairs

variable (S : Stairs F E c)

/-- Permitted localized steps. -/
def Permits (w : ℝ) (q : Profile G → ℝ) (N : Set (TimeGroup G × ℝ × ℝ)) : Prop :=
  ∀ (u z : Profile G), Smooth u → Smooth z → u ≤ z → (∃ m, z ≤ S.f m) →
    (∀ y, u y < z y → (y,u y,z y) ∈ N) →
    q z - q u ≤ w * (E z).toReal

/-- Rule at passive point y and height r times the common profile
value. Plus a rule for steps away from the ceiling support. -/
structure CanClimb (w : ℝ) (q : Profile G → ℝ) : Prop where
  here : ∀ y ∈ tsupport c, ∀ r : I,
    ∃ N ∈ 𝓝 (y,r.val*S.f 0 y,r.val*S.f 0 y), S.Permits w q N
  outside : S.Permits w q {p | c p.1 = 0}

private def Stage (g : Profile G) : Prop := Smooth g ∧ ∀ m, g ≤ S.f m

private def interpP (a b : I) (m : ℕ) (g : Profile G) : Profile G :=
  a.val.toNNReal • S.f m + (b.val - a.val).toNNReal • g

private def Move (q : Profile G → ℝ) (r : I) (u z : ℕ → Profile G) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ p : I × I in 𝓝 (r,r), p.1 < p.2 →
    ∀ᶠ m in atTop,
      q (S.interpP p.1 p.2 m (z m)) - q (S.interpP p.1 p.2 m (u m))
        ≤ ε * (p.2.val - p.1.val)

private def CanFill (q : Profile G → ℝ) (r : I) (L : Set (TimeGroup G)) : Prop :=
  ∀ g, S.Stage g → ∃ h, S.Stage h ∧ g ≤ h ∧ (∀ m, EqOn h (S.f m) L) ∧
    S.Move q r (fun _ => g) (fun _ => h)

variable {S} {w : ℝ} {q : Profile G → ℝ} {r : I}

private theorem Move.trans {u v z : ℕ → Profile G} (m₁ : S.Move q r u v) (m₂ : S.Move q r v z) :
    S.Move q r u z := by
  intro ε hε
  filter_upwards [m₁ _ (half_pos hε), m₂ _ (half_pos hε)] with p h k l
  filter_upwards [h l,k l] with m hm km
  linarith

private theorem interpP_apply (S : Stairs F E c) {a b : I} (l : a < b)
    (m) (g : Profile G) (x) :
    S.interpP a b m g x = a.val*S.f m x + (b.val-a.val)*g x := by
  unfold interpP
  rw [Profile.add_apply, Profile.smul_apply, Profile.smul_apply,
    Real.coe_toNNReal _ a.property.1,
    Real.coe_toNNReal _ (sub_nonneg.mpr (show a.val ≤ b.val from l.le))]

private theorem small_real (S : Stairs F E c) :
    Tendsto (fun m => (E (S.f m)).toReal) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp S.small

private theorem interpP_smooth (S : Stairs F E c) (a b m)
    {g : Profile G} (hg : Smooth g) : Smooth (S.interpP a b m g) :=
  (isC_const.mul (S.smooth m)).add (isC_const.mul hg)

private theorem interpP_energy (S : Stairs F E c) {a b : I} (l : a < b)
    (m) (g : Profile G) (hg : Smooth g) :
    (E (S.interpP a b m g)).toReal ≤
      2 * (a.val^2 * (E (S.f m)).toReal + (b.val-a.val)^2 * (E g).toReal) := by
  have h := S.wave.add (a.val.toNNReal • S.f m) ((b.val-a.val).toNNReal • g)
  rw [S.wave.smul,S.wave.smul] at h
  have x := S.wave.smooth (S.smooth m)
  have y := S.wave.smooth hg
  apply (ENNReal.toReal_mono (by finiteness) h).trans
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal,
    Real.coe_toNNReal _ a.property.1, Real.coe_toNNReal _ (sub_nonneg.mpr (show a.val ≤ b.val from l.le)),
    ENNReal.toReal_ofNat, le_refl]

private theorem Permits.move {N} (P : S.Permits w q N) (hw : 0 ≤ w)
    {u z : ℕ → Profile G}
    (hu : ∀ m, Smooth (u m)) (hz : ∀ m, Smooth (z m))
    (uz : ∀ m, u m ≤ z m) (bd : ∀ m, z m ≤ S.f m)
    (B : ℝ) (hB : ∀ᶠ m in atTop, (E (z m)).toReal ≤ B)
    (loc : ∀ᶠ p : I × I in 𝓝 (r,r), p.1 < p.2 → ∀ m x, u m x < z m x →
      (x, S.interpP p.1 p.2 m (u m) x, S.interpP p.1 p.2 m (z m) x) ∈ N) :
    S.Move q r u z := by
  intro ε hε
  have lim : Tendsto (fun p : I × I => w * (2 * (p.2.val - p.1.val) * B)) (𝓝 (r,r)) (𝓝 0) := by
    have c : Continuous (fun p : I × I => w * (2 * (p.2.val - p.1.val) * B)) := by fun_prop
    simpa using c.tendsto (r,r)
  filter_upwards [loc,lim.eventually (gt_mem_nhds hε)] with p hit hp
  intro l
  let a := p.1
  let b := p.2
  let d := b.val-a.val
  have hd : 0 < d := sub_pos.mpr l
  have lim2 := (((S.small_real.const_mul (a.val^2)).add_const (d^2 * B)).const_mul 2).const_mul w
  have l2 : w * (2 * (a.val^2*0 + d^2 * B)) < ε*d := by
    rw [mul_zero,zero_add,show w * (2 * (d^2 * B)) = w * (2*d*B) * d by ring]
    exact mul_lt_mul_of_pos_right hp hd
  filter_upwards [hB,lim2.eventually (gt_mem_nhds l2)] with m mB e
  have order (g h : Profile G) x (hx : g x ≤ h x) :
      S.interpP a b m g x ≤ S.interpP a b m h x := by
    rw [S.interpP_apply l, S.interpP_apply l]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx hd.le)
  have upper : S.interpP a b m (z m) ≤ S.f m := by
    intro x
    apply (order _ _ x (bd m x)).trans
    rw [S.interpP_apply l, ← add_mul, add_sub_cancel]
    exact mul_le_of_le_one_left ((S.f m).nonneg x) b.property.2
  apply (P _ _ (S.interpP_smooth a b m (hu m)) (S.interpP_smooth a b m (hz m))
    (fun x => order _ _ x (uz m x)) ⟨m,upper⟩
    (fun x h => hit l m x (lt_of_not_ge (fun k => h.not_ge (order _ _ x k))))).trans
  refine le_trans ?_ (le_of_lt (show w * (2 * (a.val^2 * (E (S.f m)).toReal + d^2 * B)) < _ from e))
  apply mul_le_mul_of_nonneg_left _ hw
  apply (S.interpP_energy l m _ (hz m)).trans
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left mB (sq_nonneg _)))
    (by norm_num)

private theorem CanClimb.fill_local (H : S.CanClimb w q) (hw : 0 ≤ w)
    (r : I) (y) (hy : y ∈ tsupport c) :
    ∃ L ∈ 𝓝 y, S.CanFill q r L := by
  obtain ⟨N,hN,P⟩ := H.here y hy r
  have cf := (S.smooth 0).continuous
  have nb : {x | x ∈ S.U ∧ (x,r.val*S.f 0 x,r.val*S.f 0 x) ∈ interior N} ∈ 𝓝 y := by
    have a := S.op.mem_nhds (S.contains hy)
    have b : Continuous (fun x => (x,r.val*S.f 0 x,r.val*S.f 0 x)) := by fun_prop
    exact (show ∀ᶠ x in 𝓝 y, x ∈ S.U from a).and ((b.tendsto y).eventually
      (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hN)))
  obtain ⟨b,sb,K,loc,hb,eb⟩ := exists_smooth_tsupport_local nb
  refine ⟨{x | b x = 1},eb,fun g hg => ?_⟩
  let v (x) := g x + b x * (S.f 0 x - g x)
  have sv : Smooth v := hg.1.add (sb.mul ((S.smooth 0).sub hg.1))
  have gv x : g x ≤ v x :=
    le_add_of_nonneg_right (mul_nonneg (hb x).1 (sub_nonneg.mpr (hg.2 0 x)))
  have vn x : 0 ≤ v x := (g.nonneg x).trans (gv x)
  have vs x : v x ≤ S.f 0 x := by
    unfold v; linarith [mul_le_of_le_one_left (sub_nonneg.mpr (hg.2 0 x)) (hb x).2]
  let h : Profile G := ⟨v,(S.f 0).isSignal.of_norm_le_norm sv.continuous.measurable
    (fun x => by rw [Real.norm_of_nonneg (vn x), Profile.norm_apply]; exact vs x),vn⟩
  have bd m : h ≤ S.f m := by
    intro x
    by_cases bx : b x = 0
    · change g x + b x * _ ≤ _
      rw [bx, zero_mul, add_zero]
      exact hg.2 m x
    · exact (vs x).trans_eq (S.agree m (loc (subset_tsupport _ bx)).1).symm
  refine ⟨h, ⟨sv,bd⟩, gv, ?_, ?_⟩
  · intro m x (bx : b x = 1)
    change g x + b x * _ = _
    have hx : x ∈ tsupport b := subset_tsupport _ (by rw [mem_support,bx]; norm_num)
    rw [bx, one_mul, add_sub_cancel, S.agree m (loc hx).1]
  apply P.move hw (fun _ => hg.1) (fun _ => sv) (fun _ => gv) bd (E h).toReal
    (.of_forall fun _ => le_rfl)
  let hit (p : I × I) x := (x,
    p.1.val*S.f 0 x + (p.2.val-p.1.val)*g x,
    p.1.val*S.f 0 x + (p.2.val-p.1.val)*h x)
  have ch := (show Continuous h from sv.continuous)
  have cg := hg.1.continuous
  have ct : Continuous (fun z : (I × I) × TimeGroup G => hit z.1 z.2) := by
    unfold hit; fun_prop
  have event : ∀ᶠ p in 𝓝 (r,r), ∀ x ∈ tsupport b, hit p x ∈ N := by
    apply K.isCompact.eventually_forall_of_forall_eventually
    intro x hx
    have n : N ∈ 𝓝 (hit (r,r) x) :=
      mem_interior_iff_mem_nhds.mp (by simpa [hit] using (loc hx).2)
    exact ct.tendsto ((r,r),x) n
  filter_upwards [event] with p hp l m x hx
  have hx' : x ∈ tsupport b := by
    apply subset_tsupport
    intro e
    change g x < g x + b x * _ at hx
    rw [e, zero_mul, add_zero] at hx
    exact lt_irrefl _ hx
  rw [S.interpP_apply l,S.interpP_apply l,S.agree m (loc hx').1]
  exact hp x hx'

private theorem CanClimb.fill (H : S.CanClimb w q) (hw : 0 ≤ w)
    (r : I) : S.CanFill q r (tsupport c) := by
  refine c.hasCompactSupport.isCompact.induction_on ?_ ?_ ?_ ?_
  · intro g hg
    refine ⟨g,hg,le_rfl,fun m x hx => hx.elim,?_⟩
    exact fun ε hε => .of_forall fun p l => .of_forall fun m =>
      (sub_self _).trans_le (mul_nonneg hε.le (sub_nonneg.mpr l.le))
  · intro _ _ sub fill g hg
    obtain ⟨h,a,b,d,e⟩ := fill g hg
    exact ⟨h,a,b,fun m => (d m).mono sub,e⟩
  · intro _ _ f₁ f₂ g hg
    obtain ⟨h,ch,gh,eh,p⟩ := f₁ g hg
    obtain ⟨j,cj,hj,ej,t⟩ := f₂ h ch
    refine ⟨j,cj,gh.trans hj,?_,p.trans t⟩
    rintro m x (hx|hx)
    · exact le_antisymm (cj.2 m x) ((eh m hx).symm.trans_le (hj x))
    · exact ej m hx
  · intro x hx
    obtain ⟨L,a,b⟩ := H.fill_local hw r x hx
    exact ⟨L,mem_nhdsWithin_of_mem_nhds a,b⟩

private theorem CanClimb.step (H : S.CanClimb w q) (hw : 0 ≤ w) (r : I) :
    S.Move q r (fun _ => 0) S.f := by
  obtain ⟨g,hg,_,eg,p⟩ := H.fill hw r 0 ⟨isC_const, fun _ => bot_le⟩
  apply p.trans
  apply H.outside.move hw (fun _ => hg.1) S.smooth hg.2 (fun _ => le_rfl)
    1 (S.small_real.eventually (ge_mem_nhds zero_lt_one))
  refine .of_forall fun _ _ m x hx => ?_
  show c x = 0
  by_contra e
  exact hx.ne (eg m (subset_tsupport _ e))

/-- A cost respecting the local step rule has arbitrarily small
increase on climbing to a sufficiently late profile. -/
theorem CanClimb.climb (H : S.CanClimb w q) (hw : 0 ≤ w) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, q (S.f m) - q 0 ≤ ε := by
  let P (a : I) (m) := a.val.toNNReal • S.f m
  let R (a b : I) := ∀ᶠ m in atTop, q (P b m) - q (P a m) ≤ ε * (b.val - a.val)
  suffices R 0 1 by simpa [R,P] using this
  apply by_steps
  · intro a
    simp [R]
  · intro a b d ab bd
    filter_upwards [ab,bd] with m h k
    linarith
  · intro r
    filter_upwards [H.step hw r ε hε] with p hp l
    filter_upwards [hp l] with m hm
    have eu : S.interpP p.1 p.2 m 0 = P p.1 m := by simp [interpP,P]
    have ez : S.interpP p.1 p.2 m (S.f m) = P p.2 m := by
      ext x
      unfold P
      rw [S.interpP_apply l, ← add_mul, add_sub_cancel,
        Profile.smul_apply, Real.coe_toNNReal _ p.2.property.1]
    rwa [eu,ez] at hm

end Stairs
end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
