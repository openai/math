module
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Flow
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.SharpLoss

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet OAI.NumberTheory.HeckeWeil.AR Coh Filter Topology

private theorem near {α : Type*} (P : α → Prop) (f : α → ℝ)
    (nonempty : ∃ x, P x) (C : ℝ) (bound : ∀ x, P x → f x ≤ C)
    {ε : ℝ} (e : 0 < ε) :
    ∃ x, P x ∧ ∀ y, P y → f y - f x ≤ ε := by
  let D := f '' {x | P x}
  have bdd : BddAbove D := ⟨C, by rintro _ ⟨x,h,rfl⟩; exact bound x h⟩
  have ne : D.Nonempty := Set.Nonempty.image f nonempty
  obtain ⟨_,⟨x,h,rfl⟩,u⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSup D) e)
  refine ⟨x,h,fun y p => ?_⟩
  linear_combination le_csSup bdd (Set.mem_image_of_mem f p) + u.le

private theorem near2 {α : Type*} (P : α → Prop) (f g : α → ℝ)
    (nonempty : ∃ x, P x) (C D : ℝ)
    (bound : ∀ x, P x → f x ≤ C) (bound' : ∀ x, P x → g x ≤ D)
    {ε : ℝ} (e : 0 < ε) :
    ∃ x, P x ∧ (∀ y, P y → f y - f x ≤ ε) ∧
      (∀ y, P y → f y = f x → g y - g x ≤ ε) := by
  obtain ⟨w,p,h⟩ := near P f nonempty C bound e
  obtain ⟨x,⟨px,wx⟩,k⟩ := near (fun y => P y ∧ f w ≤ f y) g ⟨w,p,le_rfl⟩ D
    (fun y hy => bound' y hy.1) e
  exact ⟨x,px, fun y py => (sub_le_sub le_rfl wx).trans (h y py),
    fun y py eq => k y ⟨py,wx.trans eq.ge⟩⟩

variable {W : Coh} [W.Here]
    {X : W.C.Radial} {Q : Set Nat.Primes} {B : Box}

private def gain (X : W.C.Radial) (p : Nat.Primes) (u v : ℝ) (a : W.G.Cut) : ℝ :=
  W.deg (X.obj v) ((W.η.arr (X.rad p u v)).map a) - W.deg (X.obj u) a

private theorem gain_shift (h : X.IsFlow Q) {p q : Nat.Primes} (hp : p ∈ Q)
    (hq : q ∈ Q) (ne : p ≠ q) {u v d : ℝ} (l : u ≤ v) (hd : 0 ≤ d)
    {a} (ra : W.Reg (X.obj u) a) :
    gain X p u (u+d) a = gain X p v (v+d) ((W.η.arr (X.rad q u v)).map a) := by
  have r : u ≤ u+d := le_add_of_nonneg_right hd
  have s : v ≤ v+d := le_add_of_nonneg_right hd
  have t : u+d ≤ v+d := add_le_add l le_rfl
  have sq := h.rad_comm hp hq r l (w := v+d) (by ring)
  have eq : (W.η.arr (X.rad q (u+d) (v+d))).map ((W.η.arr (X.rad p u (u+d))).map a) =
      (W.η.arr (X.rad p v (v+d))).map ((W.η.arr (X.rad q u v)).map a) := by
    rwₒ [← Arr.map_comp, ← W.η.arr_compT, sq, W.η.arr_compT, Arr.map_comp]
  have rb := (h.isogeny hp r).reg_map ra
  have rc := (h.isogeny hq l).reg_map ra
  have rd := (h.isogeny hp s).reg_map rc
  have i := (h.isSharp hq l).preMap ra rfl
  have j := (h.isSharp hq t).preMap rb eq
  have cp : (W.place p).Coprime (W.place q) := W.coprime (by simpa)

  rw [gain, gain, ← rb.d_pre, ← ra.d_pre, ← rd.d_pre, ← rc.d_pre]
  refine ((h.isSharp hp r).preMap ra rfl).d_square ((h.isSharp hp s).preMap rc rfl)
    i.isogeny.on j.isogeny.on (i.localIso cp) (j.localIso cp) ?_
  rw [← W.preMap_comp (h.valid.rad ..) (h.valid.rad ..) ra rb rd le_rfl eq.le, sq]
  exact W.preMap_comp (h.valid.rad ..) (h.valid.rad ..) ra rc rd le_rfl le_rfl


/-- Invariant (not necessarily regular) cuts on a flow;
reference degree and coarse upper bound on all regular subcuts. -/
public structure Growth (X : W.C.Radial) (Q : Set Nat.Primes) (B : Box)
    (U : ℝ → W.G.Cut) (f : ℝ → ℝ) : Prop extends X.FlowsIn Q B where
  invariant {p : Nat.Primes} (hp : p ∈ Q) {u v : ℝ} (le : u ≤ v) :
    (W.η.arr (X.rad p u v)).map (U u) ≤ U v
  rate : ∃ r, HasRate f r
  bounded : ∃ C, ∀ᶠ v : ℝ in atTop, ∀ {a}, W.Reg (X.obj v) a → a ≤ U v →
    W.deg (X.obj v) a - f v ≤ C

namespace Growth

variable {U : ℝ → W.G.Cut} {f : ℝ → ℝ} (g : Growth X Q B U f)
    {p : Nat.Primes} {u d : ℝ}
include g

private theorem gain_le (hp : p ∈ Q) (hd : 0 ≤ d)
    {a} (ra : W.Reg (X.obj u) a) (ua : a ≤ U u) :
    gain X p u (u+d) a ≤ f (u+d) - f u := by
  obtain ⟨q,hq,ne⟩ := g.two.exists_ne p
  obtain ⟨C,t⟩ := g.bounded
  obtain ⟨w,high⟩ := eventually_atTop.mp (t.and (eventually_ge_atTop u))
  rw [← sub_nonpos, ← mul_zero (B.highDepth p d + 1)]
  apply ge_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds
    (s := Set.Ioi 0) tendsto_id).const_mul _)
  filter_upwards [self_mem_nhdsWithin] with ε e

  obtain ⟨⟨v,b⟩, ⟨vw,rb,ub⟩, size, score⟩ := near2
    (fun x : ℝ × W.G.Cut => w ≤ x.1 ∧ W.Reg (X.obj x.1) x.2 ∧ x.2 ≤ U x.1)
    (fun x => len x.2) (fun x => W.deg (X.obj x.1) x.2 - f x.1)
    ⟨(w,⊥),le_rfl,(g.bundle w).reg_bot,bot_le⟩ (W.r (X.obj w)) C
    (fun y hy => by rw [g.r_eq w y.1]; exact len_mono hy.2.1.le)
    (fun y hy => (high _ hy.1).1 hy.2.1 hy.2.2) e
  dsimp only at vw rb ub size score
  have uv := (high v vw).2
  have vd := le_add_of_nonneg_right (a := v) hd
  have s := g.sharp hp vd
  rw [add_sub_cancel_left] at s
  have len_b : len ((W.η.arr (X.rad p v _)).map b) = len b :=
    s.generic.mono.len_map (by wt)
  have low : gain X p v (v+d) b - (f (v+d)-f v) ≤ ε := by
    have := score (v+d, (W.η.arr (X.rad p v (v+d))).map b)
      ⟨vw.trans vd, s.reg_map rb, (Arr.map_mono _ ub).trans (g.invariant hp vd)⟩ len_b
    unfold gain
    linear_combination this
  rw [gain_shift g.toIsFlow hp hq ne.symm uv hd ra]
  have rc := (g.isogeny hq uv).reg_map ra
  have uc := (Arr.map_mono _ ua).trans (g.invariant hq uv)
  have slack := size (v, b ⊔ (W.η.arr (X.rad q u v)).map a)
    ⟨vw,rb.sup rc,sup_le ub uc⟩
  have l := s.deg_map_diff_mono rc (rb.sup rc) le_sup_right
  have r := (s.deg_interval rb (rb.sup rc) le_sup_left rfl rfl).2
  rw [W.place_weight, one_mul] at r
  obtain ⟨_,m⟩ := g.rate
  rw [m v (v+d), add_sub_cancel_left] at low
  rw [m u (u+d), add_sub_cancel_left, id_eq]
  unfold gain at low ⊢
  linear_combination l + r + low + mul_le_mul_of_nonneg_left slack s.hi_nonneg


/-- Suppose approximating cuts I(v) pull back along a p-ray from u
to cuts inside U(u), and converge there to U(u).
If they asymptotically match the reference f from below up to
nonnegative excess, and the reverse inequality holds for U(u)
provided U(u) is regular, then we have regularity and equality
and the excess tends to zero. -/
public theorem exact_of_approx (hp : p ∈ Q) {I : ℝ → W.G.Cut}
    (reg : ∀ v : ℝ, W.Reg (X.obj v) (I v))
    (inside : ∀ v, u ≤ v → (W.η.arr (X.rad p u v)).comap (I v) ≤ U u)
    (approx : Tendsto (fun v : ℝ => (W.η.arr (X.rad p u v)).comap (I v)) atTop (𝓝 (U u)))
    {excess : ℝ → ℝ} (pos : ∀ v, 0 ≤ excess v)
    (lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ v : ℝ in atTop,
      f v + excess v - ε ≤ W.deg (X.obj v) (I v))
    (upper : W.Reg (X.obj u) (U u) → W.deg (X.obj u) (U u) ≤ f u) :
    W.Reg (X.obj u) (U u) ∧ W.deg (X.obj u) (U u) = f u ∧
      Tendsto excess atTop (𝓝 0) := by
  have bound (b : ℝ) (freq : ∃ᶠ v in atTop, b ≤ excess v) :
      W.Reg (X.obj u) (U u) ∧ f u + b ≤ W.deg (X.obj u) (U u) := by
    have h (ε : ℝ) (e : 0 < ε) :
        W.Reg (X.obj u) (U u) ∧ f u + b - ε ≤ W.deg (X.obj u) (U u) := by
      refine ((Coh.Metric.closed (g.bundle u)).mem_of_frequently_of_tendsto ?_
        (approx.prodMk_nhds (tendsto_const_nhds (x := f u + b - ε))) : _)
      refine (freq.and_eventually ((eventually_ge_atTop u).and (lower ε e))).mono ?_
      rintro v ⟨bv,l,hv⟩
      have i := g.isogeny hp l
      have rv := reg v
      have r := i.reg_comap rv
      refine ⟨r, ?_⟩
      have k := g.gain_le hp (sub_nonneg.mpr l) r (inside v l)
      rwₒ [add_sub_cancel, gain, i.generic.epi.map_comap] at k
      linear_combination bv + hv + k
    exact ⟨(h 1 zero_lt_one).1,
      le_of_forall_pos_le_add fun ε e => sub_le_iff_le_add.mp (h ε e).2⟩
  obtain ⟨r,l⟩ := bound 0 (Eventually.of_forall pos).frequently
  rw [add_zero] at l
  refine ⟨r,(upper r).antisymm l,tendsto_order.mpr
    ⟨fun _ h => Eventually.of_forall fun v => h.trans_le (pos v), ?_⟩⟩
  intro b hb
  by_contra! freq
  exact (lt_add_of_pos_right _ hb).not_ge ((bound b freq).2.trans (upper r))

end Growth
end OAI.NumberTheory.BSD.RADCOM.Renew

/-! ### Constructing invariant cuts by width limits

Complementary to Growth: we record also the process setting up
its inputs, taking limits of pullbacks of the approximations. -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet OAI.NumberTheory.HeckeWeil.AR Coh Filter Topology
variable {W : Coh} [W.Here]

def grab (X : W.C.Radial) (p : Nat.Primes) (I : ℝ → W.G.Cut) (u v : ℝ) :=
  (W.η.arr (X.rad p u v)).comap (I v)

structure Gather (X : W.C.Radial) (Q : Set Nat.Primes) (p : Nat.Primes)
    (I U : ℝ → W.G.Cut) : Prop extends X.IsFlow Q where
  hp : p ∈ Q
  leI (v : ℝ) : I v ≤ (W.η.ob (X.obj v)).full
  step {q : Nat.Primes} (hq : q ∈ Q) {u v : ℝ} (h : u ≤ v) :
    (W.η.arr (X.rad q u v)).map (I u) ≤ I v
  lim (u : ℝ) : U u = @limUnder _ _ _ ⟨⊥⟩ atTop (grab X p I u)

namespace Gather
variable {X : W.C.Radial} {Q : Set Nat.Primes} {p : Nat.Primes} {I U : ℝ → W.G.Cut}
    (s : Gather X Q p I U) {u v w : ℝ}
include s

theorem map_grab (l : u ≤ v) :
    (W.η.arr (X.rad p u v)).map (grab X p I u v) = I v := by
  unfold grab
  have e := s.leI v
  have val := s.valid
  rwₒ [(s.isogeny s.hp l).generic.epi.map_comap]

theorem le_grab (u v : ℝ) :
    grab X p I u v ≤ (W.η.ob (X.obj u)).full := by
  unfold grab
  have val := s.valid
  wt

theorem mono_grab (l : u ≤ v) (k : v ≤ w) :
    grab X p I u v ≤ grab X p I u w := by
  have val := s.valid
  unfold grab
  have e := s.leI v
  rwₒ [← s.rad_comp s.hp l k, W.η.arr_compT, Arr.comap_comp]
  apply Arr.comap_mono
  rwₒ [← Arr.map_le_iff_le_comap]
  exact s.step s.hp k

theorem tendsto (u : ℝ) : Tendsto (grab X p I u) atTop (𝓝 (U u)) := by
  have : Nonempty W.G.Cut := ⟨⊥⟩
  have m : Monotone (fun v => grab X p I u (max u v)) :=
    fun _ _ l => s.mono_grab (le_max_left ..) (max_le_max le_rfl l)
  have t := tendsto_atTop_ciSup m ⟨_,Set.forall_mem_range.mpr (fun _ => s.le_grab ..)⟩
  rw [s.lim]
  refine tendsto_nhds_limUnder ⟨_, t.congr' ((eventually_ge_atTop u).mono ?_)⟩
  exact fun _ l => congrArg _ (max_eq_right l)

theorem le (u : ℝ) : U u ≤ (W.η.ob (X.obj u)).full :=
  le_of_tendsto (s.tendsto u) (Eventually.of_forall (s.le_grab u))

theorem inside (l : u ≤ v) : grab X p I u v ≤ U u :=
  ge_of_tendsto (s.tendsto u) ((eventually_ge_atTop v).mono (fun _ => s.mono_grab l))

theorem approx (u : ℝ) : I u ≤ U u := by
  have h := s.inside (le_refl u)
  rwa [grab, s.rad_self s.hp, W.η.arr_idT, Ob.comap_id, inf_of_le_left (s.leI _)] at h

theorem len (u : ℝ) :
    Tendsto (fun v : ℝ => len (I v)) atTop (𝓝 (len (U u))) := by
  refine (s.tendsto u).len.congr' ?_
  filter_upwards [eventually_ge_atTop u] with v l
  have val := s.valid
  have b := s.le_grab u v
  rwₒ [← s.map_grab l,(s.isogeny s.hp l).generic.mono.len_map]

theorem invariant {q : Nat.Primes} (hq : q ∈ Q) (l : u ≤ v) :
    (W.η.arr (X.rad q u v)).map (U u) = U v := by
  have val := s.valid
  have iso := (s.isogeny hq l).generic
  apply eq_of_len_eq
  · apply le_of_tendsto (((W.η.arr (X.rad q u v)).continuous_map.tendsto _).comp (s.tendsto u))
    filter_upwards [eventually_ge_atTop u] with w k
    rw [Function.comp_apply]
    have t : v ≤ w + (v-u) := by linear_combination k
    apply le_trans _ (s.inside t)
    conv => rhs; rw [grab]
    rwₒ [← Arr.map_le_iff_le_comap, ← Arr.map_comp,
      ← W.η.arr_compT, s.rad_comm hq s.hp l k (by ring),
      W.η.arr_compT, Arr.map_comp, s.map_grab k]
    exact s.step hq (le_add_of_nonneg_right (sub_nonneg.mpr l))
  · have b := s.le u
    rwₒ [iso.mono.len_map]
    exact tendsto_nhds_unique (s.len u) (s.len v)

theorem mono {I' U'} (t : Gather X Q p I' U') (h : ∀ v, I v ≤ I' v) (u : ℝ) :
    U u ≤ U' u :=
  le_of_tendsto_of_tendsto' (s.tendsto u) (t.tendsto u) fun v =>
    Arr.comap_mono _ (h v)

variable {Y : W.C.Radial} {I' U' : ℝ → W.G.Cut}
  (t : Gather Y Q p I' U') {f : ℝ → W.G.Arr}
  (on : ∀ u, f u :ₒ W.η.ob (X.obj u) ⟶ W.η.ob (Y.obj u))
  (sq : ∀ u v, W.η.arr (Y.rad p u v) ⊚ f u = f v ⊚ W.η.arr (X.rad p u v))
include t on sq


private theorem path (l : u ≤ v) :
    (f u).map (grab X p I u v) =
      grab Y p (fun w => (f w).map (I w)) u v := by
  have sx := s.valid
  have sy := t.valid
  apply ((t.isogeny t.hp l).generic.mono.map_inj (by wt) (by unfold grab; wt)).mp
  rwₒ [← Arr.map_comp, sq, Arr.map_comp, s.map_grab l, grab,
    (t.isogeny t.hp l).generic.epi.map_comap]

theorem map_le (h : ∀ v, (f v).map (I v) ≤ I' v) (u : ℝ) :
    (f u).map (U u) ≤ U' u := by
  apply le_of_tendsto_of_tendsto (((f u).continuous_map.tendsto _).comp (s.tendsto u)) (t.tendsto u)
  filter_upwards [eventually_ge_atTop u] with v l
  rw [Function.comp_apply, s.path t on sq l]
  exact Arr.comap_mono _ (h v)

theorem map_eq (h : ∀ v, (f v).map (I v) = I' v) (u : ℝ) :
    (f u).map (U u) = U' u := by
  apply tendsto_nhds_unique_of_eventuallyEq (((f u).continuous_map.tendsto _).comp (s.tendsto u))
    (t.tendsto u)
  filter_upwards [eventually_ge_atTop u] with v l
  rw [Function.comp_apply, s.path t on sq l, funext h]

end Gather
end OAI.NumberTheory.BSD.RADCOM.Renew
