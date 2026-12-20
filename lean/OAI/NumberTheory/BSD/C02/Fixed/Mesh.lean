module

public import OAI.NumberTheory.BSD.C02.Fixed.Active

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Fixed

open HeckeWeil AR BSD.Sep Assign
open Transcendence.Schanuel.CAT

/-- Uniform mesh of [0,d]. -/
structure Grid where
  n : ℕ
  step : ℝ
  nonneg : 0 ≤ step

namespace Grid

variable (G : Grid)

abbrev cells : Slot := Slot.of (Fin (G.n+1))

def endpt : ℝ := G.n * G.step

def level (i : G.cells) : ℝ := i.val * G.step

theorem bounds (i : G.cells) : 0 ≤ G.level i ∧ G.level i ≤ G.endpt :=
  ⟨mul_nonneg (Nat.cast_nonneg _) G.nonneg,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) G.nonneg⟩

theorem exists_grid {d ε : ℝ} (hd : 0 ≤ d) (he : 0 < ε) :
    ∃ G : Grid, G.endpt = d ∧ G.step ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (d / ε)
  have p := (div_nonneg hd he.le).trans_lt hn
  exact ⟨⟨n, d/n, div_nonneg hd p.le⟩,
    mul_div_cancel₀ _ p.ne', ((div_le_iff₀' p).mpr ((div_lt_iff₀ he).mp hn).le)⟩

private theorem round {L : Type*} [Lattice L] [IsModularLattice L]
    (a b : ℕ → L) (n : ℕ) (s z : L)
    (ha : Monotone a) (hb : Antitone b) (h : z ≤ b 0)
    (he : b n ≤ a n) (hs : ∀ i ≤ n, a i ⊓ b i ≤ s)
    (hz : ∀ i, z ≤ a i ⊔ b (i+1)) :
    z ≤ s := by
  have aux (i : ℕ) (hi : i ≤ n) : z ≤ (s ⊓ a i) ⊔ b i := by
    induction i with
    | zero => exact h.trans le_sup_right
    | succ i ih =>
      have hn := (Nat.le_succ i).trans hi
      calc
        z ≤ ((s ⊓ a i) ⊔ b i) ⊓ (a i ⊔ b (i+1)) := le_inf (ih hn) (hz i)
        _ = (s ⊓ a i) ⊔ (a i ⊓ b i) ⊔ b (i+1) := by
          rw [sup_inf_assoc_of_le _ (inf_le_right.trans le_sup_left), sup_assoc,
            ← inf_sup_assoc_of_le _ (hb (Nat.le_succ i)), inf_comm (b i)]
        _ ≤ (s ⊓ a i) ⊔ b (i+1) := by
          rw [sup_eq_left.mpr (show a i ⊓ b i ≤ s ⊓ a i from le_inf (hs _ hn) inf_le_left)]
        _ ≤ _ := sup_le_sup (inf_le_inf le_rfl (ha (Nat.le_succ i))) le_rfl
  have k := hs _ le_rfl
  rw [inf_eq_right.mpr he] at k
  exact (aux _ le_rfl).trans (sup_le inf_le_left k)

variable {X : Type*} [BT X]

def path (x y : X) := weave G.cells G.level (fun i => shift y (-G.level i)) x

theorem path_le_chord {x y : X} (h : x ≤ y) (t : unitInterval) :
    G.path x y t ≤ chord x y t := by
  rw [path, weave, Finset.sup'_le_iff]
  intro i _
  refine sup_le ?_ ((chord_same x t).symm.le.trans (chord_mono le_rfl h t))
  let c := G.level i
  let z := shift y (-c) ⊓ x
  have hz := chord_mono (show shift z 0 ≤ x from (shift_zero z).le.trans inf_le_right)
    (show shift z c ≤ y from shift_le_iff.mpr inf_le_left) t
  rwa [chord_shift, chord_same, mul_zero, zero_add, mul_comm] at hz

theorem chord_le_path {x y : X} (h : x ≤ y) (hu : y ≤ shift x G.endpt)
    (t : unitInterval) :
    chord x y t ≤ shift (G.path x y t) (G.step*t) := by
  rw [le_shift_iff]
  let c (i : ℕ) : ℝ := i * G.step
  have cm : Monotone c :=
    fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) G.nonneg
  let a i := shift x (c i * t)
  let b i := shift y (-(c i * (1-t)))
  have ta := unitInterval.nonneg t
  have tb := unitInterval.one_minus_nonneg t
  have ch (i : ℕ) : chord (a i) (b i) t = chord x y t := by
    rw [chord_shift, show (1 - (t : ℝ)) * (c i*t) + t * -(c i*(1-t)) = 0 by ring, shift_zero]
  have hs := mul_nonneg G.nonneg ta
  refine round a b G.n _ _ (fun _ _ h =>
    shift_le_shift le_rfl (mul_le_mul_of_nonneg_right (cm h) ta))
    (fun _ _ h => shift_le_shift le_rfl
      (neg_le_neg (mul_le_mul_of_nonneg_right (cm h) tb))) ?_ ?_ ?_ ?_
  · simp only [b, c, Nat.cast_zero, zero_mul, neg_zero, shift_zero]
    exact (shift_le _ (neg_nonpos.mpr hs)).trans
      ((chord_mono h le_rfl t).trans (chord_same _ _).le)
  · unfold b a
    rw [shift_le_iff, shift_shift,
      show c G.n*t + - -(c G.n*(1-t)) = c G.n by ring]
    exact hu
  · intro i hi
    rw [path, weave]
    refine Finset.le_sup'_of_le _ (Finset.mem_univ (⟨i, Nat.lt_succ_of_le hi⟩ : G.cells)) ?_
    refine le_sup_of_le_left ?_
    change _ ≤ shift (shift y (-c i) ⊓ x) (c i*t)
    rw [shift_inf, shift_shift, show -c i + c i*t = -(c i*(1-t)) by ring, inf_comm]
  · intro i
    have v := (chord_mono (show a (i+1) ≤ a (i+1) ⊔ b (i+1) from le_sup_left)
      le_sup_right t).trans (chord_same _ _).le
    rw [ch] at v
    refine (shift_le_shift v le_rfl).trans ?_
    rw [shift_sup]
    refine sup_le_sup ?_ (shift_le _ (neg_nonpos.mpr hs))
    unfold a
    rw [shift_shift, show c (i+1)*t + -(G.step*t) = c i*t by
      simp only [c, Nat.cast_add, Nat.cast_one]
      ring]

theorem dist_path (hr : rate X = 1) {x y : X} (h : x ≤ y) (hu : y ≤ shift x G.endpt)
    (t : unitInterval) :
    dist (G.path x y t) (chord x y t) ≤ G.step*t := by
  refine (dist_mono_left (G.path_le_chord h t) (G.chord_le_path h hu t)).trans ?_
  rw [dist_comm, dist_to_shift, hr, Real.sqrt_one, one_mul,
    abs_of_nonneg (mul_nonneg G.nonneg (unitInterval.nonneg t))]

end Grid

/-! ## From segment to separation -/

section Strut

variable {I Site : Type} {C : Catalog Site} {Ω : Type*}
variable {W : Ω → RowWeb I C} [∀ ω, (W ω).TrayData] [∀ ω, (W ω).Trays]
variable {common : CommonPred W} (rules : LitRules W common)
variable (s : Schedule) (r : Request) {R : Rack C} {A : Slot}
variable (y : Profile W R A) (x : Profile W R (r.D*A))

private theorem foldSq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a^2 = b^2/2) :
    b ≤ 2*a ∧ a ≤ b := by
  constructor
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, h]
    linarith only [sq_nonneg b]
  · refine le_of_sq_le_sq ?_ hb
    rw [h]
    exact half_le_self (sq_nonneg b)

/-- A separating segment with the required margins. Here we take an
increasing segment (one can arrange this by adding a scalar term). -/
structure Strut (common : CommonPred W) : Prop where
  common_y : common y
  common_x : common x
  lo (ω) : (W ω).diag r.D (y ω) ≤ x ω
  hi (ω) : x ω ≤ shift ((W ω).diag r.D (y ω)) s.K
  lower (ω) (t : unitInterval) : 4 / s.K * t ≤
    disp (W ω) (Gate.swap r.D) (chord ((W ω).diag r.D (y ω)) (x ω) t)
  upper (ω) (i) : disp (W ω) (r.gate i) (x ω) ≤ s.K / 2 * (r.ε + (r.gate i).err)

variable {x y r s}
include rules

theorem spark_of_strut (h : Strut s r y x common) :
    ∃ (B : Slot) (p : Profile W R B), Spark W common s r p := by
  have hk := s.pos
  obtain ⟨G, e, hg⟩ := Grid.exists_grid hk.le
    (lt_min (div_pos one_pos hk) (div_pos (mul_pos hk r.ε_pos) (by norm_num : (0 : ℝ) < 4)))
  obtain ⟨B, p, z, hp, glow, hz⟩ :=
    weave_spec rules G.cells (fun i ω => shift (x ω) (-G.level i)) y
      (fun _ => rules.shifted _ h.common_x) h.common_y G.level s.K
      (fun i => (G.bounds i).1) (fun i => (G.bounds i).2.trans e.le)
  refine ⟨B, p, hp, z, glow, ?_⟩
  intro ω t ht ht1 _
  obtain ⟨lo,hi,d⟩ := hz ω t ht.le
  let u : unitInterval := ⟨t,ht.le,ht1⟩
  let v := (W ω).diag r.D (y ω)
  let w := G.path v (x ω) t
  let q := chord v (x ω) u
  have near : dist w q ≤ G.step*t :=
    G.dist_path ((W ω).rate_one _ _) (h.lo ω) (by rw [e]; exact h.hi ω) u
  have bounds (g : Gate r.D) :
      disp (W ω) g w ≤ 2 * disp (W ω) g (z ω t) ∧
      disp (W ω) g (z ω t) ≤ disp (W ω) g w :=
    foldSq dist_nonneg dist_nonneg (d g)
  refine ⟨(shift_le _ (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) ht.le)).trans lo,
    hi, ?_, ?_⟩
  · let g := Gate.swap r.D
    have ht' : 4 / s.K * t ≤ disp (W ω) g q := h.lower ω u
    have le := ht'.trans (disp_le (W ω) g q w)
    rw [dist_comm q w] at le
    have sn := near.trans (mul_le_mul_of_nonneg_right (hg.trans (min_le_left ..)) ht.le)
    change _ ≤ disp (W ω) g (z ω t)
    linear_combination le/2 + sn + (bounds g).1/2
  · intro i
    let g := r.gate i
    refine (bounds g).2.trans ((disp_le (W ω) g w q).trans ?_)
    have du : disp (W ω) g q ≤ t * (s.K / 2 * (r.ε + g.err)) :=
      (disp_chord (W ω) g (x ω) (y ω) u).trans
        (mul_le_mul_of_nonneg_left (h.upper ω i) ht.le)
    have err : 0 ≤ g.err := Real.sqrt_nonneg _
    have m : G.step ≤ s.K * (r.ε + g.err) / 4 :=
      (hg.trans (min_le_right ..)).trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right err) hk.le) (by norm_num))
    refine (add_le_add du (mul_le_mul_of_nonneg_left
      (near.trans (mul_le_mul_of_nonneg_right m ht.le)) zero_le_two)).trans ?_
    change _ ≤ s.K * (r.ε + g.err) * t
    exact le_of_eq (by ring)

end Strut

/-! ## Nearest root and segment -/

open RowWeb Filter Topology

variable {I Site : Type} {C : Catalog Site} {Ω : Type*}
variable (W : Ω → RowWeb I C) [∀ ω, (W ω).TrayData]
variable (common : CommonPred W)

/-- Closure properties and the swap lower bound. -/
structure RootRules : Prop extends LitRules W common where
  meet {R : Rack C} {A : Slot} {x y : Profile W R A} :
    common x → common y → common (fun ω => x ω ⊓ y ω)
  join {R : Rack C} {A : Slot} {x y : Profile W R A} :
    common x → common y → common (fun ω => x ω ⊔ y ω)
  closed {R : Rack C} {A : Slot} {x : Profile W R A} :
    (∀ ε : ℝ, 0 < ε → ∃ y, common y ∧ ∀ ω, dist (x ω) (y ω) ≤ ε) → common x
  swap {R : Rack C} {D A : Slot} {x : Profile W R (D*A)} (hx : common x) (ω) :
    ∃ y : Profile W R A, common y ∧
      dist (x ω) ((W ω).diag D (y ω)) ≤ disp (W ω) (Gate.swap D) (x ω)

variable {W common} {R : Rack C} {A D : Slot}
variable (r : RootRules W common)

namespace RootRules

include r

theorem path (G : Grid) {x y : Profile W R A} (hx : common x) (hy : common y)
    (t : ℝ) : common (fun ω => G.path (x ω) (y ω) t) := by
  let a (i : G.cells) (ω : Ω) :=
    shift (shift (y ω) (-G.level i) ⊓ x ω) (G.level i*t) ⊔ x ω
  have e : (fun ω => G.path (x ω) (y ω) t) = Finset.univ.sup' Finset.univ_nonempty a := by
    funext ω
    rw [Finset.sup'_apply]
    rfl
  rw [e]
  exact Finset.sup'_induction _ _ (fun _ h _ k => r.join h k)
    (fun _ _ => r.join (r.shifted _ (r.meet (r.shifted _ hy) hx)) hx)

theorem arc_up {x y : Profile W R A} (hx : common x) (hy : common y)
    {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ ω, x ω ≤ y ω) (hu : ∀ ω, y ω ≤ shift (x ω) d) (t : unitInterval) :
    common (fun ω => chord (x ω) (y ω) t) := by
  apply r.closed
  intro ε he
  obtain ⟨G,e,hg⟩ := Grid.exists_grid hd he
  subst d
  refine ⟨_, r.path G hx hy t, fun ω => ?_⟩
  rw [dist_comm]
  exact (G.dist_path ((W ω).rate_one _ _) (h ω) (hu ω) t).trans
    ((mul_le_of_le_one_right G.nonneg t.2.2).trans hg)

theorem arc_bounded {x y : Profile W R A} (hx : common x) (hy : common y)
    {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ ω, x ω ≤ shift (y ω) d) (hu : ∀ ω, y ω ≤ shift (x ω) d) (t : unitInterval) :
    common (fun ω => chord (x ω) (y ω) t) := by
  have q := r.arc_up hx (r.shifted d hy) (add_nonneg hd hd) h
    (fun ω => by rw [← shift_shift]; exact shift_le_shift (hu ω) le_rfl) t
  have e (ω) : chord (x ω) (shift (y ω) d) t =
      shift (chord (x ω) (y ω) t) (t*d) := by
    simpa only [shift_zero, mul_zero, zero_add] using chord_shift (x ω) (y ω) 0 d t
  simpa only [e, shift_shift, add_neg_cancel, shift_zero] using r.shifted (-(t*d)) q

theorem closed_of_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {x : Profile W R A} {p : ι → Profile W R A}
    (hp : ∀ᶠ i in l, common (p i)) (h : ∀ ω, Tendsto (fun i => p i ω) l (𝓝 (x ω))) :
    common x := by
  apply r.closed
  intro ε he
  cases isEmpty_or_nonempty Ω
  · exact ⟨_, r.zero R A, fun ω => isEmptyElim ω⟩
  let a : Ω := Classical.ofNonempty
  obtain ⟨i,hi,di⟩ := (hp.and (Metric.tendsto_nhds.mp (h a) ε he)).exists
  refine ⟨p i, hi, fun ω => ?_⟩
  have e : dist (x ω) (p i ω) = dist (x a) (p i a) :=
    tendsto_nhds_unique_of_eventuallyEq ((h ω).dist tendsto_const_nhds)
      ((h a).dist tendsto_const_nhds) (hp.mono (fun _ hj => r.dist_eq hj hi ω a))
  rw [e, dist_comm]
  exact di.le

theorem clipd {x : Profile W R A} (hx : common x) (a b : ℝ) :
    common (fun ω => clip (x ω) a b) :=
  r.join (r.meet hx (r.shifted b (r.zero R A))) (r.shifted a (r.zero R A))

theorem arc {x y : Profile W R A} (hx : common x) (hy : common y) (t : unitInterval) :
    common (fun ω => chord (x ω) (y ω) t) := by
  refine r.closed_of_limit (p := fun s ω => chord (clip (x ω) (-s) s) (clip (y ω) (-s) s) t)
    (l := atTop) ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with s hs
    have h := (neg_nonpos.mpr hs).trans hs
    exact r.arc_bounded (r.clipd hx (-s) s) (r.clipd hy (-s) s) (sub_nonneg.mpr h)
      (fun _ => (inCap_clip _ h).le_shift (inCap_clip _ h))
      (fun _ => (inCap_clip _ h).le_shift (inCap_clip _ h)) t
  · exact fun ω => Transcendence.Schanuel.CAT.tendsto_chord (BT.tight (x ω)).tendsto_clip
      (BT.tight (y ω)).tendsto_clip tendsto_const_nhds

theorem slice_closed (ω) :
    IsClosed {p : W ω R A.row | ∃ x : Profile W R A, common x ∧ x ω = p} := by
  refine IsSeqClosed.isClosed ?_
  intro v z hv hz
  choose p hp e using hv
  have h (a) : CauchySeq (fun i => p i a) := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq ε he
    refine ⟨n, fun i hi j hj => ?_⟩
    rw [r.dist_eq (hp i) (hp j) a ω, e, e]
    exact hn i hi j hj
  choose x hx using fun a => cauchySeq_tendsto_of_complete (h a)
  exact ⟨x, r.closed_of_limit (Eventually.of_forall hp) hx,
    tendsto_nhds_unique_of_eventuallyEq (hx ω) hz (Eventually.of_forall e)⟩

variable [∀ ω, (W ω).Trays]

theorem nearest {x : Profile W R (D*A)} (hx : common x) :
    ∃ y : Profile W R A, common y ∧ ∀ ω z, common z →
      dist (x ω) ((W ω).diag D (y ω)) ≤ dist (x ω) ((W ω).diag D (z ω)) := by
  cases isEmpty_or_nonempty Ω
  · exact ⟨_, r.zero R A, fun ω => isEmptyElim ω⟩
  let a : Ω := Classical.ofNonempty
  let S := {p : W a R A.row | ∃ y : Profile W R A, common y ∧ y a = p}
  let d := (W a).diag D (R := R) (A := A.row)
  have id : Isometry d := Isometry.of_dist_eq ((W a).dist_diag D)
  have closed : IsClosed (d '' S) := id.isClosedEmbedding.isClosedMap _ (r.slice_closed a)
  have conv : Geoconvex (d '' S) := by
    rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩ _ ⟨_,⟨z,hz,rfl⟩,rfl⟩ t
    exact ⟨_, ⟨_, r.arc hy hz t, rfl⟩, id.map_chord ..⟩
  have ne : S.Nonempty := ⟨_, _, r.zero R A, rfl⟩
  have hp := conv.projects closed.isComplete (ne.image d) (x a)
  obtain ⟨_,⟨y,hy,rfl⟩,e⟩ := hp.mem
  refine ⟨y, hy, fun ω z hz => ?_⟩
  calc
    _ = dist (x a) (d (y a)) := r.dist_eq hx (r.dup D hy) ω a
    _ ≤ dist (x a) (d (z a)) := by rw [e]; exact hp.dist_le ⟨_, ⟨z,hz,rfl⟩, rfl⟩
    _ = _ := r.dist_eq hx (r.dup D hz) a ω

/-- The root may be clipped inside any interval of common repetitions that contains x. -/
theorem clipped {x : Profile W R (D*A)} {l u : Profile W R A}
    (hx : common x) (hl : common l) (hu : common u)
    (hx₁ : ∀ ω, (W ω).diag D (l ω) ≤ x ω)
    (hx₂ : ∀ ω, x ω ≤ (W ω).diag D (u ω)) :
    ∃ y : Profile W R A, common y ∧ (∀ ω, l ω ≤ y ω ∧ y ω ≤ u ω) ∧
      ∀ ω z, common z →
        dist (x ω) ((W ω).diag D (y ω)) ≤ dist (x ω) ((W ω).diag D (z ω)) := by
  obtain ⟨y,hy,h⟩ := r.nearest hx
  refine ⟨_, r.join (r.meet hy hu) hl,
    fun ω => ⟨le_sup_right, sup_le inf_le_right
      (((W ω).diag_le_diag_iff D ..).mp ((hx₁ ω).trans (hx₂ ω)))⟩, fun ω z hz => ?_⟩
  refine le_trans ?_ (h ω z hz)
  rw [diag_sup, diag_inf]
  have p := dist_inf_right_le (x ω) ((W ω).diag D (y ω)) ((W ω).diag D (u ω))
  rw [inf_eq_left.mpr (hx₂ ω)] at p
  have q := (dist_sup_right_le _ _ ((W ω).diag D (l ω))).trans p
  rwa [sup_eq_left.mpr (hx₁ ω)] at q

/-- Lower displacement along the whole segment, using the swap estimate
at intermediate times. -/
theorem along {x : Profile W R (D*A)} {y : Profile W R A}
    (hx : common x) (hy : common y) (ω)
    (near : ∀ z, common z →
      dist (x ω) ((W ω).diag D (y ω)) ≤ dist (x ω) ((W ω).diag D (z ω)))
    (t : unitInterval) :
    disp (W ω) (Gate.swap D) (x ω) / 2 * t ≤
      disp (W ω) (Gate.swap D) (chord ((W ω).diag D (y ω)) (x ω) t) := by
  have h := disp_le (W ω) (Gate.swap D) (x ω) ((W ω).diag D (y ω))
  rw [disp_diag, zero_add, ← div_le_iff₀' (by norm_num : (0 : ℝ) < 2)] at h
  refine (mul_le_mul_of_nonneg_right h t.2.1).trans ?_
  let v := (W ω).diag D (y ω)
  let p := chord v (x ω) t
  obtain ⟨z,hz,le⟩ := r.swap (r.arc (r.dup D hy) hx t) ω
  refine le_trans ?_ le
  have i := (near z hz).trans (dist_triangle (x ω) p _)
  unfold p v at i
  rw [dist_comm (x ω) (chord ..), dist_chord_right, dist_comm _ (x ω)] at i
  change _ ≤ dist (chord ((W ω).diag D (y ω)) (x ω) t) _
  linear_combination i

/-- Separation from the clipped common point with its displacement estimates. -/
theorem spark (s : Schedule) (q : Request)
    (x : Profile W R (q.D*A)) (b : Profile W R A)
    (hx : common x) (hb : common b) {H : ℝ} (hH : 4*H ≤ s.K)
    (hm : ∀ ω, x ω ∈ Set.Icc (shift ((W ω).diag q.D (b ω)) (-H))
      (shift ((W ω).diag q.D (b ω)) H))
    (lb : ∀ ω, 8 / s.K ≤ disp (W ω) (Gate.swap q.D) (x ω))
    (ub : ∀ ω i, disp (W ω) (q.gate i) (x ω) ≤ s.K / 2 * (q.ε + (q.gate i).err)) :
    ∃ (B : Slot) (p : Profile W R B), Spark W common s q p := by
  obtain ⟨y,hy,hbdy,near⟩ := r.clipped hx (r.shifted (-H) hb) (r.shifted H hb)
    (fun ω => by rw [diag_shift]; exact (hm ω).1)
    (fun ω => by rw [diag_shift]; exact (hm ω).2)
  have bd (ω) :
      shift ((W ω).diag q.D (b ω)) (-H) ≤ (W ω).diag q.D (y ω) ∧
      (W ω).diag q.D (y ω) ≤ shift ((W ω).diag q.D (b ω)) H := by
    rw [← diag_shift, ← diag_shift, diag_le_diag_iff, diag_le_diag_iff]
    exact hbdy ω
  refine spark_of_strut r.toLitRules ⟨hy, r.shifted (2*H) hx, ?_, ?_, ?_, ?_⟩
  · intro ω
    refine (bd ω).2.trans ?_
    rw [le_shift_iff, shift_shift, show H + -(2*H) = -H by ring]
    exact (hm ω).1
  · intro ω
    refine (shift_le_shift (hm ω).2 le_rfl).trans
      (le_trans ?_ (shift_le_shift (bd ω).1 le_rfl))
    rw [shift_shift, shift_shift]
    exact shift_le_shift le_rfl (by linarith only [hH])
  · intro ω t
    have e := chord_shift ((W ω).diag q.D (y ω)) (x ω) 0 (2*H) t
    rw [shift_zero] at e
    rw [e, disp_shift]
    exact le_trans (mul_le_mul_of_nonneg_right (by linear_combination lb ω / 2) t.2.1)
      (r.along hx hy ω (near ω) t)
  · intro ω i
    rw [disp_shift]
    exact ub ω i

end RootRules
end OAI.NumberTheory.BSD.C02.Fixed
