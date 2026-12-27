module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.Assemble.Pack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Trop.Trop

/-!
### One transition: new hardware

One cell hosts a pack of old blocks. We know how to combine the
kernels to a single one exposing the packed parent tapes (`Pack`).

Now splice an entire block of such cells with the same number of Layer
devices. New block settings are old settings plus Layer reports. This
file handles the estimates and circuit descriptions at the level of
kernels and blocks (independently of any planner).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.Assemble

@[expose] public noncomputable section

-- Views of arrays-of-products-of-arrays etc.
set_option synthInstance.maxSize 8192

variable {s : Size} {i : ℕ} {p : Port s}

/-- Inputs for the splice construction. -/
structure Join (h : Hard p i) where
  g : s.Going i
  box : Layer.Device (s.cfg i)
  γ : ℝ
  nonneg : 0 ≤ γ
  sp : Splice s.k (s.Grid i) h.Slot box.Cat
  price : sp.Priced s.M s.C (s.ℓ i) s.δ γ

lemma exists_join (h : Hard p i) (g : s.Going i) (box : Layer.Device (s.cfg i)) :
    Nonempty (Join h) := by
  obtain ⟨γ,n,k⟩ := s.splice _ (s.ℓ_big i)
  have t : Fintype.card box.Cat = s.ℓ i * Fintype.card h.Slot := by
    rw [box.cat_card,Size.ℓ,mul_assoc,h.slot_volume]
    rfl
  obtain ⟨sp,price⟩ := k _ _ _ (s.card_Grid i) t
  exact ⟨⟨g,box,γ,n,sp,price⟩⟩

namespace Hard
variable (h : Hard p i)

/-- Workers of a new block. -/
abbrev Pos := s.Grid i × h.Local
/-- Slot rail frame for a new block. -/
abbrev Frame := Rail s.k (s.Grid i × h.Slot)

/-- Cell settings in a new block (for all its old blocks). -/
abbrev Base := s.Grid i → h.Setting
/-- Full block option. -/
abbrev Opt := h.Base × (s.Grid i → (s.cfg i).Msg)

def priv (w : h.Pos → p.W) : h.Pos → p.A := fun l => (w l).2

def frame (w : h.Pos → p.W) : h.Frame :=
  fun k b t => (w (t.1,t.2.1)).1 k b t.2.2

def assemble (v : h.Pos → p.A) (x : h.Frame) : h.Pos → p.W :=
  fun l => (pullRail (fun t => (l.1,l.2,t)) x,v l)

/-- Array of cell kernels for the splice. -/
def pack (o : h.Base) (v : h.Pos → p.A) (c : s.Grid i) :=
  h.mux (o c) (fun l => v (c,l))

lemma card_pos (g : s.Going i) : Fintype.card h.Pos = s.j (i+1) := by
  rw [Fintype.card_prod,Fintype.card_prod,s.card_Grid,s.card_Row,h.card,s.j_next,
    ←g.ok.d_size]
  ac_rfl

lemma thin_opt (g : s.Going i) : Thin ((s.j (i+1))^2 * s.T^4) h.Opt := by
  refine ((Thin.pi fun _ => Thin.pi fun _ => h.thin).prod
    (Thin.pi fun _ => g.msg_box.thin)).mono ?_
  rw [s.card_Grid,s.card_Row,s.j_next]
  trop [s.basic,(s.dy_j i).pos,g.ok.d_size,g.ok.d_big,(s.dyL i).pos]

lemma wired_priv : Wired h.priv := .pi fun l => (Wired.id.app l).snd

lemma wired_frame : Wired h.frame :=
  .pi fun k => .pi fun b => .pi fun t =>
    (((Wired.id.app (t.1,t.2.1)).fst.app k).app b).app t.2.2

lemma wired_assemble : Wired (Function.uncurry h.assemble) :=
  .pi fun l => .pair
    (.pi fun k => .pi fun b => .pi fun t => ((Wired.id.snd.app k).app b).app (l.1,l.2,t))
    (Wired.id.fst.app l)

lemma frame_box : Box (s.B^8 * s.L i * (s.cfg i).w) h.Frame := by
  refine (((Box.bool.fun_type _).fun_type _).fun_type _).mono ?_
  rw [Fintype.card_fin,Fintype.card_bool,Fintype.card_prod,s.card_Grid]
  trop [s.basic,h.slot_volume,(s.dy_x i).pos]

end Hard

lemma Size.parent_box (s : Size) (i : ℕ) :
    Box (4 * (s.cfg i).w) (s.cfg i).Parent := by
  refine ((s.tag_box i).fun_type (Fin (s.cap i))).mono ?_
  rw [Fintype.card_fin,mul_left_comm,s.cap_volume,s.cfg_w]

namespace Join
variable {h : Hard p i} (j : Join h)

lemma cat_card : Fintype.card j.box.Cat = s.C * (s.cfg i).w := j.box.cat_card

/-- All physical new calls of a block. -/
abbrev Call := s.Grid i × j.box.Slot
abbrev Calls := j.Call → s.Flag (i+1)

lemma physical : Fintype.card j.Call * s.R (i+1) ≤ s.B^100 * s.w (i+1) := by
  have t := j.box.physical
  rw [s.cfg_R',s.cfg_B] at t
  rw [Fintype.card_prod,s.card_Grid]
  trop [j.g.w_next,s.basic]

abbrev Pins := (s.cfg i).Pins j.box.Cat
abbrev State := Splice.State s.k (s.Grid i) j.box.Cat
abbrev Scratch := j.State × (s.Grid i → (s.cfg i).Parent)

lemma state_box : Box (s.B^8 * s.L i * (s.cfg i).w) j.State := by
  refine (Box.bool.fun_type _).mono ?_
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,s.card_Grid,j.cat_card]
  trop [s.basic]

lemma scratch_box : Box (s.B^9 * s.L i * (s.cfg i).w) j.Scratch := by
  refine (j.state_box.prod ((s.parent_box i).fun_type _)).mono ?_
  rw [s.card_Grid]
  trop [s.basic]

def pins (x : h.Frame) (z : j.Scratch) (c : s.Grid i) : j.Pins :=
  (z.2 c,j.sp.cat x z.1 c)

/-- Cell-product with splice scratch left open. -/
def coeff (o : h.Base) (v : h.Pos → p.A) (x : h.Frame)
    (z : j.Scratch) : ℚ :=
  ∏ c, h.pack o v c (j.sp.old x z.1 c) (z.2 c)

/-- Spliced contraction of the indicated layer array. -/
def mix (o : h.Base) (v : h.Pos → p.A)
    (L : s.Grid i → j.Pins → ℚ) (x : h.Frame) : ℚ :=
  j.sp.contract (h.pack o v) L x

lemma expand (o v L x) :
    j.mix o v L x = ∑ z, j.coeff o v x z * ∏ c, L c (j.pins x z c) := by
  simp only [mix,Splice.contract,Finset.prod_mul_distrib]; rfl

lemma coeff_int (o v x z) : IntVal (j.coeff o v x z) := .prod fun _ => h.mux_int j.g ..

lemma coeff_mag (o v x z) :
    PowBd ((4 * s.B^300 * s.L i * (s.cfg i).w : ℕ) : ℤ) (j.coeff o v x z) := by
  unfold coeff
  refine (PowBd.prod fun _ => h.mux_mag ..).mono ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,s.card_Grid]
  trop

/-! ### New hardware -/

def actual (r : s.Grid i → (s.cfg i).Msg) (t : j.Calls) (c : s.Grid i) (y : j.Pins) :=
  j.box.core (y,r c,fun a => t (c,a))

abbrev Input := (h.Opt × (h.Pos → p.W)) × j.Calls

def core (u : j.Input) :=
  j.mix u.1.1.1 (h.priv u.1.2) (j.actual u.1.1.2 u.2) (h.frame u.1.2)

lemma core_mag (u) :
    PowBd ((s.B^300 * s.w (i+1) : ℕ) : ℤ) (j.core u) := by
  unfold core mix
  refine (j.sp.powBd_contract _ _ (s.parent_box i).thin.card (fun _ _ _ => h.mux_mag ..)
    (fun _ _ => j.box.mag _) _).mono ?_
  rw [s.card_Grid,j.cat_card,s.cfg_B]
  trop [j.g.w_next,s.basic]

/-- Splicing only requires wiring (old and catalyst projections come
with the splice). The additional arrays "frame × state" ensure that
we can recover every input and scratch variable on the nose. -/
abbrev Chassis :=
  (s.Grid i → h.Face) ×
  (s.Grid i → j.Pins × (s.cfg i).Msg × (s.cfg i).Child j.box.Slot) ×
  h.Frame × j.State

def plug (u : j.Input × j.Scratch) : j.Chassis :=
  let x := h.frame u.1.1.2
  (fun c => (u.1.1.1.1 c, fun l => h.priv u.1.1.2 (c,l),
    j.sp.old x u.2.1 c, u.2.2 c),
   fun c => (j.pins x u.2 c, u.1.1.1.2 c, fun a => u.1.2 (c,a)),
   x,u.2.1)

def read (q : j.Chassis) : j.Input × j.Scratch :=
  let o : h.Opt := (fun c => (q.1 c).1, fun c => (q.2.1 c).2.1)
  let v : h.Pos → p.A := fun l => (q.1 l.1).2.1 l.2
  (((o,h.assemble v q.2.2.1),fun a => (q.2.1 a.1).2.2 a.2),
    q.2.2.2, fun c => (q.1 c).2.2.2)

lemma left_inverse : Function.LeftInverse j.read j.plug := fun _ => rfl

lemma wired_proj {f : h.Frame → j.State → Bool} (hf : Splice.Copies f) :
    Wired (fun u : j.Input × j.Scratch => f (h.frame u.1.1.2) u.2.1) := by
  rcases hf with ⟨k,b,t,hf⟩ | ⟨a,hf⟩ <;> simp_rw [hf]
  · exact (((h.wired_frame.comp Wired.id.fst.fst.snd).app k).app b).app t
  · exact Wired.id.snd.fst.app a

lemma wired_plug : Wired j.plug := by
  have wx : Wired (fun u : j.Input × j.Scratch => h.frame u.1.1.2) :=
    h.wired_frame.comp Wired.id.fst.fst.snd
  refine .pair (.pi fun c => ?_) (.pair (.pi fun c => ?_) (.pair wx Wired.id.snd.fst))
  · exact .pair (Wired.id.fst.fst.fst.fst.app c)
      (.pair (.pi fun l => (h.wired_priv.comp Wired.id.fst.fst.snd).app (c,l))
        (.pair (.pi fun k => .pi fun b => .pi fun t => j.wired_proj (j.sp.old_proj c k b t))
          (Wired.id.snd.snd.app c)))
  · exact .pair (.pair (Wired.id.snd.snd.app c)
      (.pi fun k => .pi fun b => .pi fun t => j.wired_proj (j.sp.cat_proj c k b t)))
      (.pair (Wired.id.fst.fst.fst.snd.app c)
        (.pi fun a => Wired.id.fst.snd.app (c,a)))

lemma wired_read : Wired j.read := by
  refine .pair (.pair (.pair ?o ?a) ?t) ?s
  case o =>
    exact .pair (.pi fun c => (Wired.id.fst.app c).fst)
      (.pi fun c => (Wired.id.snd.fst.app c).snd.fst)
  case a =>
    exact h.wired_assemble.comp
      (.pair (.pi fun l => (Wired.id.fst.app l.1).snd.fst.app l.2) Wired.id.snd.snd.fst)
  case t => exact .pi fun a => (Wired.id.snd.fst.app a.1).snd.snd.app a.2
  case s => exact .pair Wired.id.snd.snd.snd (.pi fun c => (Wired.id.fst.app c).snd.snd.snd)

lemma easy_core : Easy (s.n^2000 * s.w (i+1)) j.core := by
  have a := easy_pi fun _ : s.Grid i => h.easy_mux j.g
  have b := easy_pi fun _ : s.Grid i => j.box.easy
  have c := (h.frame_box.prod j.state_box).easy
  have hw := (a.tensor (b.tensor c)).pull j.wired_plug j.wired_read j.left_inverse
  refine easy_congr (hw.sum_right.mono ?_) ?_
  · rw [s.card_Grid,s.cfg_n]
    trop [s.basic,j.g.w_next]
  · intro u
    rw [core,j.expand]
    simp only [mul_one]
    rfl

def next : Hard p (i+1) where
  J := h.Pos
  O := h.Opt
  Call := j.Call
  ker := j.core
  card := h.card_pos j.g
  thin := h.thin_opt j.g
  physical := j.physical
  easy := j.easy_core
  mag := j.core_mag

def mass (r : s.Grid i → (s.cfg i).Msg) :=
  min (∑ c, (r c).enabled) (Fintype.card j.Call)

lemma supports (opt : h.Opt) (w : h.Pos → p.W) (t : j.Calls)
    (nz : j.next.ker ((opt,w),t) ≠ 0) :
    FlagTape.enabled t ≤ j.mass opt.2 := by
  change j.core _ ≠ 0 at nz
  rw [core,j.expand] at nz
  obtain ⟨z,-,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  refine le_min (le_of_eq ?_) (enabled_le t)
  rw [FlagTape.enabled,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun c hc =>
    j.box.enabled _ _ _ ((Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz)) c hc)

lemma load (r : s.Report i) (lt : s.Light i r) :
    4 * (∑ b, j.mass (fun c => r (b,c))) * s.R (i+1) ≤ s.W (i+1) := by
  rw [s.W_next]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)) lt
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun _ _ => min_le_left _ _

def closed (r : s.Grid i → (s.cfg i).Msg) (c : s.Grid i) (y : j.Pins) :=
  j.box.closed (r c) y

lemma closed_prod (r) (y : s.Grid i → j.Pins) :
    ∏ c, j.closed r c (y c) =
      ∑ t : j.Calls, (∏ c, j.actual r t c (y c)) * ∏ a, (t a).wt := by
  rw [← (Equiv.curry _ _ _).symm.sum_comp]
  simp only [closed,j.box.closed_eq]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.prod_prod_type,Finset.prod_mul_distrib]
  rfl

lemma closed_mix (o : h.Base) (r) (w : h.Pos → p.W) :
    j.next.closed ((o,r),w) = j.mix o (h.priv w) (j.closed r) (h.frame w) := by
  change ∑ t : j.Calls, j.mix o (h.priv w) (j.actual r t) (h.frame w) *
    (∏ a, (t a).wt) = _
  simp only [j.expand,j.closed_prod,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

/-! ### Accuracy

Many blocks in parallel. We apply layer accuracy across all cells.
-/

abbrev Bases (h : Hard p i) := s.Blk (i+1) → h.Base
abbrev Work (h : Hard p i) := s.Blk (i+1) → h.Pos → p.W

def full (o : Bases h) (w : Work h) (L : s.Cell i → j.Pins → ℚ) : ℚ :=
  ∏ b, j.mix (o b) (h.priv (w b)) (fun c => L (b,c)) (h.frame (w b))

def coeffs (o : Bases h) (w : Work h) (z : s.Blk (i+1) → j.Scratch) : ℚ :=
  ∏ b, j.coeff (o b) (h.priv (w b)) (h.frame (w b)) (z b)

def points (w : Work h) (z : s.Blk (i+1) → j.Scratch) (u : s.Cell i) : j.Pins :=
  j.pins (h.frame (w u.1)) (z u.1) u.2

lemma full_expand (o w L) :
    j.full o w L = ∑ z, j.coeffs o w z * ∏ u, L u (j.points w z u) := by
  simp only [full, j.expand, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib,Fintype.prod_prod_type]
  rfl

lemma coeffs_int (o w z) : IntVal (j.coeffs o w z) := .prod fun _ => j.coeff_int ..

lemma coeffs_mag (o w z) : PowBd ((s.B^301 * s.W i : ℕ) : ℤ) (j.coeffs o w z) := by
  unfold coeffs
  refine (PowBd.prod fun _ => j.coeff_mag ..).mono ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,s.card_Blk]
  trop [s.basic,j.g.w_total]

lemma scratch_count : Fintype.card (s.Blk (i+1) → j.Scratch) ≤ 2^(s.B^9 * s.W i) :=
  ((j.scratch_box.fun_type _).mono (by rw [s.card_Blk]; trop [j.g.w_total])).thin.card

def target (o w) := j.full o w (fun _ => (s.cfg i).target)

/-- Product of closed new block kernels, for a report array. -/
def output (o : Bases h) (w : Work h) (r : s.Report i) : ℚ :=
  ∏ b, j.next.closed ((o b,fun c => r (b,c)),w b)

lemma output_int (o w r) : IntVal (j.output o w r) := .prod fun _ => j.next.closed_int _

lemma output_full (o w r) :
    j.output o w r = j.full o w (fun u => j.box.closed (r u)) :=
  Finset.prod_congr rfl fun _ _ => j.closed_mix ..

/-- The report sum before price discards. -/
def replacement (o : Bases h) (w : Work h) : ℚ :=
  ∑ r : s.Report i, if (s.cfg i).Cut r then
    2^(∑ u, (r u).exponent) * j.output o w r else 0

lemma replacement_expand (o w) :
    j.replacement o w = ∑ z, j.coeffs o w z *
      ∑ r : s.Report i, if (s.cfg i).Cut r then 2^(∑ u, (r u).exponent) *
        ∏ u, j.box.closed (r u) (j.points w z u) else 0 := by
  simp only [replacement,output_full,full_expand,Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  split
  · exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  · simp

lemma accurate (o w) :
    Through ((s.B^600 * s.W i : ℕ) : ℤ) (j.target o w) (j.replacement o w) := by
  rw [target,full_expand,replacement_expand]
  have d (z) : High (-↑(s.B^301 * s.W i : ℕ)) (j.coeffs o w z) :=
    (j.coeffs_int o w z).high.mono (neg_nonpos_of_nonneg (Int.natCast_nonneg _))
  refine (Through.sum j.scratch_count (fun z =>
    (j.box.through (j.points w z)).mul_left (d z) (j.coeffs_mag ..))).mono ?_
  rw [s.cfg_B,j.g.cfg_W,le_sub_iff_add_le,le_sub_iff_add_le]
  trop [s.basic]

/-! ### Price savings -/

lemma correction (g : s.Going i) {r : s.Report i} (cut : (s.cfg i).Cut r) :
    (s.B : ℝ)^100 * (∑ u, ∑ t, ((r u).f t : ℝ)) ≤ 4 * (s.W i : ℝ) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  have h (t) : (s.B : ℝ)^100 * ∑ u, ((r u).f t : ℝ) ≤ (s.W i : ℝ) := by
    have c := cut t
    rw [s.cfg_B,g.cfg_W] at c
    rw [← Nat.cast_sum]
    trop [s.basic]
  simpa [Layer.Four] using Finset.sum_le_sum (s := Finset.univ) (fun t _ => h t)

def span (s : Size) (i : ℕ) : ℝ := 2*s.k*s.M*s.ℓ i * ((s.T*s.P : ℕ) : ℝ)

lemma stretch (g : s.Going i) :
    (Fintype.card (s.Cell i) : ℝ) * (2*s.k*s.M*s.C*(s.cfg i).w) = span s i := by
  have v : Fintype.card (s.Cell i) * (s.cfg i).w = s.W i := g.cfg_W
  unfold span Size.ℓ
  unfold Size.W at v
  trop

lemma slack (g : s.Going i) {r : s.Report i} (cut : (s.cfg i).Cut r) (heavy : ¬s.Light i r) :
    2^20 * (s.W i : ℝ) + (s.B : ℝ)^100 * (∑ u, ∑ t, ((r u).f t : ℝ)) +
        s.W i ≤ (∑ u, ((r u).enabled : ℝ)) * s.R (i+1) / 2^20 := by
  have h := correction g cut
  unfold Size.Light at heavy
  simp only [← Nat.cast_sum] at *
  trop [s.basic]

lemma price_sum (g : s.Going i) {r : s.Report i}
    (cut : (s.cfg i).Cut r) (heavy : ¬s.Light i r) :
    ∑ u, (s.cfg i).price (r u) ≤
      span s i - s.ℓ i * ((s.T*s.P : ℕ) : ℝ) / s.C := by
  have stretch := stretch g
  have slack := slack g cut heavy
  have cellvol : Fintype.card (s.Cell i) * (s.cfg i).w = s.W i := g.cfg_W
  have err : (Fintype.card (s.Cell i) : ℝ) * (2^20 * (s.cfg i).w) =
      2^20 * (s.W i : ℝ) := by trop only [cellvol]
  have gap : (s.ℓ i : ℝ) * ((s.T*s.P : ℕ) : ℝ) / s.C = s.W i := by
    unfold Size.ℓ Size.W
    trop only [s.dyC.pos]
  rw [gap]
  unfold Layer.Config.price
  simp only [div_eq_mul_inv] at slack ⊢
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul,err,
    ← Finset.sum_mul,← Finset.sum_mul,← Finset.mul_sum]
  rw [show (s.cfg i).k = s.k from rfl, show (s.cfg i).M = s.M from rfl,
    show (s.cfg i).C₀ = s.C from rfl,stretch,s.cfg_R',s.cfg_B]
  linarith only [slack]

lemma slot_total (h : Hard p i) (g : s.Going i) :
    (Fintype.card (s.Blk (i+1)) : ℝ) *
      ((Fintype.card (s.Grid i) : ℝ)*Fintype.card h.Slot) = ((s.T*s.P : ℕ) : ℝ) := by
  rw [h.card_slot,s.card_Blk,s.card_Grid]
  trop only [g.ok.d_size,g.ok.shape,g.shape]

lemma output_cheap (o : Bases h) (m : s.Blk (i+1) → h.Pos → Fin s.T)
    (v : Fin s.T → p.A) {r : s.Report i} (cut : (s.cfg i).Cut r)
    (heavy : ¬s.Light i r) :
    RailCheap s.priceBase
      (fun x => j.output o (fun b l => p.deal v x (m b l)) r) := by
  simp_rw [j.output_full]
  let f (b : s.Blk (i+1)) (t : s.Grid i × h.Slot) := (m b (t.1,t.2.1),t.2.2)
  have save (b : s.Blk (i+1)) := j.price
    (h.pack (o b) (fun l => v (m b l)))
    (fun c => j.box.cheap (r (b,c)))
  refine (Cheap.prod fun b => Cheap.pullRail (save b) (f b)).mono ?_
  rw [Splice.budget_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,slot_total h j.g]
  have ps := price_sum j.g cut heavy
  rw [Fintype.sum_prod_type] at ps
  exact Splice.budget_le j.nonneg ps

end Join
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.Assemble
