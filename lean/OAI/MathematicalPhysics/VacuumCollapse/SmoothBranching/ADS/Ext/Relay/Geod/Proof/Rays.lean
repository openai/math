module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Proof.Fare
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# Through a shot

Internal proof file: shooting, patches, matching.
Works on top of `TravelAPI` (except of course for `sailRead`, part
of that API itself).

* Render the geodesics by the raw symbols.
* Shoot through an arc family. This exploits the corridor theorem:
  the known arc paths of the central family act as approximate
  paths when nudging the launch or taking a strip patch.
* Affine isometry matching under purely germ agreements: transport the
  matched spine first using uniqueness, then continue the agreements by
  analyticity, then match displaced shots on the resulting uniform width.
* Leaves: compute how the restricted covector varies; relate the scalar
  prescription to the transported wave covector.

Here `matchAPI`, `shootAPI`, `patchAPI` bring together the proofs of
these three portions of the toolkit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Proof

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith

open Ultra Set Filter ZoomCalc DSL
open ZoomCalc.Cart (size)
open scoped Matrix

attribute [local irreducible] HasDifZ HolAt High Low

variable [Zoom]

variable {h : ℝ} {w : Scale}

theorem segment_image (s : K) : uIcc 0 s = (fun t => s*t) '' Icc 0 1 := by
  rw [← segment_eq_uIcc, segment_eq_image_lineMap]
  congr 1
  funext t
  simp [AffineMap.lineMap_apply, mul_comm]

/-! ## Rendering -/

section
variable {τ : Hy ℝ}

theorem readSingle {n : Type} [DecidableEq n] (i : n) :
    Reads (Pi.single i 1 : n → K) (fun [_] => (Pi.single i 1 : n → ℝ)) := by
  intro j; rw [Pi.single_apply]
  simp only [Pi.single_apply]
  split
  · exact Reads.one
  · exact Reads.zero

theorem readProd {n : Type} [Fintype n] {x : n → K} {y : Hy (n → ℝ)}
    (r : ∀ i, Reads (x i) (y i)) : Reads (∏ i, x i) (∏ i, y i) := by
  classical
  induction (Finset.univ : Finset n) using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Reads.one
  | @insert i s h ih =>
    simp only [Finset.prod_insert h]
    exact (r i).mul ih

theorem readDet {M : Mat4 K} {N : Hy (Mat4 ℝ)}
    (r : Reads M N) : Reads M.det N.det := by
  simp only [Matrix.det_apply']
  exact Reads.sum fun σ _ => Reads.mul (Reads.intCast _) (readProd (fun i => r (σ i) i))

theorem readInv {M : Mat4 K} {N : Hy (Mat4 ℝ)}
    (r : Reads M N) (ne : M.det ≠ 0) : Reads (M⁻¹) (N⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  refine ((readDet r).inv ne).smul ?_
  intro i j
  simp only [Matrix.adjugate_apply]
  apply readDet
  intro k l
  simp only [Matrix.updateRow_apply]
  split
  · exact readSingle i l
  · exact r k l

theorem readBil {M : Mat4 K} {N : Hy (Mat4 ℝ)} (r : Reads M N)
    {x y} {x' y' : Hy (Vec4 ℝ)} (rx : Reads x x') (ry : Reads y y') :
    Reads (bil M x y) (bil N x' y') :=
  Reads.sum (s := Finset.univ) fun i _ => (rx.apply i).mul ((r.mulVec ry).apply i)

theorem readPack {x : Launch K} {s} {x' : Hy (Launch ℝ)} {s' : Hy ℝ} (rx : Reads x x') (rs : Reads s s') :
    Reads (pack x s) (pack x' s') := by
  intro i
  cases i using Fin.lastCases with
  | last => simp only [pack_last]; exact rs
  | cast i => simp only [pack_cast]; exact rx i

theorem readRoot {d : Socket K} {d' : Hy (Socket ℝ)} (v : d.Valid)
    (e : Reads d.E d'.E) (k : Reads d.k d'.k) (g : Reads d.g d'.g) :
    Reads d.root (Raw.root d') := by
  have inv : Reads (d.E⁻¹ᵀ) (d'.E⁻¹ᵀ) := fun i j => readInv e v.section_ne j i
  have m := readInv g v.regular
  have n : Reads d.n d'.n := inv.mulVec (readPack .zero .one)
  have p : Reads d.P d'.P := inv.mulVec (readPack k .zero)
  have b : Reads d.b d'.b := (readBil m n p).neg
  have c : Reads d.c d'.c := readBil m p p
  have dl : Reads d.delta d'.delta := (b.pow 2).sub ((readBil m n n).mul c)
  simp only [Socket.root_def, Raw.root_def]
  exact p.add ((c.div (b.add dl.sqrt) (add_pos v.pos_b (K.sqrt_pos.mpr v.pos_delta)).ne').smul n)

variable [TransferTheory] [FilterTheory]

theorem rendered {A B R S : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup R] [Module ℝ R] [Reps A R] [RepsCart A R]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup S] [Module ℝ S] [Reps B S] [RepsCart B S]
    {f : A → B} {g : Hy (R → S)} {a x v} {y u : Hy R}
    (ft : Fine h τ) (m : ModelsOn f g (disc h a)) (hf : Hol f (disc h a))
    (hx : x ∈ disc h a) (rx : Reads x y) (rv : Reads v u) :
    Reads (difZ f x v) (Render.difZ τ g y u) := by
  obtain ⟨_,_,rd,ex,pos,le⟩ := ft
  exact (m.mono (disc_subset hx)).render_difZ (hf.mono (disc_subset hx)) rd ex pos le rx rv

variable [GenericTheory]

theorem sailRead [SolveTheory] {g : Background K} {z s}
    {g' : Hy (Background ℝ)} {z' : Hy (Phase ℝ)} {s' : Hy ℝ}
    (S : Safe h w g z s) (m : MetricModels h g g' (fun t => (track g z s t).1))
    (ft : Fine h τ) (rz : Reads z z') (rs : Reads s s') :
    Reads (sail g z s) (Raw.sail τ g' z' s') := by
  simp only [Raw.sail_def]
  refine S.reach.flow.reads ?_
    (TubeRoomZ.room_disc (d := h) (fun _ _ => mem_disc_self)) .zero (by rwa [sail_zero]) rs
  rintro ⟨u,p⟩ ⟨hu,hp⟩ b r

  change u ∈ _ at hu
  obtain ⟨t,ht,rfl⟩ := (segment_image s ▸ hu : u ∈ (fun t => s*t) '' Icc 0 1)
  have hx : p.1 ∈ disc h (track g z s t).1 := d1 hp
  have mv := m t ht
  have vel : Reads (vel g p) (vel g' b.2) :=
    ((readInv (mv hx r.snd.fst) (cheapTrack S ht hx).det.ne_zero).mulVec r.snd.snd).neg
  refine vel.pair ?_
  intro i
  have df := rendered ft mv (S.hol t ht) hx r.snd.fst (readSingle i)
  exact (readBil df vel vel).neg.div (Reads.ofNat 2) two_ne_zero

variable [ArcTheory] [ElemTheory] [TravelAPI] {d : Guide K} {a : Coord K}
  {d' : Hy (Guide ℝ)} (R : d.Ready h w a) (M : d.Models h d' a) (ft : Fine h τ)
include R M ft

theorem fireRead {b} (hb : b ∈ disc (castFee h) (d.aim a))
    {l k : Hy (Launch ℝ)} {s : Hy ℝ}
    (rl : Reads b.1.1 l) (rk : Reads b.1.2 k) (rs : Reads b.2 s) :
    Reads (d.fire b) (Raw.run τ d' l k s) := by
  have mm : MetricModels h d.g d'.g (fun t => (track d.g (start d b.1) b.2 t).1) :=
    fun t ht => (M.g t ht).mono (disc_subset (pointClose R hb ht))
  change Reads _ (Raw.sail _ _ _ _)
  refine (fireSafe R hb).reads mm ft ?_ rs

  have hl := disc_anti (hCast R.wide.nonneg) (d1 (d1 hb))
  have q := M.q hl rl
  have mg := mm 0 (left_mem_Icc.mpr zero_le_one)
  simp only [track_zero] at mg
  have e : Reads (d.frame b.1.1) (Raw.frame τ d' l) := by
    intro i j
    cases j using Fin.lastCases with
    | last => simp only [Guide.frame, Raw.frame, basis_last]; exact M.lead hl rl i
    | cast j =>
      simp only [Guide.frame, Raw.frame, basis_cast]
      exact rendered ft M.q (qHol R) hl rl (readSingle j) i
  exact q.pair (readRoot (d' := Raw.socket τ d' l k) (socketValid R (d1 hb))
    e rk (mg mem_disc_self q))

theorem rideRead {a' : Hy (Coord ℝ)} (ra : Reads a a') :
    Reads (d.ride a) (Raw.ride τ d' a') :=
  fireRead R M ft mem_disc_self ra.fst (M.j mem_disc_self ra.fst) ra.snd

end

/-- Individual analytic launch data. -/
structure Smooth (f : Fringe K) (I : Set (Launch K)) : Prop where
  tile : Hol f.tile I
  base : Hol f.base I
  tilt : Hol f.tilt I
  focus : Hol f.focus I
  bias : Hol f.bias I

theorem smooth {f : Fringe K} {d : Guide K} {ℓ} (F : f.Ready h d ℓ) :
    Smooth f (disc h ℓ) :=
  let a := F.wide.hol
  ⟨(a.fst.add (.const _)).congr (fun _ _ => sub_add_cancel _ _),
    (a.snd.fst.add (.const _)).congr (fun _ _ => sub_add_cancel _ _),
    a.snd.snd.fst, a.snd.snd.snd.fst, a.snd.snd.snd.snd⟩

theorem patchRead [GenericTheory] [ArcTheory] [ElemTheory] [TravelAPI]
    [TransferTheory] [FilterTheory]
    {f : Fringe K} {d : Guide K} {a : Coord K}
    (F : f.Ready h d a.1) (R : d.Ready h w a)
    {f' : Hy (Fringe ℝ)} {d' : Hy (Guide ℝ)} {τ : Hy ℝ}
    (N : f.Models h f' a.1) (M : d.Models h d' a) (ft : Fine h τ)
    {μ : K} {c : Coord K} (hp : (μ,c) ∈ disc (fee h) ((0:K),a))
    {μ' : Hy ℝ} {c' : Hy (Coord ℝ)} (r : Reads μ μ') (rc : Reads c c') :
    Reads (f.trip d μ c) (Raw.trip τ f' d' μ' c') := by
  have n := F.wide.nonneg
  have hl := disc_anti (hFee n) (d1 (d2 hp))
  have hb := castClose F R hp

  have hm : f.m μ c.1 ∈ disc h a.1 := disc_anti (hCast n) (d1 (d1 hb))
  have m : Reads (f.m μ c.1) (f'.m μ' c'.1) :=
    rc.fst.add (r.smul (N.bias hl rc.fst))
  have v : Reads (f.nu μ c.1) (f'.nu μ' c'.1) :=
    r.add ((N.tile hm m).sub (N.tile hl rc.fst))
  have grad {p : Launch K → K} {p' : Hy (Launch ℝ → ℝ)}
      (u : ModelsOn p p' (disc h a.1)) (j : Hol p (disc h a.1)) :
      Reads (grad3 p (f.m μ c.1)) (Raw.grad3 τ p' (f'.m μ' c'.1)) :=
    fun i => rendered ft u j hm m (readSingle i)
  have t := smooth F
  refine fireRead R M ft hb m (k := Raw.key τ f' d' μ' c'.1) ?_ rc.snd
  exact ((M.j hm m).add (v.smul ((grad N.tilt t.tilt).add
    ((N.focus hm m).smul (grad N.tile t.tile))))).add
    (((v.pow 2).div (Reads.ofNat 2) two_ne_zero).smul (grad N.focus t.focus))

/-! ## Sharp arc estimates -/

/-- Small displacement, an arc relative to `c`. -/
structure Drift {A : Type} [Sub A] [Prices A] [Arcs A]
    (h : ℝ) (c x : K → A) : Prop where
  arc : Arc (fun p => x p - c p)
  mem {p} : p ∈ delta → x p ∈ disc h (c p)

namespace Drift
variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {c x : K → A}

theorem refl : Drift h c c :=
  ⟨by simp only [sub_self]; exact .const 0, fun _ => mem_disc_self⟩

theorem add (hx : Drift h c x) {e} (he : High h e) :
    Drift h c (fun p => x p + e) := by
  constructor
  · simp only [add_sub_right_comm (x _) e]
    exact hx.arc.add (.const e)
  · intro p hp; apply mem_disc.mpr
    rw [add_sub_right_comm]
    exact (mem_disc.mp (hx.mem hp)).add he

variable [ArcTheory] {f : K → A → B}

theorem diag
    (ho : ∀ p ∈ delta, Hol (f p) (disc h (c p)))
    (ha : ∀ e, High h e → Arc (fun p => f p (c p + e)))
    (hx : Drift h c x) : Arc (fun p => f p (x p)) := by
  have a := arc_diag (fun p q => f p (c p + (x q - c q)))
    (fun p hp => ho p hp ((Arc.const _).add hx.arc) (fun q hq => mem_disc.mpr (by
      rw [add_sub_cancel_left]; exact mem_disc.mp (hx.mem hq))))
    (fun q hq => ha _ (mem_disc.mp (hx.mem hq)))
  simpa only [add_sub_cancel] using a

theorem dif (b : K → B)
    (ha : ∀ y, Drift h c y → Arc (fun p => f p (y p) - b p))
    (hx : Drift h c x)
    (ho : ∀ p ∈ delta, HolAt (f p) (x p))
    {v} (hv : Price 0 v) :
    Arc (fun p => difZ (f p) (x p) v) := by
  refine arc_of_hasDifZ (x := x) (v := fun _ => v) (f := fun p z => f p z - b p)
    (fun p hp => (((ho p hp).hasDifZ v).sub (.const _)).congr_value (sub_zero _)) ?_
  filter_upwards [eventually_high_nhdsZ h] with s hs
  rw [sub_zero] at hs
  exact ha _ (hx.add ((hs.smul_price hv).mono (add_zero _).ge))

end Drift

theorem exactAlong {f g : K → K}
    (hf : Steady f) (low : Low h (f 0))
    (move : ∀ p ∈ delta, g p ∈ disc h (f p)) :
    ∃ a : ℝ, ∀ p ∈ delta, ExactPrice a (g p) := by
  obtain ⟨a,pa⟩ := exists_exact low.ne_zero
  refine ⟨a, fun p hp => ?_⟩
  have high := (hf p hp).mul_price pa.price
  rw [div_mul_cancel₀ _ low.ne_zero, zero_add] at high
  have k := pa.add high
  rw [add_sub_cancel] at k
  have j := k.add ((mem_disc.mp (move p hp)).mono (pa.price.le low))
  rwa [add_sub_cancel] at j

theorem arcPack {k : K → Launch K} (hk : Arc k) :
    Arc (fun p => pack (k p) 0) := by
  apply arc_pi_iff.mpr
  intro i
  cases i using Fin.lastCases with
  | last => simp only [pack_last]; exact .const _
  | cast i => simp only [pack_cast]; exact hk.apply i

variable [ArcTheory]

theorem arcCheap {g : K → Mat4 K}
    (hg : Arc g) (ch : ∀ p ∈ delta, Cheap (g p)) :
    Arc (fun p => (g p)⁻¹) :=
  hg.matrix_invZ (fun p hp => by simpa only [mul_zero] using (ch p hp).price.detZ)
    (ch 0 zero_mem_delta).det

theorem arcRoot [ElemTheory] (d : K → Socket K)
    (g : Arc (fun p => (d p).g⁻¹)) (e : Arc (fun p => (d p).E))
    (k : Arc (fun p => (d p).k)) (v : (d 0).Valid)
    (de : ∃ a, ∀ p ∈ delta, ExactPrice a (d p).E.det)
    (db : ∃ a, ∀ p ∈ delta, ExactPrice a (d p).b)
    (dd : ∃ a, ∀ p ∈ delta, ExactPrice a (d p).delta) :
    Arc (fun p => (d p).root) := by
  obtain ⟨_,he⟩ := de
  obtain ⟨x,hb⟩ := db
  obtain ⟨y,hd⟩ := dd
  have z := zero_mem_delta
  have t := (e.matrix_invZ (fun p hp => (he p hp).price) (he _ z).low).transposeZ
  have n : Arc (fun p => (d p).n) := t.mulVecZ (.const _)
  have l : Arc (fun p => (d p).P) := t.mulVecZ (arcPack k)

  have a : Arc (fun p => (d p).a) := n.dotZ (g.mulVecZ n)
  have b : Arc (fun p => (d p).b) := (n.dotZ (g.mulVecZ l)).neg
  have c : Arc (fun p => (d p).c) := l.dotZ (g.mulVecZ l)
  have dl : Arc (fun p => (d p).delta) := (b.pow 2).sub (a.mul c)
  have sq := dl.sqrt (hd _ z).low (fun p hp => (hd p hp).price.sub (hd _ z).price)
  have pos := K.sqrt_pos.mpr v.pos_delta
  have lw : Low (min x (y/2)) ((d 0).b + (d 0).delta.sqrt) := by
    rcases min_choice x (y/2) with s|s <;> rw [s]
    · apply (hb 0 z).low.of_abs_le
      rw [abs_of_pos v.pos_b]
      exact (le_add_of_nonneg_right pos.le).trans (le_abs_self _)
    · apply ((hd 0 z).sqrt v.pos_delta.le).low.of_abs_le
      rw [abs_of_pos pos]
      exact (le_add_of_nonneg_left v.pos_b.le).trans (le_abs_self _)
  simp only [Socket.root_def]
  exact l.add ((c.div (b.add sq) (fun p hp =>
    ((hb p hp).price.mono (min_le_left ..)).add
      ((hd p hp).price.sqrt.mono (min_le_right ..))) lw).smul n)

omit [ArcTheory] in
theorem unHigh {p : ℝ} (pay : w.Pays h) {z} (hz : High p z) :
    High (-h+p) (w.un z) :=
  (pay.low_x.inv.smul_high hz.fst).pair (pay.low_p.inv.smul_high hz.snd)

omit [ArcTheory] in
theorem lowR (pay : w.Pays h) {r : K} (hr : Low h (r*w.x)) : Low (2*h) r := by
  have l := hr.div pay.price_x pay.low_x.ne_zero
  rw [mul_div_cancel_right₀ _ pay.low_x.ne_zero] at l
  exact l.mono (by rarith)

namespace Along

variable {W : K → Scale} {d : K → Guide K} {a : K → Coord K}
  (A : Guide.Along h W d a)

def spine (d : K → Guide K) (a : K → Coord K) (p t : K) :=
  (d p).ride ((a p).1,(a p).2*t)

include A

theorem probe {l} (hl : Drift h (fun p => (a p).1) l) :
    Arc (fun p => (d p).probe ((d p).q (a p).1) (l p)) :=
  hl.diag (fun _ hp => (A.ready _ hp).wide.hol) A.launch

theorem frame {l} (hl : Drift h (fun p => (a p).1) l) :
    Arc (fun p => (d p).frame (l p)) := by
  refine arc_matrix_iff.mpr fun i j => ?_
  cases j using Fin.lastCases with
  | last =>
    simp only [Guide.frame, basis_last]
    exact (probe A hl).snd.fst.apply i
  | cast j =>
    simp only [Guide.frame, basis_cast]
    exact (hl.dif (ha := fun _ hy => (probe A hy).fst) _
      (fun _ hp => (qHol (A.ready _ hp)).at_disc (hl.mem hp)) (price_single j)).apply i

theorem metric {t} (ht : t ∈ Icc (0 : K) 1) {x}
    (hx : Drift h (fun p => (spine d a p t).1) x) :
    Arc (fun p => (d p).g (x p)) :=
  hx.diag (fun _ hp => (A.ready _ hp).safe.hol t ht) (A.metric _ ht)

variable [GenericTheory] [ElemTheory] [TravelAPI]

theorem fire (b : K → Cast)
    (hb : ∀ p ∈ delta, b p ∈ disc (castFee h) ((d p).aim (a p)))
    (dl : Arc (fun p => (b p).1.1 - (a p).1))
    (k : Arc (fun p => (b p).1.2))
    (s : Arc (fun p => (b p).2)) :
    Arc (fun p => (d p).report ((d p).Z (a p)) ((d p).fire (b p))) := by
  let z p := start (d p) (b p).1
  have zp := zero_mem_delta
  have r := A.ready _ zp
  have n := r.wide.nonneg
  have l : Drift h (fun p => (a p).1) (fun p => (b p).1.1) :=
    ⟨dl, fun h => disc_anti (hCast n) (d1 (d1 (hb _ h)))⟩
  have q : Arc (fun p => (z p).1 - (d p).q (a p).1) := (probe A l).fst
  have momentum : Arc (fun p => (z p).2) := by
    let t0 := left_mem_Icc.mpr (zero_le_one (α := K))
    have at0 : Drift h (fun p => (spine d a p 0).1) (fun p => (z p).1) := by
      simp only [spine, mul_zero, Guide.ride, Guide.run, sail_zero]
      exact ⟨q, fun hp => disc_anti (by rarith [n])

        (d1 (startClose (A.ready _ hp) (d1 (hb _ hp))))⟩
    refine arcRoot (fun p => (d p).socket (b p).1.1 (b p).1.2)
      (arcCheap (metric A t0 at0)
        (fun p hp => cheapTrack (A.ready _ hp).safe t0 (at0.mem hp)))
      (frame A l) k (socketValid r (d1 (hb _ zp))) ?_ ?_ ?_
    · exact exactAlong A.steady_frame r.margin.low_det (fun p hp =>
        (Step.ofFair (purseGuide (A.ready _ hp)).det).send n
          (by unfold castFee; rarith [n]) (d1 (hb _ hp)))
    · exact exactAlong A.steady_b r.margin.low_b (fun p hp =>
        (Step.ofFair (purseGuide (A.ready _ hp)).b).send n
          (by unfold castFee; rarith [n]) (d1 (hb _ hp)))
    · exact exactAlong A.steady_delta r.margin.low_delta (fun p hp =>
        (Step.ofFair (purseGuide (A.ready _ hp)).delta).send n
          (by unfold castFee; rarith [n]) (d1 (hb _ hp)))
  have center {t} (ht : t ∈ Icc (0 : K) 1) :
      Arc (fun p => spine d a p t - ((z p).1,0)) := by
    refine ((A.center _ ht).sub (q.pair (.const 0))).congr ?_
    intro p _
    apply Prod.ext
    · exact sub_sub_sub_cancel_right ..
    · exact sub_zero _
  have safe := fun p hp => fireSafe (A.ready p hp) (hb p hp)
  have C : Corridor (2*h) W (fun p => (d p).g) z (fun p => (b p).2) (spine d a) := by
    refine ⟨fun p hp => (safe p hp).reach, ?_, ?_, A.scales, s, momentum, ?_, fun _ => center, ?_⟩
    · intro p hp
      obtain ⟨_,_,_,T,_,low⟩ := (safe p hp).tank
      exact ⟨_,_,_,T,lowR (safe p hp).pays low⟩
    · intro p hp t ht
      have v := A.ready p hp
      exact (unHigh v.safe.pays (mem_disc.mp
        (trackShift v.safe (dataClose v (hb p hp)) ht))).mono (by rarith [n])
    · intro p hp
      obtain ⟨_,_,_,T,_⟩ := (A.ready p hp).safe.tank
      exact T.lifts
    · intro t ht e de he
      apply metric A ht
      constructor
      · simp only [add_sub_cancel_left]
        exact A.scales.arc_x.smul de
      · intro p hp
        apply mem_disc.mpr
        rw [add_sub_cancel_left]
        exact ((safe p hp).pays.price_x.smul_high (he p hp)).mono (by rarith)
  have t1 := right_mem_Icc.mpr (zero_le_one (α := K))
  have y := C.arc _ t1
  simp only [track_one] at y
  have dx : Drift h (fun p => (spine d a p 1).1)
      (fun p => ((d p).fire (b p)).1) := by
    constructor
    · exact (y.fst.sub (center t1).fst).congr (fun _ _ => sub_sub_sub_cancel_right ..)
    · intro p hp
      have u := pointClose (A.ready p hp) (hb p hp) t1
      rw [track_one] at u
      exact u
  refine Arc.pair ?_ (metric A t1 dx)
  have x := dx.arc
  simp only [spine, mul_one] at x
  exact x.pair y.snd

theorem ride {e} (he : High (fee h) e) :
    Arc (fun p => (d p).report ((d p).Z (a p)) ((d p).ride (a p + e))) := by
  have n := (A.ready _ zero_mem_delta).wide.nonneg
  have l := Drift.refl (c := fun p => (a p).1) |>.add ((he.mono (hFee n)).fst)
  refine fire A (fun p => (d p).aim (a p + e)) ?_ l.arc (probe A l).snd.snd
    (A.time.add (.const _))
  exact fun p hp => aimClose (A.ready p hp) (mem_disc.mpr (by rwa [add_sub_cancel_left]))

theorem patch {f} (F : Fringe.Along h f d a)
    {μ : K} {e : Coord K} (hm : High (fee h) μ) (he : High (fee h) e) :
    Arc (fun p => (f p).report (d p) ((f p).base (a p).1)
      ((d p).Z (a p)) (μ,a p + e)) := by
  let c p := (a p).1
  have n := (A.ready _ zero_mem_delta).wide.nonneg
  have P {y} (hy : Drift h c y) :
      Arc (fun p => (f p).probe ((f p).tile (c p)) ((f p).base (c p)) (y p)) :=
    hy.diag (fun p hp => (F.ready p hp).wide.hol) F.launch
  let b p := cast (f p) (d p) (μ,a p + e)
  have hb {p} (hp : p ∈ delta) : b p ∈ disc (castFee h) ((d p).aim (a p)) :=
    castClose (F.ready p hp) (A.ready p hp)
      (d12 (mem_disc.mpr (by rwa [sub_zero]))
        (mem_disc.mpr (by rwa [add_sub_cancel_left])))
  let l p := c p + e.1
  let m p := (f p).m μ (l p)

  have hl : Drift h c l := Drift.refl.add (he.mono (hFee n)).fst
  have ml : Drift h c m := by
    refine ⟨?_,fun hp => disc_anti (hCast n) (d1 (d1 (hb hp)))⟩
    exact (hl.arc.add ((Arc.const μ).smul (P hl).snd.snd.snd.snd)).congr
      (fun _ _ => (add_sub_right_comm ..).symm)
  have v : Arc (fun p => (f p).nu μ (l p)) :=
    (Arc.const μ).add (((P ml).fst.sub (P hl).fst).congr
      (fun _ _ => sub_sub_sub_cancel_right ..))
  have w : Arc (fun p => (f p).nu μ (l p) ^ 2 / 2) := by
    simp only [div_eq_mul_inv]
    exact (v.pow 2).mul (.const _)
  have u := (P ml).snd
  refine Arc.pair ?_ (fire A b (fun _ => hb) ml.arc ?_ (A.time.add (.const _)))
  · refine ((u.fst.add (v.mul u.snd.fst)).add (w.mul u.snd.snd.fst)).congr ?_
    intro p _
    simp only [Fringe.probe, Fringe.u, c, l, m, Prod.fst_add]
    abel
  · have grad (g : K → Launch K → K) (x : K → K)
        (pr : ∀ y, Drift h c y → Arc (fun p => g p (y p) - x p))
        (sm : ∀ p ∈ delta, Hol (g p) (disc h (c p))) :
        Arc (fun p => grad3 (g p) (m p)) :=
      arc_pi_iff.mpr (fun i => ml.dif x pr
        (fun p hp => (sm p hp).at_disc (ml.mem hp)) (price_single i))
    have sm := fun p hp => smooth (F.ready p hp)

    have tile := grad (fun p => (f p).tile) _ (fun _ h => (P h).fst) (fun _ hp => (sm _ hp).tile)
    have tilt := grad (fun p => (f p).tilt) (fun _ => 0)
      (fun _ h => (P h).snd.snd.fst.sub (.const _)) (fun _ hp => (sm _ hp).tilt)
    have focus := grad (fun p => (f p).focus) (fun _ => 0)
      (fun _ h => (P h).snd.snd.snd.fst.sub (.const _)) (fun _ hp => (sm _ hp).focus)
    exact ((probe A ml).snd.snd.add
      (v.smul (tilt.add (u.snd.snd.fst.smul tile)))).add (w.smul focus)

end Along

/-! ## Locality through a shot -/

namespace Match

def tr (b : Coord K) (e : Launch K) : Coord K := (b.1+e,b.2)

omit [ArcTheory] in
theorem trEq (b : Coord K) (e : Launch K) :
    b+(e,0) = tr b e := Prod.ext rfl (add_zero _)

omit [Zoom] [ArcTheory] in
theorem translate {X : Type} [AddCommGroup X] [Prices X] {x} (e : X) :
    MapsTo (fun y => y+e) (disc h x) (disc h (x+e)) := by
  intro y hy; simpa only [mem_disc, add_sub_add_right_eq_sub] using hy

variable {m : Motion} {d d' : Guide K} {w' : Scale} {a : Coord K} {e}
  (M : m.Match h d d' a e) (R : d.Ready h w a) (R' : d'.Ready h w' (tr a e))
include M R R'

theorem launch {l} (hl : l ∈ disc h a.1) :
    d'.q (l+e) = m.pos (d.q l) ∧ d'.lead (l+e) = m.A *ᵥ d.lead l ∧ d'.j (l+e) = d.j l := by
  have plus := Hol.id (U := disc h a.1) |>.add (.const e)
  have w := R.wide.hol.snd
  have eq : (d'.q (l+e), d'.lead (l+e), d'.j (l+e)) =
      (m.pos (d.q l),m.A *ᵥ d.lead l,d.j l) := by

    refine (((qHol R').pair R'.wide.hol.snd).comp plus (translate _)).eqOn_disc_of_eventuallyEq
      ((((Hol.const _).mulVecZ (qHol R)).add (.const _)).pair
        (((Hol.const _).mulVecZ w.fst).pair w.snd)) ?_ hl
    obtain ⟨p,k⟩ := M.launch
    filter_upwards [disc_mem_nhdsZ p] with x hx
    exact Prod.ext (k x hx).1 (Prod.ext (k x hx).2.1 (k x hx).2.2)
  simpa only [Prod.mk.injEq] using eq

theorem start {l} (hl : l ∈ disc h a.1)
    (g : d.g (d.q l) = m.Aᵀ * d'.g (m.pos (d.q l)) * m.A) (k) :
    d'.start (l+e) k = m.phase (d.start l k) := by
  refine start_motion ((qHol R).at_disc hl) ((qHol R').at_disc (translate _ hl))
    ?_ (launch M R R' hl).2.1 g k
  filter_upwards [disc_mem_nhdsZ h] with x hx
  exact (launch M R R' (disc_subset hl hx)).1

variable [SolveTheory] [StabilityAPI] [GenericTheory]

/-- Match on the spine itself. This uses the metric agreement only
at germs, no uniform width. -/
theorem center {t} (ht : t ∈ Icc (0 : K) 1) :
    d'.Z (a.1+e,a.2*t) = m.pos (d.Z (a.1,a.2*t)) := by
  refine congrArg Prod.fst (track_match M.det ?_ R.safe R'.safe.reach ?_ _ ht)
  · have j := (launch M R R' mem_disc_self).2.2
    unfold tr; dsimp only; rw [j]
    obtain ⟨p,k⟩ := M.metric 0 (left_mem_Icc.mpr zero_le_one)
    simp only [mul_zero, Guide.Z, Guide.ride, Guide.run, sail_zero] at k
    exact start M R R' mem_disc_self (k _ mem_disc_self) _
  · intro t ht
    obtain ⟨p,k⟩ := M.metric t ht
    filter_upwards [disc_mem_nhdsZ h,disc_mem_nhdsZ p] with x h g
    exact ⟨R.symm t ht x h,k x g⟩

/-- Now continue the germ agreement through the width. -/
theorem metric {t} (ht : t ∈ Icc (0 : K) 1) {x}
    (hx : x ∈ disc (2*h) (d.Z (a.1,a.2*t))) :
    d.g x = m.Aᵀ * d'.g (m.pos x) * m.A := by
  have map : MapsTo m.pos (disc (2*h) (d.Z (a.1,a.2*t))) (disc h (d'.Z (a.1+e,a.2*t))) := by
    rw [center M R R' ht]
    intro y hy; apply mem_disc.mpr
    rw [Motion.pos, Motion.pos, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]

    exact high_pi_iff.mpr fun i => High.sum (s := Finset.univ) fun j _ =>
      ((M.price.entry i j).mul_high ((mem_disc.mp hy).apply j)).mono (by rarith)
  have g := (R'.safe.hol _ ht).comp
    (((Hol.const _).mulVecZ Hol.id).add (.const _)) map
  refine ((R.safe.hol _ ht).mono
    (disc_anti (by rarith [R.wide.nonneg]))).eqOn_disc_of_eventuallyEq
      (((Hol.const _).matMulZ g).matMulZ (.const _)) ?_ hx
  obtain ⟨p,k⟩ := M.metric t ht
  exact (show ∀ᶠ x in _, _ from mem_of_superset (disc_mem_nhdsZ p) (fun x h => k x h))

variable [ElemTheory] [TravelAPI]

theorem fire {l k s} (hb : ((l,k),s) ∈ disc (castFee h) (d.aim a))
    (hb' : ((l+e,k),s) ∈ disc (castFee h) (d'.aim (tr a e))) :
    d'.fire ((l+e,k),s) = m.phase (d.fire ((l,k),s)) := by
  have close {t} (ht : t ∈ Icc (0 : K) 1) :
      (track d.g (d.start l k) s t).1 ∈ disc (2*h) (d.Z (a.1,a.2*t)) :=
    disc_anti (by rarith [R.wide.nonneg]) (d1 (trackShift R.safe (dataClose R hb) ht))
  change sail _ _ _ = m.phase (sail _ _ _)
  rw [← track_one, ← track_one d.g]
  refine track_match M.det ?_ (fireSafe R hb) (fireSafe R' hb').reach ?_
    _ (right_mem_Icc.mpr zero_le_one)

  · have ht := left_mem_Icc.mpr (zero_le_one (α := K))
    have x := close ht
    rw [track_zero] at x
    have hl := disc_anti (hCast R.wide.nonneg) (d1 (d1 hb))
    exact start M R R' hl
      (metric M R R' ht x) k
  · intro t ht
    filter_upwards [disc_mem_nhdsZ (2*h)] with x hx
    have u := disc_subset (close ht) hx
    exact ⟨R.symm t ht _ (disc_anti (by rarith [R.wide.nonneg]) u),metric M R R' ht u⟩

theorem ride {b} (hb : b ∈ disc (fee h) a) :
    d'.ride (tr b e) = m.phase (d.ride b) := by
  have hb' : tr b e ∈ disc (fee h) (tr a e) := d12 (translate _ (d1 hb)) (d2 hb)
  have k := (launch M R R' (disc_anti (hFee R.wide.nonneg) (d1 hb))).2.2
  have b' := aimClose R' hb'
  change d'.fire ((_,d'.j (b.1+e)),_) = _
  conv_rhs at b' => simp only [Guide.aim,tr,k]
  rw [k]; exact fire M R R' (aimClose R hb) b'

variable {f f' : Fringe K}

theorem patch (N : f.Match f' a.1 e) (F : f.Ready h d a.1) (F' : f'.Ready h d' (a.1+e))
    {μ} (hm : High (fee h) μ) {b} (hb : b ∈ disc (fee h) a) :
    f'.trip d' μ (tr b e) = m.phase (f.trip d μ b) ∧
    f'.u μ (b.1+e) - f'.base (a.1+e) = f.u μ b.1 - f.base a.1 := by
  have matchProbe := F.wide.hol.eqOn_disc_of_eventuallyEq
    (F'.wide.hol.comp (Hol.id.add (.const e)) (translate _))
    (by
      obtain ⟨p,j⟩ := N
      filter_upwards [disc_mem_nhdsZ p] with x hx
      exact j x hx)
  have eq {x} (hx : x ∈ disc h a.1) := (matchProbe hx).symm
  simp only [Fringe.probe, Prod.mk.injEq] at eq
  have μm : μ ∈ disc (fee h) 0 := mem_disc.mpr (by rwa [sub_zero])
  have hb' : tr b e ∈ disc (fee h) (tr a e) := d12 (translate _ (d1 hb)) (d2 hb)
  have x := castClose F R (d12 μm hb)
  have x' := castClose F' R' (d12 μm hb')
  have zmem : f.m μ b.1 ∈ disc h a.1 := by
    have hx := disc_anti (hCast R.wide.nonneg) (d1 (d1 x)); exact hx

  have l := eq (disc_anti (hFee R.wide.nonneg) (d1 hb))
  obtain ⟨t,u,r,s,_⟩ := eq zmem
  have me : f'.m μ (b.1+e) = f.m μ b.1 + e := by
    rw [Fringe.m, Fringe.m, l.2.2.2.2, add_right_comm]
  have v : f'.nu μ (b.1+e) = f.nu μ b.1 := by
    rw [Fringe.nu, Fringe.nu, me, sub_eq_iff_eq_add.mp t, sub_eq_iff_eq_add.mp l.1]
    abel
  refine ⟨?_, by simp only [Fringe.u, me, v, r, s, sub_eq_iff_eq_add.mp u]; abel⟩
  have grad {p p' : Launch K → K} (c : K)
      (h' : Hol p' (disc h (a.1+e)))
      (e' : ∀ z ∈ disc h a.1, p' (z+e) - c = p z) :
      grad3 p' (f.m μ b.1 + e) = grad3 p (f.m μ b.1) := by
    funext i
    have d := (((HasDifZ.id (v := Pi.single i 1)).add (.const e)).comp
      (h'.at_disc (translate _ zmem))).sub (HasDifZ.const c)
    rw [add_zero, sub_zero] at d
    have ev : p =ᶠ[nhdsZ (f.m μ b.1)] (fun z => p' (z+e)-c) := by
      filter_upwards [disc_mem_nhdsZ h] with z hz
      exact (e' z (disc_subset zmem hz)).symm
    rw [grad3, grad3, difZ_congr ev, d.difZ]
  have sm := smooth F'

  have ke : f'.key d' μ (b.1+e) = f.key d μ b.1 := by
    rw [Fringe.key, Fringe.key, v, me, Fringe.keyWith, Fringe.keyWith,
      (launch M R R' zmem).2.2, s,
      grad (p := f.tilt) 0 sm.tilt (fun z hz => by rw [sub_zero,(eq hz).2.2.1]),
      grad (p := f.focus) 0 sm.focus (fun z hz => by rw [sub_zero,(eq hz).2.2.2.1]),
      grad (p := f.tile) (f'.tile (a.1+e)-f.tile a.1) sm.tile
        (fun z hz => by rw [sub_eq_iff_eq_add.mp (eq hz).1]; abel)]
  change d'.fire ((f'.m μ (b.1+e), f'.key d' μ (b.1+e)),_) = _
  simp only [cast, Fringe.cast, tr, me,ke] at x' ⊢
  exact fire M R R' x x'

end Match

section
omit [Zoom]

theorem matchAPI [SolveTheory] [StabilityAPI] [GenericTheory] [ElemTheory] [TravelAPI] :
    MatchAPI where
  ride M R R' b hb := by
    rw [Match.trEq] at R'
    rw [Match.trEq]
    exact Match.ride M R R' hb
  patch M N R R' F F' _ hm b hb := by
    rw [Match.trEq] at R'
    rw [Match.trEq]
    exact Match.patch M R R' N F F' hm hb
  scale := Retime.scale_match

theorem shootAPI [TravelAPI] [ActionAPI] [GenericTheory] [TransferTheory]
    [FilterTheory] [ElemTheory] : ShootAPI where
  correct v := (Root.valid v).1
  unique v := Root.unique v
  subtime R := subtime R
  fire_laws R _ hb := fireLaws R (disc_anti (castFee_le R.wide.nonneg) hb)
  fire_reads R _ _ M ft _ hb := fireRead R M ft (disc_anti (castFee_le R.wide.nonneg) hb)
  ride_fair := rideFair
  ride_joint := rideJoint
  ride_pull R := ridePull R
  ride_time R := rideTime R
  ride_reads R _ _ _ M ft := rideRead R M ft
  arc_ride A _ := Along.ride A

end

/-! ## Leaves of a strip -/

/-- The first transverse coefficient in the restricted covector,
at fixed launch label (not including relabeling). -/
def offset (f : Fringe K) (l : Launch K) :=
  grad3 f.tilt l + f.focus l • grad3 f.tile l

theorem grad_dot {u : Launch K → K} {l} (h : HolAt u l) (v) :
    grad3 u l ⬝ᵥ v = difZ u l v := by
  rw [dotProduct_comm, dif_eq_sum h]
  rfl

theorem hol_grad {u : Launch K → K} {l} (h : HolAt u l) : HolAt (grad3 u) l :=
  holAt_pi_iff.mpr fun _ => h.holAt_difZ_const _

namespace Leaf
variable {f : Fringe K} {d : Guide K}

section
variable {ℓ} (F : f.Ready h d ℓ)
include F

theorem slope {l} (hl : l ∈ disc h ℓ) (v) :
    d.j l ⬝ᵥ v = difZ f.base l v + f.tilt l * difZ f.tile l v := by
  rw [F.slope _ hl, add_dotProduct, smul_dotProduct, grad_dot ((smooth F).base.at_disc hl),
    grad_dot ((smooth F).tile.at_disc hl), smul_eq_mul]

theorem curl (j : HolAt d.j ℓ) (u v) :
    difZ d.j ℓ u ⬝ᵥ v - difZ d.j ℓ v ⬝ᵥ u =
      difZ f.tilt ℓ u * difZ f.tile ℓ v - difZ f.tilt ℓ v * difZ f.tile ℓ u := by
  have hb := (smooth F).base.at_disc mem_disc_self
  have ht := (smooth F).tile.at_disc mem_disc_self
  have dj (u v) : difZ d.j ℓ u ⬝ᵥ v =
      difZ (fun l => difZ f.base l v) ℓ u +
        (difZ f.tilt ℓ u * difZ f.tile ℓ v +
          f.tilt ℓ * difZ (fun l => difZ f.tile l v) ℓ u) := by
    have d1 := ((j.hasDifZ u).dotZ (.const v)).difZ
    have d2 := (((hb.holAt_difZ_const v).hasDifZ u).add
      (((smooth F).tilt.at_disc mem_disc_self).hasDifZ u |>.mul
        ((ht.holAt_difZ_const v).hasDifZ u))).difZ
    rw [dotProduct_zero, add_zero] at d1
    rw [← d1, ← d2]
    apply difZ_congr
    filter_upwards [disc_mem_nhdsZ h] with l hl
    exact slope F hl v
  rw [dj, dj, hb.difZ_comm, ht.difZ_comm]
  abel

theorem offset_dot (v) :
    offset f ℓ ⬝ᵥ v = difZ f.tilt ℓ v + f.focus ℓ * difZ f.tile ℓ v := by
  rw [offset, add_dotProduct, smul_dotProduct, grad_dot ((smooth F).tilt.at_disc mem_disc_self),
    grad_dot ((smooth F).tile.at_disc mem_disc_self), smul_eq_mul]

variable {l μ}

theorem du (hl : l ∈ disc h ℓ) (hm : f.m μ l ∈ disc h ℓ) {v dv}
    (md : HasDifZ (Function.uncurry f.m) (μ,l) (difZ f.tile l v,v) dv) :
    f.du μ l v = f.key d μ l ⬝ᵥ dv := by
  have s := smooth F
  have i := HasDifZ.id (x := (μ,l)) (v := (difZ f.tile l v,v))
  have nd : HasDifZ (Function.uncurry f.nu) (μ,l) (difZ f.tile l v,v)
      (difZ f.tile (f.m μ l) dv) :=
    (i.fst.add ((md.comp (s.tile.at_disc hm)).sub
      (i.snd.comp (s.tile.at_disc hl)))).congr_value (add_sub_cancel _ _)
  have b := md.comp (s.base.at_disc hm)
  have t := md.comp (s.tilt.at_disc hm)
  have c := md.comp (s.focus.at_disc hm)
  refine ((b.add (nd.mul t)).add (((nd.pow 2).divConstGeo 2).mul c)).difZ.trans ?_
  rw [Fringe.key, Fringe.keyWith, add_dotProduct, add_dotProduct, smul_dotProduct,
    smul_dotProduct, add_dotProduct, smul_dotProduct, grad_dot (s.tile.at_disc hm),
    grad_dot (s.tilt.at_disc hm), grad_dot (s.focus.at_disc hm), slope F hm]
  simp only [smul_eq_mul, Function.uncurry_apply_pair]
  ring

theorem md0 {v μ} :
    HasDifZ (Function.uncurry f.m) (0,ℓ) (μ,v) (v + μ • f.bias ℓ) := by
  have i := HasDifZ.id (x := ((0:K),ℓ)) (v := (μ,v))
  simpa only [zero_smul,add_zero] using!
    i.snd.add (i.fst.smul (i.snd.comp ((smooth F).bias.at_disc mem_disc_self)))

theorem du0 (v) : f.du 0 ℓ v = d.j ℓ ⬝ᵥ v := by
  rw [du F mem_disc_self (by rw [mZero]; exact mem_disc_self) (md0 F),
    Fringe.key_zero, dotProduct_add, dotProduct_smul, F.bias_j, smul_zero, add_zero]

theorem keys0 (j : HolAt d.j ℓ) (μ v) :
    difZ (keys f d) (0,ℓ) (μ,v) =
      (v + μ • f.bias ℓ, difZ d.j ℓ (v + μ • f.bias ℓ) + μ • offset f ℓ) := by
  have i := HasDifZ.id (x := ((0:K),ℓ)) (v := (μ,v))
  have md := md0 F (v := v) (μ := μ)
  have eq : Function.uncurry f.m (0,ℓ) = ℓ := mZero ..
  have nu : Function.uncurry f.nu (0,ℓ) = 0 := by
    rw [Function.uncurry_apply_pair, Fringe.nu, mZero, sub_self, add_zero]
  have s := smooth F
  have t := s.tile.at_disc mem_disc_self
  have r := s.tilt.at_disc mem_disc_self
  have c := s.focus.at_disc mem_disc_self
  have nd : HasDifZ (Function.uncurry f.nu) (0,ℓ) (μ,v) μ := by
    refine (i.fst.add ((md.comp (g := f.tile) (by rwa [eq])).sub
      (i.snd.comp t))).congr_value ?_
    rw [eq, t.difZ_dir_add, t.difZ_dir_smul, F.bias_tile, smul_zero, add_zero]
    dsimp only
    rw [sub_self, add_zero]
  have a := md.comp (g := d.j) (by rwa [eq])

  have b := md.comp (g := offset f)
    (by rw [eq]; exact (hol_grad r).add (c.smul (hol_grad t)))
  have g := md.comp (g := grad3 f.focus) (by rw [eq]; exact hol_grad c)
  have sq := (nd.pow 2).divConstGeo 2
  refine (md.pair ((a.add (nd.smul b)).add (sq.smul g))).difZ.trans ?_
  rw [eq,nu]; simp

end

/-- Key derivative gives all trip variations, including endpoint
Wronskians via the cast laws. -/
theorem trip {μ a} (hk : HolAt (keys f d) (μ,a.1))
    (hs : HolAt d.fire (cast f d (μ,a))) (n : K) (v : Coord K) :
    HasDifZ (Function.uncurry (f.trip d)) (μ,a) (n,v)
      (difZ d.fire (cast f d (μ,a))
        (difZ (keys f d) (μ,a.1) (n,v.1),v.2)) := by
  have i := HasDifZ.id (x := (μ,a)) (v := (n,v))
  exact (((i.fst.pair i.snd.fst).comp hk).pair i.snd.snd).comp hs

theorem trip_hol {μ a} (hk : HolAt (keys f d) (μ,a.1))
    (hs : HolAt d.fire (cast f d (μ,a))) :
    HolAt (Function.uncurry (f.trip d)) (μ,a) :=
  hs.comp (f := cast f d)
    (((hk.comp (x := (μ,a)) (f := fun z : K × Coord K => (z.1,z.2.1))
      (HolAt.id.fst.pair HolAt.id.snd.fst))).pair HolAt.id.snd.snd)

theorem laws [TravelAPI] [ElemTheory] [GenericTheory] [ActionAPI] {a}
    (F : f.Ready h d a.1) (R : d.Ready h w a)
    {μ c} (p : (μ,c) ∈ disc (fee h) ((0:K),a)) :
    f.Laws h w d μ c := by
  have n := R.wide.nonneg
  have z := castClose F R p
  have s := fireLaws R z
  have k := (keysStep F R).hol.at_disc
    (disc_anti (by unfold fee; rarith [n]) (d12 (d1 p) (d1 (d2 p))))
  refine ⟨s, ?_, ?_⟩
  · have i := ((HasDifZ.const μ).pair (HasDifZ.id (x := c) (v := ((0:Launch K),(1:K)))))
    refine (i.comp (trip_hol k s.hol)).difZ.trans ((trip k s.hol _ _).difZ.trans ?_)
    rw [show ((0:K),((0:Launch K),(1:K)).1) = 0 from rfl, difZ_dir_zero]
    exact s.time
  · intro v
    have hl := disc_anti (hFee n) (d1 (d2 p))
    have hm := disc_anti (hCast n) (d1 (d1 z))
    rw [du F hl hm (k.hasDifZ _).fst]
    have e := (trip k s.hol (difZ f.tile c.1 v.1) v).fst.difZ
    change difZ (Function.uncurry (f.hit d)) (μ,c) (f.leaf c.1 v) = _ at e
    rw [e]
    exact s.pull _

end Leaf

omit [Zoom] in
theorem patchAPI [GenericTheory] [TransferTheory] [FilterTheory] [ElemTheory]
    [TravelAPI] [ActionAPI] : PatchAPI where
  u_joint := uJoint
  du_zero := Leaf.du0
  fair F R := patchFair F R
  laws := Leaf.laws
  joint _ R N M := patchJoint N M R
  reads := patchRead
  arc F A := Along.patch A F

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Proof
