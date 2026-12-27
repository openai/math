module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Plane.Batch

/-! # Spanning slices

Here are the slices we use to define phase. In a single auxiliary variable X
we use a seed at parameters (d,a,b), with b in the tilt. The seed consists
of f of degree ≤ a admitting g of degree ≤ d matching i·f at i·b through
d−4a, for all i : Fp. We saturate by the X elementary operators.

`span`: the slices with d and a/d arbitrarily small span everything.
We use successively larger batches with d as upper endpoint of bin, b from
the vertical reading in the grid. The contributing seed element is the vertical
reading on the Y interpolant in that bin; for g take it on the X interpolant.
The slanted linear identity gives their matching.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker

variable {p : Nat.Primes}

open FM
attribute [-simp] End.one_def End.mul_def

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]

namespace Window

variable (W : Window p C) (x : Track) (d a : ℝ) (b : TiltInt p)

def packet : Readout (Fp p) W.room where
  source := (W.pad x).deg d
  read i := (W.pad x).tay (bud (digit i * b)).val (d-4*a)

def seed :=
  (W.pad x).deg a ⊓ (W.packet x d a b).admits (fun i =>
    ((W.packet x d a b).read i * ink i).coeHom)

def slice := closeBy (W.pad x).ring (W.seed x d a b)


lemma mem_seed (f) :
    f ∈ W.seed x d a b ↔
    f ∈ (W.pad x).deg a ∧
    ∃ g ∈ (W.pad x).deg d, ∀ i,
      g - ink i • f ∈ (W.pad x).van (bud (digit i * b)).val (d-4*a) := by
  rw [seed,FM.mem_inf,Readout.mem_admits]
  refine and_congr_right fun _ => exists_congr fun g =>
    and_congr_right fun _ => forall_congr' fun i => ?_
  rw [Console.mem_van,map_sub, sub_eq_zero, ← intCast_act, ← mul_act]
  rfl

lemma seed_pres {z} (hz : (W.pad x).Central z) : Pres z (W.seed x d a b) := by
  intro f hf
  rw [mem_seed] at *
  obtain ⟨hf,g,hg,he⟩ := hf
  refine ⟨hz.deg hf, _,hz.deg hg, fun i => ?_⟩
  simpa only [map_sub,map_zsmul] using hz.van (he i)

lemma slice_pres {z} (hz : (W.pad x).Central z) : Pres z (W.slice x d a b) :=
  pres_closeBy _ _ hz (W.seed_pres _ _ _ _ hz)

lemma slice_self : (W.pad x).Stable (W.slice x d a b) := closeBy_stable ..

lemma slice_stable {t : Track} (ne : t.key ≠ x.key) :
    (W.pad t).Stable (W.slice x d a b) :=
  fun _ hz => W.slice_pres _ _ _ _ (W.pad_separate ne hz)

end Window


namespace Plane.Batch

variable {W : Window p C} {P : Plane W} {k : ℕ} {r a : ℝ}
    (h : P.Batch k r a) (hp : (p : End W.room) = 0)
include h hp

lemma seed_bin (z : P.Solution k r a) (b : TiltInt p) {l d : ℝ}
    (hl : l ≤ d) (hd : d ≤ l+a) :
    P.padY.tay (bud b).val a ❯ P.bin l d ❯ z.gy ∈ W.seed P.x d a b := by
  have hc := W.pad_separate P.sep.symm (P.padY.tay_mem (bud b).val a)
  rw [W.mem_seed]
  refine ⟨hc.deg (h.bin_small z l d), _, hc.deg
    (mem_of_le (P.total_le_degX _) (P.bin_total hl (z.g 0))), fun i => ?_⟩
  have ht : _ ∈ P.point (bud (digit i * b)) (bud b) (l - 2*a) :=
    h.toCool.point_of_order (Eventually.of_forall fun n => by simp; exact Bound.zero)
      (h.bin_line z i hl)
  rw [h.linear hp (z.lines 0) z.vertical (z.lines i)] at ht
  have ht' := P.tayY_of_point ht a
  simp only [map_sub,map_zsmul] at ht'
  exact mem_of_le (P.padX.van_anti _ (by linarith)) ht'


variable {T : Subobject W.room}

lemma collects (hT : ∀ d ∈ Icc r (width p k r), ∀ b, W.seed P.x d a b ≤ T)
    (z : P.Solution k r a) (j) : Rows.entry z.x j ∈ T := by
  let u : Net p k := Pi.single j 1
  rw [← datum_single z.x j, ← h.recover z u]
  let op := P.padY.tay (node u).val a
  suffices g : ∀ n : ℕ, ∀ d ∈ Icc r (width p k r), d-r ≤ n*a →
      op ❯ P.chop 1 d ❯ z.gy ∈ T by
    simpa only [(h.chop_window z).2] using g _ _ ⟨h.fit,le_rfl⟩
      ((div_le_iff₀ h.tiny).mp (Nat.le_ceil _))
  intro n
  induction n with
  | zero =>
    intro d hd hn
    obtain rfl : d = r := by push_cast at hn; linarith [hd.1]
    rw [(h.chop_window z).1,map_zero]; exact T.zero_mem
  | succ n ih =>
    intro d hd hn
    rcases le_total (d-r) (n*a) with he|he
    · exact ih d hd he
    push_cast at hn
    let l := r + (n : ℝ)*a
    have hl : l ≤ d := by unfold l; linarith
    have hd' : d ≤ l+a := by unfold l; linarith
    have hr : r ≤ l := le_add_of_nonneg_right (mul_nonneg (by positivity) h.tiny.le)
    have hg := ih l ⟨hr,hl.trans hd.2⟩ (by simp [l])
    have hh := mem_of_le (hT d hd _) (h.seed_bin hp z (plant p k u) hl hd')
    rw [bin,sub_act,map_sub] at hh
    simpa only [op,node,sub_add_cancel] using T.add_mem hh hg


lemma ambient_loss (hT : ∀ d ∈ Icc r (width p k r), ∀ b, W.seed P.x d a b ≤ T)
    (tx : Rack.count P.x.ori a * a = P.x.A)
    (ty : Rack.count P.y.ori a * a = P.y.A)
    (hx : P.padX.Stable T) (hy : P.padY.Stable T) :
    k * dirDist ⊤ T ≤ (p + 1 : ℝ) * (2 * len W.room) := by
  have hx' := Console.test_defect Console.Stable.top hx h.tiny
  rw [top_inf_eq] at hx'
  have hs : P.padY.Stable (P.padX.deg a) :=
    fun _ ha _ hf => (W.pad_separate P.sep.symm ha).deg hf
  have hy' := Console.test_defect hs hy h.tiny
  let X := (Rack.count P.x.ori a : ℝ)
  let Y := (Rack.count P.y.ori a : ℝ)
  have e : dirDist ⊤ T ≤ X * Y * dirDist (P.box a a) T :=
    hx'.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hy' (by positivity))
  refine (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg k)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (h.loss T (h.collects hp hT)) (by positivity)).trans_eq ?_
  calc
    _ = (p+1 : ℝ) * (2 * ((X*a)*(Y*a) * P.density)) := by ring
    _ = _ := by rw [tx,ty,P.density_area]

end Plane.Batch


namespace Window

variable (W : Window p C) (x : Track)

def span (D : ℝ → ℝ → Prop) := ⨆ d, ⨆ a, ⨆ _ : D d a, ⨆ b, W.slice x d a b

lemma slice_le_span {D : ℝ → ℝ → Prop} {d a} (h : D d a) (b) :
    W.slice x d a b ≤ W.span x D :=
  le_iSup_of_le d <| le_iSup_of_le a <| le_iSup_of_le h <| le_iSup _ _

lemma span_le {D} {T} (h : ∀ d a, D d a → ∀ b, W.slice x d a b ≤ T) :
    W.span x D ≤ T :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun hda => iSup_le (h _ _ hda)


lemma span_mono : Monotone (W.span x) :=
  fun _ _ h => W.span_le x fun d a hda b => W.slice_le_span x (h d a hda) b

lemma span_or (D E) :
    W.span x (fun d a => D d a ∨ E d a) = W.span x D ⊔ W.span x E :=
  le_antisymm (W.span_le x fun _ _ he b => he.elim
    (fun h => (W.slice_le_span x h b).trans le_sup_left)
    (fun h => (W.slice_le_span x h b).trans le_sup_right))
    (sup_le (W.span_mono x (fun _ _ => Or.inl)) (W.span_mono x (fun _ _ => Or.inr)))

lemma span_sends {D z T} (h : ∀ d a, D d a → ∀ b, Sends z (W.slice x d a b) T) :
    Sends z (W.span x D) T :=
  Sends.iSup fun _ => Sends.iSup fun _ => Sends.iSup fun hda => Sends.iSup (h _ _ hda)

lemma span_self (D) : (W.pad x).Stable (W.span x D) :=
  fun _ ha => Sends.pres_sup fun _ => Sends.pres_sup fun _ =>
    Sends.pres_sup fun _ => Sends.pres_sup fun _ => (W.slice_self ..).mem ha

lemma span_stable {t : Track} (ne : t.key ≠ x.key) (D) :
    (W.pad t).Stable (W.span x D) :=
  fun _ ha => Sends.pres_sup fun _ => Sends.pres_sup fun _ =>
    Sends.pres_sup fun _ => Sends.pres_sup fun _ => (W.slice_stable _ _ _ _ ne).mem ha


def Small (ε d a : ℝ) := 0 < d ∧ d ≤ ε ∧ 0 < a ∧ a ≤ ε*d

lemma tile (u : Pitch) {b} (hb : 0 < b) :
    ∃ a, 0 < a ∧ a ≤ b ∧ Rack.count u a * a = u.aperture := by
  obtain ⟨n,hn⟩ := exists_nat_gt (u.aperture / b)
  have hu : 0 < u.aperture := u.aperture_pos
  have hn0 := (div_pos hu hb).trans hn
  refine ⟨_,div_pos hu hn0,(div_le_comm₀ hn0 hb).mpr hn.le,?_⟩
  rw [Rack.count, div_div_cancel₀ hu.ne',Nat.ceil_natCast, mul_div_cancel₀ _ hn0.ne']

theorem span_small (hp : (p : End W.room) = 0) (u : Ori) {ε : ℝ} (he : 0 < ε) :
    W.span (aux u) (Small ε) = ⊤ := by
  let v : Ori := ⟨⟨u.marker.width,u.marker.pos,u.marker.tag+1⟩, false⟩
  let P : Plane W :=
    ⟨aux u,aux v,fun h => Nat.ne_of_lt (Nat.lt_succ_self u.marker.tag)
      (congrArg (fun z => z.2.tag) h)⟩
  have hc : P.Cool := ⟨fun _ => aux_σ ..,fun _ => aux_σ ..⟩
  let T := W.span P.x (Small ε)
  refine top_unique (show ⊤ ≤ T from ?_)
  by_contra h
  have ht : 0 < dirDist ⊤ T :=
    lt_of_le_of_ne (dirDist_nonneg ..) (Ne.symm (dirDist_eq_zero.not.mpr h))
  let b := min (min ε (P.x.A / 2)) (1/4)
  have hx : 0 < P.x.A := P.x.ori.aperture_pos
  have hb : 0 < b := by unfold b; positivity
  have lim : Tendsto (fun k => (Fintype.card (Net p k) : ℝ)) atTop atTop := by
    simp_rw [net_card,Nat.cast_pow]
    exact tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast p.prop.one_lt)
  obtain ⟨k,hk,hq⟩ := ((tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (((p+1 : ℝ) * (2 * len W.room)) / dirDist ⊤ T))).and
    (lim.inv_tendsto_atTop.eventually (ge_mem_nhds hb))).exists
  let q : ℝ := Fintype.card (Net p k)
  let r := q⁻¹ ^ 2
  have hq0 : 0 < q := by unfold q; positivity
  have hi : 0 < q⁻¹ := inv_pos.mpr hq0
  have hr : 0 < r := pow_pos hi _
  change q⁻¹ ≤ b at hq
  obtain ⟨⟨qe,qx⟩,q4⟩ : (q⁻¹ ≤ ε ∧ q⁻¹ ≤ P.x.A / 2) ∧ q⁻¹ ≤ 1/4 := by
    simpa only [b,le_min_iff] using hq
  have rr : r ≤ q⁻¹ := by unfold r; nlinarith
  have e : Plane.width p k r = q⁻¹ := by
    change q * (q⁻¹ ^ 2) = q⁻¹
    rw [sq,mul_inv_cancel_left₀ hq0.ne']
  obtain ⟨a,ha,har,mt⟩ := tile P.x.ori (mul_pos hi hr)
  have h4 : 4*a ≤ r := by linarith [mul_le_mul_of_nonneg_right q4 hr.le]
  have le : Plane.width p k r + 2*a ≤ P.x.A := by linarith
  have H : P.Batch k r a := ⟨hc,ha,h4,le,le⟩
  refine ((div_lt_iff₀ ht).mp hk).not_ge (H.ambient_loss hp ?_ mt mt
    (W.span_self _ _) (W.span_stable _ P.sep.symm _))
  rw [e]
  intro d hd c
  have hs : Small ε d a :=
    ⟨hr.trans_le hd.1,hd.2.trans qe,ha,har.trans (mul_le_mul qe hd.1 hr.le he.le)⟩
  exact (le_closeBy ..).trans (W.slice_le_span _ hs c)

end Window
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
