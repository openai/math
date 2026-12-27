module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.Harvest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Inversion


namespace OAI.NumberTheory.BirchSwinnertonDyer

public noncomputable section

namespace BSD.P2.Diagonal
open _root_.CategoryTheory CategoryTheory SharedCat

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]

structure Duo (P : Pencil) (a : ℚ) (W : Wire C) where
  x : Ruler P a W
  y : Ruler P a W
  comm : x.Comm y

structure Test (P : Pencil) (a : ℚ) where
  fst : Card P a
  snd : Card P a
  fst_nonneg : 0 ≤ fst.t
  snd_nonneg : 0 ≤ snd.t
  eq : snd.x = fst.x

variable {P : Pencil} {a : ℚ} {W : Wire C} (D : Duo P a W) (k : Test P a)

namespace Test
@[expose] def point := k.fst.x
@[expose] def total : ℝ := (k.fst.t : ℝ) + k.snd.t
lemma nonneg : 0 ≤ k.total := by
  unfold total; exact_mod_cast add_nonneg k.fst_nonneg k.snd_nonneg

/-- Subtest, independent of choices of both probes. -/
@[expose] def Sub (j : Test P a) :=
  k.point = j.point ∧ k.fst.t ≤ j.fst.t ∧ k.snd.t ≤ j.snd.t
end Test

namespace Duo

@[expose] def op : W.Operator := D.y.probe k.snd * D.x.probe k.fst

lemma op_apply (f) : D.op k f = D.y.probe k.snd (D.x.probe k.fst f) := rfl
lemma op_swap (f) : D.op k f = D.x.probe k.fst (D.y.probe k.snd f) := (D.comm.apply ..).symm
lemma cost : Sheet.Cost (D.op k) (k.snd.fee + k.fst.fee) :=
  (D.y.cost _).mul (D.x.cost _)

variable {k} {f z : W.Union} {x y : P.Point} {d e h l : ℝ} {p : Pole}

lemma factor {j} (h : k.Sub j) (f) : D.op k (D.op j f) = D.op k f := by
  rw [op_apply,op_apply,D.comm.apply,D.x.factor_apply h.1 h.2.1,
    D.y.factor_apply (k.eq.trans <| h.1.trans j.eq.symm) h.2.2,op_apply]

variable {D} in
lemma smaller {j} (h : k.Sub j) (hz : D.op j f = 0) : D.op k f = 0 := by
  rw [← D.factor h,hz,map_zero]

/-- Diagonal order at least d. -/
@[expose] def Van (f : W.Union) (x : P.Point) (d : ℝ) : Prop :=
  ∀ k : Test P a, k.point = x → k.total < d → D.op k f = 0

variable {v : AbsPlace} (hv : P.Sound v)

/-- Lower bound on the potential. -/
@[expose] def Pot (f : W.Union) (x : P.Point) (l : ℝ) (y : P.Point) (m g : ℝ) :=
  ∀ u : ℚ, 0 ≤ u → D.y.Pot hv (D.x.axis hv x u f) y m (g-l*u)

@[expose] def G (f : W.Union) (x : P.Point) (l g : ℝ) :=
  D.Pot hv f x l x l g

private lemma witness (x) {s t : ℚ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∃ k : Test P a, k.point = x ∧ k.fst.t = s ∧ k.snd.t = t ∧
      D.y.axis hv x t (D.x.axis hv x s f) = D.op k f := by
  refine ⟨⟨D.x.free hv x s,D.y.free hv x t,?_,?_,?_⟩,?_⟩ <;>
    simp [Test.point,Ruler.axis,op_apply,hs,ht]

variable {D}

/-- Improved probe order bound from a local gain at the center. -/
lemma gain (hh : D.G hv f k.point l (-p (.inl v) + l*d))
    {c} (hc : Sheet.Cost (D.op k) c) :
    W.Order v (D.op k f) (-(p+c) (.inl v) + (d-k.total)*l) := by
  obtain ⟨j,hj,hs,ht,e⟩ := D.witness hv (f:=f) k.point k.fst_nonneg k.snd_nonneg
  have hb := (hh _ k.fst_nonneg _ k.snd_nonneg).cost hc
  rw [e,D.factor ⟨hj.symm,hs.ge,ht.ge⟩] at hb
  apply hb.mono
  rw [Pole.add_apply,Test.total]; linarith

open Real
variable {hv} {g m : ℝ}

lemma pot_swap :
    D.Pot hv f x l y m g ↔
      ∀ u : ℚ, 0 ≤ u → D.x.Pot hv (D.y.axis hv y u f) x l (g-m*u) := by
  constructor <;> intro hi b hb a ha <;> rw [sub_right_comm,Ruler.axis,Ruler.axis]
  · rw [D.comm.apply]
    exact hi a ha b hb
  · rw [← D.comm.apply]
    exact hi a ha b hb

lemma move_y {z} (hm : 0 ≤ m) (hc : P.chord v y z ≤ exp (-m)) :
    D.Pot hv f x l y m g ↔ D.Pot hv f x l z m g :=
  forall_congr' fun _ => forall_congr' fun _ => D.y.common _ hm hc

lemma move_x {z} (hl : 0 ≤ l) (hc : P.chord v x z ≤ exp (-l)) :
    D.Pot hv f x l y m g ↔ D.Pot hv f z l y m g := by
  rw [pot_swap,pot_swap]
  exact forall_congr' fun _ => forall_congr' fun _ => D.x.common _ hl hc

lemma move (hl : 0 ≤ l) (hc : P.chord v x y ≤ exp (-l)) :
    D.G hv f x l g ↔ D.G hv f y l g := by
  unfold G
  rw [move_x hl hc, move_y hl hc]

lemma G.mono (p : D.G hv f x l g) (le : d ≤ g) : D.G hv f x l d :=
  fun u hu => (p u hu).mono (by gcongr)

lemma G.add (p : D.G hv f x l g) (q : D.G hv z x l g) : D.G hv (f+z) x l g := by
  intro a ha b hb
  rw [map_add,map_add]
  exact (p a ha b hb).add (q a ha b hb)

lemma G.sub (p : D.G hv f x l g) (q : D.G hv z x l g) : D.G hv (f-z) x l g := by
  intro a ha b hb
  rw [map_sub,map_sub]
  exact (p a ha b hb).sub (q a ha b hb)

lemma G.rise (p : D.G hv f x l g) (hh : 0 ≤ h) (hz : D.Van f x d) :
    D.G hv f x (l+h) (g+h*d) := by
  intro a ha b hb
  rcases lt_or_ge ((a:ℝ)+b) d with hab | hab
  · obtain ⟨k,hk,rfl,rfl,e⟩ := D.witness hv (f:=f) x ha hb
    rw [e,hz k hk hab]
    exact Wire.order_zero _
  exact (p a ha b hb).mono (by linarith [mul_le_mul_of_nonneg_left hab hh])

lemma G.forward (p : D.G hv f x l g) (hh : 0 ≤ h) : D.G hv f x (l+h) g := by
  have van : D.Van f x 0 := fun k _ lt => (k.nonneg.not_gt lt).elim
  simpa using p.rise hh van

lemma g_order (hf : W.Order v f g) : D.G hv f x 0 g := by
  intro a _
  rw [zero_mul,sub_zero]
  exact Ruler.pot_order (D.x.safe hv x a hf) le_rfl

variable (hv) in
lemma Van.moves (hz : D.Van f x d)
    (hl : 0 ≤ l) (hc : P.chord v x y ≤ exp (-l)) (hf : f ∈ W.span p) :
    D.G hv f y l (-p (.inl v) + l*d) := by
  rw [← move hl hc]
  simpa using (g_order (hv:=hv) (Wire.order_of_mem hf v)).rise hl hz

lemma value (hl : 0 ≤ l) (bad : ¬ D.G hv f x l g) :
    ∃ p < g, Value (D.G hv f x l) p := by
  apply exact_value G.mono _ _ bad
  · intro p hp a ha b hb
    apply Wire.order_of_slack
    intro j hj
    simpa using hp _ (lt_sub_iff_add_lt.mp (lt_sub_iff_add_lt.mp hj)) a ha b hb
  obtain ⟨p,z,rfl⟩ := W.exists_emb f
  refine ⟨-p (.inl v),?_⟩
  rw [← zero_add l]
  exact (g_order (Wire.order_of_mem (W.emb_mem_span z) v)).forward hl

/-- Pick ε-minimizing probe at common node, in specified x-branch. -/
lemma pick (pg : Value (D.G hv f x l) g)
    (hl : 0 ≤ l) (hc : P.chord v x y ≤ exp (-l))
    {ε : ℝ} (he : 0 < ε) :
    ∃ (u : ℚ) (_ : 0 ≤ u) (r : ℝ), l*u+r ≤ g+ε ∧
      Value (D.y.Pot hv (D.x.axis hv y u f) x l) r := by
  have bad : ¬ D.Pot hv f y l x l (g+ε) := by
    rw [← move_x hl hc]
    exact fun hi => (lt_add_of_pos_right _ he).not_ge (pg.2 hi)
  unfold Pot at bad
  push Not at bad
  obtain ⟨u,hu,bad⟩ := bad
  obtain ⟨r,lt,hr⟩ := Ruler.value hl bad
  exact ⟨u,hu,r,by linarith,hr⟩

variable {w : ℝ}

private lemma first (hk : D.op k f = 0) (hf : W.Order v f w)
    (hl : 0 ≤ l) (pg : D.G hv f k.point l g)
    (hh : 0 ≤ h) (hle : g+h*k.snd.t ≤ w+l*k.fst.t) :
    D.Pot hv f k.point l k.point (l+h) (g+h*k.snd.t) := by
  intro a ha b hb
  rcases le_total k.snd.t b with le | le
  · exact (pg a ha b hb).mono (by
      linarith [mul_le_mul_of_nonneg_left (Rat.cast_le (K:=ℝ) |>.mpr le) hh])
  rcases le_total a k.fst.t with ha' | ha'
  · obtain ⟨j,hj,rfl,rfl,e⟩ := D.witness hv (f:=f) k.point ha hb
    rw [e,smaller ⟨hj,ha',le⟩ hk]
    exact Wire.order_zero _
  refine (D.y.safe hv _ _ (D.x.safe hv _ _ hf)).mono ?_
  have le' : (k.fst.t:ℝ) ≤ a := by exact_mod_cast ha'
  exact (sub_le_self _ (by positivity)).trans (by linarith [mul_le_mul_of_nonneg_left le' hl])

private lemma small {a b : ℝ} (lt : a < b) (d : ℝ) : ∃ h > (0:ℝ), a+h*d < b := by
  open Filter Topology in
    exact ((eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0)).and
      (((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).mono_left
        nhdsWithin_le_nhds |>.eventually (gt_mem_nhds (by simpa)))).exists

/-- Rectangle comparison at a branching node. -/
lemma local_rect (hk : D.op k f = 0) (hf : W.Order v f w)
    (hl : 0 < l) (he : P.chord v k.point y = exp (-l))
    (hz : D.Van f y d) :
    D.G hv f k.point l (w + l * min (k.fst.t:ℝ) (d+k.snd.t)) := by
  by_contra bad
  obtain ⟨g,lt,pg⟩ := value hl.le bad
  rw [mul_min_of_nonneg _ _ hl.le,add_min,lt_min_iff] at lt
  obtain ⟨h,hh,le⟩ := small lt.1 k.snd.t
  have pp := (move_x hl.le he.le).mp (first hk hf hl.le pg.1 hh.le le.le)
  have pq := ((move hl.le he.le).mp pg.1).rise hh.le hz
  -- reserve ε to absorb both surcharges and the root estimate
  obtain ⟨ε,hε,small⟩ := small (mul_lt_mul_of_pos_left lt.2 hh) (2*l+h)
  obtain ⟨u,hu,r,low,hr⟩ := pick pg hl.le he.le hε
  have high := Ruler.pair hr hl hh.le he
    (Ruler.pot_order (D.x.safe hv _ _ hf) le_rfl)
    (s:=h*k.snd.t-ε) (t:=h*(d-u)-ε)
    ((pp u hu).mono (by linarith))
    ((pq u hu).mono (by linarith))
  linarith [mul_le_mul_of_nonneg_left low hh.le]

variable {t : ℚ} {δ : ℝ} {S : Finset P.Point}

private lemma second
    (hl : 0 < l) (he : P.chord v x y = exp (-l))
    (hn : f ∈ D.x.thin t)
    (hx : x ∈ S) (hd : (infy P (a-t)).support ⊆ S)
    (sep : (S : Set P.Point).Pairwise fun i j => P.chord v i j = 1)
    (pg : D.G hv f x l g)
    (hh : 0 ≤ h)
    (pz : D.G hv z x l d) (low : g < d) (le : g+h*δ ≤ d)
    (van : D.Van (f-z) y δ) :
    D.Pot hv f x l y (l+h) (g+h*(δ-t)) := by
  have diff := (move hl.le he.le).mp (pg.sub (pz.mono low.le))
  have diag : D.G hv f y (l+h) (g+h*δ) := by
    rw [← sub_add_cancel f z]
    exact (diff.rise hh van).add ((((move hl.le he.le).mp pz).forward hh).mono le)
  rw [pot_swap]
  intro u hu
  refine (Ruler.budget hl hh he ((D.comm.preserves _).thin hn) hx hd sep
    (pot_swap.mp diag u hu)).mono ?_
  rw [mass_infy,Rat.cast_sub]
  linarith

/-- Agreement on the diagonal upgrades the potential at any
infinite branching node (with infinity points separated at root). -/
lemma local_agree
    (hl : 0 < l) (q : ℕ → P.Point) (hq : ∀ i, P.chord v x (q i) = exp (-l))
    (sep : Pairwise fun i j => P.chord v (q i) (q j) = exp (-l))
    (hn : f ∈ D.x.thin t)
    (hx : x ∈ S) (hd : (infy P (a-t)).support ⊆ S)
    (off : (S : Set P.Point).Pairwise fun i j => P.chord v i j = 1)
    (lt : (t:ℝ) < δ) (van : ∀ y, D.Van (f-z) y δ)
    (pz : D.G hv z x l d) :
    D.G hv f x l d := by
  by_contra bad
  obtain ⟨g,low,pg⟩ := value hl.le bad
  obtain ⟨h,hh,le⟩ := small low δ
  let ε := h * (δ-t) / 2
  have hε : 0 < ε := half_pos (mul_pos hh (sub_pos.mpr lt))
  obtain ⟨u,hu,r,cheap,hr⟩ := pick pg hl.le (by simp [exp_nonneg] :
    P.chord v x x ≤ exp (-l)) hε
  obtain ⟨n,large⟩ := exists_nat_gt (a*h/ε)
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by
    have := D.x.pos
    exact_mod_cast (show (0:ℝ) < n from lt_of_le_of_lt (by positivity) large))
  have high := Ruler.fan_total hr hl.le hh.le (fun i : Fin n => q i)
    (fun i => (hq i).le) (fun _ _ ne => (sep (fun e => ne (Fin.ext e))).ge)
    (fun _ => ε)
    (fun i => (second hl (hq i) hn hx hd off pg.1 hh.le pz low le.le
      (van _) u hu).mono (by unfold ε at *; linarith))
  exact ((div_lt_iff₀ hε).mp large).not_ge (by simpa using high)

end Duo
end BSD.P2.Diagonal

end


public noncomputable section

namespace BSD.P2.Diagonal.Duo
open _root_.CategoryTheory CategoryTheory SharedCat

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable {P : Pencil} {a : ℚ} {W : Wire C} {D : Duo P a W}
variable {f z : W.Union} {x y : P.Point} {d e h ε : ℝ}
variable {p : Pole} {k : Test P a}

lemma Van.mono (hv : D.Van f x d) (he : e ≤ d) : D.Van f x e :=
  fun k hk h => hv k hk (h.trans_le he)

lemma van_nonpos (hd : d ≤ 0) : D.Van f x d :=
  fun k _ h => (h.not_ge (hd.trans k.nonneg)).elim

private lemma threshold {r : ℝ} (hr : 0 < r) (b : ℝ) :
    ∃ H, ∀ t, H ≤ t → b < r*t :=
  ⟨b/r + 1, fun _ ht => (div_lt_iff₀' hr).mp ((lt_add_one _).trans_le ht)⟩

open Filter Topology Real

/-- Upgrade: on arbitrarily long rays, potential gains see the order. -/
private lemma upgrade (hf : f ∈ W.span p)
    (hi : ∀ᶠ v in Pencil.outside, ∃ hv : P.Sound v, ∀ b, ∃ l ≥ b,
      D.G hv f x l (-p (.inl v) + l*d)) :
    D.Van f x d := by
  intro k he hk
  subst x
  by_contra hn
  let q := p + (k.snd.fee + k.fst.fee)
  have large : ∀ᶠ v in Pencil.outside, ∀ b, W.Order v (D.op k f) (-q (.inl v) + b) := by
    filter_upwards [hi] with v hi b
    obtain ⟨hv,hi⟩ := hi
    obtain ⟨B,hB⟩ := threshold (sub_pos.mpr hk) b
    obtain ⟨l,le,high⟩ := hi B
    exact (gain hv high (D.cost k)).mono (add_le_add le_rfl (hB l le).le)
  -- impossible: width rule forces finite order at some such place
  have : (cofinite : Filter (Place ℚ)).NeBot :=
    (show Tendsto _ Pencil.outside cofinite from tendsto_comap).neBot
  obtain ⟨w,hw⟩ := (Pencil.outside.iff.mp large).exists
  apply (lt_add_one q.width).not_ge
  rw [← show ((q.width+1) • Pole.atBase w).width = q.width+1 by simp]
  refine Wire.width_rule D.x.len hn (D.cost k p hf) ((Pole.isPin_atBase w).smul _) ?_
  intro v pos
  exact hw v (by by_contra ne; simp [Pole.atBase_inl,ne] at pos) _

/-- Vanishing on a rectangle improves a global order bound locally. -/
lemma rectangle (hv : ∀ x, D.Van f x h)
    (hk : D.op k f = 0) :
    D.Van f k.point (min k.fst.t (k.snd.t+h)) := by
  obtain ⟨p,f,rfl⟩ := W.exists_emb f
  refine upgrade (W.emb_mem_span f) ?_
  filter_upwards [D.x.land.sound] with v hv'
  refine ⟨hv',fun b => ?_⟩
  obtain ⟨l,q,hl,le,hq,-⟩ := hv'.branch k.point b
  refine ⟨l,le,?_⟩
  rw [add_comm _ h]
  exact local_rect hk (Wire.order_of_mem (W.emb_mem_span f) v) hl (hq 0) (hv _)

/-- Comparing diagonal orders for x-width strictly below δ. -/
lemma agreement {t : ℚ} {δ : ℝ} (hlt : (t:ℝ) < δ)
    (hn : f ∈ D.x.thin t) (hv : D.Van z x h)
    (hv' : ∀ y, D.Van (f-z) y δ) :
    D.Van f x h := by
  have ⟨p,hf,hz⟩ : ∃ p, f ∈ W.span p ∧ z ∈ W.span p := by
    obtain ⟨q,f,rfl⟩ := W.exists_emb f
    obtain ⟨r,z,rfl⟩ := W.exists_emb z
    exact ⟨q ⊔ r,W.span_mono le_sup_left (W.emb_mem_span _),
      W.span_mono le_sup_right (W.emb_mem_span _)⟩
  classical
  let S := insert x (infy P (a-t)).support
  have off : ∀ᶠ v in Pencil.outside, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → P.chord v x y = 1 :=
    (eventually_all_finset _).mpr fun _ _ =>
      (eventually_all_finset _).mpr fun _ _ =>
        eventually_all.mpr fun ne => Pencil.outside.apart ne
  refine upgrade hf ?_
  filter_upwards [D.x.land.sound,off] with v good off
  refine ⟨good,fun b => ?_⟩
  obtain ⟨l,q,hl,le,hq,sep⟩ := good.branch x b
  exact ⟨l,le,local_agree hl q hq sep hn (Finset.mem_insert_self ..)
    (Finset.subset_insert ..) (fun _ hx _ hy => off _ hx _ hy) hlt hv'
    (hv.moves good hl.le (by simp [exp_nonneg]) hz)⟩

/-! ## Excess -/

variable {H : ℝ} {S T : Finset P.Point} {g : P.Point → Pole} {r : P.Point → ℝ}

/-- Integrated bound for nonzero test. -/
private lemma integrated (hf : f ∈ W.span p)
    (hv : ∀ x ∈ S, D.Van f x (r x)) (hT : S ⊆ T)
    (hg : Constellation T k.point H g)
    {c} (hc : Sheet.Cost (D.op k) c) (hk : k.total ≤ d)
    (hn : D.op k f ≠ 0) :
    (∑ x ∈ S, (r x-d)⁺) * H ≤ p.width + c.width := by
  let m := ∑ x ∈ S, (r x - d)⁺ • g x
  apply le_trans (b := m.width)
  · simp only [Finset.sum_mul,m,Pole.width_sum,Pole.width_smul]
    exact Finset.sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_left (hg.overlap x (hT hx)).wide (posPart_nonneg _)
  rw [← Pole.width_add]
  have pin : m.IsPin := by
    intro z
    rw [Pole.sum_apply]
    exact Finset.sum_eq_zero fun x hx => by simp [(hg.overlap x (hT hx)).fee.pin z]
  refine Wire.width_rule D.x.len hn (hc p hf) pin ?_
  intro v pos
  simp only [m,Pole.sum_apply,Pole.smul_apply] at pos ⊢
  obtain ⟨x,hx,gx⟩ : ∃ x ∈ S, 0 < (r x-d)⁺ * g x (.inl v) := by
    by_contra! h; exact pos.not_ge (Finset.sum_nonpos h)
  have pos' := pos_of_mul_pos_right gx (posPart_nonneg _)
  obtain ⟨good,he⟩ := (hg.overlap x (hT hx)).high v pos'
  rw [Finset.sum_eq_single_of_mem x hx]
  · have hi := (hv x hx).moves good pos'.le he hf
    apply (gain good hi hc).mono
    have hd : 0 < r x-d := (lt_sup_iff.mp (pos_of_mul_pos_left gx pos'.le)).resolve_right (lt_irrefl _)
    rw [posPart_eq_self.mpr hd.le]
    gcongr
  intro w hw ne
  have hlo : 0 ≤ g w (.inl v) := (hg.overlap w (hT hw)).fee.nonneg _
  have hh : min (g w (.inl v)) (g x (.inl v)) ≤ 0 := by
    rw [← Pole.inf_apply,hg.disjoint (hT hw) (hT hx) ne]; exact le_rfl
  rw [((min_le_iff.mp hh).resolve_right pos'.not_ge).antisymm hlo,mul_zero]

private lemma exchange (hf : f ∈ W.span p) (hv : D.Van f y d)
    {g : Pole} (hg : Overlap k.point y H g) (hk : k.total < d)
    (hn : D.op k f ≠ 0) :
    (d-k.total)*H ≤ p.width + (k.snd.fee+k.fst.fee).width := by
  have rev : Overlap y k.point H g := by
    refine ⟨hg.fee,hg.wide,fun v hv => ?_⟩
    obtain ⟨good,le⟩ := hg.high v hv
    exact ⟨good,(good.metric.chord_comm ..).trans_le le⟩
  have c : Constellation {y} k.point H (fun _ => g) :=
    ⟨by simpa, by simp [Set.Pairwise]⟩
  simpa [posPart_eq_self.mpr (sub_nonneg.mpr hk.le)] using
    integrated (r:=fun _ => d) hf (by simpa) (Finset.Subset.refl _) c (D.cost k) le_rfl hn

variable (A : Harvest P a)

private lemma too_much
    (hv : ∀ x ∈ S, D.Van f x (r x))
    (hd : d ≤ A.edge) (large : 2*(a:ℝ) + A.slope*d < ∑ x ∈ S, (r x-d)⁺)
    (x) : D.Van f x d := by
  classical
  obtain ⟨p,hf⟩ : ∃ p, f ∈ W.span p := by
    obtain ⟨p,u,rfl⟩ := W.exists_emb f
    exact ⟨_,W.emb_mem_span u⟩
  intro k he hk
  subst x
  by_contra hn
  obtain ⟨e,find⟩ := A.find (insert k.point S) (Finset.insert_nonempty ..)
  obtain ⟨B,hB⟩ := threshold (sub_pos.mpr large) (p.width + 2*e)
  obtain ⟨R,hR⟩ := threshold (sub_pos.mpr hk) (p.width + (k.snd.fee+k.fst.fee).width)
  obtain ⟨H,hH,y,g,hg,cards⟩ := find (max (max B R) 0)
  rw [ge_iff_le,max_le_iff,max_le_iff] at hH
  refine (hR H hH.1.2).not_ge (exchange hf ?_ (hg.overlap _ (Finset.mem_insert_self ..)) hk hn)
  intro j he hj
  have sum : j.fst.t + j.snd.t ≤ A.edge :=
    Rat.cast_le (K:=ℝ) |>.mp (by rw [Rat.cast_add]; exact hj.le.trans hd)
  obtain ⟨u,huy,hus,cu⟩ := cards _ j.fst_nonneg ((le_add_of_nonneg_right j.snd_nonneg).trans sum)
  obtain ⟨v,hvy,hvs,cv⟩ := cards _ j.snd_nonneg ((le_add_of_nonneg_left j.fst_nonneg).trans sum)
  let i : Test P a := ⟨u,v,hus.symm ▸ j.fst_nonneg,hvs.symm ▸ j.snd_nonneg,hvy.trans huy.symm⟩
  have eq : i.point = y := huy
  apply smaller ⟨he.trans eq.symm,hus.ge,hvs.ge⟩
  by_contra hn
  have le : i.total ≤ d := by simpa [Test.total,i,hus,hvs] using hj.le
  have high := integrated hf hv (Finset.subset_insert _ _) (eq.symm ▸ hg) (D.cost i) le hn
  rw [Pole.width_add] at high
  dsimp only [i] at high
  unfold Test.total at hj
  linarith [hB H hH.1.1, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj.le A.slope_nonneg) hH.2]

variable (D) in
/-- The infimum diagonal order is finite, with value d. -/
@[expose] def Bottom (f : W.Union) (d : ℝ) :=
  Value (fun t => ∀ x, D.Van f x t) d

lemma bottom (bad : ¬ ∀ x, D.Van f x h) : ∃ d < h, D.Bottom f d := by
  apply exact_value (fun hi le x => (hi x).mono le) _
    ⟨0,fun _ => van_nonpos le_rfl⟩ bad
  intro g hi x k he hk
  obtain ⟨t,lt,lt'⟩ := exists_between hk
  exact hi t lt' x k he lt

/-- Total excess bound, on any finite set. It suffices to have lower
bounds on individual orders and to pin only the infimum order. -/
lemma excess (base : D.Bottom f d) (hd : d < A.edge)
    (hv : ∀ x ∈ S, D.Van f x (r x)) :
    (∑ x ∈ S, (r x-d)) ≤ 2*(a:ℝ) + A.slope*d := by
  by_contra! large
  obtain ⟨e,de,he,h⟩ : ∃ e : ℝ, d < e ∧ e < A.edge ∧
      2*(a:ℝ) + A.slope*e < ∑ x ∈ S, (r x-e) := by
    apply Eventually.exists (f:=𝓝[>] d)
    refine eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds <|
      (gt_mem_nhds hd).and ?_)
    exact (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds large
  exact de.not_ge (base.2 (too_much A hv he.le
    (h.trans_le (Finset.sum_le_sum fun _ _ => le_posPart _))))

/-- Finite rectangular tests against a background of prior vanishing
(T will be the infinity fiber; S the set of centers of the tests). -/
lemma rectangles
    {δ b : ℝ} (hd : δ ≤ A.edge)
    (hv : ∀ x ∈ T, D.Van f x (r x))
    (hst : Disjoint S T)
    (tests : ∀ x ∈ S, ∃ k : Test P a, k.point = x ∧ k.snd.t = b ∧
      δ+b ≤ k.fst.t ∧ D.op k f = 0)
    (large : 2*(a:ℝ)+A.slope*δ < S.card*b + ((∑ x ∈ T, r x) - T.card*δ))
    : ∀ x, D.Van f x δ := by
  classical
  by_contra bad
  obtain ⟨d,hlt,base⟩ := bottom bad
  let r' (x) := if x ∈ S then d+b else r x
  have rs x (hs : x ∈ S) : r' x = d+b := _root_.ite_eq_left hs
  have rt x (ht : x ∈ T) : r' x = r x := _root_.ite_eq_right (Finset.disjoint_right.mp hst ht)
  refine (excess (S:=S ∪ T) (r:=r') A base (hlt.trans_le hd) ?_).not_gt ?_
  swap
  · rw [Finset.sum_union hst]
    apply lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hlt.le A.slope_nonneg))
    refine large.trans_le (add_le_add ?_ ?_)
    · rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun x hs => by rw [rs x hs]; linarith
    · rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun x ht => by rw [rt x ht]; linarith
  · intro x hx
    rcases Finset.mem_union.mp hx with hs|ht
    · obtain ⟨k,rfl,rfl,hh,hk⟩ := tests x hs
      rw [rs _ hs]
      exact (rectangle base.1 hk).mono (le_min (by linarith) (add_comm ..).le)
    · rw [rt x ht]
      exact hv x ht

end BSD.P2.Diagonal.Duo

end
end OAI.NumberTheory.BirchSwinnertonDyer
