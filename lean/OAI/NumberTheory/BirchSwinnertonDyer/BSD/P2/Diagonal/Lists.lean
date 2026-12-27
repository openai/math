module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DiagonalProbe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Display

/-!
# Reading probe actions at an anchor slot

For any reading depth t between 0 and a, the reading has
exact fraction t/a of slot length. Estimate on large wires,
then telescope.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

public noncomputable section

namespace BSD.P2.Diagonal

namespace Ruler
open _root_.CategoryTheory CategoryTheory Limits SharedCat SharedCat.FM

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable {P : Pencil} {a : ℚ} {W : Wire C} (X : Ruler P a W)
variable {p : Pole} (s : Slot W p)

/-- Reading (probe action) on a slot. -/
def read (k : Card P a) : Op (W.obj p) :=
  (s.acts_cost (X.cost k) k.nonneg k.pin).choose

lemma acts_read (k : Card P a) : s.Acts (X.probe k) (X.read s k) :=
  (s.acts_cost (X.cost k) k.nonneg k.pin).choose_spec

variable {k j : Card P a}

lemma read_factor (hx : k.x = j.x) (ht : k.t ≤ j.t) :
    X.read s k * X.read s j = X.read s k :=
  (X.acts_read s k).absorb (X.acts_read s j) (X.probe_factor hx ht)

lemma read_factor_zero (hx : k.x = j.x) (ht : k.t ≤ j.t)
    {z} (h : X.read s j z = 0) : X.read s k z = 0 := by
  rw [← X.read_factor s hx ht, Module.End.mul_apply,h,map_zero]

lemma read_idem (k) : X.read s k * X.read s k = X.read s k :=
  X.read_factor s rfl le_rfl

variable {X} in
lemma Comm.read {Q b} {Y : Ruler Q b W} (h : X.Comm Y) (k l) :
    Commute (X.read s k) (Y.read s l) :=
  (X.acts_read s k).comm (Y.acts_read s l) (h k l)


/-! ## On large wires -/

open Canvas _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count Filter

private def h (x : P.Point) (t w : ℝ) :=
  X.factor * reference X.u (fun _ : Unit => P) (fun _ => a) w (.atom (.jet () x)) t

private lemma size_jet (p x t) : size ((X.jet p x).level t) = X.h x t p.width :=
  X.displays p (.atom (.jet () x)) t

private def rate (t : ℝ) := X.factor*(1-t/a)

private lemma lower (x : P.Point) {t : ℝ} (ht : 0 ≤ t) :
    ∃ K : ℝ, ∀ w, 0 ≤ w → X.rate t * w ≤ X.h x t w + K := by
  have := X.arith
  obtain ⟨F,hx,hF⟩ := ((P.eventually_goodPoint x).and Pole.H.eventually_atLevel).exists
  have hp : (0:ℝ) < a := by exact_mod_cast X.pos
  let B : Canvas := ⟨X.u,F,a/X.factor,div_pos hp X.factor_pos⟩
  let A := fun _ : Unit => a
  let Q := fun _ : Unit => P
  obtain ⟨q,hq,qn,bound⟩ := matrix_bound (P:=Q) (C:=B) (i:=()) A hx t
  refine ⟨(t / B.c)*q.width,?_⟩
  intro w hw
  let r := w • Pole.H
  have hr : r.Valid B.F := (show Pole.H.Valid B.F from ⟨Pole.isPin_H,hF⟩).smul w
  have wr : r.width = w := by simp [r]
  have vol : volume A / B.c = X.factor := by
    simp [volume_eq_prod,A,B]
    field_simp
  have d : B.Rows (rows t) t := by simpa [posPart_eq_self.mpr ht] using Rows.rows B t
  let M : Mat (B.coords Q A) (B.window Q A () d) := fun n => matrix Q A () x n 0 _
  have hM : MatBound (B.scale Unit) B.F (r+q-r) M := by
    rw [add_sub_cancel_left]
    exact bound d le_rfl (fun _ => 0)
  let f : B.obj Q A r ⟶ _ := roomMap _ (B.window Q A () d) B.F r (r+q) M
  have test := jetTest_kernel (C:=B) (P:=Q) (a:=A) (d:=B.window Q A () d) (M:=M)
    (i:=()) (b:=x) (m:=rows t) hr (hr.add hq) hM
    (Eventually.of_forall fun _ _ => vanish_matrix ..)
  have eq := size_eval (P:=Q) (C:=B) (e:=.atom (.jet () x)) A hr
    (by simpa [Marker.AtLevel]) t
  simp only [Term.eval,mark,wr,vol,jetScore_level (P:=Q) (i:=()) hr hx t,test.jetCut hr] at eq

  have ker := size_kernel_add_rk f
  change size (kernelSubobject f) = X.h x t w at eq
  rw [eq,len_obj,posPart_eq_self.mpr (show 0 ≤ A from fun _ => X.pos.le),
    wr,posPart_eq_self.mpr hw,vol] at ker
  have bd : rk f ≤ t/B.c * (w+q.width) := by
    refine (rk_le_len_target _).trans_eq ?_
    rw [len_room,volume_window,Pole.width_add,wr,
      posPart_eq_self.mpr (add_nonneg hw (Pole.width_nonneg qn))]
    have : IsEmpty {i : Unit // i ≠ ()} := ⟨fun i => i.2 rfl⟩
    simp only [volume_eq_prod,Fintype.prod_empty]
    have := B.F.degree_pos
    field_simp
  rw [show X.rate t = X.factor - t/B.c by simp [rate,B,div_eq_mul_inv]; ring]
  linarith only [ker,bd]

private lemma upper (x : P.Point) {t : ℚ} (ht : t ≤ a) :
    ∃ K : ℝ, ∀ w, 0 ≤ w → X.h x t w ≤ X.rate t * w + K := by
  obtain ⟨y,-,ne⟩ := (X.land.low.sdiff (Set.finite_singleton x)).nonempty
  change y ≠ x at ne
  obtain ⟨K,hK⟩ := X.lower y (Rat.cast_nonneg.mpr (sub_nonneg.mpr ht))
  refine ⟨K,fun w hw => ?_⟩
  let r := w • Pole.H
  have hr : r.width = w := by simp [r]
  let b := a - t
  have eq : (X.jet r x).level t ⊓ (X.jet r y).level b = ⊥ := by
    rw [FM.ext_iff]
    intro f
    rw [mem_inf, ← emb_mem_deep, ← emb_mem_deep,FM.mem_bot,
      ← W.emb_inj,map_zero]
    refine ⟨fun ⟨hf,hg⟩ => ?_,fun e => by simp [e]⟩
    have : W.emb r f ∈ X.van (Finsupp.single x t + Finsupp.single y b) := by
      rw [X.mem_van]; intro z
      rcases eq_or_ne z x with rfl | hx
      · simpa [ne.symm] using hf
      rcases eq_or_ne z y with rfl | hy
      · simpa [hx] using hg
      simp [hx,hy]
    rw [X.total (by simp [b])] at this
    exact this
  have sum : X.h x t w + X.h y b w ≤ X.factor*w := by
    rw [← hr,← X.size_jet,← X.size_jet,← size_inf_add_size_sup,
      eq,size_bot,zero_add]
    exact (size_le_len _).trans_eq (by rw [X.len,hr,posPart_eq_self.mpr hw])
  have rates : X.rate t + X.rate b = X.factor := by
    simp only [b,rate,Rat.cast_sub,sub_div,div_self
      (Rat.cast_pos (K:=ℝ) |>.mpr X.pos).ne']
    ring
  rw [← rates] at sum
  linarith [hK w hw]

/-! ## At a slot -/

lemma read_deep (k) {f z} (h : s.Rep f z) (hf : f ∈ X.deep k.x k.t) :
    X.read s k z = 0 :=
  (X.acts_read s k h).of_zero ((X.probe_zero k).mpr hf)

/-- On a sufficiently wide wire: vanishing cut maps onto read kernel. -/
private lemma kernel (k) {q : Pole} (hq : s.Fits q) (le : p+k.fee ≤ q) :
    ((X.jet q k.x).level k.t).push (Slot.project hq) =
      kernelSubobject (ofEl (X.read s k)) := by
  rw [FM.ext_iff]; intro z
  rw [mem_push,mem_kernelSubobject,ap_ofEl]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact X.read_deep s _ (Slot.rep_project hq y) ((X.emb_mem_deep ..).mpr hy)
  intro hz
  have emb := s.rep_emb z
  have ha := emb.sub (X.acts_read s k emb)
  rw [hz,sub_zero] at ha
  obtain ⟨y,hy⟩ := (W.mem_span ..).mp (sub_mem
    (W.span_mono hq.le (W.emb_mem_span z)) (W.span_mono le (X.cost k p (W.emb_mem_span z))))
  rw [← hy] at ha
  exact ⟨y,by rw [← emb_mem_deep,hy]; exact X.sub_probe _ _, (Slot.rep_project hq y).unique ha⟩

private lemma increment (k : Card P a) {w} (hw : k.fee.width ≤ w) :
    X.h k.x k.t w + size (kernelSubobject (ofEl (X.read s k))) =
      X.h k.x k.t (w+p.width) := by
  let q := p + k.fee + (w-k.fee.width) • Pole.H
  have nn := smul_nonneg (sub_nonneg.mpr hw) Pole.H_nonneg
  have fits : s.Fits q :=
    (s.fits_base.add k.nonneg k.pin).add nn (Pole.isPin_H.smul _)
  have width : q.width = w+p.width := by simp [q]; ring
  have inc := size_inf_add_size_push (Slot.project fits) ((X.jet q k.x).level k.t)
  rw [X.kernel s k fits (le_add_of_nonneg_right nn),Slot.kernel_project,inf_comm,
    Sheet.cut, ← Subobject.push_pull,X.pull,size_push_of_mono,
    X.size_jet,X.size_jet,Pole.width_sub,width,s.width,add_sub_cancel_right] at inc
  exact inc

private lemma telescope {f : ℝ → ℝ} {b K d r : ℝ}
    (lo : ∃ c, ∀ w, 0 ≤ w → r*w ≤ f w + c)
    (hi : ∃ c, ∀ w, 0 ≤ w → f w ≤ r*w + c)
    (hb : 0 ≤ b) (hK : 0 ≤ K)
    (h : ∀ w, K ≤ w → f w + d = f (w+b)) :
    d = r*b := by
  obtain ⟨L,hL⟩ := lo
  obtain ⟨U,hU⟩ := hi
  have tel (n : ℕ) : f (K+n*b) = f K + n*d := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc, ← h _ (by simp; positivity),
        ih,add_mul,one_mul,add_assoc]
  by_contra ne
  obtain ⟨n,hn⟩ := exists_nat_gt ((L+U) / |d-r*b|)
  rw [div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne)),
    ← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), ← abs_mul] at hn
  have hn' : 0 ≤ K+n*b := by positivity
  apply hn.not_ge
  rw [abs_le]
  constructor <;> linarith [tel n,hL K hK,hL _ hn',hU K hK,hU _ hn']

/-- Reading rank. -/
lemma read_rank (k : Card P a) (ht : 0 ≤ k.t) (ha : k.t ≤ a) :
    rk (ofEl (X.read s k)) = SharedCat.len (W.obj p) * ((k.t:ℝ)/a) := by
  have eq := telescope (X.lower k.x (Rat.cast_nonneg.mpr ht)) (X.upper k.x ha)
    s.wide (Pole.width_nonneg k.nonneg) (fun _ => X.increment s k)
  rw [eq_sub_of_add_eq' (size_kernel_add_rk _),eq,X.len,posPart_eq_self.mpr s.wide]
  unfold rate
  ring

end Ruler
end BSD.P2.Diagonal

end

/-!
## Lists filling a width

On a slot, reads of nonnegative depths totaling a, at distinct
points, are jointly independent and detecting; on the image of
any commuting operator the same; hence the read image lengths
there are again proportional to depth.
-/

public noncomputable section

namespace BSD.P2.Diagonal
open _root_.CategoryTheory CategoryTheory Limits SharedCat SharedCat.FM

variable {P : Pencil} {a : ℚ}
variable {ι : Type*} [Fintype ι]

/-- A full read list. -/
structure CardList (l : ι → Card P a) : Prop where
  nonneg i : 0 ≤ (l i).t
  inj : Function.Injective fun i => (l i).x
  total : ∑ i, (l i).t = a

namespace Ruler

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable {W : Wire C} (X : Ruler P a W)
variable {p : Pole} (s : Slot W p)
variable {l : ι → Card P a}

open Pattern

private lemma independent_lt
    (pos : ∀ i, 0 ≤ (l i).t)
    (inj : Function.Injective fun i => (l i).x)
    (lt : ∑ i, (l i).t < a) :
    Row.Independent (fun i => ofEl (X.read s (l i))) ⊤ := by
  classical
  intro i z _
  let D j := Finsupp.single (l j).x (l j).t
  have hd j : 0 ≤ D j := Finsupp.single_nonneg.mpr (pos _)
  let E := ∑ j ∈ Finset.univ.erase i, D j
  have mass : mass (D i) + mass E < a := by
    rw [← map_add,Finset.add_sum_erase _ _ (Finset.mem_univ _)]
    simpa [D]
  have disj : Disjoint (D i).support E.support := by
    rw [Finset.disjoint_left]
    intro x hx
    obtain rfl : x = (l i).x :=
      Finset.mem_singleton.mp (Finsupp.support_single_subset hx)
    rw [Finsupp.notMem_support_iff,Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun j hj =>
      Finsupp.single_eq_of_ne (inj.ne (Finset.mem_erase.mp hj).1.symm)
  obtain ⟨c,hc⟩ := step_any X.land (hd i) (Finset.sum_nonneg fun j _ => hd j) mass disj
  obtain ⟨g,hg,-,sub,e⟩ := X.split_all hc (W.emb_mem_span z) trivial (by simp)
  obtain ⟨y,hy⟩ := (s.fits_base.add hc.fee.nonneg hc.fee.pin).rep hg
  rw [van_single] at sub
  simp only [ap_ofEl]
  refine ⟨y,by simp,?_,fun j ne => X.read_deep s _ hy ?_⟩
  · symm; simpa [sub_eq_zero] using X.read_deep s (l i) ((s.rep_emb z).sub hy) sub
  rw [← van_single]
  exact X.van_anti (Finset.single_le_sum (fun k _ => hd k)
    (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)) e

private lemma sum_rank (pos : ∀ i, 0 ≤ (l i).t)
    {t : ℚ} (ht : t ≤ 1) (eq : ∑ i, (l i).t = t*a) :
    ∑ i, rk (ofEl (X.read s (l i))) = t * SharedCat.len (W.obj p) := by
  have le : ∑ i, (l i).t ≤ a := eq.trans_le (mul_le_of_le_one_left X.pos.le ht)
  have bound i : (l i).t ≤ a :=
    (Finset.single_le_sum (fun j _ => pos j) (Finset.mem_univ i)).trans le
  simp_rw [fun i => X.read_rank s _ (pos i) (bound i)]
  rw [← Finset.mul_sum, ← Finset.sum_div, ← Rat.cast_sum, eq, Rat.cast_mul,
    mul_div_cancel_right₀ _ (Rat.cast_ne_zero.mpr X.pos.ne'), mul_comm]

open Topology Filter

lemma read_null (hl : CardList l) : Row.null (fun i => ofEl (X.read s (l i))) = ⊥ := by
  let L := SharedCat.len (W.obj p)
  have h : Continuous (fun t : ℚ => L - t*L) :=
    continuous_const.sub (Rat.continuous_coe_real.mul continuous_const)
  rw [← size_eq_zero]
  apply le_antisymm _ (size_nonneg _)
  rw [show 0 = L - ↑(1:ℚ)*L by simp]
  apply ge_of_tendsto ((h.tendsto _).mono_left (nhdsWithin_le_nhds (s:=Set.Iio 1)))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨pos,lt⟩
  choose k hx ht using fun i => Card.exists_at X.land a (l i).x (t*(l i).t)
  have kn i : 0 ≤ (k i).t := by rw [ht]; exact mul_nonneg pos.le (hl.nonneg i)
  have eq : ∑ i, (k i).t = t*a := by simp_rw [ht, ← Finset.mul_sum,hl.total]
  have sm := (X.independent_lt s kn (by simpa [hx] using hl.inj)
    (eq.trans_lt (mul_lt_of_lt_one_left X.pos lt))).sum_total
  rw [X.sum_rank s kn lt.le eq] at sm
  rw [← eq_sub_of_add_eq sm]
  apply size_mono
  rw [FM.le_iff]; intro x
  simp only [Row.mem_null,ap_ofEl]
  intro hv i
  exact X.read_factor_zero s (hx i) (by rw [ht]; exact mul_le_of_le_one_left (hl.nonneg i) lt.le) (hv i)

lemma independent (hl : CardList l) :
    Row.Independent (fun i => ofEl (X.read s (l i))) ⊤ :=
  Row.independent_of_sum (by
    simpa using (X.sum_rank s hl.nonneg le_rfl (by simpa using hl.total)).le) (X.read_null s hl)

lemma read_detects_list (hl : CardList l) {z}
    (hv : ∀ i, X.read s (l i) z = 0) : z = 0 :=
  (Row.null_eq_bot _).mp (X.read_null s hl) z (by simpa)

variable {k : Card P a}

private lemma cons (kn : 0 ≤ k.t) (pos : ∀ i, 0 ≤ (l i).t)
    (ne : ∀ i, k.x ≠ (l i).x)
    (inj : Function.Injective fun i => (l i).x)
    (total : k.t + ∑ i, (l i).t = a) :
    CardList (fun i : Option ι => i.elim k l) := by
  refine ⟨?_,?_,by simpa [Fintype.sum_option]⟩
  · rintro (_|i)
    · exact kn
    · exact pos _
  · rintro (_|i) (_|j) h
    · rfl
    · exact (ne j h).elim
    · exact (ne i h.symm).elim
    · exact congrArg some (inj h)

/-! ## Rank on a commuting image -/
omit [Length C] [Length.Complete C] in
lemma ofEl_mul {V : C} (β α : Op V) :
    ofEl (β*α) = ofEl α ≫ ofEl β := by
  apply ap_ext; intro x; simp


private lemma pieces (ha : 0 < a) {t : ℚ} (ht : t ≤ a) :
    ∃ (m n : ℕ) (u : ℚ), 0 ≤ u ∧ u ≤ a ∧
      n*u = a ∧ t+m*u = a := by
  let r := (a-t)/a
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr ht) ha.le
  have hd : (1:ℚ) ≤ r.den := by exact_mod_cast r.den_pos
  have hd' := zero_lt_one.trans_le hd
  refine ⟨r.num.toNat,r.den,a/r.den, by positivity, div_le_self ha.le hd,
    mul_div_cancel₀ _ hd'.ne',?_⟩
  have hm : (r.num.toNat:ℚ) = r.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr)
  rw [hm, ← mul_div_assoc, ← div_mul_eq_mul_div, r.num_div_den]
  unfold r
  rw [div_mul_cancel₀ _ ha.ne', add_sub_cancel]

private lemma portion (g : P.IsGeom) (pa : 0 < a)
    {len : ℝ} (v : Card P a → ℝ)
    (tot : ∀ {ι : Type} [Fintype ι] {l : ι → Card P a},
      CardList l → ∑ i, v (l i) = len)
    (kn : 0 ≤ k.t) (ka : k.t ≤ a) :
    v k = len * ((k.t:ℝ)/a) := by
  obtain ⟨m,n,u,un,ua,eq,eq'⟩ := pieces pa ka
  let p := Set.Infinite.natEmbedding _ (g.low.sdiff (Set.finite_singleton k.x))
  let e := p.trans (Function.Embedding.subtype _)
  choose l hx ht using fun i : ℕ => Card.exists_at g a (e i) u
  have ne (i) : k.x ≠ (l i).x := by rw [hx];exact fun h => (p i).2.2 h.symm
  have pos (i) : 0 ≤ (l i).t := by rw [ht]; exact un
  obtain ⟨j,jx,jt⟩ := Card.exists_at g a k.x (a-u)
  let r := len - v j
  have swap (i) : v (l i) = r := by
    have h := tot (cons (pos i) (l:=fun _ : Unit => j)
      (fun _ => jt.symm ▸ sub_nonneg.mpr ua)
      (fun _ => jx.symm ▸ (ne i).symm)
      (fun _ _ _ => rfl) (by simp [ht,jt]))
    simpa [r,eq_sub_iff_add_eq,Fintype.sum_option] using h
  have inj (m) : Function.Injective (fun i : Fin m => (l i).x) :=
    fun _ _ h => Fin.ext (e.injective (by simpa only [hx] using h))
  have all : (n:ℝ)*r = len := by
    simpa [swap] using tot ⟨fun _ => pos _,inj n,by simp [ht,eq]⟩
  have part : v k + (m:ℝ)*r = len := by
    simpa [Fintype.sum_option,swap] using tot (cons kn (fun _ => pos _) (fun _ => ne _)
      (inj m) (by simp [ht,eq']))
  have cast : (k.t:ℝ) = ↑a - m * (u:ℝ) := by
    exact_mod_cast eq_sub_of_add_eq eq'
  rw [← mul_div_assoc,eq_div_iff (by positivity),eq_sub_of_add_eq part,
    cast, ← all, ← (show (n:ℝ)*u = a by exact_mod_cast eq)]
  ring

lemma rank_fraction (kn : 0 ≤ k.t) (ka : k.t ≤ a)
    (α : Op (W.obj p)) (h : ∀ j, Commute (X.read s j) α) :
    rk (ofEl (X.read s k * α)) = rk (ofEl α) * ((k.t:ℝ)/a) := by
  refine portion X.land X.pos (fun j => rk (ofEl (X.read s j * α))) ?_ kn ka
  intro _ _ l hl
  simp_rw [ofEl_mul]
  exact (Row.sum_transferred _ (fun i => by rw [← ofEl_mul, ← ofEl_mul,(h _).eq])
    (X.independent s hl) (X.read_null s hl)).symm

/-! ## Narrowing -/

variable {b : ℚ}

/-- Narrowing to a slot slice is exactly setting some reads at
infinity to zero. -/
private lemma mask (hb : 0 < b) (ba : b ≤ a) :
    ∃ l : (infy P (a-b)).support → Card P a,
      (∀ i, (l i).x = i) ∧ (∀ i, (l i).t = infy P (a-b) i) ∧
      ∀ z, z ∈ X.slice b p ↔ ∀ i, X.read s (l i) z = 0 := by
  obtain ⟨l,x,t,cost⟩ := X.zeroCost hb ba
  refine ⟨l,x,t,fun z => ⟨fun hz i => ?_,fun hz => ?_⟩⟩
  · apply X.read_deep s _ (s.rep_emb z)
    rw [x,t]
    exact (X.mem_van ..).mp ((X.emb_mem_thin ..).mpr hz) i
  obtain ⟨y,hy,eq⟩ := (W.mem_put ..).mp (cost p _ (W.emb_mem_span z))
  suffices y = z by rwa [← this]
  refine (s.rep_emb y).unique ?_
  rw [eq]
  simpa only [hz,Finset.sum_const_zero,sub_zero] using
    (s.rep_emb z).sub (Slot.Rep.sum (fun i (_ : i ∈ Finset.univ) =>
      X.acts_read s (l i) (s.rep_emb z)))

lemma keep_slice (hb : 0 < b) (ba : b ≤ a)
    {y z} (hz : z ∈ X.slice b p)
    (keep : ∀ j, X.read s j z = 0 → X.read s j y = 0) :
    y ∈ X.slice b p := by
  obtain ⟨_,_,_,iff⟩ := X.mask s hb ba
  exact (iff y).mpr fun i => keep _ ((iff z).mp hz i)

lemma narrow_read (hb : 0 < b) (ba : b ≤ a)
    (kt : k.t = b) (off : P.y0 k.x = 1) (z) :
    ∃ y ∈ X.slice b p, X.read s k y = X.read s k z ∧
      ∀ α : Op (W.obj p), (∀ j, Commute (X.read s j) α) → α z = 0 → α y = 0 := by
  obtain ⟨l,x,t,iff⟩ := X.mask s hb ba
  let D := infy P (a-b)
  let L (i : Option D.support) := i.elim k l
  have hl : CardList L := by
    apply cons (by rw [kt]; exact hb.le)
    · intro i
      rw [t]
      exact infy_nonneg (sub_nonneg.mpr ba) _
    · intro i
      rw [x]
      exact fun e => Finsupp.mem_support_iff.mp i.2 (by rw [← e];exact infy_zero off _)
    · intro i j e; exact Subtype.ext (by simpa [x] using e)
    · have mass : ∑ i : D.support, D i = a-b := by
        rw [← Finset.attach_eq_univ,Finset.sum_attach _ (fun i => D i)]
        simpa only [mass_def,Finsupp.sum] using mass_infy P (a-b)
      simp_rw [kt,t]
      rw [mass,add_sub_cancel]
  obtain ⟨y,-,e,h⟩ := X.independent s hl none z (by simp)
  simp only [ap_ofEl] at e h
  refine ⟨y,(iff y).mpr (fun i => h (some i) (by simp)),e,?_⟩
  intro α c hz
  apply X.read_detects_list s hl
  intro i
  rw [← Module.End.mul_apply,(c _).eq,Module.End.mul_apply]
  rcases eq_or_ne i none with rfl | ne
  · rw [e,← Module.End.mul_apply,← (c _).eq,Module.End.mul_apply,hz,map_zero]
  rw [h i ne,map_zero]

end Ruler
end BSD.P2.Diagonal

end
end OAI.NumberTheory.BirchSwinnertonDyer
