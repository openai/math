module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Microscope.Record

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Distance

/-!
# Comparing primary and secondary limits

Build the transport. The primary side uses an identity microscope; in
particular its record map agrees with the usual level-regularized limit.

We get a call comparison in emitter orientation, and more generally
a cross inequality

  τ(min(f₂,t)) + call(g₂,t) ≤ τ(f₁ ∨ g₁)

which will be needed for cost transfer.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Topology
namespace BSD.H.Restrict.Microscope
open SharedCat P2 P2.Score P2.Primary

/-- Unit lens. -/
abbrev oneLens (L : Type) [CompleteLattice L] : Lens L where
  w := 1
  w_pos := zero_lt_one
  C := ⊤
  Δ := 1
  Δ_pos := zero_lt_one

section

variable {L : Type} [CompleteLattice L]

variable [MetricSpace L] [LengthLattice L] [CompleteSpace L]

lemma oneLens_sample (f : Score L) :
    (oneLens L).sample f = f.restrict ⊤ := by
  simp [Lens.sample,Lens.zoom,oneLens]

lemma restrict_low {f : Score L} {a} (h : const a ≤ f) (x) : const a ≤ f.restrict x := by
  simpa [Score.restrict] using Score.map_mono _ (isMap_restrict x) h

lemma restrict_high {f : Score L} {b} (h : f ≤ const b) (x) : f.restrict x ≤ const b := by
  simpa [Score.restrict] using Score.map_mono _ (isMap_restrict x) h

private lemma oneLoss {f : Score L} {a} (h : const a ≤ f) :
    (oneLens L).loss f a = 0 := by
  rw [Lens.loss, oneLens_sample, ← Frame.negative_sq]
  have hb : 0 ≤ (f.restrict ⊤).shift (-a) := by
    simpa [zero_eq] using shift_mono (restrict_low h ⊤) (le_refl (-a))
  rw [inf_eq_right.mpr hb,d₂_self]; norm_num

private lemma oneCross {f g : Score L} {a t b} (hb : t ≤ b)
    (hf : const a ≤ f ∧ f ≤ const b) (hg : const a ≤ g ∧ g ≤ const b) :
    (oneLens L).cross f g a t b ≤ (f ⊔ g).trace := by
  have bf : f.Bounded := ⟨_,_,hf⟩
  have bg : g.Bounded := ⟨_,_,hg⟩
  have ff := bf.l1.restrict ⊤
  have gg := bg.l1.restrict ⊤
  let k := (f ⊔ g).restrict ⊤
  have hk : k.L1 := (bf.sup bg).l1.restrict ⊤
  have fk : f.restrict ⊤ ≤ k := Score.map_mono _ _ le_sup_left
  have gk : g.restrict ⊤ ≤ k := Score.map_mono _ _ le_sup_right
  rw [Lens.cross, show (oneLens L).w = 1 from rfl, one_mul, oneLens_sample, oneLens_sample,
    sup_eq_left.mpr (restrict_low hf.1 ⊤),
    inf_eq_left.mpr (sup_le (restrict_high hg.2 ⊤) (const_mono hb)),
    trace_shift (gg.sup (.const t))]
  refine le_trans (add_le_add
    (trace_mono (ff.inf (.const t)) (hk.inf (.const t)) (inf_le_inf fk le_rfl))
    (add_le_add (trace_mono (gg.sup (.const t)) (hk.sup (.const t))
      (sup_le_sup gk le_rfl)) le_rfl)) ?_
  have hr : k.trace = (f ⊔ g).trace := by simp [k,trace]
  rw [← hr, ← add_assoc, add_comm (k ⊓ const t).trace, trace_sup_add_inf hk (.const t),
    trace_const, neg_mul, add_neg_cancel_right]
end

abbrev page (u : Ultrafilter ℕ) : Plate u := ⟨ℕ,id,u,tendsto_id⟩

abbrev unit (u : Ultrafilter ℕ) (X : ℕ → Type) [∀ n, CompleteLattice (X n)] : Microscope X (page u) :=
  ⟨fun n => oneLens (X n)⟩

section

variable {X : ℕ → Type} [∀ n, CompleteLattice (X n)]

@[expose] def pack {u : Ultrafilter ℕ} (x : ∀ n, X n) : ∀ i, (unit u X).Piece i :=
  fun i => ⟨x i,le_top⟩

end

variable {X : ℕ → Type} [∀ n, CompleteLattice (X n)] [∀ n, MetricSpace (X n)]
  [∀ n, LengthLattice (X n)] [∀ n, CompleteSpace (X n)]
variable {Y : ℕ → Type} [∀ n, CompleteLattice (Y n)] [∀ n, MetricSpace (Y n)]
  [∀ n, LengthLattice (Y n)] [∀ n, CompleteSpace (Y n)]
variable {u : Ultrafilter ℕ} {π : Plate u} {M : Microscope Y π}
  {h : ∀ n, X n → WithTop ℝ}
  {G : ∀ n, Score (X n) → Score (Y n)} {k : ∀ n, Y n → WithTop ℝ}

abbrev Base (u : Ultrafilter ℕ) (h : ∀ n, X n → WithTop ℝ) :=
  (unit u X).Frame (fun _ f => f) h

theorem base (hu : ↑u ≤ (atTop : Filter ℕ)) {W : ℝ}
    (hr : Tendsto (fun n => size (⊤ : X n)) ↑u (𝓝 W)) (ht : ∀ n, h n ⊤ ≤ 0) :
    Nonempty (Base u h) := by
  refine Frame.make hu hr
    ⟨fun _ _ hf => hf.l2, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩ ⟨?_,?_,?_,?_⟩
  · exact hr.congr fun _ => (one_mul _).symm
  · refine ⟨fun _ => 0,fun i => ?_,fun d hd => .of_forall fun _ => by rwa [mul_zero]⟩
    rw [zero_mul]
    exact ht _
  · intro f a b _ hf
    exact tendsto_const_nhds.congr fun n => (oneLoss (hf n).1).symm
  · intro f g a t b _ hb hf hg ε hε
    exact .of_forall fun n => (oneCross hb (hf n) (hg n)).trans (le_add_of_nonneg_right hε.le)

namespace Frame

variable (D : Base u h) (F : M.Frame G k)
  {f g : ∀ n, Score (X n)}

@[expose] def cut : BoundedLatticeHom (∀ n, X n) D.T where
  toFun x := D.q (pack x)
  map_bot' := map_bot D.q
  map_top' := map_top D.q
  map_inf' x y := D.q.map_inf' (pack x) (pack y)
  map_sup' x y := D.q.map_sup' (pack x) (pack y)

lemma cut_mono {x y} (h : ∀ᶠ n in u, x n ≤ y n) : D.cut x ≤ D.cut y :=
  D.mono (x := pack x) (y := pack y) h

lemma cut_size (x) :
    Tendsto (fun n => size (x n)) ↑u (𝓝 (size (D.cut x))) :=
  (D.size_limit (pack x)).congr fun _ => one_mul _

lemma cut_tracks (hf : Uniform u f) : Tracks D.cut f (D.record f) := by
  apply Tracks.of_level
  intro a
  rw [(D.tracks hf).level]
  refine iInf_congr fun b => iInf_congr fun _ => congrArg D.q (funext fun i => Subtype.ext ?_)
  change (((oneLens _).sample (f i)).level b : X i) = _
  rw [oneLens_sample,level_restrict,coe_restrictMap,inf_top_eq]
  rfl

lemma cut_trace (hf : Uniform u f) :
    Tendsto (fun n => (f n).trace) ↑u (𝓝 (D.record f).trace) := by
  have tr := D.cut_tracks hf
  obtain ⟨_,_,h⟩ := hf
  exact tr.tendsto_trace D.cut_size h

lemma mass_eq : size (⊤ : D.T) = size (⊤ : F.T) :=
  tendsto_nhds_unique D.rank F.rank

private lemma cross_box {a t b} (ha : a ≤ t) (hb : t ≤ b)
    (hf : Box f a b) (hg : Box g a b) :
    (F.record f ⊓ const t).trace +
      ((F.record g ⊔ const t).trace - t * size (⊤ : F.T))
      ≤ (D.record f ⊔ D.record g).trace := by
  have tr := (D.cut_tracks hf.uniform).sup (D.cut_tracks hg.uniform)
  have ht := tr.tendsto_trace D.cut_size (.of_forall fun n =>
    ⟨le_sup_of_le_left (hf n).1,sup_le (hf n).2 (hg n).2⟩)
  exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto
    (F.cross_limit hf hg ha hb) ((ht.comp π.tendsto).add_const ε)
    (F.sharp.cross _ _ _ _ _ ha hb hf hg ε hε)

theorem cross (hf : Uniform u f) (hg : Uniform u g) (t) :
    (F.record f ⊓ const t).trace +
      ((F.record g ⊔ const t).trace - t * size (⊤ : F.T))
      ≤ (D.record f ⊔ D.record g).trace := by
  obtain ⟨f',A,hf,_,bf⟩ := uniform_patch hf
  obtain ⟨g',B,hg,_,bg⟩ := uniform_patch hg
  rw [D.record_congr hf, D.record_congr hg, F.record_congr hf, F.record_congr hg]
  let C := max (max A B) |t|
  have ht := abs_le.mp (show |t| ≤ C from le_max_right ..)
  have h₁ : A ≤ C := (le_max_left ..).trans (le_max_left ..)
  have h₂ : B ≤ C := (le_max_right ..).trans (le_max_left ..)
  exact cross_box D F ht.1 ht.2 (bf.mono (neg_le_neg h₁) h₁) (bg.mono (neg_le_neg h₂) h₂)

lemma call_le (hf : Uniform u f) (t) :
    (F.record f ⊔ const t).trace ≤ (D.record f ⊔ const t).trace := by
  have h := cross D F (.const t) hf t
  rwa [record_const, record_const, inf_idem, trace_const, add_sub_cancel, sup_comm (const t)] at h

lemma op_bounds {L : Type} [CompleteLattice L] {x : Score L} {a b}
    (h : const a ≤ x ∧ x ≤ const b) :
    const (-b) ≤ x.op ∧ x.op ≤ const (-a) := by
  rw [← op_const, ← op_const, op_le_op, op_le_op]
  exact h.symm

section
variable {X' : ℕ → Type} [∀ n, CompleteLattice (X' n)]

/-- Back to emitter orientation. -/
abbrev emit (p : ∀ n, Score (X' n)ᵒᵈ) : ∀ n, Score (X' n) :=
  fun n => (p n).op

lemma emit_op (f : ∀ n, Score (X' n)) : emit (fun n => (f n).op) = f :=
  funext fun _ => op_op _

lemma emit_uniform {p : ∀ n, Score (X' n)ᵒᵈ} (hp : Uniform u p) : Uniform u (emit p) :=
  let ⟨a,b,hp⟩ := hp
  ⟨-b,-a,hp.mono fun _ => op_bounds⟩
end

open OrderDual

@[expose] def transport : Transport u (fun n => (X n)ᵒᵈ) F.Tᵒᵈ where
  Z := D.Tᵒᵈ
  latticeZ := (inferInstance : CompleteLattice D.Tᵒᵈ)
  metricZ := (inferInstance : MetricSpace D.Tᵒᵈ)
  lengthZ := (inferInstance : LengthLattice D.Tᵒᵈ)
  completeZ := (inferInstance : CompleteSpace D.Tᵒᵈ)
  cut x := toDual (D.cut (fun n => ofDual (x n)))
  cut_mono h := D.cut_mono h
  cut_inf x y := D.cut.map_sup' (fun n => ofDual (x n)) (fun n => ofDual (y n))
  cut_sup x y := D.cut.map_inf' (fun n => ofDual (x n)) (fun n => ofDual (y n))
  cut_bot := D.cut.map_top'
  cut_top := D.cut.map_bot'
  tendsto x := by
    simp only [size_dual]
    exact D.rank.sub (D.cut_size (fun n => ofDual (x n)))
  bar p := (D.record (emit p)).op
  level_bar {p} hp := by
    have ht := (D.cut_tracks (emit_uniform hp)).op
    rw [show (fun n => (emit p n).op) = p from funext fun n => op_op (p n)] at ht
    exact ht.level
  mass := by simp [size_dual, D.mass_eq F]
  send p := (F.record (emit p)).op
  send_congr h := congrArg _ (F.record_congr (h.mono fun _ => congrArg Score.op))
  send_bounds {a b p} hp := by
    have hb := F.record_bounds (f := emit p) (hp.mono fun _ => op_bounds)
    simpa using op_bounds hb
  send_shift {p} hp c := by
    rw [show emit (fun n => (p n).shift c) = fun n => (emit p n).shift (-c) from
      funext fun n => op_shift (p n) c, F.record_shift (emit_uniform hp), op_shift, neg_neg]
  send_scale {p} hp c := by
    rw [show emit (fun n => (p n).scale c) = fun n => (emit p n).scale c from
      funext fun n => op_scale (p n) c, F.record_scale (emit_uniform hp), op_scale]
  send_add_le {p q} hp hq := by
    rw [show emit (fun n => p n + q n) = fun n => emit p n + emit q n from
      funext fun n => op_add (p n) (q n), ← op_add, op_le_op]
    exact F.record_add (emit_uniform hp) (emit_uniform hq)
  send_mono {p q} hp hq hs h := by
    rw [op_le_op]
    exact F.record_mono (emit_uniform hq) (emit_uniform hp)
      (hs.mono fun n hn => (hasOpp_op (q n)).mpr ((hasOpp_iff_level _).mpr hn))
      (h.mono fun _ => (op_le_op ..).mpr)
  le_trace_send_inf {p} hp b := by
    simpa only [← trace_op, op_sup, op_const, neg_neg] using
      neg_le_neg (call_le D F (emit_uniform hp) (-b))

@[expose] def relay : Relay X u where
  S := F.T
  tr := D.transport F

lemma cut_good (x : ∀ n, X n) (b : ℝ)
    (hx : ∀ d : ℝ, b < d → ∀ᶠ n in u, h n (x n) ≤ (d : WithTop ℝ)) :
    D.Good h (D.cut x) b := by
  classical
  apply Film.Good.closed
  intro ε hε
  let d := b + ε/2
  let P (n) := h n (x n) ≤ (d : WithTop ℝ)
  have hp : ∀ᶠ n in u, P n := hx d (lt_add_of_pos_right b (half_pos hε))
  obtain ⟨r,hr,_⟩ := D.sharp.cost
  refine ⟨D.cut x,by rwa [dist_self],fun i => if P i then pack x i else ⊤,?_,
    fun i => if P i then d else r i,?_,?_⟩
  · exact D.congr (hp.mono fun _ hi => _root_.ite_eq_left hi)
  · intro i
    dsimp only
    split
    · rename_i hi
      rw [mul_one]; exact hi
    · exact hr i
  · intro c hc
    filter_upwards [hp] with n hn
    rwa [one_mul, _root_.ite_eq_left hn]

structure Agrees (f : ∀ n, Score (X n)) : Prop where
  uniform : Uniform u f
  law : (D.record f).law = (F.record f).law

@[expose] def Match (x : D.T) (y : F.T) : Prop :=
  ∃ f t, Agrees D F f ∧ x = (D.record f).strict t ∧ y = (F.record f).strict t

lemma agrees {p} (hp : (D.relay F).tr.Rec p) : Agrees D F (emit p) :=
  ⟨emit_uniform hp.uniform,law_op_eq_iff.mp hp.law.symm⟩

lemma op_send (p) :
    ((D.relay F).tr.send p).op = F.record (emit p) := op_op (F.record (emit p))

namespace Agrees

variable {D F}

lemma trace (hf : Agrees D F f) : (D.record f).trace = (F.record f).trace := by
  simp [Score.trace,hf.law]

lemma congr (hf : Agrees D F f) (he : ∀ᶠ n in u, f n = g n) : Agrees D F g :=
  ⟨hf.uniform.congr he,by rw [← D.record_congr he, ← F.record_congr he, hf.law]⟩

lemma shift (hf : Agrees D F f) (c) : Agrees D F (fun n => (f n).shift c) := by
  refine ⟨hf.uniform.shift c,?_⟩
  rw [D.record_shift hf.uniform,F.record_shift hf.uniform,law_shift,law_shift,hf.law]

lemma scale (hf : Agrees D F f) {c} (hc : 0 ≤ c) :
    Agrees D F (fun n => (f n).scale c) := by
  refine ⟨hf.uniform.scale c,?_⟩
  rw [D.record_scale hf.uniform,F.record_scale hf.uniform,
    law_scale _ hc,law_scale _ hc,hf.law]

lemma zero : Agrees D F (fun _ => 0) := by
  refine ⟨.zero,?_⟩
  rw [record_zero, record_zero, zero_eq,zero_eq,law_const,law_const,D.mass_eq F]

end Agrees

private lemma call_op_op {L : Type} [CompleteLattice L] [MetricSpace L]
    [LengthLattice L] [CompleteSpace L] (z : Score L) (t) :
    z.op.op.call t = z.call t := by
  have eq := (show (z ⊔ const t).op.op = z.op.op ⊔ const t by
    rw [op_sup, op_const, op_inf, op_const, neg_neg])
  rw [call,call, ← eq, trace_op, trace_op]
  simp [size_dual]

lemma sees : (D.relay F).Sees M G := by
  intro f a b hab hf t
  change Tendsto _ _ (𝓝 ((F.record (emit (fun n => (f n).op))).op.op.call t))
  rw [emit_op, call_op_op, call]
  have tr := ((F.tracks (Box.uniform hf)).sup (.const a)).inf (.const b)
  rw [sup_eq_left.mpr (F.bounds hf).1,inf_eq_left.mpr (F.bounds hf).2] at tr
  have h := F.trace_limit (tr.sup (.const t)) (a := t) (b := max b t)
    (fun _ => ⟨le_sup_right,sup_le
      (inf_le_of_right_le (const_mono (le_max_left ..)))
      (const_mono (le_max_right ..))⟩)
  refine (h.sub (F.mass.const_mul t)).congr fun i => ?_
  rw [Lens.reading,call,mul_sub,rank_eq,mul_left_comm t]

end Frame
end BSD.H.Restrict.Microscope

end OAI.NumberTheory.BirchSwinnertonDyer
