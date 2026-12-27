module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Dial.Medium.Efficiency

/-! # Degree and order estimates on a stroke

For affine g, compress parallel line interpolation through s into
the bin in T of width δ. Then Z degree cost ≤ p s + δ,
or R + δ if efficient. Vanishing gain s − δ at c where g(c) = i
(after subtracting i), and even augmentation of factor lists.
Specializes through echo to note(g(c)) on efficient inputs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker


open FM
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

namespace Dial.Medium

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {W : Window p C} {D : Dial p} {z : Ori}
    (m : D.Medium z) {f : El W.room} {V : Subobject W.room}
    {e : ℝ}


variable (W)

/-- Compressed interpolant (X_g). -/
def write (g : Stroke p) := (D.panel W).squeeze D.δ (m.gradient W g)

lemma write_links {W' : Window p C} {a : W.room ⟶ W'.room}
    (ht : (D.panel W).Matches (D.panel W') a)
    (ha : (m.plane W).Carries a) (g) :
    Links a (m.write W g) (m.write W' g) :=
  ht.squeeze _ (m.gradient_links g ha)

lemma write_central {u : Track} (ht : (aux D.t).key ≠ u.key)
    (hz : (aux z).key ≠ u.key) (g) :
    (W.pad u).Central (m.write W g) :=
  fun _ ha => (links_comm.mp (m.write_links W (W.pad_separate ht.symm ha).matches
    (((m.plane W).mem_keep _).mp ((m.plane W).ring_le ht.symm hz.symm ha)) g)).symm

variable {W}

lemma bottom : D.δ ≤ D.stop D.t := by
  unfold stop
  linarith [D.δ_le,D.breadth_lb,D.wide',D.pos]

lemma total (hf : f ∈ (W.deck z).deg e) (ht : f ∈ (D.panel W).deg D.δ) :
    f ∈ (m.plane W).total 1 (e + D.δ) :=
  (m.plane W).mem_total zero_le_one ht hf (by linarith)

lemma dom (hf : f ∈ (W.deck z).deg (D.stop z)) (ht : f ∈ (D.panel W).deg D.δ) :
    f ∈ m.domain W :=
  mem_of_le ((m.plane W).total_mono _ (by
    have : D.δ ≤ D.stop D.t := bottom
    unfold stop at *
    unfold cap
    linarith [m.wide])) (m.total hf ht)

lemma degree (g) (hf : f ∈ (W.deck z).deg e) :
    m.write W g ❯ f ∈ (W.deck z).deg (e + D.width) := by
  rw [width,add_left_comm]
  exact Console.squeeze_sends (m.deg W _) (m.deg W _)
    (fun _ hx ht => mem_of_le ((m.plane W).total_le_degY zero_le_one _)
      (m.coarse g (m.total hx ht))) hf

lemma fast_bound (fast : D.Fast W V) (g) (h : f ∈ V) (hf : f ∈ (W.deck z).deg e)
    (ht : f ∈ (D.panel W).deg D.δ) :
    m.gradient W g ❯ f ∈ m.bound D.cost (e + D.cost) := by
  rw [cost, add_left_comm e]
  exact m.efficient g fast.ne (mem_of_le fast.span h) D.positive.le bottom
    (mem_inf.mpr ⟨ht,m.total hf ht⟩)

lemma cost (fast : D.Fast W V) (g) (h : f ∈ V) (hf : f ∈ (W.deck z).deg e) :
    m.write W g ❯ f ∈ (W.deck z).deg (e + D.cost) := by
  refine Console.squeeze_sends (fast.stable.inf (m.deg W _)) (m.deg W _) ?_
    (mem_inf.mpr ⟨h,hf⟩)
  intro x hx ht
  obtain ⟨hx,hx'⟩ := FM.mem_inf.mp hx
  exact mem_of_le ((m.plane W).total_le_degY zero_le_one _)
    (FM.mem_inf.mp (m.fast_bound fast g hx hx' ht)).2

lemma write_order (g) (hf : f ∈ (W.deck z).deg (D.stop z))
    {R r} (hv : f ∈ W.order (aux z) R r) :
    m.write W g ❯ f ∈ W.order (aux z) R r := by
  refine Console.squeeze_sends ((m.deg W _).inf (m.order W R r)) (m.order W R r)
    ?_ (mem_inf.mpr ⟨hf,hv⟩)
  intro x hx ht
  obtain ⟨hx,hx'⟩ := FM.mem_inf.mp hx
  exact m.gradient_rod g (m.dom hx ht) hx'

lemma write_van (g) (hf : f ∈ (W.deck z).deg (D.stop z))
    (c : Center p) {r} (hv : f ∈ (W.deck z).van c.val r) :
    m.write W g ❯ f ∈ (W.deck z).van c.val r := by
  rw [← W.order_root] at hv ⊢
  exact m.write_order _ hf hv


lemma raise {g : Stroke p} {c i} (hc : g.read c = digit i)
    (hf : f ∈ (W.deck z).deg (D.stop z))
    {R r} (hx : f ∈ W.order (aux z) R r)
    {U : Subobject W.room} (st : (D.panel W).Stable U)
    (h : ∀ y ∈ (m.plane W).total 1 z.aperture,
      y ∈ (m.plane W).order (g.through (g.read c)) D.s →
      y ∈ W.order (aux z) R r → (D.panel W).low D.δ ❯ y ∈ U) :
    m.write W g ❯ f - ink i • f ∈ U := by
  refine Console.squeeze_int ((m.deg W _).inf (m.order W R r)) st D.positive _
    ?_ (mem_inf.mpr ⟨hf,hx⟩)
  intro v hv ht
  obtain ⟨hv,hv'⟩ := FM.mem_inf.mp hv
  have hd := m.dom hv ht
  exact h _ (Subobject.sub_mem _ (m.interpolate g v).2.1
    (Plane.zsmul_mem _ (m.fits hd))) (by rw [hc]; exact m.readings g hd i)
    (Subobject.sub_mem _ (m.gradient_rod g hd hv') (Plane.zsmul_mem _ hv'))

lemma gain_at {g : Stroke p} {c i} (hc : g.read c = digit i)
    (hf : f ∈ (W.deck z).deg (D.stop z))
    {r} (hx : f ∈ (W.deck z).van (bud c).val r) :
    m.write W g ❯ f - ink i • f ∈ (W.deck z).van (bud c).val (r + D.gain) := by
  rw [← W.order_root] at hx
  refine m.raise hc hf hx (m.van W _ _) ?_
  rw [W.order_root,Dial.gain, ← add_sub_assoc]
  exact fun _ => fun a b d => (m.cool W).through_gain g a b d _

lemma augment_at {g : Stroke p} {c i} (hc : g.read c = digit i)
    (hf : f ∈ (W.deck z).deg (D.stop z))
    {r} (hr : r ≤ D.s)
    {l} (hx : f ∈ W.factors (aux z) l r) :
    m.write W g ❯ f - ink i • f ∈ W.factors (aux z) (c :: l) (r - D.δ) :=
  m.raise hc hf hx (m.factors W _ _)
    (fun _ a b d => (m.cool W).through_augment g a
      (mem_of_le ((m.plane W).order_anti _ hr) b) d _)

lemma augment {g : Stroke p} {c} (hc : g.read c = 0)
    (hf : f ∈ (W.deck z).deg (D.stop z))
    {r} (hr : r ≤ D.s)
    {l} (hv : f ∈ W.factors (aux z) l r) :
    m.write W g ❯ f ∈ W.factors (aux z) (c :: l) (r - D.δ) := by
  simpa only [ink_zero,zero_smul,sub_zero] using
    m.augment_at (g := g) (i := 0) (c := c) (by rwa [map_zero]) hf hr hv

lemma gain_zero {g : Stroke p} {c} (hc : g.read c = 0)
    (hf : f ∈ (W.deck z).deg (D.stop z))
    {r} (hv : f ∈ (W.deck z).van (bud c).val r) :
    m.write W g ❯ f ∈ (W.deck z).van (bud c).val (r + D.gain) := by
  simpa only [ink_zero,zero_smul,sub_zero] using!
    m.gain_at (g := g) (i := 0) (by rwa [map_zero]) hf hv


lemma gain_one {g : Stroke p} {c} (hc : g.read c = 1)
    (hf : f ∈ (W.deck z).deg (D.stop z))
    {r} (hv : f ∈ (W.deck z).van (bud c).val r) :
    m.write W g ❯ f - f ∈ (W.deck z).van (bud c).val (r + D.gain) := by
  simpa only [ink_one,one_smul] using!
    m.gain_at (g := g) (i := 1) (by rwa [map_one]) hf hv

lemma mark_zero {g : Stroke p} {c} (hc : g.read c = 0)
    (hf : f ∈ (W.deck z).deg (D.stop z)) :
    m.write W g ❯ f ∈ (W.deck z).van (bud c).val D.gain := by
  simpa only [zero_add] using m.gain_zero hc hf (r := 0)
    (by rw [Console.van_top _ _ le_rfl]; exact mem_top _)

lemma mark_one {g : Stroke p} {c} (hc : g.read c = 1)
    (hf : f ∈ (W.deck z).deg (D.stop z)) :
    m.write W g ❯ f - f ∈ (W.deck z).van (bud c).val D.gain := by
  simpa only [zero_add] using m.gain_one hc hf (r := 0)
    (by rw [Console.van_top _ _ le_rfl]; exact mem_top _)

lemma compare (g : Stroke p) (c) (hd : f ∈ m.domain W)
    (ht : m.gradient W g ❯ f ∈ (D.panel W).deg D.color) :
    m.gradient W g ❯ f - D.paint W (g.read c) ❯ f ∈
      (W.deck z).van (bud c).val D.echo := by
  rw [Console.mem_van,map_sub,sub_eq_zero]
  rw [← ((m.paint W _).tay _ _).acts]
  refine ((D.ready (g.read c)).interp_unique W ⟨?_,fun i => ?_⟩).symm
  · rw [palette_width]
    exact (W.pad_separate m.apart.symm ((W.deck z).tay_mem _ _)).deg ht
  have hp := (m.cool W).point_of_order (Eventually.of_forall (g.on_line (digit i) c))
    (m.readings g hd i)
  simpa only [map_sub,map_zsmul] using! (m.plane W).tayY_of_point hp D.echo

lemma specialize (fast : D.Fast W V)
    (g : Stroke p) (c) (hf : f ∈ V)
    (hd : f ∈ (W.deck z).deg (D.stop z)) :
    m.write W g ❯ f - D.note W (g.read c) ❯ f ∈ (W.deck z).van (bud c).val D.echo := by
  rw [write, Dial.note, ← sub_act, ← Console.squeeze_sub]
  refine Console.squeeze_sends (fast.stable.inf (m.deg W _)) (m.van W _ _) ?_
    (mem_inf.mpr ⟨hf,hd⟩)
  intro x hx ht
  obtain ⟨hx,hx'⟩ := FM.mem_inf.mp hx
  rw [sub_act]
  exact m.compare g c (m.dom hx' ht) (mem_of_le ((D.panel W).deg_mono D.color_lb)
    (FM.mem_inf.mp (m.fast_bound fast g hx hx' ht)).1)

end Dial.Medium


variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]

/-- Signature: degree cost, gain at one point, matching precision at a second point.
Tested up to degree L. -/
structure Signature (W : Window p C) (z : Ori) (V : Subobject W.room) (L : ℝ)
    (c c' : Center p) (atSecond : End W.room) (cost gain prec : ℝ)
    (op : End W.room) : Prop where
  bound {f d} : f ∈ V → d ≤ L →
    f ∈ (W.deck z).deg d → op ❯ f ∈ (W.deck z).deg (d+cost)
  at_c {f r} : f ∈ V → f ∈ (W.deck z).deg L → f ∈ (W.deck z).van c.val r →
    op ❯ f ∈ (W.deck z).van c.val (r + gain)
  at_c' {f} : f ∈ V → f ∈ (W.deck z).deg L →
    op ❯ f - atSecond ❯ f ∈ (W.deck z).van c'.val prec

variable {W : Window p C} {z : Ori} {V : Subobject W.room} {f : El W.room}

lemma Signature.unique {L L' cost cost' gain gain' prec prec' c c' T A B}
    (h : Signature W z V L c c' T cost gain prec A)
    (h' : Signature W z V L' c c' T cost' gain' prec' B)
    (stable : (W.deck z).Stable V) (apart : Apart c c')
    (gap : max cost cost' < min gain gain' + min prec prec')
    (hf : f ∈ V)
    (ha : f ∈ (W.deck z).deg L)
    (hb : f ∈ (W.deck z).deg L') :
    A ❯ f = B ❯ f := by

  let k := W.deck z
  have hm : f ∈ k.deg (min L L') := by rcases min_choice L L' with e|e <;> rwa [e]
  rcases le_total (min L L') 0 with hn|hn
  · simp [k.deg_bot hn] at hm
    simp [hm]
  refine Console.short_test stable c.val (sub_pos.mpr gap) hn
    (P := fun x => A ❯ x = B ❯ x)
    (fun x y hx hy => by rw [map_add,map_add,hx,hy]) ?_ f hf hm
  intro a b _ _ hab hb x hx hd hv
  obtain ⟨ha,hb⟩ := le_min_iff.mp hb
  have hxa := mem_of_le (k.deg_mono ha) hd
  have hxb := mem_of_le (k.deg_mono hb) hd
  refine sub_eq_zero.mp (W.crt_two (aux z) apart (u := a + min gain gain')
    (v := min prec prec') (Subobject.sub_mem _ ?_ ?_) (Subobject.sub_mem _ ?_ ?_) ?_)
  · exact mem_of_le (k.deg_mono (by linarith [le_max_left cost cost'])) (h.bound hx ha hd)
  · exact mem_of_le (k.deg_mono (by linarith [le_max_right cost cost'])) (h'.bound hx hb hd)
  · exact mem_of_le (k.van_anti _ (by gcongr; exact min_le_left ..)) (h.at_c hx hxa hv)
  · exact mem_of_le (k.van_anti _ (by gcongr; exact min_le_right ..)) (h'.at_c hx hxb hv)
  · simpa using Subobject.sub_mem _
      (mem_of_le (k.van_anti _ (min_le_left prec prec')) (h.at_c' hx hxa))
      (mem_of_le (k.van_anti _ (min_le_right prec prec')) (h'.at_c' hx hxb))


namespace Dial

namespace Medium

variable {D : Dial p} (m : D.Medium z)

lemma signature (fast : D.Fast W V) {g : Stroke p} {c c'}
    (hc : g.read c = 0) (hc' : g.read c' = 1) :
    Signature W z V (D.stop z) (bud c) (bud c') 1
      D.cost D.gain D.gain (m.write W g) where
  bound hv _ hf := m.cost fast _ hv hf
  at_c _ hf hv := m.gain_zero hc hf hv
  at_c' _ hf := by rw [one_act]; exact m.mark_one hc' hf

end Medium
end Dial
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
