module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.PowerReduction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.Theta

/-! # Higher coefficients: powering on a tuned event

At high coefficients we use the Mth power of write, M=p^k.
This file: setup, degree cost, and factorization error expansion.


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

namespace Dial

section
variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {W : Window p C} {n : ℕ}

/-- An event E at high coefficients, with neutral Witt scalars T
(at the exponent of interest). On E the dial is tuned mod p
with k-fold rooted Teichmüller elements acting by the notes. -/
structure Loud (c : W.Companion n) (D : Dial p) (k : ℕ)
    (T : AInf p →+* End W.room) (E : End W.room)
    (V : Subobject c.lo.room) : Prop where
  idem : IsIdempotentElem E
  neutral : W.Neutral E
  scalars (a) : W.Neutral (T a)
  tuned : D.Tuned c.lo V
  reduces {f} : f ∈ reach E → ap c.drop f ∈ V
  reduces_T (b) {f} : f ∈ reach E →
    ap c.drop (T (AInf.teich (shoot p k b)) ❯ f) = D.note c.lo b ❯ ap c.drop f

namespace Medium

variable {D : Dial p} {z : Ori} (m : D.Medium z)

def factor (k : ℕ) (T : AInf p →+* End W.room) (b) :=
  m.write W .self - T (AInf.teich (shoot p k b))

def error (k : ℕ) (T : AInf p →+* End W.room) (b) :=
  m.factor k T b - m.write W (.shift b)

end Medium

namespace Loud

variable {c : W.Companion n} {D : Dial p} {k : ℕ}
    {T : AInf p →+* End W.room}
    {E : End W.room} {V : Subobject c.lo.room}
    (h : Loud c D k T E V)
    {z : Ori} (m : D.Medium z) {f : El W.room}
include h


lemma stable (z) : (W.deck z).Stable (reach E) :=
  (h.neutral.deck z).reach

lemma write (g) : Pres (m.write W g) (reach E) :=
  Sends.reach_of_comm (h.neutral.write m g).symm

lemma scalar (a) : Pres (T a) (reach E) :=
  Sends.reach_of_comm ((h.scalars a).comm h.neutral)

lemma proj (z d f) :
    (E * (W.deck z).low d) ❯ f ∈ reach E ⊓ (W.deck z).deg d := by
  rw [mul_act]
  exact mem_inf.mpr ⟨act_mem_reach ..,(h.neutral.deck z).deg ((W.deck z).apply_low ..)⟩

lemma proj_fix {d} (hf : f ∈ reach E ⊓ (W.deck z).deg d) :
    (E * (W.deck z).low d) ❯ f = f := by
  obtain ⟨hf,hd⟩ := FM.mem_inf.mp hf
  rw [mul_act,(W.deck z).mem_deg.mp hd,(mem_reach_idem h.idem).mp hf]


lemma split (g) {d}
    (hf : f ∈ reach E) (hd : f ∈ (W.deck z).deg d) :
    ∃ x ∈ reach E ⊓ (W.deck z).deg (d + D.cost),
      ∃ y ∈ reach E ⊓ (W.deck z).deg (d + D.width),
        m.write W g ❯ f = x + (p : End W.room) ❯ y := by
  let a := m.write W g ❯ f
  let x := (W.deck z).low (d + D.cost) ❯ a
  have hx := (h.stable z).low (d + D.cost) (h.write m g hf)
  have hx' : x ∈ (W.deck z).deg (d + D.cost) := (W.deck z).apply_low ..
  have ha : a-x ∈ reach E ⊓ (W.deck z).deg (d + D.width) :=
    mem_inf.mpr ⟨Subobject.sub_mem _ (h.write m g hf) hx, Subobject.sub_mem _
      (m.degree _ hd) (mem_of_le ((W.deck z).deg_mono (by gcongr; exact D.cost_le)) hx')⟩
  have hz : ap c.drop (a-x) = 0 := by
    rw [map_sub,(c.match_pad _).low _ a,c.write m g f,
      (c.lo.deck z).mem_deg.mp (m.cost h.tuned.fast g (h.reduces hf)
        ((c.match_pad _).deg hd)),sub_self]
  obtain ⟨y,hy⟩ := c.drop_div hz
  refine ⟨x,mem_inf.mpr ⟨hx,hx'⟩,_,h.proj _ (d + D.width) y,?_⟩
  rw [(Nat.cast_commute _ _).acts,hy,h.proj_fix ha,add_sub_cancel]


lemma cost (g) (hf : f ∈ reach E) {d} (hd : f ∈ (W.deck z).deg d) (i : ℕ) :
    (m.write W g)^i ❯ f ∈ (W.deck z).deg (d + i*D.cost + n*D.width) := by
  let F d := reach E ⊓ (W.deck z).deg d
  have mono : Monotone F := fun _ _ hd => inf_le_inf le_rfl ((W.deck z).deg_mono hd)
  have hx := iterated_cost c.room_killed mono (m.write W g) D.cost_le
    (fun _ _ hx => h.split m g (FM.mem_inf.mp hx).1 (FM.mem_inf.mp hx).2)
    i d (mem_inf.mpr ⟨hf,hd⟩)
  refine mem_of_le ((W.deck z).deg_mono ?_) (FM.mem_inf.mp hx).2
  gcongr
  exact sub_le_self _ D.cost_pos.le

lemma error_pres (b) : Pres (m.error k T b) (reach E) :=
  ((h.write m _).sub (h.scalar _)).sub (h.write m _)

lemma error_deg (b) {d} (hd : f ∈ (W.deck z).deg d) :
    m.error k T b ❯ f ∈ (W.deck z).deg (d + D.width) := by
  rw [Medium.error,Medium.factor,sub_act,sub_act]
  exact Subobject.sub_mem _ (Subobject.sub_mem _ (m.degree _ hd)
    (mem_of_le ((W.deck z).deg_mono (le_add_of_nonneg_right D.width_pos.le))
      (((h.scalars _).deck z).deg hd))) (m.degree _ hd)


lemma error_factors (b) (hd : f ∈ (W.deck z).deg (D.stop z))
    {l r} (ha : f ∈ W.factors (aux z) l r) :
    m.error k T b ❯ f ∈ W.factors (aux z) l r := by
  rw [Medium.error,Medium.factor,sub_act,sub_act]
  exact Subobject.sub_mem _ (Subobject.sub_mem _ (m.write_order _ hd ha)
    ((h.scalars _).factors z l r ha)) (m.write_order _ hd ha)

lemma error_zero (b) (hf : f ∈ reach E) (hd : f ∈ (W.deck z).deg (D.stop z)) :
    ap c.drop (m.error k T b ❯ f) = 0 := by
  rw [Medium.error,Medium.factor,sub_act,sub_act,map_sub,map_sub,
    c.write m _ f, c.write m _ f, h.reduces_T b hf,
    h.tuned.write_shift m b (h.reduces hf) ((c.match_pad _).deg hd),sub_self]

lemma error_raise (b) (hf : f ∈ reach E) (hd : f ∈ (W.deck z).deg (D.stop z))
    {i} (hl : f ∈ layer W.room p i) :
    m.error k T b ❯ f ∈ layer W.room p (i+1) :=
  layer_raise _ (h.proj z (D.stop z)) (fun _ => h.proj_fix) _
    (fun _ hx => c.drop_div (h.error_zero m b (FM.mem_inf.mp hx).1 (FM.mem_inf.mp hx).2))
    (mem_inf.mpr ⟨hf,hd⟩) hl


/-- Expand the product. Summands retain factors through s-steps*δ,
and are in the coefficient layer indexed by the number dropped.
Test with any additive predicate. -/
lemma expansion (hf : f ∈ reach E) {d} (hd : f ∈ (W.deck z).deg d)
    (l : List (TiltInt p)) (hw : d + l.length * D.width ≤ D.stop z)
    (P : El W.room → Prop) (hadd : ∀ x y, P x → P y → P (x+y))
    (test : ∀ u : List (TiltInt p), u.Sublist l → ∀ x, x ∈ reach E →
      x ∈ (W.deck z).deg (d + l.length * D.width) →
      x ∈ layer W.room p (l.length - u.length) →
      x ∈ W.factors (aux z) u (D.s - l.length * D.δ) → P x) :
    P ((l.map (m.factor k T)).prod ❯ f) := by
  induction l generalizing P with
  | nil =>
    simp only [List.map_nil,List.prod_nil,one_act]
    exact test [] (.refl _) f hf (by simpa) (by simp [layer_zero]) (by simp)
  | cons b l ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      ← add_assoc,sub_add_eq_sub_sub] at hw test
    have hw' := (le_add_of_nonneg_right D.width_pos.le).trans hw
    rw [List.map_cons,List.prod_cons,mul_act]
    refine ih hw' (fun x => P (m.factor k T b ❯ x))
      (fun _ _ hx hy => by rw [map_add]; exact hadd _ _ hx hy) ?_
    intro u hu x hx hxd hxl hxf
    have hstop := mem_of_le ((W.deck z).deg_mono hw') hxd

    rw [show m.factor k T b = m.error k T b + m.write W (.shift b) from
      (sub_add_cancel _ _).symm, add_act]
    apply hadd
    · refine test _ (hu.cons b) _ (h.error_pres m b hx) (h.error_deg m b hxd) ?_
        (mem_of_le (W.factors_anti _ _ (sub_le_self _ D.positive.le))
          (h.error_factors m b hstop hxf))
      rw [Nat.succ_sub hu.length_le]
      exact h.error_raise m b hx hstop hxl
    · refine test _ (hu.cons_cons b) _ (h.write m _ hx) (m.degree _ hxd) ?_
        (m.augment (by simp) hstop
          (sub_le_self _ (mul_nonneg (by positivity) D.positive.le)) hxf)
      rw [List.length_cons,Nat.succ_sub_succ_eq_sub]
      exact layer_pres _ _ _ hxl

lemma power_order (hf : f ∈ reach E) {d} (hd : f ∈ (W.deck z).deg d)
    (hw : d + p^k * D.width ≤ D.stop z)
    (hk : n ≤ k) (hs : (p:ℝ)^k * D.δ ≤ D.s)
    {r} (hr : (k+1:ℝ)*r ≤ (k+1-n)*((p:ℝ)^k * (D.s - p^k * D.δ)) - W.D)
    {a l} (roots : Roots a k l) :
    (l.map (m.factor k T)).prod ❯ f ∈ W.powerOrder z a r := by
  refine h.expansion m hf hd l (by rwa [roots.length,Nat.cast_pow])
    (· ∈ W.powerOrder z a r) (fun _ _ => Subobject.add_mem _) ?_

  intro u hu x _ _ hxl hxf
  rcases le_total n (l.length - u.length) with e|e
  · rw [layer_killed c.room_killed e,FM.mem_bot] at hxl
    simp [hxl]
  · rw [roots.length,Nat.cast_pow] at hxf
    exact mem_of_le (W.roots z roots hk hu e (sub_nonneg.mpr hs) hr) hxf

end Loud

lemma Medium.gain_pow {D : Dial p} {z} (m : D.Medium z)
    {f : El W.room} {d} (hd : f ∈ (W.deck z).deg d)
    (i : ℕ) (hw : d + i*D.width ≤ D.stop z) :
    let y := (m.write W .self)^i ❯ f
    y ∈ (W.deck z).deg (d + i*D.width) ∧
    y ∈ (W.deck z).van 0 (i*D.gain) := by
  simp only
  rw [show 0 = (bud (0 : TiltInt p)).val by simp]
  induction i with
  | zero => simp [hd,Console.van_top _ _ le_rfl]
  | succ i ih =>
    simp only [pow_succ',mul_act,Nat.cast_succ,add_mul,one_mul,←add_assoc] at hw ⊢
    have hw' := (le_add_of_nonneg_right D.width_pos.le).trans hw
    obtain ⟨hd',hv⟩ := ih hw'
    exact ⟨m.degree _ hd',m.gain_zero (by simp) (mem_of_le ((W.deck z).deg_mono hw') hd') hv⟩

end


open AInf

section
open Polynomial

lemma lifted_factorization {S : Type*} [Ring S]
    (T : AInf p →+* S) (Y : S)
    (comm : ∀ a, Commute (T a) Y)
    {a : AInf p} {k l} (roots : Roots (θ a) k l) :
    ∃ r, Y^((p : ℕ)^k) - T a -
        (l.map fun b => Y - T (teich (shoot p k b))).prod =
      T (xi p 0) * r := by
  let P := X^((p : ℕ)^k) - C a -
    (l.map fun b => X - C (teich (shoot p k b))).prod
  have h0 : P.map θ = 0 := by
    simp only [P,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,
      Polynomial.map_list_prod,List.map_map,Function.comp_def,θ_teich,roots.fact,sub_self]
  have hd : C (xi p 0) ∣ P :=
    (C_dvd_iff_dvd_coeff ..).mpr fun i =>
      (θ_eq_zero _).mp (by rw [← coeff_map,h0,coeff_zero])
  obtain ⟨Q,hq⟩ := hd
  let f := eval₂RingHom' T Y comm
  have fc (u) : f (C u) = T u := eval₂_C ..
  have fx : f X = Y := eval₂_X ..
  use f Q
  simpa [_root_.map_list_prod, P, fx, fc, Function.comp_def] using congrArg f hq

end


structure Margin (D : Dial p) (n k : ℕ) (duration lo hi w d : ℝ) : Prop where
  layers : n ≤ k
  positive : 0 < d
  depth : (k+1:ℝ) * (w+d) ≤
    (k+1-n) * ((p:ℝ)^k * (D.s - p^k * D.δ)) - duration
  valid : (p:ℝ)^k * D.δ ≤ D.s
  left : lo + d ≤ p^k * D.gain
  right : d + p^k * D.cost + n*D.width ≤ hi

namespace Loud

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {W : Window p C} {n : ℕ}
variable {c : W.Companion n} {D : Dial p} {k : ℕ}
    {T : AInf p →+* End W.room}
    {E : End W.room} {V : Subobject c.lo.room}
    (h : Loud c D k T E V)
    {z : Ori} (m : D.Medium z) {f : El W.room}
include h

lemma order {lo hi w d} (margin : D.Margin n k W.D lo hi w d)
    (hw : d + p^k * D.width ≤ D.stop z)
    (hf : f ∈ reach E) (hd : f ∈ (W.deck z).deg d)
    (a) :
    (m.write W .self)^((p : ℕ)^k) ❯ f - T a ❯ f ∈
      W.powerOrder z (θ a) (w+d) ⊔ reach (T (xi p 0)) := by
  obtain ⟨l,roots⟩ := exists_roots (θ a) k
  obtain ⟨r,hr⟩ := lifted_factorization T _ (fun x => (h.scalars x).write m .self) roots
  rw [sub_eq_iff_eq_add] at hr
  rw [← sub_act, hr, add_act, mul_act]
  refine Subobject.add_mem _ (mem_of_le le_sup_right (act_mem_reach ..)) (mem_of_le le_sup_left ?_)
  exact h.power_order m hf hd hw margin.layers margin.valid margin.depth roots


lemma step {lo hi w d} (margin : D.Margin n k W.D lo hi w d) (a) :
    W.Step (reach E) (reach (T (xi p 0))) (θ a) (T a) lo hi w := by
  obtain ⟨z,m,hw⟩ := (D.medium.and
    (D.eventually_stop (d + p^k * D.width))).exists
  have hp := D.cost_pos
  have hp' := D.width_pos
  have hd : d ≤ hi := ((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))).trans margin.right
  refine W.step_via z (h.scalars _).safe _ (fun u => (m.write_desk u .self).pow ((p:ℕ)^k))
    (h.stable z) margin.positive hd
    (h.scalars a).desk ((h.scalars a).deck z) ?_
  intro f he hf
  have hc := h.cost m .self he hf ((p:ℕ)^k)
  have hv := (m.gain_pow hf ((p:ℕ)^k) (by simpa)).2
  rw [Nat.cast_pow] at hc hv
  refine ⟨mem_of_le ((W.deck z).deg_mono margin.right) hc,
    mem_of_le ((W.deck z).van_anti _ margin.left) hv, ?_,
    h.order m margin hw he hf a⟩
  simpa using h.order m margin hw he hf 1

end Loud


open Topology

lemma margin_exists (p : Nat.Primes) (x : Ori) (n : ℕ) (duration : ℝ)
    {lo hi w q} (hq : (0:ℝ) < q)
    (hl : lo < q) (hu : q < hi) (hw : w < q) :
    ∃ k : ℕ, ∃ D : Dial p, x.marker ≠ D.t.marker ∧
      D.s < q/p^k ∧ q/p^k < D.R ∧
      ∃ d, D.Margin n k duration lo hi w d := by
  have hp : 1 < (p:ℝ) := by exact_mod_cast p.prop.one_lt
  have hdep : ∀ᶠ k : ℕ in atTop, (k+1:ℝ)*w < (k+1-n)*q - duration := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop ((duration + n*q)/(q-w)))] with k hk
    linarith [(div_lt_iff₀ (sub_pos.mpr hw)).mp hk]
  have hcost : ∀ᶠ k : ℕ in atTop, q + n*(p*(q/p^k)) < hi := by
    have h := tendsto_const_nhds (x := q) |>.add
      (((tendsto_pow_atTop_atTop_of_one_lt hp).const_div_atTop q).const_mul (p:ℝ)
        |>.const_mul (n:ℝ))
    exact h.eventually (gt_mem_nhds (by simpa))
  obtain ⟨k,hk,hd,hc⟩ := ((eventually_ge_atTop n).and (hdep.and hcost)).exists

  let M : ℝ := p ^ k
  let r := q/M
  have hM : 0 < M := pow_pos (by linarith) _
  have hr : 0 < r := by unfold r; positivity
  have hmr : M*r = q := mul_div_cancel₀ _ hM.ne'
  have near : ∀ᶠ e in 𝓝[>] (0:ℝ),
      ((k+1:ℝ)*(w+e) < (k+1-n)*(M*(r-e-M*e)) - duration) ∧
      (M*e < r-e) ∧
      (lo+e < M*(r-e-e)) ∧
      (e + M*(r+e+e) + n*(p*(r-e)+e) < hi) := by
    refine mem_nhdsWithin_of_mem_nhds (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_)))
    all_goals
      apply ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
      simpa [hmr]
  obtain ⟨e,⟨D,ne,hs,hR,hδ⟩,hd',hv',hl',hc'⟩ :=
    ((narrowing p x hr).and near).exists
  have he : 0 < e := hδ ▸ D.positive
  refine ⟨k,D,ne,?_,?_,e,⟨hk,he,?_,?_,?_,?_⟩⟩
  · change _ < r; linarith only [he,hs]
  · change r < _; linarith only [he,hR]
  · rw [hs,hδ]; exact hd'.le
  · rw [hδ,hs]; exact hv'.le
  · rw [gain,hs,hδ]; exact hl'.le
  · rw [cost,width,breadth,hR,hδ,hs]; exact hc'.le

end Dial
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
