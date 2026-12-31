module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.ControlSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.J.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Two.R.Crossing
import OAI.MathematicalPhysics.NewtonianGravity.Two.R.Peeling
import OAI.MathematicalPhysics.NewtonianGravity.JoinConv

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.R.Relay

open Filter Triple
open scoped Topology ContDiff FastNormed Pair PortCache

/-!
## Reduction

Here we show how to conclude once genuine regular passages can achieve a
bridging task in any given cone. We use:

* Access by chains of regular passages. From a given power-small center
  larger than spin scale, such chains can reach a very fine net in
  some cone. Another chain from the spin-scale ball covers that same
  cone, even without approximation.
* A nonempty chain can be realized as one regular passage if allowed a small
  change at the exit.
* Time reversal: here always in the sense of spin-preserving reversal,
  i.e., including a reflection.
-/

section

/-- In any given cone, we can hit two targets at once: one prescribing
the entrance center to belong to a given fine net, the other unrestricted
on small patches for the exit center after reversal. -/
def Spans (S : Station) (j : ℕ → ℝ) : Prop :=
  ∀ {C}, IsCone C → ∀ (P Q : ℕ → Pair → Prop),
    (∀ x ∈ C, ∀ N : ℕ, ∀ᶠ v in atTop ×ˢ 𝓝 x, ∃ y, P v.1 y ∧ dist y v.2 < j v.1 ^ N) →
    (∀ x ∈ C, ∀ᶠ v in atTop ×ˢ 𝓝 x, Q v.1 v.2) →
    ∃ᶠ n in atTop, ∃ x y, P n x ∧ S.Step (j n) x y ∧ Q n (Center.back 2 y)

variable {S : Station}

section
variable {j : ℝ} {x y z : Pair} {U : Set Pair}

private theorem back (h : S.Step j x y) : S.Step j (Center.back 2 y) (Center.back 2 x) := by
  obtain ⟨F, hf, rfl⟩ := h
  obtain ⟨G, hg, h, _⟩ := hf.reverse
  exact ⟨G, hg, congrArg Prod.fst h.self_of_nhds⟩

private theorem back_chain (h : S.Chain j x y) : S.Chain j (Center.back 2 y) (Center.back 2 x) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.head (back h)

private theorem join (hs : S.Good) (h : S.Step j x y) (h' : S.Step j y z) (hu : U ∈ 𝓝 z) :
    ∃ v ∈ U, S.Step j x v := by
  obtain ⟨F, hf, rfl⟩ := h
  obtain ⟨G, hg, rfl⟩ := h'
  let w : Port 2 := (x, 0)
  change U ∈ 𝓝 (F.dial G 0 w).1 at hu
  rw [← F.join_zero G S.par] at hu
  have c := Cross.joinNear_const (z := w) (k := ∞) (by decide) hf.smooth hg.smooth hs.par_pos
  have a := hf.join_near (x := w) hg hs.seam
  have t := Wind.tendsto_mesh.prodMk_nhds (tendsto_const_nhds (x := w))
  have e := c.join.fst.continuousAt.tendsto.comp t
  obtain ⟨n, hn, hp, hv⟩ :=
    ((eventually_gt_atTop 0).and ((t.eventually a).and (e.eventually hu))).exists
  exact ⟨_, hv, _, hp (Wind.isMesh_mesh hn), rfl⟩

private theorem realize (hs : S.Good) (h : S.Chain j x y) (hu : IsOpen U) (hy : y ∈ U) :
    ∃ z ∈ U, x = z ∨ S.Step j x z := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨_, hy, .inl rfl⟩
  | head h _ ih =>
    obtain ⟨z, hz, rfl | h'⟩ := ih
    · exact ⟨_, hz, .inr h⟩
    obtain ⟨v, hv, h⟩ := join hs h h' (hu.mem_nhds hz)
    exact ⟨v, hv, .inr h⟩

end

/-! ### Reaching a ball -/

/-- The center can get into the open ball by a chain. -/
private def Hits (S : Station) (j : ℝ) (x : Pair) (r : ℝ) : Prop :=
  ∃ y, ‖y‖ < r ∧ S.Chain j x y

section
variable {d : ℕ} {j : ℕ → ℝ} {x : ℕ → Pair} {w : Pair}

/-- The key argument on a subsequence with converging direction.
Here the starting center is specified as a scale times an order-one
vector. -/
private theorem direction {a : ℕ → ℝ}
    (hn : Access S.Chain) (hs : Spans S j)
    (ha : Tendsto a atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < a n ∧ a n ^ d ≤ j n)
    (hr : Tendsto (fun n => j n / a n) atTop (𝓝 0))
    (hw : w ≠ 0) (hx : Tendsto x atTop (𝓝 w)) :
    ∃ K > 0, ∃ᶠ n in atTop, Hits S (j n) (a n • x n) (K * j n) := by
  obtain ⟨C, hc, K, hK, h⟩ := hn j a x w d ha hp hr hx hw
  let P (n : ℕ) := S.Chain (j n) (a n • x n)
  let Q (n : ℕ) (z : Pair) := ∃ v, ‖v‖ < K * j n ∧ S.Chain (j n) v z
  have r := hs hc P Q
    (fun y hy N => (h y hy N).mono fun _ hh => by
      obtain ⟨z, hz, h⟩ := hh.2; exact ⟨z, h, hz⟩)
    (fun y hy => (h y hy 0).mono fun _ hh => hh.1)
  refine ⟨K, hK, r.mono ?_⟩
  rintro n ⟨z, y, hz, s, v, hv, h⟩
  have h' := back_chain h
  rw [Center.back_back] at h'
  exact ⟨_, by rwa [Center.norm_back], (hz.tail s).trans h'⟩

private theorem no_bad (hn : Access S.Chain)
    (hs : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → Spans S (j ∘ φ))
    (hj : SmallSpin j) (hx : ∀ n, ‖x n‖ ^ d ≤ j n)
    (bad : ∀ n, ¬ Hits S (j n) (x n) ((n + 1 : ℝ) * j n)) :
    False := by
  let a (n : ℕ) := ‖x n‖
  have low (n : ℕ) : (n + 1 : ℝ) * j n ≤ a n :=
    le_of_not_gt fun h => bad n ⟨_, h, .refl⟩
  have ha (n) : 0 < a n := lt_of_lt_of_le (mul_pos (by positivity) (hj.pos n)) (low n)
  have small : Tendsto a atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun _ hb => .of_forall fun n => hb.trans (ha n), ?_⟩
    intro b hb
    filter_upwards [hj.tendsto.eventually (gt_mem_nhds (pow_pos hb d))] with n h
    exact lt_of_not_ge fun e => h.not_ge ((pow_le_pow_left₀ hb.le e d).trans (hx n))
  have hr : Tendsto (fun n => j n / a n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (div_pos (hj.pos n) (ha n)).le)
      (fun n => (div_le_div_iff₀ (ha n) (by positivity)).mpr
        (by rw [one_mul, mul_comm]; exact low n))
  let y (n : ℕ) := (a n)⁻¹ • x n
  have unit (n : ℕ) : y n ∈ Metric.sphere 0 1 := by
    unfold y
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg (ha n).le]
    exact inv_mul_cancel₀ (ha n).ne'
  obtain ⟨w, hw, φ, inc, hy⟩ := (isCompact_sphere _ _).tendsto_subseq unit
  rw [Metric.mem_sphere, dist_zero_right] at hw
  have hφ := inc.tendsto_atTop
  obtain ⟨K, _, hit⟩ := direction hn (hs φ hφ) (small.comp hφ)
    (.of_forall fun _ => ⟨ha _, hx _⟩) (hr.comp hφ)
    (norm_pos_iff.mp (by rw [hw]; exact one_pos)) hy
  obtain ⟨n, ⟨z, hz, h⟩, hK⟩ := (hit.and_eventually
    ((tendsto_natCast_atTop_atTop.comp hφ).eventually (eventually_ge_atTop K))).exists
  refine bad (φ n) ⟨z, hz.trans_le (mul_le_mul_of_nonneg_right
    (hK.trans (le_add_of_nonneg_right zero_le_one)) (hj.pos _).le), ?_⟩
  change S.Chain (j (φ n)) (a (φ n) • ((a (φ n))⁻¹ • x (φ n))) z at h
  rwa [smul_inv_smul₀ (ha _).ne'] at h

private theorem hits_uniform (hn : Access S.Chain)
    (hs : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → Spans S (j ∘ φ))
    (hj : SmallSpin j) (d : ℕ) :
    ∃ K > 0, ∀ᶠ n in atTop, ∀ y, ‖y‖ ^ d ≤ j n → Hits S (j n) y (K * j n) := by
  by_contra! h
  have bad (n : ℕ) := frequently_atTop.mp (h (n + 1 : ℝ) (by positivity)) n
  choose φ hφ x hx using bad
  have t := tendsto_atTop_mono hφ tendsto_id
  exact no_bad (j := j ∘ φ) hn (fun ψ hψ => hs _ (t.comp hψ))
    ⟨hj.tendsto.comp t, fun _ => hj.pos _⟩ (fun n => (hx n).1) (fun n => (hx n).2)

theorem finish (hs : S.Good) (hj : SmallSpin j) (hn : Access S.Chain)
    (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → Spans S (j ∘ φ)) :
    S.Relay j := by
  intro d _
  obtain ⟨K, hK, h⟩ := hits_uniform hn h hj d
  refine ⟨K, hK, ?_⟩
  filter_upwards [h] with n h y hy
  have go (z) (hz : ‖z‖ ^ d ≤ j n) :
      ∃ v, ‖v‖ < K * j n ∧ (z = v ∨ S.Step (j n) z v) := by
    obtain ⟨v, hv, c⟩ := h z hz
    exact realize hs c (isOpen_lt continuous_norm continuous_const) hv
  refine ⟨go y hy, ?_⟩
  obtain ⟨z, hz, rfl | e⟩ := go (Center.back 2 y) (by rwa [Center.norm_back])
  · rw [Center.norm_back] at hz
    exact ⟨y, hz, .inl rfl⟩
  · have e' := back e
    rw [Center.back_back] at e'
    exact ⟨_, by rwa [Center.norm_back], .inr e'⟩

end

end

section

/-- Coordinates: crossed inputs, then the free scalar. -/
abbrev Param := Port 2 × ℝ

def base (x : Pair) : Param := ((x, 0), 0)

/-- The desired chart. Before matching the open link:

* First, traverse the reverse of `G`.
* Then one link (center and binding matched).
* Then the joined passage, with inlet `X` and outlet `Y`.

The crossed coordinates are realized exactly: outer center and binding,
and outlet binding, are as prescribed by the parameter. -/
structure Chart (S : Station) (C : Set Pair) (j : ℕ → ℝ) (G : ℝ → Cross 2) (x : Pair)
    (X Y : ℕ → Param → Port 2) (D E : Param → Port 2) : Prop where
  inlet : CConv ∞ atTop (base x) X D
  outlet : CConv ∞ atTop (base x) Y E
  path : ∀ᶠ z in atTop ×ˢ 𝓝 (base x), Path S (j z.1) (𝓝 z.2) (X z.1) (Y z.1)
  cost : ∃ b : ℕ, ∀ᶠ z in atTop ×ˢ 𝓝 (base x), ∀ v,
    j z.1 ^ b * ‖fderiv ℝ (Y z.1) z.2 v‖ ≤ ‖fderiv ℝ (X z.1) z.2 v‖
  coords : ∀ᶠ z in atTop ×ˢ 𝓝 (base x),
    (outer (G (j z.1)) (X z.1 z.2) z.2.1.2.1).1 = z.2.1.1 ∧
    (Y z.1 z.2).2.1 = z.2.1.2.2
  passes : S.SpinPass G (𝓝 (0, req (D (base x)) 0))
  center : (outer (G 0) (D (base x)) 0).1 = x
  left : x ∈ C
  right : Center.back 2 (E (base x)).1 ∈ C
  tangent : fderiv ℝ E (base x) (0, 1) ≠ 0
  transversal : ∃ γ : ℝ → Pair, CAt ∞ γ 0 ∧ γ 0 = x ∧
    ∀ᶠ t in 𝓝 0, (D (base (γ t))).2.1 = t

variable {S : Station} {C : Set Pair} {j : ℕ → ℝ} {G : ℝ → Cross 2} {x : Pair}

theorem Chart.reindex {X Y D E} (h : Chart S C j G x X Y D E)
    {φ : ℕ → ℕ} (t : Tendsto φ atTop atTop) :
    Chart S C (j ∘ φ) G x (X ∘ φ) (Y ∘ φ) D E := by
  have hh := (t.comp tendsto_fst).prodMk (tendsto_snd (g := 𝓝 (base x)))
  obtain ⟨b, hb⟩ := h.cost
  exact ⟨h.inlet.reindex t, h.outlet.reindex t, hh.eventually h.path, ⟨b, hh.eventually hb⟩,
    hh.eventually h.coords, h.passes, h.center, h.left, h.right, h.tangent, h.transversal⟩

abbrev Args := Pair × Pair

variable {U V : ℕ → Args → Port 2} {D E : Pair → Port 2}

/-- Local smoothness for the family members. -/
theorem germs {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {F : ℕ → A → B} {f : A → B} {z}
    (h : CConv ∞ atTop z F f) :
    ∀ᶠ t in atTop ×ˢ 𝓝 z, CAt ∞ (F t.1) t.2 :=
  (OpenFilter.eventually_nhds h.eventually_contDiffAt).mono fun _ h =>
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h

/-! ### Chart coordinates -/

/-- At given parameters, coordinates to prescribe on the join.
We want `coords` to vanish. -/
private def coords (G : Cross 2) (U V : Args → Port 2) (p : Param × Args) : Args :=
  ((outer G (U p.2) p.1.1.2.1).1 - p.1.1.1, ((V p.2).2.1, p.2.2.2) - (p.1.1.2.2, p.1.2))

/-- What's left at the limit; using regular ejection parameters. -/
private def limit (G : ℝ → Cross 2) (D : Pair → Port 2) (p : Param × Args) : Args :=
  ((outer (G 0) (D p.2.1) p.1.1.2.1).1 - p.1.1.1, p.2.2 - (p.1.1.2.2, p.1.2))

private theorem coords_conv (hj : SmallSpin j) (h : J.Join S j 0 D 0 E U V)
    (hg : S.SpinPass G (𝓝 (0, req (D 0) 0))) (he : ∀ y, (E y).2.1 = y.1) (x : Pair) :
    CConv ∞ atTop (base x, 0) (fun n => coords (G (j n)) (U n) (V n)) (limit G D) := by
  have o : CAt ∞ (fun z : ℝ × Port 2 × ℝ => outer (G z.1) z.2.1 z.2.2) (0, D 0, 0) :=
    outer_sm_of cAt_snd.snd
      (cm (cAt_fst.prodMk (req_sm cAt_snd.fst cAt_snd.snd)) hg.smooth)
  have i := cConv_id (k := ∞) (x := (base x, (0 : Args))) (l := (atTop : Filter ℕ))
  have a := (cConv_const hj.tendsto).prodMk ((i.snd.post h.left).prodMk i.fst.fst.snd.fst)
  have b := (a.comp_left o).fst.sub i.fst.fst.fst
  have c := (((i.snd.post h.right).snd.fst.prodMk i.snd.snd.snd).sub
    (i.fst.fst.snd.snd.prodMk i.fst.snd))
  refine (b.prodMk c).congr (.of_forall fun _ => rfl) (.of_forall fun z => ?_)
  dsimp only [limit]
  rw [he]

private def curve (G : ℝ → Cross 2) (D : Pair → Port 2) (y : Pair) : Pair :=
  (outer (G 0) (D y) 0).1

variable {F : J.Fountain S j}

private theorem curve_sm (hd : Ready F D G) : CAt ∞ (curve G D) 0 :=
  (outer_sm (sm hd.passes.passes) hd.regular.smooth .const).fst

private theorem invertible (hd : Ready F D G) :
    (fderiv ℝ (fun y => limit G D (base x, y)) 0).IsInvertible := by
  refine i_ker fun v h => ?_
  have a := (move (Dx.id (0 : Args) v).fst (cdif (curve_sm hd))).sub_const x
  have e := (a.prodMk ((Dx.id 0 v).snd.sub_const 0)).eq
  have hz : (fderiv ℝ (curve G D) 0 v.1, v.2) = 0 := e.symm.trans h
  have hz' := congrArg Prod.snd hz
  exact Prod.ext (hd.rank.injective ((congrArg Prod.fst hz).trans (map_zero _).symm)) hz'

private abbrev Solve (j : ℕ → ℝ) (G : ℝ → Cross 2) (D : Pair → Port 2)
    (U V : ℕ → Args → Port 2) (P : ℕ → Param → Args) (p : Param → Args) : Prop :=
  ImplicitConv ∞ atTop (base (curve G D 0)) 0
    (fun n => coords (G (j n)) (U n) (V n)) (limit G D) P p

private theorem solve (hj : SmallSpin j) (h : J.Join S j 0 D 0 E U V)
    (hd : Ready F D G) (he : ∀ y, (E y).2.1 = y.1) :
    ∃ P p, Solve j G D U V P p := by
  have c := coords_conv hj h hd.passes he (curve G D 0)
  exact ⟨_, _, c.implicit (by decide) (Prod.ext (sub_self _) (sub_self _)) (invertible hd)⟩

variable {P : ℕ → Param → Args} {p : Param → Args}

/-- At the limit the first parameter coordinates track the test curve
exactly: bindings `t` along it. -/
private theorem probe (h : Solve j G D U V P p) (hd : Ready F D G) :
    ∃ γ : ℝ → Pair, CAt ∞ γ 0 ∧ γ 0 = curve G D 0 ∧
      ∀ᶠ t in 𝓝 0, (D (p (base (γ t))).1).2.1 = t := by
  let y := fun t : ℝ => (t, (0 : ℝ))
  let γ := fun t => curve G D (y t)
  have hy : CAt ∞ y 0 := CAt.id.prodMk .const
  have hc : CAt ∞ γ 0 := cm hy (curve_sm hd)
  have hv : CAt ∞ (fun t => (base (γ t), y t, (0 : Pair))) 0 :=
    ((hc.prodMk .const).prodMk .const).prodMk (hy.prodMk .const)
  refine ⟨γ, hc, rfl, ?_⟩
  filter_upwards [(tends hv).eventually h.unique_limit] with t ht
  have he : p (base (γ t)) = (y t, 0) := (ht (Prod.ext (sub_self _) (sub_self _))).symm
  rw [he, hd.regular.binding]

/-- The limiting exit derivative -/
private theorem exit (h : Solve j G D U V P p) (he : F.Emit .future 0 E) :
    fderiv ℝ (fun z => E (p z).2) (base (curve G D 0)) (0, 1) ≠ 0 := by
  let b := base (curve G D 0)
  have e : (fun z => E (p z).2) =ᶠ[𝓝 b] (fun z => E (z.1.2.2, z.2)) :=
    h.limit.mono fun _ hz => congrArg E (sub_eq_zero.mp (congrArg Prod.snd hz))
  rw [e.fderiv_eq]
  have i := Dx.id b (0, 1)
  rw [(move (i.fst.snd.snd.prodMk i.snd) ((F.smooth he).differentiableAt (by decide))).eq]
  exact fun hz => one_ne_zero (congrArg Prod.snd (F.inj he (hz.trans (map_zero _).symm)))

/-! ### Assemble -/

private theorem makeChart (h : J.Join S j 0 D 0 E U V)
    (hd : Ready F D G) (he : F.Emit .future 0 E)
    (left : curve G D 0 ∈ C) (right : Center.back 2 (E 0).1 ∈ C)
    (s : Solve j G D U V P p) :
    Chart S C j G (curve G D 0)
      (fun n z => U n (P n z)) (fun n z => V n (P n z))
      (fun z => D (p z).1) (fun z => E (p z).2) := by
  have t := s.conv.tendsto_nhds
  rw [s.center] at t
  refine ⟨?_, ?_, ?_, ?_, ?_, by rw [s.center]; exact hd.passes, by rw [s.center]; rfl,
    left, by rw [s.center]; exact right, exit s he, probe s hd⟩
  · refine s.conv.post (q := fun y => D y.1) ?_
    rw [s.center]
    exact h.left
  · refine s.conv.post (q := fun y => E y.2) ?_
    rw [s.center]
    exact h.right
  · filter_upwards [t.eventually h.path.eventually, germs s.conv] with z pa c
    exact pa.comp (tendsto_const_nhds.prodMk_nhds (tends c))
      ((cont_ev c).mono fun _ hc => continuousAt_const.prodMk hc)
  · obtain ⟨b, hb⟩ := h.cost
    refine ⟨b, ?_⟩
    filter_upwards [germs s.conv, t.eventually (hb.and ((germs h.left).and (germs h.right)))]
      with z c ⟨hb, hU, hV⟩ v
    rw [(move (dx c v) (cdif hV)).eq, (move (dx c v) (cdif hU)).eq]
    exact hb _
  · filter_upwards [s.solves] with z hz
    have e := congrArg Prod.fst (sub_eq_zero.mp (congrArg Prod.snd hz))
    exact ⟨sub_eq_zero.mp (congrArg Prod.fst hz), e⟩

theorem chart {B : Loss.Hol.Dock} (hs : S.Good) (hj : SmallSpin j)
    (hb : S.Collinear B) (ctrl : Control S) (F : J.Fountain S j) (hc : IsCone C) :
    ∃ G x X Y D E, Chart S C j G x X Y D E := by
  obtain ⟨D, G, hd, hl⟩ := ready hs hb ctrl F hc
  obtain ⟨E', he', hr⟩ := regular hs hb F .future hc
  let E := fun y => Port.back 2 (E' y)
  have he : F.Emit .future 0 E := he'.beam
  have hr : Center.back 2 (E 0).1 ∈ C := (Center.back_back _).symm ▸ hr
  obtain ⟨U, V, h⟩ := F.join (f := D) hd.regular.beam he
  obtain ⟨_, _, s⟩ := solve hj h hd he'.binding
  exact ⟨_, _, _, _, _, _, makeChart h hd he hl hr s⟩

end

section

/-- Binding to match. -/
private def b (X : Param → Port 2) (z : Param) := (X z).2.1

/-- Gap. -/
private def g (G : Cross 2) (X : Param → Port 2) (z : Param) := gap G (X z) z.1.2.1

variable {S : Station} {C : Set Pair} {j : ℕ → ℝ} {G : ℝ → Cross 2} {x : Pair}
    {X Y : ℕ → Param → Port 2} {D E : Param → Port 2}

section
variable (h : Chart S C j G x X Y D E) (hj : SmallSpin j)
include h

private theorem conv_b : CConv ∞ atTop (base x) (fun n => b (X n)) (b D) :=
  h.inlet.snd.fst

include hj

private theorem conv_g : CConv ∞ atTop (base x)
    (fun n => g (G (j n)) (X n)) (g (G 0) D) := by
  have c : CAt ∞ (fun z : ℝ × Port 2 × ℝ => gap (G z.1) z.2.1 z.2.2)
      (0, D (base x), 0) :=
    gap_sm_of cAt_snd.fst
      (cm (cAt_fst.prodMk (req_sm cAt_snd.fst cAt_snd.snd)) h.passes.smooth)
  have i := cConv_id (k := ∞) (x := base x) (l := (atTop : Filter ℕ))
  exact ((cConv_const hj.tendsto).prodMk (h.inlet.prodMk i.fst.snd.fst)).comp_left c

private theorem tendsto_req :
    Tendsto (fun z => (j z.1, req (X z.1 z.2) z.2.1.2.1))
      (atTop ×ˢ 𝓝 (base x)) (𝓝 (0, req (D (base x)) 0)) := by
  have c : CAt ∞ (fun z : Port 2 × ℝ => req z.1 z.2) (D (base x), 0) :=
    req_sm cAt_fst cAt_snd
  have s := tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 (base x))
  have t := (tends c).comp (h.inlet.tendsto.prodMk_nhds s.fst_nhds.snd_nhds.fst_nhds)
  have d := (hj.tendsto.comp tendsto_fst).prodMk_nhds t
  exact d

end

/-! ### Tangent estimate -/

section
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : ℕ → Param → A} {f : Param → A}
    {H : ℕ → Param → B} {Z : ℕ → Param} {r : ℕ → ℝ}

private theorem small_move (hf : CConv ∞ atTop (base x) F f)
    (hz : Tendsto Z atTop (𝓝 (base x)))
    (ht : Tendsto (fun n => r n • da (F n) (Z n)) atTop (𝓝 0))
    {k : A → B} (hk : CAt ∞ k (f (base x)))
    (he : ∀ᶠ z in atTop ×ˢ 𝓝 (base x), H z.1 z.2 = k (F z.1 z.2)) :
    Tendsto (fun n => r n • da (H n) (Z n)) atTop (𝓝 0) := by
  have t := hf.tendsto_apply hz
  have dt := (hk.contDiffAt.continuousAt_fderiv (by decide)).tendsto.comp t
  have d := clm_limit dt ht
  rw [map_zero] at d
  refine d.congr' ?_
  filter_upwards [(tendsto_id.prodMk hz).eventually ((germs hf).and (lift_near he)),
    t.eventually hk.eventually] with n h hk
  have e := (move (dx h.1 (0, 1)) (cdif hk)).congr_of_eventuallyEq h.2
  rw [map_smul]
  exact congrArg (r n • ·) e.eq.symm

end

/-- The four items the inlet can be reconstructed from:
spin, crossed inputs, binding and gap. -/
private def record (j : ℝ) (B G : Param → ℝ) (z : Param) : ℝ × Port 2 × Pair :=
  (j, z.1, B z, G z)

private theorem small_record {B G : ℕ → Param → ℝ} {b g : Param → ℝ} {Z : ℕ → Param}
    (hb : CConv ∞ atTop (base x) B b) (hg : CConv ∞ atTop (base x) G g)
    (hz : Tendsto Z atTop (𝓝 (base x)))
    (fb : Flat j (fun n => da (B n) (Z n))) (fg : Flat j (fun n => da (G n) (Z n))) (N : ℕ) :
    Tendsto (fun n => (j n ^ N)⁻¹ • da (record (j n) (B n) (G n)) (Z n)) atTop (𝓝 0) := by
  have t := (tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds
    ((tendsto_const_nhds (x := (0 : Port 2))).prodMk_nhds ((fb N).prodMk_nhds (fg N)))
  refine t.congr' ?_
  filter_upwards [(tendsto_id.prodMk hz).eventually ((germs hb).and (germs hg))]
    with n h
  have e : Dx (Z n) (0, 1) (record (j n) (B n) (G n)) (0, 0, da (B n) (Z n), da (G n) (Z n)) :=
    (Dx.const _ _ (j n)).prodMk ((Dx.id _ _).fst.prodMk ((dx h.1 _).prodMk (dx h.2 _)))
  conv_rhs => rw [da, e.eq]
  simp only [Prod.smul_mk, smul_zero, smul_eq_mul, inv_mul_eq_div, zero_div]

private theorem decode (h : Chart S C j G x X Y D E) (hj : SmallSpin j) :
    ∃ k : ℝ × Port 2 × Pair → Port 2, CAt ∞ k (record 0 (b D) (g (G 0) D) (base x)) ∧
      ∀ᶠ z in atTop ×ˢ 𝓝 (base x),
        X z.1 z.2 = k (record (j z.1) (b (X z.1)) (g (G (j z.1)) (X z.1)) z.2) := by
  obtain ⟨P, hp, he, _⟩ := h.passes.reverse
  let u := record 0 (b D) (g (G 0) D) (base x)
  let w (z : ℝ × Port 2 × Pair) : Port 2 := (z.2.1.1, z.2.1.2.1, z.2.2.1)
  let k (z : ℝ × Port 2 × Pair) : Port 2 :=
    ((P z.1 (w z)).1, z.2.2.1, z.2.2.2 + (P z.1 (w z)).2.2)
  have hi := CAt.id (n := ∞) (x := u)
  have hw : CAt ∞ w u := hi.snd.fst.fst.prodMk (hi.snd.fst.snd.fst.prodMk hi.snd.snd.fst)
  have c : CAt ∞ (fun z => P z.1 (w z)) u :=
    cm (hi.fst.prodMk hw) hp.smooth (Prod.ext rfl (Prod.ext h.center.symm rfl))
  refine ⟨k, c.fst.prodMk (hi.snd.snd.fst.prodMk (hi.snd.snd.snd.add c.snd.snd)), ?_⟩
  filter_upwards [(tendsto_req h hj).eventually he, h.coords] with z hr hz
  have a := run_center hr
  have c := congrArg (fun y => y.2.2) (run hr)
  rw [hz.1] at a c
  have e {u v w : ℝ} (h : w = v) : u = u - v + w := by rw [h, sub_add_cancel]
  exact Prod.ext a.symm (Prod.ext rfl (e c))

private theorem not_flat (h : Chart S C j G x X Y D E) (hj : SmallSpin j) {Z : ℕ → Param}
    (hz : Tendsto Z atTop (𝓝 (base x)))
    (fb : Flat j (fun n => da (b (X n)) (Z n)))
    (fg : Flat j (fun n => da (g (G (j n)) (X n)) (Z n))) : False := by
  obtain ⟨k, hk, he⟩ := decode h hj
  obtain ⟨N, hN⟩ := h.cost
  have i := cConv_id (k := ∞) (x := base x) (l := (atTop : Filter ℕ))
  have c : CConv ∞ atTop (base x) (fun n => record (j n) (b (X n)) (g (G (j n)) (X n)))
      (record 0 (b D) (g (G 0) D)) :=
    (cConv_const hj.tendsto).prodMk (i.fst.prodMk ((conv_b h).prodMk (conv_g h hj)))
  have t := small_move (H := X) c hz (small_record (conv_b h) (conv_g h hj) hz fb fg N) hk he
  have y := (da_conv h.outlet).tendsto_apply hz
  suffices e : ‖da E (base x)‖ ≤ ‖(0 : Port 2)‖ by
    rw [norm_zero] at e
    exact h.tangent (norm_le_zero_iff.mp e)
  refine le_of_tendsto_of_tendsto y.norm t.norm ?_
  filter_upwards [(tendsto_id.prodMk hz).eventually hN] with n hn
  have pos := pow_pos (hj.pos n) N
  rw [norm_smul, norm_inv, Real.norm_of_nonneg pos.le, le_inv_mul_iff₀ pos]
  exact hn _

/-! ### Filling by solving the residual -/

/-- A path in crossed coordinates on an open set is a step when
bindings vanish. -/
private theorem step_of {j : ℝ} {z : Port 2} {U V : Port 2 → Port 2}
    (hu : CAt ∞ U z) (hv : CAt ∞ V z)
    (h : Path S j (𝓝 z) U V)
    (he : ∀ᶠ w in 𝓝 z, (U w).1 = w.1 ∧ (U w).2.1 = w.2.1 ∧ (V w).2.1 = w.2.2)
    (hz : z.2 = 0) :
    S.Step j z.1 (V z).1 := by
  obtain ⟨x, rfl⟩ : ∃ x, z = (x, 0) := ⟨_, Prod.ext rfl hz⟩
  refine ⟨_, ⟨one_ne_zero, (hv.fst.prodMk (hu.snd.snd.prodMk hv.snd.snd)).ev, ?_⟩, rfl⟩
  simp only [portScale_one]
  exact h.congr_ports
    (he.mono fun _ h => Prod.ext h.1.symm (Prod.ext h.2.1.symm rfl))
    (he.mono fun _ h => Prod.ext rfl (Prod.ext h.2.2.symm rfl))

private theorem solved_step {j : ℝ} {G : Cross 2} {X Y : Param → Port 2} {z : Param} {η : Pair}
    (hs : S.Good) (hx : CAt ∞ X z) (hy : CAt ∞ Y z)
    (hp : Path S j (𝓝 z) X Y)
    (hg : S.Passes j G (𝓝 (req (X z) z.1.2.1)))
    (hm : Wind.IsMesh η)
    (he : ∀ᶠ w in 𝓝 z,
      ((outer G (X w) w.1.2.1).1 = w.1.1 ∧ (Y w).2.1 = w.1.2.2) ∧
      Wind.Safe S.par η (g G X w))
    (hz : z.1.2 = 0)
    (sol : Solves (R.residual S.par η (b X) (g G X)) z) :
    S.Step j z.1.1 (Y z).1 := by
  rcases z with ⟨w, v⟩
  obtain ⟨a, h0, ha⟩ := sol
  change a w = v at h0
  subst v
  let z := fun t => (t, a t)
  have cz : CAt ∞ z w := CAt.id.prodMk (ha.mono fun _ h => h.1)
  have cx := cm cz hx
  have p := path hg cx cAt_snd.fst
  have t := tends cz
  have q := hp.comp t (cont_ev cz)
  refine step_of (outer_sm (sm hg) cx cAt_snd.fst) (cm cz hy) (p.join q hs.seam ?_) ?_ hz
  · filter_upwards [ha, t.eventually he] with _ ha he
    exact connects ⟨sub_eq_zero.mp ha.2, he.2⟩ hm
  · exact (t.eventually he).mono fun _ h => ⟨h.1.1, rfl, h.1.2⟩

private theorem steps (h : Chart S C j G x X Y D E) (hs : S.Good) (hj : SmallSpin j)
    {η : ℕ → Pair} (ht : Tendsto η atTop (𝓝 0)) (hm : ∀ᶠ n in atTop, Wind.IsMesh (η n)) :
    ∀ᶠ z in atTop ×ˢ 𝓝 (base x), z.2.1.2 = 0 →
      Solves (R.residual S.par (η z.1) (b (X z.1)) (g (G (j z.1)) (X z.1))) z.2 →
      S.Step (j z.1) z.2.1.1 (Y z.1 z.2).1 := by
  have hw := (hs.par_pos.safe_zero _).eventually tendsto_const_nhds (ht.comp tendsto_fst)
    (conv_g h hj).tendsto
  filter_upwards [germs h.inlet, germs h.outlet, h.path,
    (tendsto_req h hj).eventually h.passes.eventually,
    tendsto_fst.eventually hm, lift_near (h.coords.and hw)] with _ hx hy hp hg hm he
  exact solved_step hs hx hy hp hg.passes hm he

/-! ### Hitting targets -/

private theorem spanning (hs : S.Good) (hj : SmallSpin j)
    (charts : ∀ C, IsCone C → ∃ G x X Y D E, Chart S C j G x X Y D E) : Spans S j := by
  intro C hc P Q hP hQ bad
  obtain ⟨G, x, X, Y, D, E, h⟩ := charts C hc
  let T (n : ℕ) (z : Port 2) := P n z.1 ∧ z.2 = 0
  have miss (η : ℕ → Pair) (ht : Tendsto η atTop (𝓝 0))
      (hm : ∀ᶠ n in atTop, Wind.IsMesh (η n)) :
      ∀ᶠ z in atTop ×ˢ 𝓝 (base x), T z.1 z.2.1 →
        ¬ Solves (R.residual S.par (η z.1) (b (X z.1)) (g (G (j z.1)) (X z.1))) z.2 := by
    have t := (h.outlet.fst.clm (Center.back 2)).tendsto_nhds
    filter_upwards [steps h hs hj ht hm, t.eventually (hQ _ h.right), tendsto_fst.eventually bad]
      with _ s q bad target sol
    exact bad ⟨_, _, target.1, s target.2 sol, q⟩
  obtain ⟨γ, c, h0, hγ⟩ := h.transversal
  have dense (N : ℕ) : ∀ᶠ z in atTop ×ˢ 𝓝 0,
      ∃ y, T z.1 y ∧ dist y (γ z.2, 0) < j z.1 ^ N := by
    filter_upwards [(tendsto_fst.prodMk ((tends' c h0).comp tendsto_snd)).eventually
      (hP x h.left N)] with z hp
    obtain ⟨y, hy, d⟩ := hp
    refine ⟨(y, 0), ⟨hy, rfl⟩, ?_⟩
    rwa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
  obtain ⟨_, hz, fb, fg⟩ := schur (x := ((x, 0) : Port 2))
    hs.par_pos ⟨hj.tendsto, .of_forall hj.pos⟩ (conv_b h) (conv_g h hj) miss
    (c.prodMk .const) (Prod.ext h0 rfl) hγ dense
  exact not_flat h hj (hz.prodMk_nhds tendsto_const_nhds) fb fg

end

public theorem bridge {S : Station} {j : ℕ → ℝ} {B : Loss.Hol.Dock}
    (hs : S.Good) (hj : SmallSpin j)
    (hb : S.Collinear B) (ctrl : Control S) (F : J.Fountain S j) :
    S.Relay j := by
  refine finish hs hj ctrl.net fun _ t =>
    spanning hs ⟨hj.tendsto.comp t, fun _ => hj.pos _⟩ ?_
  intro C hc
  obtain ⟨_, _, _, _, _, _, h⟩ := chart hs hj hb ctrl F hc
  exact ⟨_, _, _, _, _, _, h.reindex t⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.R.Relay
