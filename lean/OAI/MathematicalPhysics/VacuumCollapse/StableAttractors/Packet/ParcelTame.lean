module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelModes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelSampling -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelRolling

-- internal

/-!
# Tame multiplication

Multiplication by coordinates and by slowly varying coefficients.

* For coordinate multiplication, only the narrow condition is tricky.
  Taper the coordinate at radius K^p; its spectrum is concentrated
  near zero by spectral decay. Use convolution and stability of tuning.
* Then allow coefficients that vary slowly (derivative cap K^-δ):
  for narrowness, approximate by Taylor polynomials.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Set Filter Topology
open scoped Est

open Ep (K H)

variable [Epoch] [Ladder]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {p : ℋ Parcel} {A B c t : ℋ ℝ} {δ : ℝ}
open PO -- internal

open Gauge Parcel Net
section

variable {f : ℋ (X 3 → E)}

-- begin internal

/-- Taper coordinate at a huge radius to apply spectral decay. -/
private theorem taper (hp : Shape p) (i : Fin 3) :
    ∃ v : ℋ (X 3 → ℂ), (∀ y : ℋ (X 3), K.g.Sym ⊤ v y (fun _ => K.val ^ (-Ep.p))
      (K.val ^ Ep.p)) ∧ Focus v 0 ∧ Ev (∀ y ∈ p.box, v y = y i) := by
  let r : ℋ ℝ := K.val ^ Ep.p
  have hr : Ev (0 < r) := Ev.all (Real.rpow_pos_of_pos K.pos _)
  let v : ℋ (X 3 → ℂ) := fun y => ((cubeBell r y * y i : ℝ) : ℂ)
  have hoff (y : ℋ (X 3)) (hy : Ev (r < ‖y‖)) : Ev (v =ᶠ[𝓝 y] 0) := by
    evt [hr, hy]
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hy)] with z hz
    simp [v, cube_zero hr hz]
  refine ⟨v, fun y => ?_, fun y hy => ?_, Ev.forall_iff.mpr (fun y => Ev.imp_iff.mpr fun hy => ?_)⟩
  · by_cases h : Ev (‖y‖ ≤ r)
    · have hx : K.g.Sym ⊤ (fun x => x i) y (fun _ => K.val ^ (-Ep.p)) r :=
        (drift_coord i (by dust +zeta [])).sym
          (by dust [h, show Ev (‖y i‖ ≤ ‖y‖) from Ev.all (norm_le_pi_norm _ _)])
      exact (((cube (r := r) (by intro; dust +zeta [])).mul hx).clm Complex.ofRealCLM).mono
        (by dust +zeta [])
    · exact Sym.zero.congr (hoff _ (by evt [Ev.not_iff.mpr h] with h; exact lt_of_not_ge h))
  · have h : Ev (r < ‖y‖) := by
      dust +zeta [hy, show Ev (‖y 0‖ ≤ ‖y‖) from Ev.all (norm_le_pi_norm _ _)]
    evt [hoff _ h] with he; exact he.eq_of_nhds
  · have hp' : Ev (0 < 0.99 * r) := by evt [hr]; positivity
    have h : Ev (‖y‖ ≤ 0.99 * r) := by dust +zeta [hp', hp.box_size hy]
    evt [hr, h]; simp [v, cube_one hr h]

omit [Ladder] in
private theorem ft_mul [Cur] (v : X 3 → ℂ) (f : X 3 → E) (k : Key) :
    ft (fun y => v y • f y) k = ∑ l ∈ keys, ft v (k-l) • ft f l := by
  let g (l : Key) (y : X 3) := plane l y • v y • ft f l
  have he (j : Key) (hj : j ∈ keys) :
      v (loc j) • f (loc j) = (∑ l ∈ keys, g l) (loc j) := by
    calc
      _ = v (loc j) • synth (ft f) (loc j) := by rw [synth_ft f hj]
      _ = _ := by
        rw [synth, Finset.sum_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl (fun l _ => smul_comm _ _ _)
  calc
    _ = ft (∑ l ∈ keys, g l) k := by
      unfold ft
      congr 1
      exact Finset.sum_congr rfl fun j hj => by dsimp only; rw [he j hj]
    _ = ∑ l ∈ keys, ft (g l) k := map_sum (four k) g keys
    _ = _ := Finset.sum_congr rfl fun l _ =>
      (ft_plane (fun y => v y • ft f l) l k).trans
        (ft_map (ContinuousLinearMap.toSpanSingleton ℂ (ft f l)) v _)

-- end internal

/-- Multiplication by a coordinate. -/
theorem Packed.coord (hf : Packed p f A) (hp : Shape p) (i : Fin 3) :
    Packed p (fun x => x i • f x) A := /-impl-/ by
  have he : Envelope p (fun y => y i • f y) A := by
    refine (hf.envelope.smul (B := 1) (fun y hy => ?_)).mono (by dust [])
    exact (drift_coord i (by dust [hp.caps_lo i])).sym
      (by dust [hp.box_size hy, show Ev (‖y i‖ ≤ ‖y‖) from Ev.all (norm_le_pi_norm _ _)])
  obtain ⟨v, hv, hfocus, ht⟩ := taper hp i
  refine he.packed fun k hk hn => ?_
  by_contra hd
  have hlow := he.hear_freq hp hk hd
  have heq : Ev (p.hear (fun y => y i • f y) k =
      ∑ l ∈ keys, ft v (k-l) • p.hear f l) := by
    evt [ht, hp.cage_box, hp.cut_off] with ht hs ho
    unfold Parcel.hear
    rw [← ft_mul]
    congr 1
    ext y
    rw [sealAt, sealAt]
    by_cases hy : y ∈ p.cage
    · rw [ht y (interior_subset (hs hy))]
      exact smul_comm _ (y i) _
    · rw [(ho y hy).eq_of_nhds, Pi.zero_apply, zero_smul, zero_smul, smul_zero]
  apply hd
  refine (Dust.sum keys_modt (f := fun l => ft v (k-l) • p.hear f l) ?_).congr
    (by evt [heq]; exact heq.symm)
  intro l hl
  have hvd := dom_ft (fun j _ => (hv (loc j)).val) (k-l)
  by_cases ht' : Dust (p.hear f l) A
  · dust [hvd, ht']
  obtain ⟨htun, hfreq, _⟩ := hf.hear_tuned hp hl ht'
  have hm : Ev (k-l ∈ keys) := key_of_eta (by
    simp only [eta_sub]
    dust [hfreq, hlow, hp.tone_hi])
  have hg : ¬ K.g.Dom (eta (k-l) 0) (K.val ^ (-Ep.p)) := by
    intro hg; apply hn; apply htun.move
    simp only [eta_sub, Pi.sub_apply] at hg
    dust [hg, hp.tone_lo]
  dust +defeq [ft_decay hv hfocus hm hg, hp.hear_dom (fun _ => hf.val) l]

omit [Ladder] in
theorem Packed.fsum {I : Type} {s : Finset I} {v : ℋ (I → X 3 → E)}
    (h : ∀ i ∈ s, Packed p (v i) A) : Packed p (fun y => ∑ i ∈ s, v i y) A := /-impl-/ by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Packed.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Packed.monomial (hf : Packed p f A) (hp : Shape p)
    {I : Type} (s : Finset I) (a : I → Fin 3) :
    Packed p (fun y => (∏ i ∈ s, y (a i)) • f y) A := /-impl-/ by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hf
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi, mul_smul] using ih.coord hp (a i)

-- begin internal

private theorem taylor_mul (hf : Packed p f A) (hp : Shape p)
    {L : ℋ (X 3 → E →L[ℂ] F)}
    (h : K.g.Sym ⊤ L 0 (fun _ => 1) B) (n : ℕ) :
    Packed p (fun y => radPoly n L 0 y (f y)) (B*A) := by
  let : NormedSpace ℝ (E →L[ℂ] F) := inferInstance -- cache
  simp only [radPoly, sum_apply, smul_apply]
  apply Packed.fsum
  intro j _
  refine (Packed.real_smul (A := B*A) ?_ (B := 1) (by dust [])).mono (by dust [])
  let v : ℋ ((Fin j → Fin 3) → X 3 → F) := fun a y =>
    (∏ l, y (a l)) • pds (List.ofFn a) L 0 (f y)
  refine (Packed.fsum (s := Finset.univ) (v := v) ?_).congr hp ?_
  · intro a _
    refine (hf.clm ?_).monomial hp Finset.univ a
    simpa only [List.map_const', List.prod_replicate, one_pow, mul_one] using
      h.bound (List.ofFn a) le_top
  · evt [h.uc j le_top] with hu
    intro y _
    filter_upwards with z
    rw [iter_expansion hu, sum_apply]
    simp only [v, smul_apply, Axes.coord_pi]

-- end internal

omit [Epoch] [Ladder] in
theorem Parcel.box_convex (p : Parcel) : Convex ℝ p.box := /-impl-/ by
  simpa [box, Metric.closedBall] using convex_closedBall (0 : X 3) (4*p.width)

theorem Shape.zero_box (hp : Shape p) : Ev (0 ∈ p.box) := /-impl-/ by
  evt [hp.wide_pos] with hw
  change ‖(0 : X 3)‖ ≤ _
  rw [norm_zero]; positivity

/-- Multiplication by a slowly varying coefficient. -/
theorem Packed.tame (hf : Packed p f A) (hp : Shape p)
    {L : ℋ (X 3 → E →L[ℂ] F)} (hδ : 0 < δ)
    (h : ∀ x : ℋ (X 3), Ev (x ∈ p.box) →
      K.g.Sym ⊤ L x (fun _ => K.val ^ (-δ)) B) :
    Packed p (fun x => L x (f x)) (B * A) := /-impl-/ by
  let : NormedSpace ℝ (E →L[ℂ] F) := inferInstance -- cache
  have he : Envelope p (fun y => L y (f y)) (B*A) :=
    hf.envelope.clm (fun x hx => (h x hx).cost (fun i => by dust [hp.caps_lo i, hδ]))
  refine he.packed (fun k hk ht r => ?_)
  obtain ⟨n, hn⟩ := exists_nat_gt (-r / δ)
  let g : ℋ (X 3 → F) := fun y => radPoly n L 0 y (f y)
  have hg : Packed p g (B*A) := taylor_mul hf hp
    ((h 0 hp.zero_box).cost (fun _ => by dust [hδ])) _
  have herr (y : ℋ (X 3)) (hy : Ev (y ∈ p.box)) :
      K.g.Dom (L y (f y) - g y) (B*A*K.val ^ r) := by
    have hd : K.g.Dom (L y - radPoly n L 0 y) (B * (K.val ^ (-δ))^n) := by
      refine (TopBound.taylor (x := 0) (v := y) (n := n)
        (fun t ht => ((h _ ?_).lower le_top).topBound) ?_).congr ?_
      · evt [hp.zero_box, hy, ht] with h0 hy ht
        simpa using p.box_convex.add_smul_sub_mem h0 hy ht
      · intro i
        simp only [Axes.coord_pi]
        dust [hp.box_size hy, show Ev (‖y i‖ ≤ ‖y‖) from Ev.all (norm_le_pi_norm _ _)]
      · evt []; rw [zero_add]
    exact (dom_eval hd (hf.val hy)).trans (by dust [(div_lt_iff₀ hδ).mp hn])
  dust [hp.hear_sub (f := fun x => L x (f x)) (g := g) herr k, hg.narrow k hk ht]

end

variable {f : ℋ (X 4 → E)}

theorem Roll.coord (hf : Roll p f t c A) (hp : Shape p) (i : Fin 3) :
    Roll p (fun x => x i.succ • f x) t c A := /-impl-/ by
  refine hf.space_smul hp (a := fun y => y i) (fun x _ n _ => ?_) (fun h => h.coord hp i)
  evt []; est

/-- Multiplication by a coefficient slowly varying spatially. -/
theorem Roll.tame (hf : Roll p f t c A) (hp : Shape p)
    {L : ℋ (X 4 → E →L[ℂ] F)} (hδ : 0 < δ)
    (h : ∀ x : ℋ (X 3), Ev (x ∈ p.box) →
      K.g.Sym ⊤ L (X.cons t x) (X.cons c fun _ => K.val ^ (-δ)) B) :
    Roll p (fun x => L x (f x)) t c (B * A) := /-impl-/ by
  let : NormedSpace ℝ (E →L[ℂ] F) := inferInstance -- cache
  refine hf.multiplier hp (fun x hx => (h x hx).uc) ?_
  intro j D u hu
  refine hu.tame hp (L := fun y => pds (List.replicate j ()) (fun r => L (X.cons r y)) t)
    hδ (fun x hx => ?_)
  have hd := sym_slice ((h x hx).pds (l := ⊤) (List.replicate j 0) le_top)
  simp only [List.map_replicate, List.prod_replicate, X.cons_zero] at hd
  refine hd.congr ?_
  evt [(h x hx).uc j le_top] with h
  filter_upwards [(near_space t x).eventually h.ev_nat] with y hy using Tjet_eq hy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
