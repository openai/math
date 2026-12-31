module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Loc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroMoser

/-!
# Asymptotic estimates on the cylinder

`Ultra.GBound.loc_*` work similarly to `tor_*` in `Micro.Moser`.
In particular we transfer the Sobolev bilinear and Moser estimates of the latter
to their uniformly local versions. Also includes some standard estimates
(`bilin_loc_bound` and `comp_loc_bound`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section
open scoped FilterAll

open Filter Set Ultra Cyl Micro
open scoped ContDiff Topology FastInstances FastInstances.Normed
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

local notation:max "H[" s "]" => loc (sob s)

variable {n k : ℕ} {r s t : ℝ}
variable {R : Hy ℝ → Hy ℝ → Prop} {B : Budget} {A D : Hy ℝ}

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {w w' : Hy (Wt (Λ n))} {f : Hy (V n → E)}

theorem Cyl.loc_evValid (w : Hy (Wt (Λ n))) : EvValid (loc (E := E) w) :=
  Ev.of_forall (loc_valid _)

theorem Cyl.cdGauge_evValid (k : ℕ) : EvValid (cdGauge (E := E) (n := n) k) :=
  (cdGauge_valid _).evValid

/-! ## Elementary estimates -/

namespace Ultra.GBound

theorem loc_wmono (h : GBound R (loc w) f A) (hw : Ev (w' ≤ w)) :
    GBound R (loc w') f A :=
  h.map (filter_all _ => fun _ hf => LocBall.wmono hf ¡hw)

theorem loc_of_le (h : GBound R H[s] f A) (ht : t ≤ s) :
    GBound R H[t] f A :=
  h.map (.of_forall fun _ hf => LocBall.of_le hf ht)

theorem loc_recenter (h : GBound R (loc w) f A) (j : Hy ℤ) :
    GBound R (loc w) (recenter j f) A :=
  h.map (.of_forall fun _ hf => LocBall.recenter hf _)

theorem loc_at_zero (h : GBound R (loc w) f A) : Ev (f 0 = 0) :=
  h.mem.mono fun ⟨_, hf⟩ => hf.at_zero

theorem loc_spot (h : GBound R (loc w) f A) (j : Hy ℤ) :
    GBound R (torGauge w) (spot j f) A :=
  h.map (.of_forall fun _ hf => hf.bound _)

theorem loc_isCd [FiniteDimensional ℝ E] (h : GBound R H[s] f A)
    (hs : (k : ℝ) + n / 2 < s) : Ev (IsCd k f) :=
  h.mem.mono fun ⟨_, hf⟩ => LocBall.isCd_of_lt hf hs

variable [hR : GRel R B]
include hR

theorem loc_of_spot (h0 : Ev (f 0 = 0))
    (hf : ∀ j : Hy ℤ, GBound R (torGauge w) (spot j f) A) :
    GBound R (loc w) f A :=
  let ⟨_, ht, _, hb⟩ := (torGauge_evValid w).uniform_const (fun _ => True)
    (fun j => spot j f) A (fun j _ => hf j)
  ⟨_, filter_all _ => ⟨¡h0, fun j => (¡hb) j trivial⟩, ht⟩

theorem loc_interp {s t : Hy ℝ} (h : GBound R H[s] f A) (h' : f ≲g[B, H[t]] D)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    GBound R H[(1 - θ) * s + θ * t] f (|A| ^ (1 - θ) * |D| ^ θ) :=
  loc_of_spot h.loc_at_zero fun j => (h.loc_spot j).tor_interp (h'.loc_spot j) hθ

theorem map_mul_factor {X Y : Hy (Type*)} {p : [UIdx] → Gauge X} {q : [UIdx] → Gauge Y}
    {x : [UIdx] → X} {y : [UIdx] → Y}
    (hx : GBound R p x A) {c : Hy ℝ} (hc : c ≲[B] D)
    (h : Ev (∀ r, p x r → q y (c * r))) :
    GBound R q y (D * A) :=
  let ⟨_, hx, hr⟩ := hx
  ⟨_, filter_all _ => (¡h) _ ¡hx, GRel.mul_right hc hr⟩

theorem map_const_factor {X Y : Hy (Type*)} {p : [UIdx] → Gauge X} {q : [UIdx] → Gauge Y}
    {x : [UIdx] → X} {y : [UIdx] → Y}
    (hx : GBound R p x A) (c : ℝ) (h : Ev (∀ r, p x r → q y (c * r))) :
    GBound R q y A := by
  simpa only [one_mul] using hx.map_mul_factor (B.of_bound (.const c)) h

-- Avoid costly unfolding in failed definitional equality attempts.

attribute [local irreducible] GBound

theorem cd_loc (h : GBound R (cdGauge k) f A) :
    GBound R H[k] f A :=
  let ⟨C, _, hb⟩ := cd_loc_bound (E := E) (n := n) k
  h.map_const_factor C (.of_forall fun _ => hb)

theorem loc_cd [FiniteDimensional ℝ E] (h : GBound R H[s] f A)
    (hs : (k : ℝ) + n / 2 < s) : GBound R (cdGauge k) f A :=
  let ⟨C, _, hb⟩ := loc_cd_bound (E := E) hs
  h.map_const_factor C (.of_forall fun _ => hb)

theorem loc_eval [FiniteDimensional ℝ E] (h : GBound R H[s] f A)
    (hs : (n : ℝ) / 2 < s) (x : Hy (V n)) : R ‖f x‖ A :=
  gbound_ofNorm_iff.mp ((h.loc_cd (k := 0) (by simpa using hs)).map
    (.of_forall fun _ hf => CdBall.eval hf _))

theorem loc_clm_mul (h : GBound R (loc w) f A) {L : Hy (E →L[ℝ] F)} (hL : ‖L‖ ≲[B] D) :
    GBound R (loc w) (fun x => L (f x)) (D * A) :=
  h.map_mul_factor hL (.of_forall fun _ hf => LocBall.clm hf _)

theorem loc_clm (h : GBound R (loc w) f A) (L : E →L[ℝ] F) :
    GBound R (loc w) (fun x => L (f x)) A :=
  h.map_const_factor ‖L‖ (.of_forall fun _ hf => LocBall.clm hf _)

theorem loc_prod {g : Hy (V n → F)} (hf : GBound R (loc w) f A)
    (hg : GBound R (loc w) g A) :
    GBound R (loc w) (fun x => (f x, g x)) A :=
  ((loc_evValid _).add (hf.loc_clm (.inl ℝ E F)) (hg.loc_clm (.inr ℝ E F))).congr
    (.of_forall (funext fun _ => Prod.ext (add_zero _) (zero_add _)))

theorem loc_pi {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    {u : Hy (V n → (i : ι) → G i)}
    (h : ∀ i, GBound R (loc w) (fun x => u x i) A) :
    GBound R (loc w) u A := by
  classical
  refine ((loc_evValid _).sum (t := Finset.univ) (fun i _ =>
    (h i).loc_clm (.single ℝ G i))).congr (.of_forall ?_)
  intro _
  funext x
  rw [Finset.sum_apply]
  exact Finset.univ_sum_single _

end Ultra.GBound
end

/-! ## Linear estimates -/

variable [DilationAPI]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (V n → E)}
attribute [local irreducible] GBound

namespace Ultra.GBound

variable {η : V n → ℝ}
variable [hR : GRel R B]
include hR

theorem loc_look (h : GBound R H[s] f A) (hη : Mask η) (j : Hy ℤ) :
    GBound R (torGauge (sob s)) (look j η f) A :=
  let ⟨C, _, hb⟩ := look_loc_bound (E := E) hη s
  h.map_const_factor C (.of_forall fun _ hf => hb hf _)

theorem loc_patch (h : GBound R (torGauge (sob s)) f A) (hη : Mask η) (j : Hy ℤ) :
    GBound R H[s] (patch j η f) A :=
  let ⟨C, _, hb⟩ := patch_loc_bound (E := E) hη s
  h.map_const_factor C (.of_forall fun _ hf => hb hf _)

theorem loc_dilate (h : GBound R H[s] f A) {a : Hy ℝ} (ha : Ev (0 < a)) :
    GBound R H[s] (fun x => f (a • x)) A :=
  let ⟨C, _, hb⟩ := dilate_loc_bound (E := E) (n := n) s
  h.map_const_factor C (filter_all _ => fun _ hf => hb hf ¡ha)

theorem loc_rpd (h : GBound R H[s] f A) (hc : Ev (IsCd 1 f)) (i : Fin n) :
    GBound R H[s-1] (rpd i f) A :=
  let ⟨C, _, hb⟩ := rpd_loc_bound (E := E) (n := n) s
  h.map_const_factor C (filter_all _ => fun _ hf => hb ¡hc hf i)

theorem loc_of_rpd (h : GBound R H[s] f A) (hc : Ev (IsCd 1 f))
    (hp : ∀ i, GBound R H[s] (rpd i f) A) : GBound R H[s+1] f A :=
  let ⟨C, _, hb⟩ := of_rpd_bound (E := E) (n := n) s
  (h.loc_prod (loc_pi (u := fun x i => rpd i f x) hp)).map_const_factor C
    (filter_all _ => fun _ hf => hb ¡hc (loc_prod_exact.mp hf).1 (loc_prod_exact.mp hf).2.apply)

variable [FiniteDimensional ℝ E] {N : Hy ℝ}

omit [DilationAPI] hR in
private theorem const_fac (c : ℝ) {z : Hy ℝ} : c * z ≲[B] z := by
  simpa only [one_mul] using B.of_bound ((Bound.const c).mul (.refl z))

theorem loc_trim (h : GBound R H[s] f A) (hN : Ev (0 < N)) (ht : s ≤ t) :
    GBound R H[t] (trimLoc N f) (N ^ (t - s) * A) := by
  obtain ⟨C, _, hb⟩ := trimLoc_bound (E := E) (n := n) t
  refine h.map_mul_factor (const_fac C) ?_
  filter_upwards [hN] with _ hN r hf
  rw [mul_assoc]
  exact (hb hN hf).1 ht

theorem loc_sub_trim (h : GBound R H[s] f A) (hN : Ev (0 < N)) (ht : t ≤ s) :
    GBound R H[t] (f - trimLoc N f) (N ^ (t - s) * A) := by
  obtain ⟨C, _, hb⟩ := trimLoc_bound (E := E) (n := n) t
  refine h.map_mul_factor (const_fac C) ?_
  filter_upwards [hN] with _ hN r hf
  rw [mul_assoc]
  exact (hb hN hf).2 ht

end Ultra.GBound

/-! ## Bilinear estimates -/

variable {F G : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [DilationAPI] in
theorem Cyl.look_bilin {η θ : V n → ℝ} (he : ∀ᶠ x in 𝓝ˢ (tsupport η), θ x = 1)
    (L : E →L[ℝ] F →L[ℝ] G) (f : V n → E) (g : V n → F) (j : ℤ) :
    look j η (fun x => L (f x) (g x)) = fun x => L (look j η f x) (look j θ g x) := by
  funext x
  rw [look_apply, look_apply, look_apply, map_smul L, smul_apply]
  by_cases hx : η (wrap x) = 0
  · rw [hx, zero_smul, zero_smul]
  · have h : θ (wrap x) = 1 := subset_of_mem_nhdsSet he (subset_tsupport _ hx)
    rw [h, one_smul]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

namespace Ultra.GBound

variable [TorBoxAPI] {g : Hy (V n → F)}
variable [hR : GRel R B]
include hR

theorem loc_bilin {u : ℝ} (hf : GBound R H[s] f A) (hg : g ≲g[B, H[t]] D)
    (L : E →L[ℝ] F →L[ℝ] G) (h : SobProd n s t u) :
    GBound R H[u] (fun x => L (f x) (g x)) (A * D) := by
  obtain ⟨θ, hθ, he⟩ := (mask_spotIn (n := n)).enlarge
  refine loc_of_spot (hg.loc_at_zero.mono (by intro _ h; rw [h, map_zero])) fun j => ?_
  simp only [spot, look_bilin he]
  exact (hf.loc_spot j).tor_bilin (hg.loc_look hθ j) L h

theorem loc_bilin_tame {a d C : Hy ℝ}
    (hf : GBound R H[r] f a) (hf' : GBound R H[s] f A)
    (hg : g ≲g[B, H[r]] d) (hg' : g ≲g[B, H[s]] D)
    (L : E →L[ℝ] F →L[ℝ] G) (hr : (n : ℝ) / 2 < r) (hs : r ≤ s)
    (h : A * d ≲[B] C) (h' : a * D ≲[B] C) :
    GBound R H[s] (fun x => L (f x) (g x)) C := by
  obtain ⟨θ, hθ, he⟩ := (mask_spotIn (n := n)).enlarge
  refine loc_of_spot (hg.loc_at_zero.mono (by intro _ h; rw [h, map_zero])) fun j => ?_
  simp only [spot, look_bilin he]
  exact (hf.loc_spot j).tor_bilin_tame (hf'.loc_spot j) (hg.loc_look hθ j)
    (hg'.loc_look hθ j) L hr hs h h'

end Ultra.GBound

/-! ## Composition -/

namespace Ultra.GBound

variable [MoserAPI]

theorem loc_comp {G : Hy (E → F)}
    (hf : f ≲g[B, H[r]] 1) (hf' : f ≲g[B, H[s]] A)
    (hr : 1 + (n : ℝ) / 2 < r) (hs : r ≤ s) (hA : 1 ≲[B] A)
    (hG : ∀ v : Hy E, ‖v‖ ≲[B] 1 → JetAt B ⌈s⌉₊ 1 G v) :
    puncture (fun x => G (f x)) ≲g[B, H[s]] A := by
  have hm := mask_spotIn (n := n)
  obtain ⟨θ, hθ, he⟩ := hm.enlarge
  obtain ⟨C, _, hb⟩ := (hm.portal zero_lt_one le_rfl).fixed_coarse (E := F) s
  refine loc_of_spot (.of_forall (puncture_at_zero _)) fun j => ?_
  have hh := (hf.loc_look hθ j).tor_comp (hf'.loc_look hθ j) hr hs hA
    (TorGrowth.autonomous _ hG)
  have hh' : cutScale 1 spotIn (fun x => G (look j θ f x)) ≲g[B, torGauge (sob s)] A :=
    hh.map_const_factor C (.of_forall fun _ => hb)
  refine hh'.congr (.of_forall ?_)
  intro _
  funext x
  rw [cutScale_apply, one_smul, spot, look_apply _ spotIn]
  by_cases hx : spotIn (wrap x) = 0
  · rw [hx, zero_smul, zero_smul]
  have hs' := subset_tsupport _ hx
  have h : θ (wrap x) = 1 := subset_of_mem_nhdsSet he hs'
  rw [look_eq _ _ _ ((hm.region hs').2.trans (by norm_num)), h, one_smul, puncture_eq]
  exact smul_ne_zero (by positivity) (hm.region hs').1

theorem loc_comp_compact {G : E → F} {K : Set E}
    (hf : f ≲g[B, H[r]] 1) (hf' : f ≲g[B, H[s]] A)
    (hr : 1 + (n : ℝ) / 2 < r) (hs : r ≤ s) (hA : 1 ≲[B] A)
    (hK : IsCompact K) (hG : ∀ v ∈ K, ContDiffAt ℝ ⌈s⌉₊ G v)
    (hmem : Ev (∀ x, x ≠ 0 → f x ∈ K)) :
    puncture (fun x => G (f x)) ≲g[B, H[s]] A := by
  obtain ⟨G', hp, hc, hb, he⟩ := exists_tor_extend (G := fun z : V n × E => G z.2)
    (fun _ _ _ => rfl) hK (fun x v hv => (hG v hv).comp (x, v) contDiffAt_snd)
  refine (hf.loc_comp hf' hr hs hA ((TorGrowth.of_bounded _ hp hc hb).vertical 0)).congr ?_
  filter_upwards [hmem] with _ hm
  funext x
  by_cases hx : x = 0
  · rw [hx, puncture_at_zero, puncture_at_zero]
  · rw [puncture_eq _ hx, puncture_eq _ hx]
    exact (he 0 _ (hm x hx)).self_of_nhds

end Ultra.GBound

/-! ## Standard estimates -/

omit [DilationAPI] in
theorem Gauge.Valid.extract_bound {ι X : Type*} [Nonempty ι]
    [AddCommGroup X] [Module ℝ X] {p : Gauge X}
    (hp : p.Valid) (s : ι → Prop) (x : ι → X) (r : ι → ℝ)
    (h : ∀ i : Hy ι, Ev (s i) → x i ≲g[p] r i) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, s i → p (x i) (C * |r i|) := by
  obtain ⟨_, _, hc, hb⟩ := hp.evValid.uniform s x r h
  obtain ⟨_, hc', hb'⟩ := (hc.and hb).exists
  exact ⟨_, hc', hb'⟩

namespace Cyl

theorem bilin_loc_bound [TorBoxAPI] {u : ℝ} (L : E →L[ℝ] F →L[ℝ] G)
    (h : SobProd n s t u) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b} {f : V n → E} {g : V n → F},
      LocBall (sob s) f a → LocBall (sob t) g b →
      LocBall (sob u) (fun x => L (f x) (g x)) (C * (a * b)) := by
  obtain ⟨C, hc, hb⟩ := (loc_valid (sob u)).extract_bound
    (fun i : ((V n → E) × (V n → F)) × ℝ × ℝ =>
      H[s] i.1.1 i.2.1 ∧ H[t] i.1.2 i.2.2)
    (fun i x => L (i.1.1 x) (i.1.2 x)) (fun i => i.2.1 * i.2.2)
    (fun _ hi =>
      let ⟨hf, hg⟩ := eventually_and.mp hi
      GBound.loc_bilin (.of_ball hf) (.of_ball hg) L h)
  refine ⟨C, hc, fun {a b f g} hf hg => ?_⟩
  rw [← abs_of_nonneg (mul_nonneg hf.nonneg hg.nonneg)]
  exact hb ((f, g), a, b) ⟨hf, hg⟩

theorem comp_loc_bound [MoserAPI] {G : E → F} {K : Set E}
    (hr : 1 + (n : ℝ) / 2 < r) (hs : r ≤ s)
    (hK : IsCompact K) (hG : ∀ v ∈ K, ContDiffAt ℝ ⌈s⌉₊ G v) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a} {f : V n → E}, 1 ≤ a →
      LocBall (sob r) f M → LocBall (sob s) f a → (∀ x, x ≠ 0 → f x ∈ K) →
      LocBall (sob s) (puncture (fun x => G (f x))) (C * a) := by
  obtain ⟨C, hc, hb⟩ := (loc_valid (sob s)).extract_bound
    (fun i : (V n → E) × ℝ =>
      1 ≤ i.2 ∧ H[r] i.1 M ∧ H[s] i.1 i.2 ∧ ∀ x, x ≠ 0 → i.1 x ∈ K)
    (fun i => puncture (fun x => G (i.1 x))) Prod.snd
    (by
      intro i hi
      simp only [Ev, eventually_and] at hi
      obtain ⟨ha, hf, hg, hm⟩ := hi
      exact GBound.loc_comp_compact
        ((GBound.of_ball hf).trans_base (.const M)) (.of_ball hg) hr hs
        (Budget.base.of_bound (.of_le (.of_forall zero_le_one) ha)) hK hG hm)
  refine ⟨C, hc, fun {a f} ha hf hg hm => ?_⟩
  rw [← abs_of_nonneg (zero_le_one.trans ha)]
  exact hb (f, a) ⟨ha, hf, hg, hm⟩

end Cyl

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
