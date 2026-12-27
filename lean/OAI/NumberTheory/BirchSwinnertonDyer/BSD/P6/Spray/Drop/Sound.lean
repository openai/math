module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Billow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Detect.Reecho
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Ax

/-!
# Detecting a knock in Cp
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common.Hodge BSD.Modular.Geo Filter Topology
open scoped LaurentSeries PowerSeries

namespace BSD.P6.Spray.Drop

variable {p : Nat.Primes}

namespace Detect

variable {Φ : Sea p ≃+* ℂ} {J : Subgroup (Gp p)} {n : ℕ}

local notation "T" => tower p

private def Beat (Φ : Sea p ≃+* ℂ) (J : Subgroup (Gp p)) (k : ℕ)
    (b : Billow p → Zinc p n) : Prop :=
  (∀ s t, b (s*t) = b s + s • b t) ∧
  (∀ t : Billow p, t.val ∈ (T).H → b t = 0) ∧
  ∀ g : Gust J, ∃ e, ∀ t,
    Zinc.chi n g.val * (g • b (roll g t)) - b t =
      (t • e - e) + kappa Φ n (Sea.S p) t * (k * salt n (ell g.val.res))

private lemma restricted (a : Billow p → Zinc p n)
    (ha : ∀ᶠ t in mist (Billow p), a t = 0)
    (hm : ∀ s t, a (s*t) = a s + s • a t) :
    ∃ z, ∀ t : Billow p, t.val ∈ (T).H → p.val * a t = z - t • z := by
  let i : (T).H →* Billow p := Subgroup.inclusion (fun _ h => h.1)
  suffices ∃ z, ∀ g : (T).H, p.val * a (i g) = z - g • z from
    this.imp fun _ hz t ht => hz ⟨_, ht⟩
  refine (T).averageable.kill (Zinc.quotient n) (fun g x y h => ?_)
    (a ∘ i) (fun s t => hm (i s) (i t)) (fun F h => ?_)
  · change g.val • Zinc.quotient n ⟨_, x.property⟩ = Zinc.quotient n ⟨_, y.property⟩
    rw [← snip_eq, ← snip_eq, smul_snip, ← h]
    rfl
  · have ht : Tendsto i F (mist _) :=
      tendsto_mist (Eventually.of_forall fun _ => billow_res _) h
    exact ht.eventually ha

private lemma roll_chi (g : Gust J) (z : Zinc p n) (t : Billow p) :
    Zinc.chi n g.val * (g • ((roll g t) • z)) =
      t • (Zinc.chi n g.val * (g • z)) := by
  change _ * (g.val • ((roll g t).val • z)) = t.val • (_ * (g.val • z))
  rw [← mul_smul, mul_roll, mul_smul, smul_mul', Zinc.chi_smul]

/-- Clear the scalar and modify the cocycle so restriction to H is zero. -/
private lemma beat {x : Zinc p n} (h : Knock Φ J x)
    (v : Zinc p n) (hv : ∀ g : Gust J, g • v = v) (k : ℕ) (hk : (k : Zinc p n) = v*x) :
    ∃ b : Billow p → Zinc p n, Beat Φ J (k * p.val) b := by
  obtain ⟨a, ha, hm, he⟩ := h
  obtain ⟨z, hz⟩ := restricted a ha hm
  have hf (t : Billow p) : t • v = v := hv (billow J t)
  refine ⟨fun t => v * (p.val * a t + (t • z - z)), ?_, ?_, ?_⟩ <;> dsimp only
  · intro s t
    rw [hm, mul_smul, smul_mul', smul_add, smul_mul', smul_cast, hf, smul_sub]
    ring
  · intro t ht; rw [hz t ht, sub_add_sub_cancel, sub_self, mul_zero]
  · intro g
    obtain ⟨e, he⟩ := he g
    refine ⟨v * (p.val * e + (Zinc.chi n g.val * (g • z) - z)), fun t => ?_⟩
    rw [smul_mul', hv, smul_add, smul_mul', smul_cast, smul_sub,
      smul_mul' t, hf, smul_add t, smul_mul' t, smul_cast, smul_sub t,
      ← roll_chi, Nat.cast_mul, hk]
    linear_combination v * p.val * he t

local notation "φ" => algebraMap (Cp p) (Sea p)

/-- Project the beat equation and evaluate on a turn. -/
private lemma read_beat {b : Billow p → Zinc p n} {k : ℕ}
    (hl : ∀ g : Gust J, ‖ell g.val.res‖ ≤ 1)
    (hb : Beat Φ J k b) :
    ∃ z : Cp p, ‖z‖ ≤ 1 ∧ ∀ g : Gust J,
      g.val • snip n (φ z) - snip n (φ z) = salt n (((k * p.val : ℕ) : ℚ_[p]) * ell g.val.res) := by
  obtain ⟨bm, bz, be⟩ := hb
  have bh (s : Billow p) (g : Zephyr p) (hg : g ∈ (T).H) : g • b s = b s := by
    let t : Billow p := ⟨g, hg.1⟩
    have f : s * roll s t = t * s := Subtype.ext (mul_roll ..)
    change t • b s = _
    rw [← zero_add (t • b s), ← bz t hg, ← bm, ← f, bm,
      bz _ (roll_H _ t hg), smul_zero, add_zero]
  choose c ce using fun s => Reecho.exists_of_fixed (bh s)
  have cm (s t) : c (s*t) = c s + c t :=
    (ce _).unique (by rw [bm]; exact (ce s).add ((ce t).geometric s))
  have cz (t : Billow p) (ht : t.val ∈ (T).H) : c t = 0 :=
    (ce t).unique (by rw [bz t ht]; exact Reecho.zero)
  obtain ⟨τ, hτ⟩ := exists_turn Φ n
  have hk : kappa Φ n (Sea.S p) τ = 1 := by rw [kappa, hτ, map_one]
  obtain ⟨z, nz, hz⟩ := (ce τ).range
  refine ⟨z, nz, fun g => ?_⟩
  obtain ⟨e, he⟩ := be g
  have eh (h : Zephyr p) (hh : h ∈ (T).H) : h • e = e := by
    let t : Billow p := ⟨h, hh.1⟩
    have r := he t
    rw [bz _ (roll_H _ t hh), smul_zero, mul_zero, bz t hh, sub_zero, kappa_H t hh,
      zero_mul, add_zero] at r
    exact sub_eq_zero.mp r.symm
  obtain ⟨d, hd⟩ := Reecho.exists_of_fixed eh
  have eq : Zinc.chi n g.val * (g.val • c (roll g τ)) = g.val • c τ := by
    rw [factor c cm cz τ hτ (roll g τ), smul_mul', smul_kappa,
      ← mul_assoc, kappa_roll, hk, one_mul]
  rw [salt_mul_natCast _ (hl g), Nat.cast_mul, mul_assoc, ← hz, ← eq]
  refine ((((ce _).smul _).chi _).sub (ce _)).unique ?_
  change Reecho (_ * (g • b _) - _) _
  rw [he τ, hk, one_mul]
  simpa only [sub_self, zero_add] using
    ((hd.geometric τ).sub hd).add ((Reecho.salt_reecho n (hl g)).scale k)

private lemma estimated {b : Billow p → Zinc p n} {k : ℕ}
    (hl : ∀ g : Gust J, ‖ell g.val.res‖ ≤ 1) (hb : Beat Φ J k b) :
    ∃ z : Cp p, ∀ g ∈ J,
      ‖g • z - z - algebraMap _ _ (((k * p.val : ℕ) : ℚ_[p]) * ell g)‖ ≤ ‖(p.val : Cp p)‖ ^ n := by
  obtain ⟨z, nz, hz⟩ := read_beat hl hb
  refine ⟨z, fun g hg => ?_⟩
  obtain ⟨w, rfl⟩ := Zephyr.surjective g
  have e : w • _ - _ = _ := hz ⟨w, hg⟩
  have nφ : ‖φ z‖ ≤ 1 := (norm_algebraMap' ..).trans_le nz
  have nw : ‖w • φ z‖ ≤ 1 := (w.norm_smul _).trans_le nφ
  rw [smul_snip, ← snip_sub nw nφ, salt] at e
  rw [← norm_algebraMap' (𝕜 := Cp p) (𝕜' := Sea p),
    map_sub, map_sub, ← Zephyr.smul_cp, ← IsScalarTower.algebraMap_apply]
  refine ((snip_eq_snip (NA.sub nw nφ) ?_).mp e).trans ?_
  · rw [norm_algebraMap', norm_mul]
    exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ..)) (hl ⟨w, hg⟩)
  · rw [norm_pow, ← map_natCast φ, norm_algebraMap']

lemma approximate
    (hl : ∀ g : Gust J, ‖ell g.val.res‖ ≤ 1)
    {x : Sea p} (hx : ‖x‖ ≤ 1) (hne : x ≠ 0) (hf : ∀ g : Gust J, g • x = x)
    (h : ∀ n, Knock Φ J (snip n x)) :
    ∃ k : ℕ, k ≠ 0 ∧ ∀ n : ℕ, ∃ z : Cp p, ∀ g ∈ J,
      ‖g • z - z - algebraMap _ _ ((k : ℚ_[p]) * ell g)‖ ≤ ‖(p.val : Cp p)‖ ^ n := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hne) (T).averageable.small
  let r := p.val ^ m
  let v : Sea p := r / x
  have hv : ‖v‖ ≤ 1 := by
    rw [show v = _ from rfl, norm_div, div_le_one (norm_pos_iff.mpr hne),
      show r = _ from rfl, Nat.cast_pow, norm_pow]
    exact hm.le
  have e : v*x = r := div_mul_cancel₀ _ hne
  refine ⟨r * p.val * p.val, by unfold r; exact NeZero.ne _, fun n => ?_⟩
  have vf (g : Gust J) : g.val • v = v := by
    apply mul_right_cancel₀ hne
    conv_lhs => rhs; rw [← show g.val • x = x from hf g]
    rw [← smul_mul', e, smul_cast]
  have hv' (g : Gust J) : g • snip n v = snip n v := by
    change g.val • _ = snip n v
    rw [smul_snip, vf]
  obtain ⟨b, hb⟩ := beat (h n) _ hv' r (by rw [← snip_mul hv hx, e, snip_natCast])
  exact estimated hl hb

/-- An all-levels approximate coboundary in Cp is a coboundary. -/
lemma coboundary (c : Gp p → Cp p)
    (h : ∀ n : ℕ, ∃ z : Cp p, ∀ g ∈ J, ‖g • z - z - c g‖ ≤ ‖(p.val : Cp p)‖ ^ n) :
    ∃ z : Cp p, ∀ g ∈ J, g • z - z = c g := by
  let r := ‖(p.val : Cp p)‖
  have rp : 0 < r := norm_pos_iff.mpr (NeZero.ne _)
  have hr : r < 1 := norm_char_lt _
  let Sol (n : ℕ) := {z : Cp p // ∀ g ∈ J, ‖g • z - z - c g‖ ≤ r ^ n}
  have step (n : ℕ) (x : Sol n) :
      ∃ y : Sol (n+1), dist x.val y.val ≤ (p.val : ℝ)^2 * r ^ n := by
    obtain ⟨a, ha⟩ := h (n+1)
    obtain ⟨w, hw, dw⟩ := Cp.ax_bound J (a-x.val) (pow_pos rp n) (fun g hg => by
      rw [dist_comm, dist_eq_norm, smul_sub, sub_sub_sub_comm]
      refine NA.trans ((ha g hg).trans ?_) (by rw [norm_sub_rev]; exact x.property g hg)
      exact pow_le_pow_of_le_one rp.le hr.le (Nat.le_succ n))
    refine ⟨⟨a - algebraMap _ _ w, fun g hg => ?_⟩, ?_⟩
    · rw [smul_sub, Cp.smul_algebraMap, hw g hg, sub_sub_sub_cancel_right]
      exact ha g hg
    · change dist x.val (a - _) ≤ _
      rw [dist_comm, dist_eq_norm, sub_right_comm, ← dist_eq_norm]
      exact dw
  choose f hf using step
  let s (n) : Sol n := Nat.rec ⟨_, (h 0).choose_spec⟩ f n
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric
    (f := fun n => (s n).val) r _ hr (fun n => hf n (s n)))
  refine ⟨z, fun g hg => sub_eq_zero.mp (norm_le_zero_iff.mp ?_)⟩
  exact le_of_tendsto_of_tendsto (((hz.const_smul g).sub hz).sub_const _).norm
    (tendsto_pow_atTop_nhds_zero_of_lt_one rp.le hr)
    (Eventually.of_forall fun n => (s n).property g hg)

end Detect

/-- The knock test detects even a single Laurent scalar. -/
public lemma sound (Φ : Sea p ≃+* ℂ) (J : Subgroup (Gp p))
    (hJ : IsOpen (J : Set (Gp p))) (hl : ∀ g : Gust J, ‖ell g.val.res‖ ≤ 1)
    {x : Rift p} (hx : ‖x‖ ≤ 1)
    (hf : ∀ g : Gust J, g • algebraMap _ (Sea p) x = algebraMap _ _ x)
    (hk : ∀ n, Knock Φ J (snip n (algebraMap _ (Sea p) x))) :
    x = 0 := by
  apply Sea.injective_rift
  rw [map_zero]
  by_contra hne
  obtain ⟨k, kne, hb⟩ := Detect.approximate hl ((Sea.norm_rift x).trans_le hx) hne hf hk
  obtain ⟨z, hz⟩ := Detect.coboundary _ hb
  have e : Strain (p := p) 0 k := by
    refine ⟨-z, ?_⟩
    filter_upwards [hJ.mem_nhds J.one_mem] with g hg
    rw [smul_neg, map_natCast, Algebra.smul_def, mul_comm, ← map_natCast
      (algebraMap ℚ_[p] (Cp p)), ← map_mul, ← hz g hg, Pi.zero_apply]
    abel
  exact Nat.cast_ne_zero.mpr kne (e.unique Strain.zero)

end BSD.P6.Spray.Drop

end OAI.NumberTheory.BirchSwinnertonDyer
