module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Tag
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Legacy
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.JetRowAPI
public import OAI.NumberTheory.RankCircuits.WTag
import OAI.NumberTheory.RankCircuits.Sharp.Protocols.World
import OAI.NumberTheory.RankCircuits.Virtual.Dominated
import OAI.NumberTheory.RankCircuits.W.Depth

/-!
# From spectral worlds to payment

Via legacy worst-price bridge, a coordinate or branch test can be
paid for locally wherever projections are annihilated (for branch
tests: have sufficient tag). This is specific to the presence in the
package of a legacy config background.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum

open OAI.NumberTheory.RankCircuits Spectrum Momentum Dusk
open Filter Topology MeasureTheory NumberField

variable {D : Deck} {p : Nat.Primes} {Ω α : Type}

private lemma truncate {S : Scene} {F : Frame S} {X : Type} [AddCommGroup X]
    [Finite Ω] [Nonempty Ω] {d : Requests p F X} (laws : DemandLaws Ω d)
    {x : Clock → Ledger S p Ω} {f : Ω → X} {k : ℕ} {h : F.M → ℝ} (i : Licit h)
    (short : ∀ (g : F.M → ℝ), Licit g → (∀ q, 0 < g q → 0 < h q) →
      ∀ b, (∀ q, g q ≤ b) → Gets horizon x (d 0 f k g)) :
    Gets horizon x (d 0 f k h) := by
  let g (n : ℕ) (q : F.M) := min (h q)⁺ n
  have ig (n : ℕ) : Licit (g n) := by
    apply Licit.of_int
    refine i.mono' (i.1.inf aestronglyMeasurable_const) (.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (posPart_nonneg _) (Nat.cast_nonneg _))]
    exact min_le_left _ _
  have t : Tendsto (fun n => ∫ q, ((h q)⁺ - (g n q)⁺)⁺ ∂Λ F.M) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _q, (0 : ℝ) ∂Λ F.M by simp]
    refine tendsto_integral_of_dominated_convergence (fun q => (h q)⁺)
      (fun n => (i.1.sub (ig n).1).sup aestronglyMeasurable_const) i
      (fun n => .of_forall fun q => ?_) (.of_forall fun q => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (posPart_nonneg _)]
      exact sup_le (sub_le_self _ (posPart_nonneg _)) (posPart_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (h q)⁺)]
        with n hn
      simp [g, min_eq_left hn]
  replace t := t.const_mul (k : ℝ)
  rw [mul_zero] at t
  apply Gets.close
  intro ε he
  obtain ⟨n,hn⟩ := (t.eventually (ge_mem_nhds he)).exists
  refine ⟨_,short (g n) (ig n)
    (fun q hq => lt_of_not_ge fun m => hq.not_ge
      ((min_le_left _ _).trans (sup_le m le_rfl))) _ (fun _ => min_le_right _ _),?_⟩
  refine le_trans ?_ (le_trans (laws.pay _ _ _ (ig n) i)
    (add_le_add le_rfl (cash_le_cash hn)))
  exact le_add_of_nonneg_left ((token_nn _).trans (laws.stamp _ _ _ (ig n)))

private lemma local_deep {S : Scene} (F : Frame S) (w : World S p α) (fw : w.Forward)
    (f : α → Ainf p) (k : ℕ) (b : ℝ) (h : F.M → ℝ) (hb : ∀ q, h q ≤ b)
    (deep : ∀ᵐ q ∂Λ F.M, 0 < q.fst → 0 < h q →
      ∃ V ∈ 𝓝 q, ∀ U ⊆ V, IsCell U → PosBand U → W.Deep k b (w.proj F U f)) :
    ∀ᵐ q ∂Λ F.M, 0 < h q → h q ≤ b ∧
      ∃ V ∈ 𝓝 q, ∀ U ⊆ V, IsCell U → 0 ∉ U → W.Deep k b (w.proj F U f) := by
  have ae' : ∀ᵐ q ∂Λ F.M, q.fst ≠ 0 := by
    simpa only [F.inner_H] using Virtual.wall_null F.H_ne_zero 0
  filter_upwards [ae',deep] with q ne d hh
  refine ⟨hb q,?_⟩
  have cont : Continuous (fun q : F.M => q.fst) := by fun_prop
  rcases ne.lt_or_gt with neg|pos
  · obtain ⟨a,hq,ha⟩ := exists_between neg
    refine ⟨_, cont.continuousAt (gt_mem_nhds hq), ?_⟩
    intro U sub cell _
    rw [fw F U cell ⟨a,ha,fun _ hx => sub hx⟩]
    exact W.deep_zero
  · obtain ⟨V,hV,g⟩ := d pos hh
    obtain ⟨a,ha,hq⟩ := exists_between pos
    exact ⟨_, inter_mem hV (cont.continuousAt (Ioo_mem_nhds hq (lt_add_one _))),
      fun U sub cell _ => g U (sub.trans Set.inter_subset_left) cell
        ⟨_,_,ha,sub.trans Set.inter_subset_right⟩⟩

variable {w : World D.S p α} {U : Set Fan.Base}
  {F : Type} [Field F] [NumberField F] {f : α → 𝓞 F}

private lemma project_coord (hoff : w.M.oe D.frm U (w.signal f) = 0) (i : OAI.NumberTheory.HeckeWeil.Tile.I F) :
    w.proj D.frm U (entry p i f) = 0 := by
  have e := congrArg (Over.coord (RingOfIntegers.basis F) i) hoff
  rw [w.M.coord_oe, w.coord_signal, map_zero] at e
  exact e

variable [Finite α] [IsGalois ℚ F]
  {σ : F →+* Cp p} {m : ℕ}

private lemma project_row [Witt.JetForceAPI.{1}] (htag : w.Tag D.frm U σ m f)
    (r : Witt.Row p (𝓞 F)) (b : ℝ) (hr : Witt.jet σ 0 m b ≤ r.ker b) :
    W.Deep r.k b (w.proj D.frm U (r.val ∘ f)) := by
  classical
  have := Fintype.ofFinite α
  rw [World.Tag, w.oe_signal_eq_sum] at htag
  have h := Witt.JetForceAPI.force f _ htag r b hr
  suffices e : w.proj D.frm U (r.val ∘ f) =
      ∑ i, w.proj D.frm U (Pi.single i 1) * W.scalar w.M.A (r.val (f i)) by rwa [e]
  conv_lhs =>
    rw [show r.val ∘ f = ∑ i, r.val (f i) • Pi.single i (1 : Ainf p)
      by ext1; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, Algebra.smul_def, mul_comm]
  rfl

variable [Finite Ω] [Nonempty Ω]

omit [NumberField F] [IsGalois ℚ F] [Finite Ω] [Nonempty Ω] in
private lemma gets_uniform (x : Clock → Ledger D.S p Ω) (a : Ω → 𝓞 F)
    (hold : Gets horizon x (stamp D.S p 0 a))
    (h : Fan.Base → ℝ) (rs : List (Witt.Row p (𝓞 F)))
    (paid : ∀ r ∈ rs, Gets horizon x (digit D.frm 0 (r.val ∘ a) r.k h)) :
    Gets horizon x (ask D.frm 0 a (Folio.uniform rs h)) := by
  induction rs with
  | nil =>
    rw [Folio.uniform, List.map_nil, ask_nil, Frame.site, Scene.Apt.site_zero]
    exact hold
  | cons r rs ih =>
    rw [Folio.uniform, List.map_cons, ask_cons]
    exact (paid r List.mem_cons_self).add (ih fun _ hr => paid _ (List.mem_cons_of_mem _ hr))

public theorem paid_of_seesWorst [LegacyAPI] [DigitAPI] [BranchAPI]
    [Witt.JetForceAPI.{1}] [Witt.JetRowAPI]
    {K : Type} [Field K] [NumberField K] {v : K →+* Cp p}
    {c : Clock → Config D.S K Ω} {x : Clock → Ledger D.S p Ω} {port : Ω → α}
    (see : SeesWorst v horizon c port w)
    (fw : w.Forward)
    (extra : ∀ᶠ j in horizon, ∃ z, x j = raw v (c j) + z)
    (hold : Gets horizon x (stamp D.S p 0 (f ∘ port)))
    {cone band : Set Fan.Base}
    (off : ∀ᵐ q ∂Λ Fan.Base, 0 < q.fst → q ∉ cone →
      ∃ V ∈ 𝓝 q, ∀ U ⊆ V, IsCell U → PosBand U →
        w.M.oe D.frm U (w.signal f) = 0)
    (onCone : ∀ᵐ q ∂Λ Fan.Base, 0 < q.fst → q ∈ cone → q ∈ band →
      ∃ V ∈ 𝓝 q, ∀ U ⊆ V, IsCell U → PosBand U →
        w.Tag D.frm U σ m f) :
    Paid D σ m cone band x (f ∘ port) := by
  constructor
  · intro k h i a
    refine Gets.sum fun j _ => ?_
    apply truncate (digitLaw D.frm).toDemandLaws i
    intro g ig hg b hb
    refine (LegacyAPI.digit see D.frm (entry p j f) k ig b
      (local_deep _ w fw _ _ _ _ hb ?_)).more extra
    filter_upwards [off,a] with q ho ha pos hq
    obtain ⟨V,hV,h⟩ := ho pos (ha (hg q hq))
    refine ⟨V,hV,fun U sub cell hp => ?_⟩
    rw [project_coord (h U sub cell hp) j]
    exact W.deep_zero
  · intro h i a
    apply truncate (branchLaw D.frm σ).toDemandLaws i
    intro g ig hg b hb
    obtain ⟨rs,hrs⟩ := Witt.exists_jet_rows σ m b
    rw [(branchLaw D.frm σ).conversion _ _ _ ig rs (.of_forall fun q => hrs _ (hb q))]
    refine gets_uniform _ _ hold _ _ fun r hr => ?_
    have kernel : Witt.jet σ 0 m b ≤ r.ker b := by
      rw [← hrs b le_rfl]
      exact fun y hy => (Witt.Rows.mem_ker _).mp hy (r,b) (List.mem_map.mpr ⟨r,hr,rfl⟩)
    refine (LegacyAPI.digit see D.frm (r.val ∘ f) r.k ig b
      (local_deep _ w fw _ _ _ _ hb ?_)).more extra
    filter_upwards [off,onCone,a] with q ho hn ha pos hq
    by_cases hin : q ∈ cone
    · obtain ⟨V,hV,h⟩ := hn pos hin (ha (hg q hq) hin)
      exact ⟨V,hV,fun U sub cell hp => project_row (h U sub cell hp) r b kernel⟩
    · obtain ⟨V,hV,h⟩ := ho pos hin
      refine ⟨V,hV,fun U sub cell hp => project_row ?_ r b kernel⟩
      rw [World.Tag, h U sub cell hp]
      exact zero_mem _

end OAI.NumberTheory.BSD.RADCOM.Rostrum
