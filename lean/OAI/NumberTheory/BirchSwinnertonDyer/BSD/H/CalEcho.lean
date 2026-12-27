module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Tagged
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Tone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Chebotarev
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Discrim

/-!
# Frobenius echo

How tags replay at higher frequencies: see `Stock.Tagged.echo`.
Application to harvest: weight of prime echoes in probe bands.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open NumberField Filter
open scoped Topology

variable {F K : Type} [Field F] [NumberField F] [Places F] [IsGalois ℚ F]
  [Field K] [NumberField K]
  {g g' : K →ₐ[ℚ] F} {A : Type} {X : Stock F A} {z : A → 𝓞 K}
  {e : Axis} {i b : Band} {m : ℕ} {P : Page} {v : FPlace F}

@[expose] public section

namespace Band

/-- Band with frequencies divided by d. -/
def down (i : Band) {d : ℝ} (hd : 0 < d) : Band :=
  ⟨i.a / d,i.b / d,div_pos i.pos hd, (div_lt_div_iff_of_pos_right hd).mpr i.lt⟩


def up (b : Band) {d : ℝ} (hd : 0 < d) : Band :=
  ⟨b.a*d,b.b*d,mul_pos b.pos hd,(mul_lt_mul_iff_left₀ hd).mpr b.lt⟩

lemma inside_up {d : ℝ} (hd : 0 < d) :
    i.Inside (b.up hd) ↔ (i.down hd).Inside b :=
  and_congr (lt_div_iff₀ hd).symm (div_lt_iff₀ hd).symm

lemma mem_up {d r : ℝ} (hd : 0 < d) :
    r ∈ (b.up hd).range ↔ r/d ∈ b.range :=
  and_congr (lt_div_iff₀ hd).symm (div_lt_iff₀ hd).symm

lemma down_dilate (i : Band) (e : Axis) {d : ℝ} (hd : 0 < d) :
    ((i.down hd).cell e).dilate d = i.cell e := by
  refine Cell.ext fun q => ?_
  rw [Cell.mem_dilate,mem_cell,mem_cell,map_smul,smul_eq_mul,← div_eq_inv_mul]
  exact and_congr (div_lt_div_iff_of_pos_right hd) (div_lt_div_iff_of_pos_right hd)

end Band

omit [IsGalois ℚ F] in
lemma hue_unram (h : v.ramificationIdx ℚ = 1) (g : K →ₐ[ℚ] F) :
    Ink.Unram (hue v g) := Ink.embed_comp v h g

lemma Stock.Tagged.echo (tag : X.Tagged e g b m z)
    (h : v.ramificationIdx ℚ = 1)
    (k : ℕ) (eq : ∀ x, (v.frobOver ℚ ^ k) (g x) = g' x)
    (band : i.Inside (b.up (pow_pos (Ink.p_pos v.p) k))) :
    algebraMap _ _ (Ink.xi v.p (-k)) ^ m ∣ Twist.unscrew (hue_unram h g')
      ((X.alg v).twistProj P (i.cell e) ((X.mic v).readK z)) := by
  rw [Band.inside_up] at band
  have shifted := (tag v P _ band).shift (hue_unram h g) (hue_unram h g') k
    (Ink.phi_tone_embed v h k eq)
  rwa [BandAlg.phi_twistProj,Listener.phi_readK,zpow_natCast,Band.down_dilate] at shifted

lemma Stock.Tagged.reach (tag : X.Tagged e g b m z)
    (h : v.ramificationIdx ℚ = 1)
    (eq : ∀ x, v.frobOver ℚ (g x) = g' x)
    (band : i.Inside (b.up (Ink.p_pos v.p))) :
    Deep (m * Real.log v.p) ((X.alg v).pr.proj P (i.cell e)
      (X.mic v (fun a => CPlus.embed v (g' (z a))))) := by
  replace eq : ∀ x, (v.frobOver ℚ ^ 1) (g x) = g' x := by rw [pow_one]; exact eq
  replace band : i.Inside (b.up (pow_pos (Ink.p_pos v.p) 1)) := by simpa
  have deep := Twist.deep_eval _ (by norm_num) (tag.echo (P := P) h 1 eq band)
  rw [BandAlg.eval_twistProj,Listener.eval_readK,zpow_zero,Cell.dilate_one] at deep
  exact deep

end

namespace Harvest

open Module (finrank)

omit [Places F] in
lemma extensions (g g' : K →ₐ[ℚ] F) :
    ∃ S : Finset (Gal(F/ℚ)),
      (∀ τ ∈ S, ∀ x, τ (g x) = g' x) ∧ finrank ℚ K * S.card = finrank ℚ F := by
  let : Algebra K F := g.toRingHom.toAlgebra
  let := IsGalois.tower_top_of_isGalois ℚ K F
  let τ : Gal(F/ℚ) := .ofBijective (g'.liftNormal F) (AlgHom.normal_bijective ℚ F F _)
  let f : Gal(F/K) ↪ Gal(F/ℚ) := ⟨fun σ => τ * σ.restrictScalars ℚ, fun _ _ h =>
    AlgEquiv.restrictScalars_injective ℚ (mul_left_cancel h)⟩
  refine ⟨Finset.univ.map f, fun u hu x => ?_, ?_⟩
  · obtain ⟨σ,_,rfl⟩ := Finset.mem_map.mp hu
    change τ (σ (algebraMap K F x)) = _
    rw [σ.commutes]
    exact g'.liftNormal_commutes F x
  · rw [Finset.card_map,Finset.card_univ, Fintype.card_eq_nat_card,
      IsGalois.card_aut_eq_finrank,Module.finrank_mul_finrank]

omit [IsGalois ℚ F] in
lemma unram :
    ∃ D ∈ cofinite, ∀ v : FPlace F, v.p ∈ D → v.ramificationIdx ℚ = 1 := by
  let d := NumberField.discr F
  have hd : 0 < d.natAbs := Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
  have fin : {p : Nat.Primes | (p:ℕ) ≤ d.natAbs}.Finite :=
    (Set.finite_Iic d.natAbs).preimage Subtype.val_injective.injOn
  refine ⟨_,fin.compl_mem_cofinite,fun v hv => v.ramificationIdx_eq_one_of_not_dvd_discr
    fun h => hv (Nat.le_of_dvd hd ?_)⟩
  simpa using Int.natAbs_dvd_natAbs.mpr h

lemma cheb (g g' : K →ₐ[ℚ] F) {l u : ℝ} (hl : 0 < l) (hu : l ≤ u) :
    ∃ V : ℝ → Finset (FPlace F),
      (∀ x, ∀ v ∈ V x, v.ramificationIdx ℚ = 1 ∧ (∀ y, v.frobOver ℚ (g y) = g' y) ∧
        (v.p : ℝ) ∈ Set.Ioo (l*x) (u*x)) ∧
      Tendsto (fun x => (∑ v ∈ V x, wf v * Real.log v.p) / x) atTop
        (𝓝 ((u-l) / finrank ℚ K)) := by
  classical
  obtain ⟨S,hs,card⟩ := extensions g g'
  obtain ⟨D,hd,safe⟩ := unram (F := F)
  let T x τ := {v : FPlace F | v.p ∈ D ∧ v.frobOver ℚ = τ ∧
    (v.p : ℝ) ∈ Set.Ioo (l*x) (u*x)}
  have fin x τ : (T x τ).Finite :=
    (P1.finite_place_log_le F _).subset fun v m =>
      (Real.log_le_sub_one_of_pos (Ink.p_pos v.p)).trans
        ((sub_le_self _ zero_le_one).trans m.2.2.2.le)
  let f (v : FPlace F) := wf v * Real.log v.p
  refine ⟨fun x => S.biUnion (fun τ => (fin x τ).toFinset), ?_, ?_⟩
  · intro x v m
    obtain ⟨τ,ms,mt⟩ := Finset.mem_biUnion.mp m
    obtain ⟨vd,rfl,b⟩ := (fin x τ).mem_toFinset.mp mt
    exact ⟨safe v vd,hs _ ms,b⟩
  have tend (τ : Gal(F/ℚ)) := P1.chebotarev_mul hd τ hl hu
  have total : (u-l) / finrank ℚ K = ∑ _τ ∈ S, (u-l) / finrank ℚ F := by
    rw [Finset.sum_const,nsmul_eq_mul, ← mul_div_assoc]
    have hF : 0 < (finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    have hK : 0 < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    rw [div_eq_div_iff hK.ne' hF.ne']
    rw [← card,Nat.cast_mul]
    ring
  rw [total]
  refine (tendsto_finsetSum S (fun τ _ => tend τ)).congr (fun x => ?_)
  rw [Finset.sum_biUnion, Finset.sum_div]
  · refine Finset.sum_congr rfl fun τ _ => ?_
    rw [tsum_eq_sum (s := (fin x τ).toFinset)]
    · exact congrArg (·/x) (Finset.sum_congr rfl fun v m =>
        Set.indicator_of_mem ((fin x τ).mem_toFinset.mp m) f)
    · exact fun v m => Set.indicator_of_notMem (mt (fin x τ).mem_toFinset.mpr m) f
  · intro i _ j _ ne
    exact Finset.disjoint_left.mpr fun v mi mj => ne (((fin x i).mem_toFinset.mp mi).2.1.symm.trans
      ((fin x j).mem_toFinset.mp mj).2.1)

/-- Disjoint tag list for harvest. -/
public structure Fleet (F K J : Type) [Field F] [NumberField F] [Field K] [NumberField K] where
  b : J → Band
  m : J → ℕ
  g : J → K →ₐ[ℚ] F
  disjoint : Pairwise fun j k => Disjoint (b j).range (b k).range

namespace Fleet
variable {J : Type} (f : Fleet F K J)

@[expose] public section

/-- Echo places in the band i. -/
def Picks (i : Band) (g' : K →ₐ[ℚ] F) (V : J → Finset (FPlace F)) : Prop :=
  ∀ j, ∀ v ∈ V j, v.ramificationIdx ℚ = 1 ∧ (∀ x, v.frobOver ℚ (f.g j x) = g' x) ∧
    i.Inside ((f.b j).up (Ink.p_pos v.p))

lemma Picks.disjoint {V : J → Finset (FPlace F)} {f : Fleet F K J}
    (h : f.Picks i g' V) :
    Pairwise fun j k => Disjoint (V j) (V k) := by
  intro j k ne
  refine Finset.disjoint_left.mpr fun {v} hj hk => ?_
  have mem (t) (m : v ∈ V t) : i.a / v.p ∈ (f.b t).range :=
    (Band.mem_up _).mp (Band.inside_iff.mp (h t v m).2.2 ⟨le_rfl,i.lt.le⟩)
  exact Set.disjoint_left.mp (f.disjoint ne) (mem _ hj) (mem _ hk)

variable [Fintype J]

def rate : ℝ := (∑ j, f.m j * (f.b j).mass) / finrank ℚ K

/-- Plenty of echoes for a probe. -/
def Plenty (c : ℝ) (i : Band) : Prop :=
  ∀ g', ∃ V, f.Picks i g' V ∧ c * i.b ≤
    ∑ j, f.m j * ∑ v ∈ V j, wf v * Real.log v.p

end

variable [Fintype J]

omit [Places F] [IsGalois ℚ F] in
lemma choose_ratio {c : ℝ} (hc : c < f.rate) :
    ∃ r ∈ Set.Ioo (0:ℝ) 1, (∀ j, 1 / (f.b j).b ≤ r / (f.b j).a) ∧
      c < ∑ j, f.m j * ((r / (f.b j).a - 1 / (f.b j).b) / finrank ℚ K) := by
  refine Eventually.exists (f := 𝓝[<] (1:ℝ)) ?_
  apply Eventually.and (eventually_mem_nhdsWithin (a := (1:ℝ)) |>.and
    ((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
    |>.mono fun _ h => ⟨h.2,h.1⟩)
  apply Eventually.filter_mono nhdsWithin_le_nhds
  apply Eventually.and
  · refine eventually_all.mpr fun j =>
      (tendsto_id.div_const (f.b j).a).eventually
        (eventually_ge_nhds (sub_pos.mp (f.b j).mass_pos))
  simp only [rate,Band.mass,Finset.sum_div,mul_div_assoc] at hc
  exact (tendsto_finsetSum _ (fun _ _ => Tendsto.const_mul _
    (Tendsto.div_const ((tendsto_id.div_const _).sub_const _) _))).eventually
      (eventually_gt_nhds hc)

public theorem plenty {c : ℝ} (hc : c < f.rate) :
    ∃ R > 1, ∃ L, ∀ i : Band, L ≤ i.a → i.b ≤ R * i.a → f.Plenty c i := by
  obtain ⟨r,r01,ok,lt⟩ := f.choose_ratio hc
  refine ⟨r⁻¹, (one_lt_inv₀ r01.1).mpr r01.2, ?_⟩
  suffices h : ∀ᶠ x in atTop, ∀ i : Band, x = i.b → r*i.b ≤ i.a → f.Plenty c i by
    obtain ⟨L,hL⟩ := eventually_atTop.mp h
    exact ⟨L,fun i m le => hL _ (m.trans i.lt.le) i rfl ((le_inv_mul_iff₀ r01.1).mp le)⟩
  simp only [Plenty, @forall_comm _ (K →ₐ[ℚ] F)]
  apply eventually_all.mpr
  intro g'
  choose V safe lim using fun j => cheb (f.g j) g' (one_div_pos.mpr (f.b j).pos_b) (ok j)
  have good := (tendsto_finsetSum _ (fun j _ => (lim j).const_mul (f.m j : ℝ))).eventually
    (eventually_ge_nhds lt)
  filter_upwards [good] with x hx
  rintro i rfl hi
  refine ⟨fun j => V j i.b, fun j v m => ?_, ?_⟩
  · obtain ⟨safe',eq,lo,up⟩ := safe j i.b v m
    rw [div_mul_eq_mul_div,one_mul, div_lt_iff₀' (f.b j).pos_b] at lo
    rw [div_mul_eq_mul_div,lt_div_iff₀' (f.b j).pos] at up
    exact ⟨safe',eq,up.trans_le hi,lo⟩
  rw [← le_div_iff₀ i.pos_b,Finset.sum_div]
  simp only [mul_div_assoc]
  exact hx

end Fleet
end Harvest
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
