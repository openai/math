module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Metric

/-!
# Grading over chains of intervals
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore

open SharedCat
open scoped Classical

variable {L K : Type*} [Lattice L] [BoundedOrder L] [Lattice K] [BoundedOrder K]
variable (f g : SimpleScore L) (b : L → ℝ)

variable {b}

lemma size_isFull [m : MetricSpace L] [LengthLattice L] [CompleteSpace L] :
    IsFull (size : L → ℝ) where
  isSize := LengthLattice.isSize
  complete := by
    have he : m = (LengthLattice.isSize (X := L)).metricSpace :=
      MetricSpace.ext (Dist.ext (funext fun x => funext fun y => LengthLattice.dist_eq x y))
    rw [← he]
    infer_instance

lemma IsFull.grFn (B : Band L) (hb : IsFull b) : IsFull (B.grFn b) :=
  letI := hb.isSize.metricSpace
  letI := hb.isSize.lengthLattice
  letI : CompleteSpace L := hb.complete
  letI : Fact (B.lo ≤ B.hi) := ⟨B.le⟩
  size_isFull (L := Set.Icc B.lo B.hi)

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.IsSize.grFn (B : Band L) (hb : IsSize b) : IsSize (B.grFn b) where
  bot := B.grFn_bot _
  strictMono _ _ h := sub_lt_sub_right (hb.strictMono h) _
  modular := (hb.vol.grFn B).modular

variable {ι : Type*}

section Pi

variable {A : ι → Type*} [∀ i, Lattice (A i)] [∀ i, BoundedOrder (A i)]

lemma pi_ext {f g : SimpleScore (∀ i, A i)}
    (h : ∀ i, f.pushL (evalHom i) = g.pushL (evalHom i)) : f = g :=
  ext fun a => funext fun i => congrArg (fun u => u.level a) (h i)

lemma pi_le {f g : SimpleScore (∀ i, A i)}
    (h : ∀ i, f.pushL (evalHom i) ≤ g.pushL (evalHom i)) : f ≤ g := fun a i => h i a

variable [Fintype ι] {d : ∀ i, A i → ℝ}

omit [∀ i, BoundedOrder (A i)] in
lemma isMod_piFn (h : ∀ i, IsMod (d i)) : IsMod (piFn d) := by
  intro x y
  unfold piFn
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => h i (x i) (y i)

lemma isVol_piFn (h : ∀ i, IsVol (d i)) : IsVol (piFn d) where
  bot := Finset.sum_eq_zero fun i _ => (h i).bot
  mono _ _ hxy := Finset.sum_le_sum fun i _ => (h i).mono (hxy i)
  modular := isMod_piFn fun i => (h i).modular

lemma isSize_piFn (h : ∀ i, IsSize (d i)) : IsSize (piFn d) where
  bot := Finset.sum_eq_zero fun i _ => (h i).bot
  strictMono x y hxy := by
    obtain ⟨hle,i,hi⟩ := Pi.lt_def.mp hxy
    exact Finset.sum_lt_sum (fun j _ => (h j).strictMono.monotone (hle j))
      ⟨i, Finset.mem_univ _,(h i).strictMono hi⟩
  modular := isMod_piFn fun i => (h i).modular

lemma isFull_piFn (h : ∀ i, IsFull (d i)) : IsFull (piFn d) := by
  have hs : IsSize (piFn d) := isSize_piFn fun i => (h i).isSize
  refine ⟨hs, ?_⟩
  let m (i) := (h i).isSize.metricSpace
  let c (i) : CompleteSpace (A i) := (h i).complete
  let := hs.metricSpace.toPseudoMetricSpace
  -- Explicit projections to avoid the standard pi uniformity.
  let D : (∀ i, A i) → (∀ i, A i) → ℝ := @dist _ hs.metricSpace.toDist
  have he (x y) : D x y = ∑ i, dist (x i) (y i) := by
    change piFn d (x ⊔ y) - piFn d (x ⊓ y) = _
    rw [piFn,piFn,← Finset.sum_sub_distrib]
    rfl
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  rw [Metric.cauchySeq_iff] at hu
  have hc (i) : CauchySeq (fun n => u n i) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := hu ε hε
    refine ⟨N,fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    change _ ≤ D _ _
    rw [he]
    exact Finset.single_le_sum (fun j _ => dist_nonneg) (Finset.mem_univ i)
  choose a ha using fun i => cauchySeq_tendsto_of_complete (hc i)
  refine ⟨a, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  change Filter.Tendsto (fun n => D (u n) a) _ _
  simp_rw [he]
  simpa using tendsto_finsetSum Finset.univ fun i _ => tendsto_iff_dist_tendsto_zero.mp (ha i)

variable (F G : SimpleScore (∀ i, A i)) (d)

lemma law_piFn :
    F.law (piFn d) = ∑ i, (F.pushL (evalHom i)).law (d i) := by
  simp_rw [law_pushL]
  exact law_sum_fn F Finset.univ fun i x => d i (x i)

lemma localLaw_piFn (x : ∀ i, A i) :
    F.localLaw (piFn d) x = ∑ i, (F.pushL (evalHom i)).localLaw (d i) (x i) :=
  law_piFn (fun i u => d i (u ⊓ x i)) F

lemma pair_piFn :
    F.pair G (piFn d) = ∑ i, (F.pushL (evalHom i)).pair (G.pushL (evalHom i)) (d i) := by
  simp_rw [pair_pushL]
  exact pair_sum_fn F G Finset.univ fun i x => d i (x i)

end Pi

namespace Series
variable [Fintype ι] (s : Series L ι)

lemma isMod_grFn (hb : IsMod b) : IsMod (s.grFn b) :=
  isMod_piFn fun _ => hb.grFn _

lemma isVol_grFn (hb : IsVol b) : IsVol (s.grFn b) :=
  isVol_piFn fun _ => hb.grFn _

lemma isSize_grFn (hb : IsSize b) : IsSize (s.grFn b) :=
  isSize_piFn fun _ => hb.grFn _

lemma isFull_grFn (hb : IsFull b) : IsFull (s.grFn b) :=
  isFull_piFn fun _ => hb.grFn _

@[simp] lemma grFn_bot (b : L → ℝ) : s.grFn b ⊥ = 0 :=
  Finset.sum_eq_zero fun _ _ => Band.grFn_bot ..

@[simp] lemma grFn_top (b : L → ℝ) : s.grFn b ⊤ = b ⊤ - b ⊥ := s.tel _

variable (b) (F G : SimpleScore s.lat)

lemma law_grFn :
    F.law (s.grFn b) = ∑ i, (F.pushL (evalHom i)).law ((s.band i).grFn b) :=
  law_piFn ..

lemma localLaw_grFn (x : s.lat) :
    F.localLaw (s.grFn b) x =
      ∑ i, (F.pushL (evalHom i)).localLaw ((s.band i).grFn b) (x i) :=
  localLaw_piFn ..

lemma pair_grFn :
    F.pair G (s.grFn b) = ∑ i, (F.pushL (evalHom i)).pair
      (G.pushL (evalHom i)) ((s.band i).grFn b) :=
  pair_piFn ..

variable {b}

lemma grFn_proj (hb : IsMod b) (u : L) :
    s.grFn b (s.proj u) = b u - b ⊥ := by
  unfold grFn piFn proj
  simp only [Band.grFn_proj _ hb]
  simpa [Band.diff] using s.tel fun x => b (u ⊓ x)

lemma law_gr (hb : IsMod b) :
    (s.gr f).law (s.grFn b) = f.law b := by
  apply FiniteLaw.ext_tail
  simp [law_tail,s.grFn_proj hb]

lemma lovasz_gr (hb : IsMod b) :
    (s.gr f).lovasz (s.grFn b) = f.lovasz b := by
  rw [← law_id,s.law_gr f hb,law_id]

variable (z : ι → ℝ)

lemma law_grShift (hb : IsMod b) (φ : ℝ → ℝ) :
    (s.grShift z f).law (s.grFn b) φ =
      ∑ i, (s.band i).diff (fun u => f.localLaw b u (fun x => φ (x + z i))) := by
  rw [law_grFn]
  simp [law_shift,Band.law_gr _ _ hb,Band.diff]

lemma localLaw_grShift [IsModularLattice L] (hb : IsMod b) (u : s.lat) (φ : ℝ → ℝ) :
    (s.grShift z f).localLaw (s.grFn b) u φ =
      ∑ i, (f.localLaw b (u i) (fun x => φ (x + z i)) -
        f.localLaw b (s.band i).lo (fun x => φ (x + z i))) := by
  rw [localLaw_grFn]
  simp [localLaw_shift,Band.localLaw_gr _ _ hb]

@[simp] lemma gr_shift (a) : s.gr (f.shift a) = (s.gr f).shift a := rfl
@[simp] lemma gr_const (a) : s.gr (const a) = const a := map_const _ s.isMap_proj _
@[simp] lemma gr_zero : s.gr 0 = 0 := s.gr_const _
@[simp] lemma gr_scale (a) : s.gr (f.scale a) = (s.gr f).scale a :=
  map_scale _ _ s.isMap_proj _

lemma call_grShift_eq (b : L → ℝ) (t) :
    (s.grShift z f).call (s.grShift z g) (s.grFn b) t = (s.gr f).call (s.gr g) (s.grFn b) t := by
  simp [call,pair_grFn,pair_shift]

variable [IsModularLattice L]

lemma call_gr (hb : IsVol b) (t) :
    (s.gr f).call (s.gr g) (s.grFn b) t ≤ f.call g b t := by
  rw [call_lovasz _ _ (s.isMod_grFn hb.modular),call_lovasz _ _ hb.modular,← gr_shift,
    lovasz_gr _ _ hb.modular, ← s.lovasz_gr (f ⊔ g.shift t) hb.modular]
  exact sub_le_sub (lovasz_mono (s.isVol_grFn hb).mono
    (sup_le (s.gr_mono le_sup_left) (s.gr_mono le_sup_right))) le_rfl

lemma call_grShift (hb : IsVol b) (t) :
    (s.grShift z f).call (s.grShift z g) (s.grFn b) t ≤ f.call g b t := by
  rw [call_grShift_eq]
  exact s.call_gr f g hb _

lemma mgf_grShift (hb : IsVol b) :
    (s.grShift z f).mgf (s.grShift z g) (s.grFn b) ≤ f.mgf g b :=
  mgf_le_of_call (s.call_grShift f g z hb)

lemma dsq_gr (hb : IsVol b) :
    (s.gr f).dsq (s.gr g) (s.grFn b) ≤ f.dsq g b :=
  dsq_le_of_call (s.call_gr f g hb) (s.call_gr g f hb)

lemma sum_dsq_gr (hb : IsVol b) :
    ∑ i, ((s.band i).gr f).dsq ((s.band i).gr g) ((s.band i).grFn b) ≤ f.dsq g b := by
  simpa [dsq,pair_grFn] using s.dsq_gr f g hb

lemma gap_gr (hb : IsVol b) :
    (s.gr f).gap (s.gr g) (s.grFn b) ≤ f.gap g b :=
  gap_le_of_call (s.call_gr f g hb) (s.call_gr g f hb)

end Series

section Jumps

/-- Jump interval. -/
@[expose] def jumpBand (x : ℝ) : Band L := ⟨f.strict x,f.level x,f.strict_le_level x⟩

@[simp] lemma jumpBand_lo (x) : (f.jumpBand x).lo = f.strict x := rfl
@[simp] lemma jumpBand_hi (x) : (f.jumpBand x).hi = f.level x := rfl
lemma jumpBand_diff (b : L → ℝ) (x) : (f.jumpBand x).diff b = f.jump b x := rfl

@[expose] def jumpSeries : Series L f.jumps where
  band x := f.jumpBand x
  tel b := by
    simp only [jumpBand_diff]
    simpa [Finset.sum_attach] using f.sum_jump b f.jumps_grid

@[simp] lemma jumpSeries_band (x) : f.jumpSeries.band x = f.jumpBand x := rfl

lemma level_add_le_strict_sup (x y) :
    (f+g).level (x+y) ≤ f.strict x ⊔ g.level y := by
  refine level_add_le_iff.mpr ?_
  intro a b h
  rcases lt_or_ge x a with ha|ha
  · exact inf_le_left.trans ((f.level_le_strict ha).trans le_sup_left)
  · exact inf_le_right.trans ((g.antitone (by linarith)).trans le_sup_right)

namespace Band
variable {f} (B : Band L) {x : ℝ}

lemma shift_le_gr_add (hf : B.hi ≤ f.level x) :
    (B.gr g).shift x ≤ B.gr (f+g) := by
  intro a
  rw [level_shift,level_gr,level_gr]
  rw [← lat.coe_le,coe_proj,coe_proj]
  refine sup_le_sup (le_inf ?_ inf_le_right) le_rfl
  exact (le_inf (inf_le_right.trans hf) inf_le_left).trans (inf_le_level_add (by linarith))

lemma gr_add_le_shift [IsModularLattice L] (hf : f.strict x ≤ B.lo) :
    B.gr (f+g) ≤ (B.gr g).shift x := by
  intro a
  rw [level_shift,level_gr,level_gr]
  rw [← lat.coe_le,coe_proj,coe_proj]
  apply sup_le _ le_sup_right
  rw [sup_comm _ B.lo,← sup_inf_assoc_of_le _ B.le]
  apply inf_le_inf _ le_rfl
  simpa using (f.level_add_le_strict_sup g x (a-x)).trans (sup_le_sup hf le_rfl)

lemma const_le_gr (hf : B.hi ≤ f.level x) :
    const x ≤ B.gr f := by
  simpa [zero_eq] using B.shift_le_gr_add 0 hf

lemma gr_le_const (hf : f.strict x ≤ B.lo) :
    B.gr f ≤ const x := by
  intro y
  rw [level_const]
  split
  · exact le_top
  · next h =>
    rw [level_gr,← lat.coe_le,coe_proj,lat.coe_bot]
    exact sup_le (inf_le_left.trans ((f.level_le_strict (not_le.mp h)).trans hf)) le_rfl

end Band

@[simp] lemma jumpBand_gr (x) :
    (f.jumpBand x).gr f = const x :=
  le_antisymm ((f.jumpBand x).gr_le_const le_rfl) ((f.jumpBand x).const_le_gr le_rfl)

lemma jumpBand_gr_add [IsModularLattice L] (x) :
    (f.jumpBand x).gr (f+g) = ((f.jumpBand x).gr g).shift x :=
  le_antisymm ((f.jumpBand x).gr_add_le_shift g le_rfl) ((f.jumpBand x).shift_le_gr_add g le_rfl)

end Jumps

/-- Series presented by decreasing chain. -/
structure Descent (L : Type*) [Lattice L] [BoundedOrder L] (n : ℕ) where
  cut : Fin (n+1) → L
  anti : Antitone cut
  top : cut 0 = ⊤
  bot : cut (Fin.last n) = ⊥

namespace Descent
variable {n : ℕ} (d : Descent L n)

@[expose] def series : Series L (Fin n) where
  band i := ⟨d.cut i.succ, d.cut i.castSucc, d.anti (show i.castSucc ≤ i.succ from Nat.le_succ _)⟩
  tel b := by
    have h := (Fin.sum_univ_castSucc (fun i => b (d.cut i))).symm.trans
      (Fin.sum_univ_succ _)
    rw [d.top,d.bot] at h
    change ∑ i : Fin n, (b (d.cut i.castSucc) - b (d.cut i.succ)) = _
    rw [Finset.sum_sub_distrib]
    linarith only [h]

@[simp] lemma series_lo (i) : (d.series.band i).lo = d.cut i.succ := rfl
@[simp] lemma series_hi (i) : (d.series.band i).hi = d.cut i.castSucc := rfl

lemma sup_eq : Finset.univ.sup (fun i : Fin n => d.cut i.castSucc) = ⊤ := by
  cases n with
  | zero => simpa using (d.bot.symm.trans d.top)
  | succ n => exact top_unique (Finset.le_sup_of_le (b := 0) (Finset.mem_univ _) d.top.ge)

def score (z : Fin n → ℝ) :=
  atoms Finset.univ z (fun i => d.cut i.castSucc) d.sup_eq

lemma grid_score (z) : (d.score z).Grid (Finset.univ.image z) := grid_atoms ..

variable {z : Fin n → ℝ}

lemma level_score (hz : StrictMono z) (i) :
    (d.score z).level (z i) = d.cut i.castSucc := by
  unfold score
  refine le_antisymm (level_atoms_le_iff.mpr fun _ _ h => d.anti ?_) ?_
  · exact hz.le_iff_le.mp h
  · exact le_level_atoms (h := d.sup_eq) (w := z) (i := i) (Finset.mem_univ _) le_rfl

lemma strict_score (hz : StrictMono z) (i) :
    (d.score z).strict (z i) = d.cut i.succ := by
  rw [score,strict_atoms]
  refine le_antisymm (Finset.sup_le fun j hj => d.anti ?_) ?_
  · have h := hz.lt_iff_lt.mp (Finset.mem_filter.mp hj).2
    exact h
  by_cases h : i.val+1 < n
  · let j : Fin n := ⟨_,h⟩
    have hij : i < j := Nat.lt_succ_self _
    exact Finset.le_sup_of_le (b := j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz hij⟩) le_rfl
  · have he : i.succ = Fin.last n := Fin.ext (show i.val+1 = n by omega)
    rw [he,d.bot]
    exact bot_le

lemma law_score (hz : StrictMono z) (b : L → ℝ) (φ) :
    (d.score z).law b φ = ∑ i, (d.series.band i).diff b * φ (z i) := by
  rw [law_eval _ _ (d.grid_score z), Finset.sum_image hz.injective.injOn]
  simp [jump,d.level_score hz,d.strict_score hz,Band.diff]

lemma lovasz_score (hz : StrictMono z) (b : L → ℝ) :
    (d.score z).lovasz b = ∑ i, (d.series.band i).diff b * z i := by
  rw [← law_id,d.law_score hz]

lemma score_mono {z' : Fin n → ℝ} (h : z ≤ z') : d.score z ≤ d.score z' :=
  atoms_le_iff.mpr fun _ hi => le_level_atoms (h := d.sup_eq) hi (h _)

lemma const_le_score {t} (h : ∀ i, t ≤ z i) : const t ≤ d.score z := by
  rw [const_le_iff]
  refine top_unique (d.sup_eq.ge.trans (Finset.sup_le fun i hi => ?_))
  exact le_level_atoms (h := d.sup_eq) (w := z) (i := i) hi (h i)

lemma score_le_const {t} (h : ∀ i, z i ≤ t) : d.score z ≤ const t :=
  atoms_le_iff.mpr fun i _ => by simp [h]

end Descent

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
