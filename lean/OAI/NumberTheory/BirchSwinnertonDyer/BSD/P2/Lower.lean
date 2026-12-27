module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Fence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Poly
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Bounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.BV

/-!
# Piecewise-constant seams for step arguments
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Set Filter Topology

variable {F : Level} {G H : Fence} {p q : Profile} {d : ℝ}

/-- p is piecewise constant away from fence posts. -/
def Fence.Cuts (G : Fence) (p : Profile) : Prop :=
  ∀ ⦃x y⦄, G.Co x y → ∀ g, p ⟨x,g⟩ = p ⟨y,g⟩

lemma Fence.Cuts.mono (h : G.Cuts p) (sub : G.posts ⊆ H.posts) : H.Cuts p :=
  fun _ _ co => h fun _ ha => co _ (sub ha)

lemma Fence.Cuts.down (h : G.Cuts p) {x y} (co : G.Co x y) (g : F.G) :
    p.down F ⟨x,g⟩ = p.down F ⟨y,g⟩ := h co _

namespace Profile

def Stepped (p : Profile) : Prop := ∃ G : Fence, G.Cuts p

lemma Stepped.zero : Stepped 0 :=
  ⟨Fence.dyadic zero_lt_one 0, fun _ _ _ _ => rfl⟩

lemma Stepped.two (h : p.Stepped) (k : q.Stepped) : ∃ G : Fence, G.Cuts p ∧ G.Cuts q := by
  obtain ⟨G,h⟩ := h
  obtain ⟨H,k⟩ := k
  exact ⟨G.union H, h.mono (Fence.union_left ..), k.mono (Fence.union_right ..)⟩

lemma Stepped.add (h : p.Stepped) (k : q.Stepped) : (p + q).Stepped := by
  obtain ⟨G,h,k⟩ := h.two k
  exact ⟨G, fun _ _ co g => congrArg₂ (· + ·) (h co g) (k co g)⟩

lemma Stepped.inf (h : p.Stepped) (k : q.Stepped) : (p ⊓ q).Stepped := by
  obtain ⟨G,h,k⟩ := h.two k
  exact ⟨G, fun _ _ co g => congrArg₂ min (h co g) (k co g)⟩

lemma Stepped.smul (h : p.Stepped) (r : ℝ) : (r • p).Stepped := by
  obtain ⟨G,h⟩ := h
  exact ⟨G, fun _ _ co g => congrArg (r * ·) (h co g)⟩

lemma Stepped.repeats (h : p.Stepped) (hc : p.Compact) (hd : 0 < d) :
    ∃ G : Fence, G.Cuts p ∧ G.Repeats d := by
  obtain ⟨G,h⟩ := h
  obtain ⟨L,hL⟩ := hc
  obtain ⟨H,sub,r⟩ := Fence.exists_posts hd (((G.finite (-L) L).insert (-L)).insert L)
  refine ⟨H, fun x y co g => ?_, r⟩
  rcases co L (sub (.inl rfl)) with hi|hi
  · rcases co (-L) (sub (.inr (.inl rfl))) with lo|lo
    · rw [not_imp_comm.mp (hL _), not_imp_comm.mp (hL _)]
      · exact fun ha => lo.2.not_ge (abs_le.mp ha).1
      · exact fun ha => lo.1.not_ge (abs_le.mp ha).1
    refine h (fun a ha => ?_) g
    rcases le_total (-L) a with low|low
    · rcases le_total a L with high|high
      · exact co a (sub (.inr (.inr ⟨ha,low,high⟩)))
      · exact .inl ⟨hi.1.trans_le high, hi.2.trans_le high⟩
    · exact .inr ⟨low.trans_lt lo.1, low.trans_lt lo.2⟩
  rw [not_imp_comm.mp (hL _), not_imp_comm.mp (hL _)]
  · exact fun ha => hi.2.not_ge (abs_le.mp ha).2
  · exact fun ha => hi.1.not_ge (abs_le.mp ha).2

lemma Lsc.sliced (h : p.Lsc) (g : GQ) : LowerSemicontinuous fun t => p ⟨t,g⟩ :=
  h.lsc.comp (TimeType.continuous_mk continuous_id' continuous_const)

end Profile

namespace Fence

open Profile

def stream (G : Fence) (p : Profile) (z : TimeAxis) : ℝ :=
  G.val (fun t => p ⟨t,z.g⟩) z.t

lemma stream_bounds (G : Fence) (hp : p.Lsc) (z : TimeAxis) :
    0 ≤ stream G p z ∧ stream G p z ≤ p z := by
  obtain ⟨t,_,e⟩ := (G.least (hp.sliced z.g) z.t).1
  exact ⟨(hp.nonneg ⟨t,z.g⟩).trans e.le, val_le (hp.sliced _) (mem_star _ _)⟩

lemma stream_res (G : Fence) (hp : p.AtLevel F) {g g' : GQ} (he : F.res g = F.res g') (x) :
    stream G p ⟨x,g⟩ = stream G p ⟨x,g'⟩ :=
  congrArg (G.val · x) (funext fun _ => hp (TimeType.ext rfl he))

lemma stream_level (G : Fence) (hp : p.AtLevel F) :
    Function.FactorsThrough (stream G p) F.resTime := by
  rintro ⟨x,g⟩ ⟨y,k⟩ h
  have : x = y := congrArg TimeType.t h
  subst y
  exact stream_res G hp (congrArg TimeType.g h) _

open Classical in
/-- Open-cell values: minimum on the closed cell. Fence-post values:
minimum of the two flanking values. -/
def lower (G : Fence) (p : Profile) : Profile :=
  if hp : p.Lsc then {
    toFun := stream G p
    level' := p.level.imp fun _ h => stream_level G h
    meas := fun g => (G.lsc (hp.sliced g)).measurable
    tail := p.tail.mono fun z => by
      obtain ⟨hn,hl⟩ := stream_bounds G hp z
      exact (abs_of_nonneg hn).le.trans (hl.trans (le_abs_self _))
  }
  else 0

lemma lower_apply (G : Fence) (hp : p.Lsc) (z) :
    G.lower p z = G.val (fun t => p ⟨t,z.g⟩) z.t := by
  rw [lower,_root_.dite_eq_left hp]
  rfl

lemma lower_le (G : Fence) (hp : p.Lsc) : G.lower p ≤ p :=
  fun z => (G.lower_apply hp z).le.trans (stream_bounds G hp z).2

lemma lower_nonneg (G : Fence) (hp : p.Lsc) : 0 ≤ G.lower p :=
  fun z => (stream_bounds G hp z).1.trans (G.lower_apply hp z).ge

lemma lower_zero (G : Fence) (hp : p.Lsc) {z : TimeAxis} (hz : p z = 0) :
    G.lower p z = 0 := le_antisymm ((G.lower_le hp z).trans hz.le) (G.lower_nonneg hp z)

lemma cuts_lower (G : Fence) (hp : p.Lsc) : G.Cuts (G.lower p) := by
  intro x y co g
  rw [G.lower_apply hp,G.lower_apply hp]
  exact co.val _

lemma lower_lsc (G : Fence) (hp : p.Lsc) : (G.lower p).Lsc := by
  refine ⟨⟨G.lower_nonneg hp, hp.compact.mono (fun _ => G.lower_zero hp)⟩, ?_⟩
  obtain ⟨F,hF⟩ := p.level
  intro z a haz
  rw [G.lower_apply hp] at haz
  have hg : ∀ᶠ y in 𝓝 z, F.res y.g = F.res z.g :=
    (F.continuous_res.comp TimeType.continuous_g).continuousAt.eventually
      (show ∀ᶠ g in 𝓝 (F.res z.g), g = F.res z.g from by simp [nhds_discrete])
  filter_upwards [hg, TimeType.continuous_t.continuousAt.eventually
    (G.lsc (hp.sliced _) _ _ haz)] with y he hy
  rw [G.lower_apply hp]
  exact lt_of_lt_of_eq hy (stream_res G hF he.symm _)

lemma variation (hp : p.Lsc) (bv : p.BV) :
    ∃ C, ∀ G : Fence, (G.lower p).HasVariation C := by
  obtain ⟨b,hb⟩ := hp.compact
  obtain ⟨c,hc⟩ := bv.exists_hasVariation
  have raw := hc.raw fun z hz => (abs_le.mp (hb z hz)).1
  refine ⟨2 * Real.exp (b/2) * (2 * Real.exp (- -b/2)*c), fun G =>
    Profile.hasVariation_of_raw (fun z hz =>
      (abs_le.mp (hb z (mt (G.lower_zero hp) hz))).2) fun g => ?_⟩
  obtain ⟨s,hs,e⟩ := G.selector (hp.sliced g)
  simpa only [G.lower_apply hp, e, Function.comp_apply] using (raw g).comp_mono hs

lemma lower_reg (G : Fence) (hp : p.Regular F) : (G.lower p).Regular F := by
  refine ⟨G.lower_lsc hp.lsc, ((variation hp.lsc hp.bv).choose_spec G).bv, ?_⟩
  rw [lower, _root_.dite_eq_left hp.lsc]
  exact stream_level G hp.atLevel

lemma lower_mono (hp : p.Lsc) (sub : G.posts ⊆ H.posts) :
    G.lower p ≤ H.lower p := by
  intro z
  rw [G.lower_apply hp,H.lower_apply hp]
  exact vals (hp.sliced _) (star_anti sub _)

lemma mono_lower (hd : 0 < d) (hp : p.Lsc) :
    Monotone fun n => (dyadic hd n).lower p :=
  fun _ _ le => lower_mono hp (mono_dyadic hd le)

lemma tendsto_lower (hd : 0 < d) (hp : p.Lsc) (z) :
    Tendsto (fun n => (dyadic hd n).lower p z) atTop (𝓝 (p z)) := by
  simp_rw [lower_apply _ hp]
  exact tendsto_dyadic hd (hp.sliced _) _

end Fence

namespace Rx

open MeasureTheory

variable {P Q A B : Rx} {f g : ℕ → Rx}

/-- Step data (x-pins allowed). On open cells the seam is constant;
at endpoints it obeys the lsc condition. -/
structure Steps (F : Level) (P : Rx) : Prop extends P.Reg F where
  stepped : P.seam.Stepped

lemma Steps.zero : Steps F 0 := ⟨.zero,.zero⟩

lemma Steps.add (h : P.Steps F) (k : Q.Steps F) : (P + Q).Steps F :=
  ⟨h.toReg.add k.toReg,h.stepped.add k.stepped⟩

lemma Steps.sum {ι : Type*} {s : Finset ι} {f : ι → Rx}
    (h : ∀ i ∈ s, (f i).Steps F) : (∑ i ∈ s, f i).Steps F :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma Steps.inf (h : P.Steps F) (k : Q.Steps F) : (P ⊓ Q).Steps F :=
  ⟨h.toReg.inf k.toReg,h.stepped.inf k.stepped⟩

lemma Steps.mono (h : P.Steps F) {E : Level} (le : F ≤ E) : P.Steps E :=
  ⟨h.toReg.mono le,h.stepped⟩

lemma Steps.smul (h : P.Steps F) (hd : 0 ≤ d) : (d • P).Steps F :=
  ⟨h.toReg.smul hd,h.stepped.smul d⟩

lemma Reg.reseam (h : P.Reg F) (hp : p.Regular F) : Reg F {P with seam := p} :=
  ⟨⟨hp.nonneg,h.nonneg.2⟩,h.pin,h.y,hp,⟨hp.atLevel,h.level.x,h.level.y⟩⟩

/-- Removes only endpoint (or other null-set) weight. -/
structure Trim (P A : Rx) : Prop where
  le : A ≤ P
  pins : A.pins = P.pins
  ae : A.seam =ᵐ[volume] P.seam

lemma Trim.refl : P.Trim P := ⟨le_rfl,rfl,.rfl⟩

lemma Trim.trans (h : P.Trim A) (k : A.Trim B) : P.Trim B :=
  ⟨k.le.trans h.le,k.pins.trans h.pins,k.ae.trans h.ae⟩

lemma Trim.inf (h : P.Trim A) (k : P.Trim B) : P.Trim (A ⊓ B) := by
  refine ⟨inf_le_of_left_le h.le, by simp [h.pins,k.pins], ?_⟩
  filter_upwards [h.ae,k.ae] with z hz hz' using
    show min (A.seam z) (B.seam z) = _ by rw [hz,hz',min_self]

/-- Approximation from below with bounded variation. -/
structure Riser (F : Level) (P : Rx) (f : ℕ → Rx) : Prop where
  limit : P.Reg F
  reg : ∀ n, (f n).Reg F
  le : ∀ n, f n ≤ P
  pins : ∀ n, (f n).pins = P.pins
  variation : ∃ C, ∀ n, (f n).seam.HasVariation C
  tendsto : ∀ᵐ z, Tendsto (fun n => (f n).seam z) atTop (𝓝 (P.seam z))

namespace Riser

lemma const (h : P.Reg F) : P.Riser F (fun _ => P) := by
  obtain ⟨C,hC⟩ := h.reg.bv.exists_hasVariation
  exact ⟨h,fun _ => h,fun _ => le_rfl,fun _ => rfl,⟨C,fun _ => hC⟩,
    .of_forall fun _ => tendsto_const_nhds⟩

lemma add (h : P.Riser F f) (k : Q.Riser F g) :
    (P + Q).Riser F (fun n => f n + g n) := by
  obtain ⟨C,hC⟩ := h.variation
  obtain ⟨D,hD⟩ := k.variation
  exact ⟨h.limit.add k.limit, fun n => (h.reg n).add (k.reg n), fun n => add_le_add (h.le n) (k.le n),
    fun n => congrArg₂ (· + ·) (h.pins n) (k.pins n),
    ⟨C+D, fun n => (hC n).add (hD n)⟩, (h.tendsto.and k.tendsto).mono fun _ hz => hz.1.add hz.2⟩

lemma untrim (h : A.Riser F f) (k : P.Trim A) (hp : P.Reg F) : P.Riser F f :=
  ⟨hp,h.reg,fun n => (h.le n).trans k.le, fun n => (h.pins n).trans k.pins,
    h.variation, (h.tendsto.and k.ae).mono fun _ hz => hz.2 ▸ hz.1⟩

lemma mu (h : P.Riser F f) : Tendsto (fun n => (f n).mu) atTop (𝓝 P.mu) := by
  have ex n : (f n).x = P.x := congrArg Prod.fst (h.pins n)
  simp_rw [Rx.mu,ex]
  refine Tendsto.add_const _ (tendsto_integral_of_dominated_convergence _
    (fun n => (f n).seam.integrable.aestronglyMeasurable) P.seam.integrable
    (fun n => .of_forall fun z => ?_) h.tendsto)
  exact (Real.norm_of_nonneg ((h.reg n).reg.nonneg z)).le.trans ((h.le n).1 z)

lemma nu (h : P.Riser F f) : Tendsto (fun n => (f n).nu) atTop (𝓝 P.nu) := by
  have ey n : (f n).y = P.y := congrArg Prod.snd (h.pins n)
  simp_rw [Rx.nu,ey]
  refine Tendsto.add_const _ (tendsto_integral_of_dominated_convergence _
    (fun n => (f n).seam.integrable_R.aestronglyMeasurable) P.seam.integrable_R
    (fun n => .of_forall fun z => ?_) (h.tendsto.mono fun z hz => hz.const_mul _))
  exact (Real.norm_of_nonneg (mul_nonneg z.R_pos.le ((h.reg n).reg.nonneg z))).le.trans
    (mul_le_mul_of_nonneg_left ((h.le n).1 z) z.R_pos.le)

lemma packet (h : P.Riser F f) :
    Tendsto (fun n => ((f n).seam-P.seam).energy) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := h.variation
  obtain ⟨D,hD⟩ := h.limit.reg.bv.exists_hasVariation
  apply Profile.tendsto_energy_zero
    (.of_forall fun n => (h.reg n).level.seam.sub h.limit.level.seam)
    (.of_forall fun n => (hC n).sub hD)
  rw [← integral_zero (α := TimeAxis) (μ := volume) ℝ]
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    (Profile.integrable_bal _).abs.aestronglyMeasurable) P.seam.integrable_bal
    (fun n => .of_forall fun z => ?_) (h.tendsto.mono fun z hz => ?_)
  · rw [Real.norm_eq_abs,abs_abs]
    change |Real.exp _ * ((f n).seam z - P.seam z)| ≤ Real.exp _ * _
    rw [abs_mul,abs_of_pos (Real.exp_pos _),
      abs_of_nonpos (sub_nonpos.mpr (show (f n).seam z ≤ P.seam z from (h.le n).1 z)), neg_sub]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ ((h.reg n).reg.nonneg z)) (Real.exp_pos _).le
  · have hd := ((hz.sub_const (P.seam z)).const_mul (Real.exp (z.t/2))).abs
    rw [sub_self,mul_zero,abs_zero] at hd
    exact hd

lemma energy (h : P.Riser F f) :
    Tendsto (fun n => (f n).seam.energy) atTop (𝓝 P.seam.energy) :=
  Profile.tendsto_energy_of_sub h.limit.reg.bv (.of_forall fun n => (h.reg n).reg.bv) h.packet

lemma contact (h : P.Riser F f) (k : Q.Riser F g) :
    Tendsto (fun n => (f n).contact (g n)) atTop (𝓝 (P.contact Q)) :=
  ((h.mu.mul k.nu).add (h.nu.mul k.mu)).sub
    (((h.add k).energy.sub h.energy).sub k.energy)

lemma predLen (h : P.Riser F f) (a b) :
    Tendsto (fun n => (f n).predLen a b) atTop (𝓝 (P.predLen a b)) :=
  ((h.mu.const_sub a).mul (h.nu.const_sub b)).sub h.energy

end Riser

/-- Lower approximation of the seam (pins unchanged). -/
def lower (P : Rx) (G : Fence) : Rx := {P with seam := G.lower P.seam}

lemma Reg.lower (h : P.Reg F) (G) : (P.lower G).Steps F :=
  ⟨h.reseam (G.lower_reg h.reg), G, G.cuts_lower h.reg.lsc⟩

lemma Reg.riser (h : P.Reg F) (hd : 0 < d) :
    P.Riser F (fun n => P.lower (Fence.dyadic hd n)) := by
  obtain ⟨C,hC⟩ := Fence.variation h.reg.lsc h.reg.bv
  exact ⟨h,fun _ => (h.lower _).toReg,
    fun _ => ⟨Fence.lower_le _ h.reg.lsc,le_rfl⟩,fun _ => rfl,
    ⟨C,fun _ => hC _⟩, .of_forall (Fence.tendsto_lower hd h.reg.lsc)⟩

end Rx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
