module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Finance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HeightAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Rekey
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.GBridgeAPI

/-!
# Archimedean focus

Fix a column (target vector). Given collision-duration ratio limit:

* Request geometric bridges of suitable strength. Divide the target
  logarithm by m in a given sector, to get a chain. This works locally.
* Choose arc logarithms agreeing with the given logs locally; then on
  this neighborhood, survival forces no difference of the grid labels.
  Thus live words have color exactly given by the target vector.
* Take a finite partition, a layout of local solutions.
  Financed matinees give the corresponding festivals.

Then we fit this construction to the parameters requested for a mill.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Columns

open Common P2 Interp Topology
open scoped Common.Analytic

local notation "Ω" => AlgebraicClosure ℚ

variable {Y : GS ℚ} {a : Shape} {M : OneMotive Y a}

lemma arc_preset [Y.IsSemiAV] (x : Y.pts Ω) (z : Y.LieOver ℂ) :
    ∃ L : Arc Y x, ∀ γ, Y.mapPts γ.emb x = Y.expOver ℂ z → L.z γ = z := by
  have aux (p : Y.pts ℂ) : ∃ v, Y.expOver ℂ v = p ∧ (p = Y.expOver ℂ z → v = z) := by
    by_cases h : p = Y.expOver ℂ z
    · exact ⟨z,h.symm,fun _ => rfl⟩
    obtain ⟨v,hv⟩ := OneMotive.HasEndpoints.exp_surjective p
    exact ⟨v,hv,fun hp => (h hp).elim⟩
  choose f hf h using aux
  exact ⟨⟨(sectorPts x).map f,fun _ => hf _⟩, fun _ => h _⟩

lemma small_arc [Y.IsSemiAV] (M : OneMotive Y a) (e : M.shape → ℤ)
    (V : Set (Y.LieOver ℂ)) (hV : V ∈ 𝓝 (0 : Y.LieOver ℂ)) (γ : ArchSector) :
    ∃ (m : ℕ+) (x : Y.pts Ω) (v : Y.LieOver ℂ),
      (m : ℕ) • x = Y.extend ℚ Ω (M.points (M.proj e)) ∧
      v ∈ V ∧ (m : ℕ) • v = M.perZ e ∧
      Y.mapPts γ.emb x = Y.expOver ℂ v := by
  have ht : Filter.Tendsto (fun n : ℕ => (n : ℂ)⁻¹ • M.perZ e) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const (M.perZ e)
  obtain ⟨n,hv,hn⟩ := ((ht.eventually hV).and (Filter.eventually_gt_atTop 0)).exists
  refine ⟨⟨n,hn⟩,γ.gal⁻¹ • M.endpoint n e,_,?_,hv,?_,?_⟩
  · rw [smul_comm]
    change γ.gal⁻¹ • n • M.endpoint n e = _
    rw [M.smul_endpoint hn.ne', GS.smul_extend]
  · exact (Nat.cast_smul_eq_nsmul ℂ n _).symm.trans
      (smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn.ne') _)
  · rw [pts_emb,smul_inv_smul,M.map_endpoint]

namespace Rigging

section on

variable [Y.IsSemiAV] {L : GLimits}

def ArchOn (T : Rigging M L) (e : M.shape → ℤ) (H : ℝ) (y : PlaceOver arch) : Prop :=
  T.roster.origin.base (sector y) = e ∧
  ∀ i, (T.roster.leg i).G.ArchFocus (sector y).emb
    ((T.roster.leg i).arc.z (sector y)) L.c H

lemma arch_on (e : M.shape → ℤ) (H : ℝ)
    (n : ℕ+) {x : Y.pts Ω} (hx : (n : ℕ) • x = Y.extend ℚ Ω (M.points (M.proj e)))
    (A : GChain Y L x) (y : PlaceOver arch) (z)
    (hz : (n : ℕ) • (∑ i, z i) = M.perZ e) (ha : A.ArchNear (sector y).emb z H) :
    ∃ (T : Rigging M L), T.roster.base.width ≤ grant L ∧
      ∃ U : Zone arch, y ∈ U ∧ ∀ y' ∈ U, T.ArchOn e H y' := by
  obtain ⟨hw,s,hs⟩ := ha
  obtain ⟨U,hy,hU⟩ := zone_agree y s (fun y' c => (sector y').emb c)
    (fun c => (ArchSector.eval c).isLocallyConstant.comp_continuous sector.continuous)
  choose arc he using fun i => arc_preset (A.δ i) (z i)
  let T : Rigging M L := ⟨x,A,arc,n,M.proj e,hx⟩
  refine ⟨T,T.width hw,U,hy,fun y' hy' => ?_⟩
  have hf i := hs (sector y').emb (hU y' hy') i
  have hz' i : (arc i).z (sector y') = z i := he i _ (hf i).1
  constructor
  · change M.vec (M.proj e) ((n : ℕ) • (∑ i, (arc i).z) (sector y')) = e
    rw [loc_sum]
    simp_rw [hz',hz,M.vec_perZ]
  · intro i
    change (A.leg i).ArchFocus _ ((arc i).z _) _ _
    rw [hz']
    exact hf i

variable (T : Rigging M L) {e : M.shape → ℤ} {U : Zone arch}
    {ρ H : ℝ} (hH : ∀ i, constant (L.M i) * (L.c + ρ) < H)
    (hon : ∀ y ∈ U, T.ArchOn e H y)
include hon

omit [Y.IsSemiAV] in
lemma fair_arch : T.roster.Fair U (grant L) :=
  T.fair (fun y hy i => (((hon y hy).2 i).2 y.val (here_sector y)).1)

include hH

lemma echo {s t : ℝ} (m : Matinee arch s t s)
    (hm : m.duration / m.r.w ≤ ρ)
    (hf : m.Funds T.roster U) :
    ∃ D, (m.game hf D).Echo e := by
  let D : T.roster.Clash m.r arch m.duration := fun i =>
    ⟨fun l => U ⊓ zoneOf (localize ((T.roster.leg i).shade m.r M l)) {0}ᶜ,
      fun l y hy => (T.roster.leg i).cut_arch m.r M m.duration m.duration_nonneg
        _ y.property (sector y) (here_sector y)
        ((hon y hy.1).2 i) (T.strong hH hm i) l hy.2⟩
  refine ⟨D, ?_, fun w y hl => ?_⟩
  · exact _root_.ite_eq_left rfl
  have hh i : (T.roster.leg i).shade m.r M (w i) (sector y) = 0 :=
    of_not_not fun h => T.roster.single_live m.r D w y hl.2 i ⟨hl.1,h⟩
  change T.roster.color m.r w (sector y) = e
  rw [Roster.color,Origin.coloring_apply,(hon y hl.1).1,Roster.shade,loc_sum,
    Finset.sum_eq_zero (fun i _ => hh i),smul_zero,add_zero]

end on
end Rigging

variable [Y.IsSplitSemiAV] (M)

/-- All matinees meeting these allowances can reproduce a given vector. -/
def Echoable (e : M.shape → ℤ) (d ρ b : ℝ) : Prop :=
  ∀ {s t} (m : Matinee arch s t s), m.Welcome d d ρ →
    ∃ F : Festival M arch s t s, F.Booked m b ∧ F.Echo e

lemma Echoable.mono {M : OneMotive Y a} {e d d' ρ b b'}
    (h : Echoable M e d ρ b) (hd : d ≤ d') (hb : b ≤ b') :
    Echoable M e d' ρ b' := by
  intro s t m hm
  obtain ⟨F,hF,he⟩ := h m (hm.mono hd hd)
  exact ⟨F,⟨hF.round,hF.paid,fun _ h => hF.lite _ (hb.trans h)⟩,he⟩

lemma echoable (e : M.shape → ℤ) :
    ∃ d, ∀ ρ, ∃ b, Echoable M e d ρ b := by
  obtain ⟨L,h⟩ := exists_gChain_arch Y (Y.extend ℚ Ω (M.points (M.proj e)))
  refine ⟨Rigging.grant L,fun ρ => ?_⟩
  obtain ⟨H,hH⟩ := Rigging.strength L ρ
  obtain ⟨V,hV,hv⟩ := h H
  obtain ⟨J,hJ⟩ := exists_layout (v := arch)
    (fun A U => ∃ T : Rigging M L, A = T.roster ∧
      T.roster.base.width ≤ Rigging.grant L ∧ ∀ y ∈ U, T.ArchOn e H y)
    (fun y => by
      obtain ⟨n,x,v,hx,vV,vn,xv⟩ := small_arc M e V hV (sector y)
      obtain ⟨A,z,hz,ha⟩ := hv _ _ vV _ ⟨n,hx⟩ xv
      obtain ⟨T,hw,U,hy,hU⟩ := Rigging.arch_on (M := M) e H n hx A y z
        (by rw [hz,vn]) ha
      exact ⟨U,hy,T.roster,fun _ h => ⟨T,rfl,hw,fun _ h' => hU _ (h h')⟩⟩)
  obtain ⟨b,hb⟩ := J.light
  refine ⟨b,fun m hm => J.play hb m (fun G => G.Echo e) (fun i => ?_)⟩
  obtain ⟨T,hT,hw,hU⟩ := hJ i
  rw [hT]
  exact ⟨hm.funds (T.fair_arch hU) hw,T.echo hH hU m hm.duration _⟩

def e (i : M.shape) (j : M.shape) : ℤ := if j = i then 1 else 0

lemma uniform :
    ∃ d, 1 ≤ d ∧ ∀ ρ, ∃ b, ∀ i, Echoable M (e M i) d ρ b := by
  choose c hc using fun i => echoable M (e M i)
  obtain ⟨c',hc'⟩ := (Set.finite_range c).bddAbove
  refine ⟨max c' 1, le_max_right ..,fun ρ => ?_⟩
  choose b hb using fun i => hc i ρ
  obtain ⟨b',hb'⟩ := (Set.finite_range b).bddAbove
  exact ⟨b',fun i => Echoable.mono (hb i) (le_max_of_le_left (hc' ⟨i,rfl⟩)) (hb' ⟨i,rfl⟩)⟩

namespace Arch

open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

def ratio (r : Request) := (r.t-r.s)/r.w

lemma existsMatinee (r : Request) {d : ℝ} (hd : 1 ≤ d) (hr : r.Valid d) :
    ∃ m : Matinee arch r.s r.t r.s,
      m.Welcome d d (2*⌈ratio r⌉₊ + d) ∧
      (m.r.n : ℕ) = r.N ∧
      (m.r.w : ℝ) ≤ r.w ∧ (m.r.w : ℝ)⁻¹ ≤ 2*r.w⁻¹ ∧
      m.F ≤ d * r.w ∧
      ∀ p n, m.dest (pp p n) = r.Z + fee d r.w p n := by
  obtain ⟨w,lo,hi⟩ := exists_rat_btwn (half_lt_self hr.pos)
  have hw : 0 < (w:ℝ) := (half_pos hr.pos).trans lo
  have d0 := zero_le_one.trans hd
  let m : Matinee arch r.s r.t r.s := {
    r := ⟨⟨r.N,hr.N_pos⟩, w, by exact_mod_cast hw⟩
    Q := r.Z
    F := w * d
    tax := d * r.w
    nonneg := mul_nonneg hw.le d0
    nonneg_tax := mul_nonneg d0 hr.pos.le
    focus := hr.aligned
    finish := hr.aligned
    le := hr.le
    clear := clear_arch _
  }
  have h : (w:ℝ) * d ≤ d * r.w :=
    (mul_comm ..).le.trans (mul_le_mul_of_nonneg_left hi.le d0)
  have hi' : (w:ℝ)⁻¹ ≤ 2*r.w⁻¹ := by
    simpa only [div_eq_mul_inv,mul_inv_rev,inv_inv,one_mul] using (one_div_le_one_div_of_le (half_pos hr.pos) lo.le)
  refine ⟨m,⟨(add_le_add_right h _).trans hr.width,le_rfl,h,?_⟩,rfl,hi.le,hi',h,?_⟩
  · change (r.t - (r.s - w * d))/(w:ℝ) ≤ _
    have he : r.t - (r.s - w * d) = r.t - r.s + w * d := by ring
    rw [he,add_div,mul_div_cancel_left₀ _ hw.ne']
    gcongr
    calc
      _ ≤ (r.t - r.s) * (2*r.w⁻¹) := mul_le_mul_of_nonneg_left hi' (sub_nonneg.mpr hr.le)
      _ = 2 * ratio r := by rw [mul_left_comm];rfl
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  · intro p n
    rw [Matinee.dest,levy_pp,smul_smul,fee,← mul_assoc]

private lemma monotone_majorant (b : ℕ → ℝ) :
    ∃ f : ℝ → ℝ, (∀ x, 0 ≤ f x) ∧ Monotone f ∧ ∀ x, b ⌈x⌉₊ ≤ f x := by
  refine ⟨fun x => ∑ k ∈ Finset.range (⌈x⌉₊+1), |b k|,
    fun _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_, ?_⟩
  · intro _ _ h
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by gcongr)) (fun _ _ _ => abs_nonneg _)
  intro x
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun k => |b k|)
    (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self _)))

def gauge (d : ℝ) (f : ℝ → ℝ) (r : Request) :=
  max (max (f (ratio r)) r.w) (max (2*r.w⁻¹) (d*r.w))

structure Win (r : Request) (d : ℝ) (f : ℝ → ℝ) where
  festival (i : M.shape) : Festival M arch r.s r.t r.s
  lite (i) : (festival i).Lite (gauge d f r)
  echo (i) : (festival i).Echo (e M i)
  level (i j) : (((festival i).game j).r.n : ℕ) = r.N
  paid (i j p n) : ((festival i).game j).Paid (r.Z + fee d r.w p n) (pp p n)

lemma wins :
    ∃ d, 1 ≤ d ∧ ∃ f, (∀ x, 0 ≤ f x) ∧ Monotone f ∧
    ∀ r, r.Valid d → Nonempty (Win M r d f) := by
  obtain ⟨d,hd,h⟩ := uniform M
  choose b hb using fun n : ℕ => h (2*n + d)
  obtain ⟨f,hf,hmono,hb'⟩ := monotone_majorant b
  refine ⟨d,hd,f,hf,hmono,fun r hr => ?_⟩
  obtain ⟨m,hm,hn,hw,hi,hF,he⟩ := existsMatinee r hd hr
  choose F hF' hec using fun i => hb ⌈ratio r⌉₊ i m hm
  have hlight i := (hF' i).lite (gauge d f r)
    ((hb' _).trans (le_max_of_le_left (le_max_left ..)))
    (hw.trans (le_max_of_le_left (le_max_right ..)))
    (hi.trans (le_max_of_le_right (le_max_left ..)))
    (hF.trans (le_max_of_le_right (le_max_right ..)))
  exact ⟨⟨F,hlight,hec, fun i j => by rw [(hF' i).round j]; exact hn,
    fun i j p n => (he p n) ▸ (hF' i).paid j (pp p n) (clear_arch _)⟩⟩

variable {M} {r : Request} {d : ℝ} {f : ℝ → ℝ}
  (W : Win M r d f) (R : Realization) [R.World]

def Win.pulse : RawPulse M.cof (R.sWire r.x) r.s r.t where
  col i := (W.festival i).stream R r.x
  prefix_id a b := by
    rw [(W.echo b).entry R r.x a,e]
    split <;> simp

lemma Win.lands (p : Nat.Primes) (n : ℕ) (h : p.val ^ n ∣ r.N) :
    (W.pulse R).Lands (r.Z + fee d r.w p n) p n :=
  fun b => (W.echo b).lift R r.x (fun j => by rw [W.level]; exact h)
    (fun j => W.paid b j p n)

end Arch

/-- Arch mill for a geometric generator. -/
lemma archMill (R : Realization) [R.World] :
    Nonempty (SoftMill M.cof R.plot R.sWire) := by
  obtain ⟨d,hd,f,hf,hmono,h⟩ := Arch.wins M
  let W r hr := (h r hr).some
  refine ⟨{
    d := d
    one_le := hd
    F := f
    F_nonneg := hf
    F_mono := hmono
    pulse := fun r hr => (W r hr).pulse R
    lands := fun r hr => (W r hr).lands R
    good := ?_
  }⟩
  intro I B r hr a b z ht hw hi hz hg
  have hc : Bound.ScaledModerate B.v B.T (fun i => Arch.gauge d f (r i)) :=
    (hg.max hw).max (((Bound.ScaledModerate.const ..).mul hi).max
      ((Bound.ScaledModerate.const ..).mul hw))
  dsimp only [RawPulse.entry, Arch.Win.pulse]
  exact Festival.good R _ (fun i => (W _ (hr i)).festival (b i)) hc
    (fun i => (W _ (hr i)).lite (b i)) a z ht hz

end BSD.P4.Columns


namespace BSD.P4.Columns

theorem softMill_low (R : P2.Realization) [R.World] (C : Coeff) (h : C.IsLow) :
    Nonempty (SoftMill C R.plot R.sWire) := by
  obtain ⟨Y,a,M,_,⟨k⟩⟩ := h.geometric
  obtain ⟨m⟩ := archMill M R
  exact ⟨m.rekey k.symm (fun B x => R.tidy_sWire B x)⟩

end BSD.P4.Columns

end OAI.NumberTheory.BirchSwinnertonDyer
