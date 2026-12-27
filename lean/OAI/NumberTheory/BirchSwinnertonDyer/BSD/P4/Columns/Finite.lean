module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Finance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.GBridgeAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic.TopGroup

/-!
# Finite focus

* Request geometric bridges, asking for collision through d plus the
  widening fee c. We take scale 1. Given neighborhood of zero, we
  can request collisions giving division points very close to zero.
* Given a boundary whose point is close enough, obtain an appropriate
  layout (finite partition, chains), so on each piece a live word has
  its division point in the given neighborhood.
* Festival with this layout and level ℓ^n gives a stream that feeds
  any column satisfying `TinySpec` in this neighborhood.
  Tax incurred is compensated in advance; we need target arch pole
  large enough, linear in n log ℓ.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns

open Common P2 Interp Topology
open scoped Common.Analytic

local notation "Ω" => AlgebraicClosure ℚ

lemma tiny_nhds (ι : Type*) [Fintype ι] {X : Type*}
    [TopologicalSpace X] [AddCommMonoid X] [ContinuousAdd X]
    {U : Set X} (hU : U ∈ 𝓝 (0 : X)) :
    ∃ S ∈ 𝓝 (0 : X), ∀ f : ι → X, (∀ i, f i ∈ S) → (∑ i, f i) ∈ U := by
  have h : Continuous (fun f : ι → X => ∑ i, f i) :=
    continuous_finsetSum _ (fun i _ => continuous_apply i)
  have he : {f : ι → X | ∑ i, f i ∈ U} ∈ 𝓝 (0 : ι → X) :=
    (h.tendsto 0) (show U ∈ _ from by simpa using hU)
  rw [nhds_pi,Filter.mem_pi] at he
  obtain ⟨_,_,t,ht,h⟩ := he
  exact ⟨_,Filter.iInter_mem.mpr ht,fun f hf => h (a := f)
    (fun i _ => Set.mem_iInter.mp (hf i) i)⟩

variable {Y : GS ℚ} {a : Shape} {M : OneMotive Y a}

/-- Sector data at a finite place. -/
structure Lens (p : Nat.Primes) (K : Type) [NontriviallyNormedField K] [Algebra ℚ K] where
  η : PlaceOver (.finite p) → GalAbs ℚ
  continuous : Continuous η
  e : Ω →ₐ[ℚ] K
  unit (ℓ : Nat.Primes) : ℓ ≠ p → ‖(ℓ.val : K)‖ = 1
  norm (y z) : ‖Game.embed e (η y) z‖ = y.val.abs z

variable {p : Nat.Primes} {K : Type} [NontriviallyNormedField K] [Algebra ℚ K]

namespace Lens
variable (S : Lens p K)

abbrev embed (y : PlaceOver (.finite p)) := Game.embed S.e (S.η y)

lemma agree (y : PlaceOver (.finite p)) (s : Finset Ω) :
    ∃ U : Zone (.finite p), y ∈ U ∧
      ∀ z ∈ U, ∀ x ∈ s, S.embed z x = S.embed y x :=
  zone_agree y s _ (fun x =>
    ((gal_isLocallyConstant x).comp_continuous S.continuous.inv).comp S.e)

lemma see_pt (y) (x : Y.pts Ω) :
    Y.mapPts (S.embed y) x = Y.mapPts S.e ((S.η y)⁻¹ • x) := by
  rw [GS.smul_pts,GS.mapPts_mapPts]; rfl

def see [Y.IsSemiAV] (x : Y.pts Ω) : Local (.finite p) (Y.pts K) where
  toFun y := Y.mapPts (S.embed y) x
  isLocallyConstant := (IsLocallyConstant.iff_eventually_eq _).mpr fun y => by
    have h := (S.continuous.inv.tendsto y).eventually (OneMotive.Inputs.gal_pts Y _ x)
    filter_upwards [h] with z hz
    rw [see_pt, see_pt]
    exact congrArg _ hz

include S in
lemma pp_unit (ℓ : Nat.Primes) (n : ℕ) (h : ℓ ≠ p) :
    ‖((pp ℓ n : ℕ) : K)‖ = 1 := by
  change ‖((ℓ.val ^ n : ℕ) : K)‖ = 1
  rw [Nat.cast_pow,norm_pow,S.unit ℓ h,one_pow]

end Lens

variable [CompleteSpace K]

namespace Rigging

variable {L : GLimits}

structure FinOn (T : Rigging M L) (S : Lens p K)
    (b : a → ℤ) (H : ℝ) (U : Set (Y.pts K)) (Z : Zone (.finite p)) : Prop where
  m : T.m = 1
  boundary : T.h = b
  focus (y) : y ∈ Z → ∀ i,
    (T.roster.leg i).G.FinFocus (S.embed y) U L.c H

variable {S : Lens p K} {b : a → ℤ} {H : ℝ} {U : Set (Y.pts K)}

lemma fin_on [Y.IsSemiAV] (y : PlaceOver (.finite p))
    (A : GChain Y L (Y.extend ℚ Ω (M.points b)))
    (ha : A.FinNear (S.embed y) U H) :
    ∃ Z : Zone (.finite p), y ∈ Z ∧
      ∃ T : Rigging M L, ∀ Z' ≤ Z, T.FinOn S b H U Z' := by
  obtain ⟨s,hs⟩ := ha
  obtain ⟨Z,hy,hZ⟩ := S.agree y s
  exact ⟨Z,hy,⟨_,A,fun _ => .canonical _,1,b,one_smul ..⟩,
    fun _ h => ⟨rfl,rfl,fun z hz => hs _ (hZ z (h hz))⟩⟩

variable {T : Rigging M L} {Z : Zone (.finite p)}

lemma FinOn.fair (h : T.FinOn S b H U Z) : T.roster.Fair Z (grant L) :=
  T.fair (fun y hy i => (h.focus y hy i y.val (S.norm y)).1)

lemma FinOn.small [Y.IsSemiAV] [IsUltrametricDist K] [IsAlgClosed K]
    (h : T.FinOn S b H U Z) {ρ s t u : ℝ} {V : Set (Y.pts K)}
    (hsum : ∀ f : Fin L.d → Y.pts K, (∀ i, f i ∈ U) → (∑ i, f i) ∈ V)
    (hH : ∀ i, constant (L.M i) * (L.c + ρ) < H)
    (m : Matinee (.finite p) s t u)
    (hm : m.duration / m.r.w ≤ ρ)
    (hn : ‖((m.r.n : ℕ) : K)‖ = 1)
    (hf : m.Funds T.roster Z) :
    ∃ D, (m.game hf D).Small S.η S.e V b := by
  let D : T.roster.Clash m.r (.finite p) m.duration := fun i =>
    ⟨fun l => Z ⊓ zoneOf (S.see ((T.roster.leg i).point m.r l)) Uᶜ,
      fun l y hy => (T.roster.leg i).cut_fin m.r m.duration m.duration_nonneg
        _ (S.embed y) (S.norm y) hn (h.focus y hy.1 i) (T.strong hH hm i) l hy.2⟩
  refine ⟨D, ?_, h.m,h.boundary,fun w y hl => ?_⟩
  · exact _root_.ite_eq_right (by simp [arch])
  change Y.mapPts (S.embed y) (T.roster.point m.r w) ∈ V
  rw [Roster.point,map_sum]
  exact hsum _ (fun i => of_not_not fun hi =>
    T.roster.single_live m.r D w y hl.2 i ⟨hl.1,hi⟩)

end Rigging

namespace LocalGames

variable [IsUltrametricDist K] [IsAlgClosed K] [Y.IsSplitSemiAV]

/-- All matinees meeting the allowances (and level a unit) can
meet the local objective. -/
def Ready (M : OneMotive Y a) (S : Lens p K) (U : Set (Y.pts K)) (b : a → ℤ)
    (d c W β : ℝ) : Prop :=
  ∀ {u} (m : Matinee (.finite p) 0 d u), m.Welcome c W (d+c) → ‖((m.r.n : ℕ) : K)‖ = 1 →
    ∃ F : Festival M (.finite p) 0 d u, F.Booked m β ∧
      ∀ i, (F.game i).Small S.η S.e U b

lemma ready (M : OneMotive Y a) (S : Lens p K) {U : Set (Y.pts K)}
    (hU : U ∈ 𝓝 (0 : Y.pts K)) (d : ℝ) :
    ∃ V ∈ 𝓝 (0 : Y.pts K), ∀ b : a → ℤ, Y.extend ℚ K (M.points b) ∈ V →
      ∃ c W β, 1 ≤ c ∧ Ready M S U b d c W β := by
  obtain ⟨L,h⟩ := exists_gChain_fin Y K
  obtain ⟨H,hH⟩ := Rigging.strength L (d + Rigging.grant L)
  obtain ⟨U',hU',hsum⟩ := tiny_nhds (Fin L.d) hU
  obtain ⟨V,hV,hv⟩ := h H U' hU'
  refine ⟨V,hV,fun b hb => ?_⟩
  obtain ⟨J,hJ⟩ := exists_layout
    (fun A Z => ∃ T : Rigging M L, A = T.roster ∧ T.FinOn S b H U' Z)
    (fun y => by
      obtain ⟨A,hA⟩ := hv (S.embed y) (Y.extend ℚ Ω (M.points b))
        (by rwa [GS.mapPts_extend])
      obtain ⟨Z,hy,T,hT⟩ := Rigging.fin_on (S := S) y A hA
      exact ⟨Z,hy,T.roster,fun Z' hz => ⟨T,rfl,hT Z' hz⟩⟩)
  obtain ⟨β,hβ⟩ := J.light
  obtain ⟨W,hW⟩ := J.width
  refine ⟨_,W,β,Rigging.one_le L,fun m hm hn =>
    J.play hβ m (fun G => G.Small S.η S.e U b) (fun i => ?_)⟩
  obtain ⟨T,hT,ho⟩ := hJ i
  have hw := hW i
  rw [hT] at hw ⊢
  exact ⟨hm.funds ho.fair hw, ho.small hsum hH m hm.duration hn _⟩

end LocalGames

/-! ## Concrete matinees

Even for an invalid request, we set up a matinee (to get a stream).
-/

namespace LocalGames

variable {d c : ℝ}

def allowance (d c W : ℝ) := max c (d + W)

lemma enough (W : ℝ) (ℓ : Nat.Primes) (n : ℕ) {r : ℝ}
    (hr : allowance d c W * (1 + n * Real.log ℓ.val) ≤ r) :
    d + W ≤ r - c * (levy (pp ℓ n)).width := by
  rw [le_sub_iff_add_le,levy_pp,Pole.width_smul,Pole.width_atBase,mul_one]
  rw [mul_add,mul_one] at hr
  have h := Real.log_nonneg (show 1 ≤ (ℓ.val:ℝ) by exact_mod_cast ℓ.prop.one_lt.le)
  refine le_trans ?_ hr
  exact add_le_add (le_max_right ..)
    (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))

lemma topup (p : Nat.Primes) (r b : ℝ) :
    ∃ T : Pole, High (.finite p) 0 T ∧ High arch (-r) T ∧
      b ≤ T.width ∧ (b ≤ r → T = r • Pole.H) := by
  obtain ⟨q,hq⟩ := exists_ne p
  refine ⟨r • Pole.H + (max r b - r) • Pole.atBase (.finite q), ?_, ?_, ?_, ?_⟩
  · intro y
    have h : Place.finite p ≠ (Place.finite q : Place ℚ) :=
      fun e => hq (Place.finite.inj e.symm)
    simp [Pole.H,y.atBase_lab_of_ne h, y.atBase_lab_of_ne (show _ ≠ arch by simp [arch])]
  · intro y
    simp [Pole.H,y.atBase_lab,y.atBase_lab_of_ne (show arch ≠ .finite q by simp [arch])]
  · simp
  · intro h
    simp [max_eq_left h]

lemma book (hd : 0 < d) (hc : 1 ≤ c) (W : ℝ) (ℓ : Nat.Primes) (hne : ℓ ≠ p)
    (n : ℕ) (r : ℝ) :
    ∃ m : Matinee (.finite p) 0 d (-r),
      m.Welcome c W (d + c) ∧ (m.r.w : ℝ) = 1 ∧ m.F = c ∧ m.r.n = pp ℓ n ∧
      (allowance d c W * (1 + n * Real.log ℓ.val) ≤ r → m.dest (pp ℓ n) = r • Pole.H) := by
  obtain ⟨T,h₁,h₂,hw,hT⟩ := topup p r (d + W + c * (levy (pp ℓ n)).width)
  have clear := clear_pp hne n
  let m : Matinee (.finite p) 0 d (-r) := {
    r := ⟨pp ℓ n, 1, one_pos⟩
    Q := T - c • levy (pp ℓ n)
    F := c
    tax := c
    nonneg := zero_le_one.trans hc
    nonneg_tax := zero_le_one.trans hc
    focus y := by rw [Pole.sub_apply,Pole.smul_apply,clear y,mul_zero,sub_zero,h₁ y]
    finish y := by rw [Pole.sub_apply,Pole.smul_apply,clear_arch _ y,mul_zero,sub_zero,h₂ y]
    le := hd.le
    clear := clear
  }
  refine ⟨m,?_,Rat.cast_one,rfl,rfl,?_⟩
  · constructor <;> simp [m, Matinee.duration]
    exact le_sub_iff_add_le.mpr hw
  · intro hr
    exact (sub_add_cancel ..).trans (hT (le_sub_iff_add_le.mp (enough W ℓ n hr)))

variable [Y.IsSplitSemiAV] {S : Lens p K} {U : Set (Y.pts K)} {b : a → ℤ}
    {W β : ℝ}

omit [CompleteSpace K] in
lemma win (R : Realization) [R.World] (x : ℝ)
    (hd : 0 < d) (hc : 1 ≤ c) (h : Ready M S U b d c W β)
    (r : ℝ) (ℓ : Nat.Primes) (n : ℕ) :
    ∃ F : Festival M (.finite p) 0 d (-r), F.Lite (max c β) ∧
      (∀ w, ℓ ≠ p →
        allowance d c W * (1 + n * Real.log ℓ.val) ≤ r →
        TinySpec M S.e U b (ℓ.val ^ n) w →
          (F.stream R x).Feeds (r • Pole.H) S.η ℓ n w) := by
  obtain ⟨q,hq,hq'⟩ : ∃ q, q ≠ p ∧ (ℓ ≠ p → ℓ = q) := by
    by_cases e : ℓ ≠ p
    · exact ⟨_,e,fun _ => rfl⟩
    obtain ⟨q,hq⟩ := exists_ne p
    exact ⟨q,hq,fun h => (e h).elim⟩
  obtain ⟨m,hm,hw,hfee,hn,he⟩ := book hd hc W q hq n r
  obtain ⟨F,hF,hsmall⟩ := h m hm (by rw [hn]; exact S.pp_unit q n hq)
  refine ⟨F, ?_, ?_⟩
  · apply hF.lite _ (le_max_right ..)
    · rw [hw]; exact le_max_of_le_left hc
    · rw [hw,inv_one]; exact le_max_of_le_left hc
    · rw [hfee]; exact le_max_left ..
  · intro w hne hr hs
    obtain rfl := hq' hne
    rw [← he hr]
    exact Festival.feeds R x hsmall S.continuous (fun i => by rw [hF.round,hn]; rfl)
      (fun i => hF.paid i _ (clear_pp hne n)) hs

omit [CompleteSpace K] in
lemma mill (R : Realization) [R.World] (x : ℝ)
    (hd : 0 < d) (hc : 1 ≤ c) (h : Ready M S U b d c W β) :
    Nonempty (FinMill M.cof R.plot (R.sWire x) p S.η d (TinySpec M S.e U b)) := by
  choose F hF hf using win R x hd hc h
  refine ⟨{
    c := allowance d c W
    pos := zero_lt_one.trans_le (le_max_of_le_left hc)
    stream r ℓ n _ := (F r ℓ n).stream R x
    feeds := hf
    good := ?_
  }⟩
  intro I B r ℓ n w j t ht
  exact Festival.good R _ (fun i => F (r i) (ℓ i) (n i)) (.const ..)
    (fun i => hF (r i) (ℓ i) (n i)) j t (.const ..) ht

end LocalGames

theorem finitePulse_impl (R : Realization) [R.World] (x : ℝ)
    [Y.IsSplitSemiAV] (M : OneMotive Y a) :
    HasFinitePulse M R.plot (R.sWire x) := by
  intro p η hη K _ _ _ _ _ e hu hn d hd U hU
  obtain ⟨V,hV,h⟩ := LocalGames.ready M (p := p) ⟨η,hη,e,hu,hn⟩ hU d
  refine ⟨V,hV,fun b hb => ?_⟩
  obtain ⟨_,_,_,hc,H⟩ := h b hb
  exact LocalGames.mill R x hd hc H

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
