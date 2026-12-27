module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.VisitCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Tangent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Radius.Funded
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.RadiusBud
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Bark.Hollow

/-!
# Arithmetic of visits: ordinary and cusp cases

Prove that the branches are meromorphic and their Laurent series have:
* coefficient conjugation via the action on the marking, in particular
  jointly in a number field;
* positive arithmetic radius (no uniformity through tower yet);
* positive radius for archimedean conjugates, uniform through tower
  in base units.

The cusp case uses a graft, i.e., filling after rooting.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Plate Filter _root_.Topology Topology Common.TruncPath Laurent Radius

variable {B : Latch} {t : Tip B.U}

lemma Charter.base {g : B.G} {σ} (h : Charter g.1 σ) (a) : σ (B.σ a) = B.σ a :=
  (h a).trans (congrArg _ ((B.K.mem_fixingSubgroup_iff _).mp g.2 a a.2))

lemma Latch.hush_iff (B : Latch) {P : (ℂ →+* ℂ) → Prop} :
    (∀ᶠ σ in hush, P σ) ↔ ∀ᶠ g in 𝓝 (1 : B.G), ∀ σ, Charter g.1 σ → P σ := by
  have hb : (B.G : Set (GalAbs ℚ)) ∈ 𝓝 (1 : GalAbs ℚ) :=
    (krullTopology_mem_nhds_one_iff ℚ Qbar B.G).mpr ⟨B.K,inferInstance,by exact Set.Subset.rfl⟩
  have h := eventually_nhds_subtype_iff (B.G : Set (GalAbs ℚ)) (1:B.G)
    (fun g => ∀ σ, Charter g σ → P σ)
  rw [show ((1:B.G) : GalAbs ℚ) = 1 from rfl, nhdsWithin_eq_nhds.mpr hb] at h
  exact eventually_hush.trans h.symm

namespace Stock

variable (S : Stock B t)

/-! ## City bell: conjugation of markings at ordinary locations -/

private lemma bell_inj (p : Post B t) :
    Function.Injective (fun h => S.X.rustle (S.root h) p.pt) :=
  fun _ _ e => S.root.injective ((S.X.sway p.pt.q).injective (Subtype.ext e))

/-- Bell of σ at post p. If σ fixes base and coordinate, it carries the
reference marking to the marking numbered by this element. -/
def bell (p : Post B t) (σ : ℂ →+* ℂ) : S.G :=
  Function.invFun (fun h => S.X.rustle (S.root h) p.pt) (σ.comp (S.eval p.pt))

variable {σ : ℂ →+* ℂ} {g : B.G}

private lemma bell_eq (p : Post B t) (h)
    (e : ∀ s, σ (S.eval p.pt s) = S.eval p.pt (S.deck h s)) :
    S.bell p σ = h := by
  simp_rw [S.eval_deck] at e
  rw [bell, show σ.comp (S.eval p.pt) = S.X.rustle (S.root h) p.pt from RingHom.ext e]
  exact Function.leftInverse_invFun (S.bell_inj p) h

lemma eval_bell (p : Post B t) (hc : Charter g.1 σ) (hp : σ p.coord = p.coord)
    (s) :
    σ (S.eval p.pt s) = S.eval p.pt (S.deck (S.bell p σ) s) := by
  let x := σ.comp (S.eval p.pt)
  have hx : x.comp S.X.A = B.minus.atPoint p.pt.proj := by
    apply B.minus.ext
    · intro a
      change σ (S.eval _ (S.X.C _)) = _
      rw [S.eval_C, hc.base, B.minus.atPoint_C]
    · change σ (S.eval _ S.X.z) = _
      rw [S.eval_z, B.minus.atPoint_z]; exact hp
  obtain ⟨h,he⟩ := (S.branch (B.minus.trail p.pt.q)).surjective ⟨x,hx⟩
  rw [S.branch_apply] at he
  have e s : σ (S.eval p.pt s) = S.eval p.pt (S.deck h s) := by
    rw [S.eval_deck]
    exact congrArg (fun y => (Subtype.val y : S.X.S →+* ℂ) s) he.symm
  rw [S.bell_eq p h e]
  exact e s

lemma jet_bell (p : Post B t) (hc : Charter g.1 σ) (hp : σ p.coord = p.coord) (s j) :
    σ (S.jet p.pt s j) = S.jet p.pt (S.deck (S.bell p σ) s) j := by
  rw [jet,map_div₀,map_natCast,S.eval_bell p hc hp,S.deck_D_iter]; rfl

lemma bell_aux (a : Arc t.base B.one) (hc : Charter g.1 σ) :
    S.bell (.aux a) σ = S.ρ (B.atAux t a g) := by
  have h := B.atAux_transport t a g S.X.rep (S.root 1)
  rw [S.act,mul_one] at h
  have e := Trail.point_extend_cover B.auxiliaryAlg B.auxiliary_eq g.1
    (B.auxiliary_fix g) S.X.cov ((B.minus.trail a).act _ S.X.rep (S.root 1)) σ hc
  refine S.bell_eq _ _ fun s => ?_
  rw [S.eval_deck]
  exact (DFunLike.congr_fun ((congrArg Subtype.val h).trans e) s).symm

lemma bell_smul (γ : Loop t.base) (p : Post B t) (hc : Charter g.1 σ)
    (hp : σ p.coord = p.coord) :
    S.bell (γ • p) σ = S.mon γ * S.bell p σ * (S.mon γ)⁻¹ := by
  refine S.bell_eq _ _ fun s => ?_
  rw [Post.pt_smul, S.eval_smul, S.eval_smul, S.eval_bell p hc hp,
    ← S.deck_mul, ← S.deck_mul, ← mul_assoc, inv_mul_cancel_left]

lemma eval_alg (p : Post B t) (s) : S.eval p.pt s ∈ Plate.alg :=
  S.X.mem_alg_of_z _ (by rw [S.eval_z]; exact p.known) s

lemma hush_bell (p : Post B t) : ∀ᶠ σ in hush, S.bell p σ = 1 := by
  have e : ∀ᶠ σ in hush, ∀ s,
      σ (S.eval p.pt s) = S.eval p.pt (S.deck (S.bell p σ) s) := by
    rw [B.hush_iff]
    have h := B.hush_iff.mp (hush_fixed.mpr p.known)
    filter_upwards [h] with g hg σ hc
    exact S.eval_bell p hc (hg _ hc)
  suffices h : ∀ᶠ σ in hush, ∀ k, S.bell p σ = k → k = 1 from
    h.mono fun _ h => h _ rfl
  rw [eventually_all]
  intro k
  by_cases hk : k = 1
  · simp [hk]
  obtain ⟨s,hs⟩ : ∃ s, S.X.rustle (S.root k) p.pt s ≠ S.eval p.pt s :=
    not_forall.mp (fun h => hk (S.bell_inj p (RingHom.ext h)))
  filter_upwards [e, hush_fixed.mpr (S.eval_alg p s)] with σ h h' hk
  rw [h s,hk,S.eval_deck] at h'
  exact absurd h' hs

lemma coeff_jet {f : ℂ → Univ t.base} (hf : S.X.Bud (fun z => S.eval (f z)) 0)
    (s) (n : ℕ) :
    coeff n (fun z => S.eval (f z) s) = S.jet (f 0) s n := by
  rw [coeff_nat _ (hf.analytic s), hf.iter]; rfl

lemma coeff_city (p : Post B t) (s) (n : ℕ) :
    coeff n (S.verse (.city p) s) = S.jet p.pt s n :=
  (S.coeff_jet (S.road_bud p.pt) _ _).trans (by rw [road_zero])

lemma coeff_city_map (p : Post B t) (hc : Charter g.1 σ)
    (hp : σ p.coord = p.coord) (s) (n : ℤ) :
    σ (coeff n (S.verse (.city p) s)) =
      coeff n (S.verse (.city p) (S.deck (S.bell p σ) s)) := by
  by_cases hn : n < 0
  · rw [coeff_negative (S.verse_city_analytic ..) hn,
      coeff_negative (S.verse_city_analytic ..) hn,map_zero]
  obtain ⟨n,rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat,by omega⟩
  rw [S.coeff_city, S.coeff_city, S.jet_bell p hc hp]

/-! ## Cusp model via graft -/

abbrev chime (g : B.G) := S.ρ (B.tangent t g)

private lemma model :
    ∃ (Y : Bark (B.root S.size).A)
      (f : S.G → ℂ → Y.S →+* ℂ),
      (∀ k, Y.BudDisk (f k) (t.root S.size).radius) ∧
      f 1 0 Y.z = 0 ∧ (f 1 0).comp Y.C = B.σ ∧
      (∀ (g : B.G) σ, Charter g.1 σ → f (S.chime g) 0 = σ.comp (f 1 0)) ∧
      ∀ s, ∃ (m : ℤ) (r : Y.S), ∀ k z, z ≠ 0 → ‖z‖ < (t.root S.size).radius →
        z^m * f k z r = S.verse .cusp (S.deck k s) z := by
  obtain ⟨P⟩ := S.X.graft t S.fan_pow_size
  let x (k) := (P.tip t).symm (S.root k)
  have xt k : P.tip t (x k) = S.root k := Equiv.apply_symm_apply ..
  choose f hf he using fun k => P.Y.exists_disk_zero (t.root S.size) (x k)
  refine ⟨P.Y,f,hf,by rw [he,P.Y.at_z];rfl,
    by rw [he];exact RingHom.ext (P.Y.at_C _),?_,?_⟩
  · intro g σ hc
    have h : x (S.chime g) = P.Y.dawn g (x 1) := by
      apply (P.tip t).injective
      rw [xt, ← P.tangent t hollow, xt, S.act,mul_one]; rfl
    let L := B.root S.size
    rw [he, he, h]
    exact Trail.point_extend_cover L.centralAlg L.central_eq g.1
      (L.central_fix g) P.Y.cov (x 1) σ hc
  · intro s
    obtain ⟨n,r,hr⟩ := P.del.clear (P.root.j s)
    refine ⟨-(n:ℤ),r,fun k z hn hz => ?_⟩
    obtain ⟨w,rfl⟩ : ∃ w, qexp w = z := ⟨_, qexp_qlog hn⟩
    have hw := (t.root S.size).lt_radius.mp hz
    rw [S.verse_qexp _ w ((t.im_mul S.size).mpr hw), S.eval_deck,
      ← P.del.breeze_meet (t.root S.size) (x k) (hf k) (he k) hw,
      hr,map_mul,map_pow,P.Z.breeze_z _ _ hw,P.root.breeze_root t _ _ hw,
      zpow_neg,zpow_natCast,inv_mul_cancel_left₀ (pow_ne_zero _ hn), ← xt]
    rfl

private lemma germ_eq {r : ℝ} (hr : 0 < r) {u v : ℂ → ℂ} {m : ℤ}
    (h : ∀ z, z ≠ 0 → ‖z‖ < r → z ^ m * u z = v z) :
    shift m u =ᶠ[𝓝[≠] 0] v := by
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds _ hr)] with z hn hz
  exact h z hn (by simpa using hz)

lemma coeff_cusp_map (hc : Charter g.1 σ) (s) (n : ℤ) :
    σ (coeff n (S.verse .cusp s)) =
      coeff n (S.verse .cusp (S.deck (S.chime g) s)) := by
  obtain ⟨Y,f,hf,-,-,hgal,h⟩ := S.model
  obtain ⟨m,r,h⟩ := h s
  have e k : coeff n (S.verse .cusp (S.deck k s)) =
      coeff (n-m) (fun z => f k z r) :=
    (coeff_congr n (germ_eq (u := fun z => f k z r) (hf k).pos (h k)).symm).trans
      (coeff_shift n m _)
  rw [e,← S.deck_one s, e]
  exact (hf 1).zero.coeff_map (hf _).zero σ (hgal g σ hc) _ _

lemma verse_cusp_analytic (s) {z} (hn : z ≠ 0)
    (hz : ‖z‖ ^ (S.size : ℕ) < t.radius) :
    AnalyticAt ℂ (S.verse .cusp s) z := by
  have hr : ‖z‖ < (t.root S.size).radius := by
    rw [← t.root_radius S.size] at hz
    exact lt_of_not_ge fun h =>
      hz.not_ge (pow_le_pow_left₀ (t.root S.size).radius_pos.le h _)
  obtain ⟨Y,f,hf,-,-,-,h⟩ := S.model
  obtain ⟨m,r,h⟩ := h s
  rw [← S.deck_one s]
  refine ((analyticAt_id.zpow hn (n := m)).mul
    (((hf 1).bud hr).analytic r)).congr ?_
  filter_upwards [eventually_ne_nhds hn, (isOpen_lt continuous_norm continuous_const).mem_nhds hr]
    with x hx hx' using h 1 x hx hx'

lemma staff_cusp_analytic (s j) {z} (hn : z ≠ 0)
    (hz : ‖z‖ ^ (S.size : ℕ) < t.radius) :
    AnalyticAt ℂ (S.staff .cusp s j) z := by
  rw [S.staff_eq]
  exact analyticAt_const.smul (S.verse_cusp_analytic _ hn hz)

/-! ## Both cases -/

variable (V : Visit B t)

lemma hush_verse :
    ∀ᶠ σ in hush, ∀ s n,
      σ (coeff n (S.verse V s)) = coeff n (S.verse V s) := by
  cases V with
  | city p =>
    rw [B.hush_iff]
    filter_upwards [B.hush_iff.mp (hush_fixed.mpr p.known),
      B.hush_iff.mp (S.hush_bell p)] with g h b σ hc s n
    rw [S.coeff_city_map p hc (h σ hc),b σ hc,S.deck_one]
  | cusp =>
    rw [B.hush_iff]
    have h : Tendsto (B.tangent t) (𝓝 1) (𝓝 1) := by
      simpa using (B.continuous_tangent t).tendsto 1
    filter_upwards [h.eventually S.continuous] with g h σ hc s n
    rw [S.coeff_cusp_map hc, show S.chime g = 1 from h,S.deck_one]

lemma verse_funded : ∀ᶠ a in atTop, ∀ s, Funded a (S.verse V s) := by
  cases V with
  | city p =>
    exact (S.page_bud p).funded (by rw [S.page_city_zero,S.eval_z]; exact p.known)
  | cusp =>
    obtain ⟨Y,f,hf,hz,-,-,h⟩ := S.model
    filter_upwards [(hf 1).zero.funded (by simp [hz])] with a ha s
    obtain ⟨m,r,e⟩ := h s
    rw [← S.deck_one s]
    exact ((ha r).shift m).congr (germ_eq (hf 1).pos (e 1))

lemma verse_mero (s) : MeromorphicAt (S.verse V s) 0 := by
  obtain ⟨_,h⟩ := (S.verse_funded V).exists
  exact (h s).mero

lemma staff_mero (s j) : MeromorphicAt (S.staff V s j) 0 := by
  rw [S.staff_eq]
  exact (S.verse_mero ..).const_smul _

lemma arch_budget :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ (T : Stock B t) s v g,
      Bounded (cash (.infinite v) g) (a / (T.ram V:ℕ)) (T.verse V s) := by
  cases V with
  | city p =>
    obtain ⟨a,ha,h⟩ := B.minus.guard p.pt.proj p.known
    refine ⟨a,ha,fun T s v g => ?_⟩
    simp only [ram, PNat.one_coe, Nat.cast_one,div_one]
    exact (T.page_bud p).bounded_arch (RingHom.ext (T.page_C _ _))
      (by rw [T.page_city_zero,T.eval_z]; exact h) _ _ _
  | cusp =>
    obtain ⟨a,ha,h⟩ := B.plus.guard B.zero (by simp)
    rw [Latch.coe_zero] at h
    refine ⟨a,ha,fun T s v g => ?_⟩
    obtain ⟨Y,f,hf,hz,hc,-,he⟩ := T.model
    obtain ⟨m,r,e⟩ := he s
    rw [← T.deck_one s]
    exact (((hf 1).zero.bounded_arch hc (by rw [hz]; exact h.root _) r v g).shift m).congr
      (germ_eq (hf 1).pos (e 1))

end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
