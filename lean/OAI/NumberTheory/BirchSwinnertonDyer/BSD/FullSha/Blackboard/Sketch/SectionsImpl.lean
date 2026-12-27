module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Sketch.Pins.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Hensel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Sketch.Scheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjectiveSaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hilbert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Interpolation


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

namespace Blackboard.Sketch

open Common Filter AlgebraicGeometry CategoryTheory LineBundle

variable {O K : Type} [CommRing O] [Field K]
variable {n g : ℕ}

section Special

variable (M : Sketch K n)

private theorem integralSpace : AlgebraicGeometry.IsIntegral M.G.scheme.left :=
  M.av.integral_space

attribute [local instance] integralSpace

private theorem properSpace : IsProper M.G.space.scheme.hom := M.proper

attribute [local instance] properSpace

variable {M} in
private theorem Pins.bounds (P : M.Pins g) : ∃ c, M.Bounds (.id K) g P.r c := by
  let t := fun i => P.sectionF (some i)
  have ht (i) : t i ∈ Submodule.span K (Set.range M.sec) := by
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  have hp : TestsZeros t P.W := by
    intro S _ _ f u h
    exact (P.zero_iff (M.coords_total u)).mp (by simpa [← P.coord_sectionF] using h)
  obtain ⟨c,hc⟩ := M.separates.hilbert P.pos ht hp
  refine ⟨c, fun m => ?_⟩
  obtain ⟨p,hp,hq⟩ := hc m
  refine ⟨p,hp,fun q h => ?_⟩
  obtain ⟨b,hb⟩ := hq q h
  exact ⟨b,fun f x a ha => by simpa using hb ha.total⟩

variable {R : Type} [CommRing R] {i : K →+* R} {s k j : ℕ}

private def leaps (s : ℕ) (l : Fin n) : (M.L ^ (stride s ^ 2)).Section :=
  realize M.sec (M.iter s l) (M.iter_homog s l)

private lemma leaps_coords [IsLocalRing R] (s : ℕ) (u : M.L.Total i) :
    M.Coords (stride s • (show M.G.pt i from u.point)) (fun l => u.read (M.leaps s l)) := by
  simp only [leaps, Total.read_realize]
  exact (M.coords_total u).jump s

private lemma generated_leaps (s : ℕ) : Generated (M.leaps s) := by
  apply Generated.of_field
  intro E _ i x
  let u : M.L.Total i := ⟨x, Classical.ofNonempty⟩
  obtain ⟨l,hl⟩ := (M.leaps_coords s u).exists_unit
  exact ⟨l,(map_ne_zero_iff _ (u.frame.pow _).coord.injective).mp hl.ne_zero⟩

private def tile (w : Word n s k j) :
    (M.L ^ (stride s ^ 2 * k + stride s ^ 2 * j)).Section :=
  (word M.sec w.1).gmul (gword (M.leaps s) w.2)

private lemma read_tile (w : Word n s k j) (u : M.L.Total i) :
    u.read (M.tile w) = MvPolynomial.eval₂ i (fun l => u.coord (M.sec l)) (M.num w) := by
  rw [eval₂_num, tile, Total.read_gmul, Total.read_word, Total.read_gword]
  simp only [leaps, Total.read_realize, jump]

private lemma eventually_tile (s : ℕ) :
    ∀ᶠ k in atTop, ∀ j : ℕ,
      Submodule.span K (Set.range (M.tile (s:=s) (k:=k) (j:=j))) = ⊤ := by
  have h : Tendsto (fun k => stride s ^ 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by unfold stride; positivity)) tendsto_id
  exact h.eventually (M.separates.eventually_mixed _ (M.generated_leaps s))

namespace Pins

open MvPowerSeries
variable {M} (P : M.Pins g)
local notation "𝒮" => MvPowerSeries (Fin g) K
local notation "ι" => RingHom.id K

private theorem unique_pin [IsLocalRing R] (π : R →+* K) (hπ : π.comp i = ι)
    {y z : M.G.pt i} (hy : ∃ a, stride s • y = P.atPt i a)
    (hz : ∃ a, stride s • z = P.atPt i a)
    (e : M.G.map π hπ y = M.G.map π hπ z) :
    y = z := by
  obtain ⟨a,ha⟩ := hy
  obtain ⟨b,hb⟩ := hz
  have : a = b := P.sep ι (by
    change P.atPt _ _ = P.atPt _ _
    rw [← P.map_atPt π hπ, ← P.map_atPt π hπ, ← ha, ← hb, map_nsmul, map_nsmul, e])
  have : Etale (stride s • 𝟙 M.G).space.scheme.left :=
    M.G.nsmul_etale _ (by simpa [stride] using M.un.pow s)
  have : IsLocalHom π := .of_surjective π fun k => ⟨i k,DFunLike.congr_fun hπ k⟩
  refine uniqueLift hπ (stride s • 𝟙 M.G).space y z e ?_
  change (stride s • 𝟙 M.G).app i y = (stride s • 𝟙 M.G).app i z
  subst a; simp [ha,hb]

private theorem jet_fiber (x : M.G.pt ι) (hx : ∃ a, stride s • x = P.atPt ι a)
    (v : Fin n → 𝒮) (hv : M.Coords (stride s • P.jet x) v) :
    IsUnit ((C ∘ P.f none) ⬝ᵥ v) ∧
      Ideal.span (Set.range (fun j => (C ∘ P.f (some j)) ⬝ᵥ v)) = aug := by
  let I := Ideal.span (Set.range (fun j => (C ∘ P.f (some j)) ⬝ᵥ v))
  let k := constantCoeff (σ := Fin g) (R := K)
  have hk : k.comp (C.comp ι) = ι := by ext; simp [k]
  have ek (a) : k ((C ∘ P.f a) ⬝ᵥ v) = (ι ∘ P.f a) ⬝ᵥ (k ∘ v) := by
    rw [k.map_dotProduct]
    rw [show k ∘ C ∘ P.f a = ι ∘ P.f a by ext; simp [k]]
  obtain ⟨hn,hs⟩ := (P.cut _ _ _ (hv.map k hk)).mpr
    (by rw [map_nsmul, P.jet_center]; exact hx)
  simp_rw [← ek] at hn hs
  have hI : I ≤ RingHom.ker k :=
    Ideal.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hs j)
  refine ⟨(isUnit_map_iff k _).mp hn, le_antisymm (by rw [aug_eq_ker]; exact hI) ?_⟩
  let q := Ideal.Quotient.mk I
  let π := Ideal.Quotient.lift I k hI
  have : Nontrivial (𝒮 ⧸ I) := π.domain_nontrivial
  have : IsLocalRing (𝒮 ⧸ I) := .of_surjective' q Ideal.Quotient.mk_surjective

  let i := q.comp (C.comp ι)
  have hπ : π.comp i = ι := hk
  have he : M.G.map (g := i) q rfl (P.jet x) = M.G.map (g := i) i rfl x := by
    apply P.unique_pin (s:=s) π hπ
    · rw [← map_nsmul]
      refine (P.zero_iff (hv.map q rfl)).mp fun j => ?_
      change (q ∘ C ∘ P.f (some j)) ⬝ᵥ (q ∘ v) = _
      rw [← q.map_dotProduct]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨_,rfl⟩)
    · obtain ⟨a,ha⟩ := hx
      exact ⟨a, by rw [← map_nsmul,ha,P.map_atPt]⟩
    · rw [GS.map_map, GS.map_map, M.G.map_congr (g := ι) (hj := rfl) hπ x, GS.map_id]
      exact P.jet_center x
  rw [jet,map_add,GS.map_map] at he
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  exact Ideal.Quotient.eq_zero_iff_mem.mp (P.map_delta_zero q rfl (add_eq_left.mp he) j)

private lemma leaps_frame [IsLocalRing R] (s : ℕ) (x : M.G.pt i)
    (e : ((M.L ^ (stride s ^ 2)).fiber x).Frame) :
    M.Coords (stride s • x) (fun l => e.coord ((M.leaps s l).app x)) := by
  let u : M.L.Total i := ⟨x,Classical.ofNonempty⟩
  rw [← e.ratio_smul (u.frame.pow (stride s ^ 2))]
  simp only [LineMod.Frame.coord_smul]
  exact (M.leaps_coords s u).smul (Units.isUnit _)

private def param (s : ℕ) (z : M.G.pt ι) (l : Option (Fin g)) :
    ((M.L ^ (stride s ^ 2)).pull (M.G.translate (-z))).Section :=
  (∑ j, P.f l j • M.leaps s j).pull _

private lemma params (x z : M.G.pt ι) (hx : ∃ a, stride s • x = P.atPt ι a) :
    ∃ e : (((M.L ^ (stride s ^ 2)).pull (M.G.translate (-z))).fiber (P.jet (x+z))).Frame,
      e.coord ((P.param s z none).app _) = 1 ∧
      Ideal.span (Set.range (fun j => e.coord ((P.param s z (some j)).app _))) = aug := by
  let y : M.G.pt ((C (σ := Fin g)).comp ι) :=
    (M.G.translate (-z)).app _ (P.jet (x+z))
  have hy : y = P.jet x := by
    rw [show y = _ from M.G.translate_app .., jet,jet,map_add,map_neg]
    change M.G.map C rfl x + M.G.map C rfl z + _ + -(M.G.map C rfl z) = _
    abel
  let t (l) := ∑ j, P.f l j • M.leaps s j
  change ∃ e : ((M.L ^ (stride s ^ 2)).fiber y).Frame,
      e.coord ((t none).app y) = 1 ∧
      Ideal.span (Set.range (fun j => e.coord ((t (some j)).app y))) = aug
  have aux (e : ((M.L ^ (stride s ^ 2)).fiber y).Frame) :
      IsUnit (e.coord ((t none).app y)) ∧
      Ideal.span (Set.range (fun j => e.coord ((t (some j)).app y))) = aug := by
    let u : (M.L ^ (stride s ^ 2)).Total (C.comp ι) := ⟨y,e⟩
    have he (l) : e.coord ((t l).app y) = (C ∘ P.f l) ⬝ᵥ (fun j => u.coord (M.leaps s j)) := by
      change u.coord (t l) = _
      simp only [t,Total.coord_sum,Total.coord_smul]
      rfl
    simp only [he]
    apply P.jet_fiber x hx
    rw [← hy]
    exact leaps_frame s y e
  let e : ((M.L ^ (stride s ^ 2)).fiber y).Frame := Classical.ofNonempty
  refine ⟨(aux e).1.unit • e, ?_, (aux _).2⟩
  rw [LineMod.Frame.coord_smul]
  exact (aux e).1.unit.inv_val

private lemma untwist (p : M.G.space.Pics) (z : M.G.pt ι) (m : ℕ) (h : m • z = 0) :
    m • (M.G.translate z).pullCls p = m • p := by
  rw [← sub_eq_zero, ← smul_sub, ← GS.at_cross_local]
  have hc : M.G.Cubical p := M.av.cubical p
  change m • hc.biPrimitive.eval z = 0
  rw [← map_nsmul, h, map_zero]

variable {I : Type}

private def cloud (x : I → M.G.pt ι) : I → M.G.space.pts 𝒮 := fun t => P.jet (x t)

private lemma peaks [Fintype I] (site : I → M.G.pt ι) (hinj : Function.Injective site)
    (hp : ∀ t, ∃ b, stride s • site t = P.atPt ι b)
    (z : M.G.pt ι) (m a N : ℕ) (hz : m • z = 0)
    (hN : a + stride s ^ 2 * m = N) (ha : Fintype.card I ≤ a)
    (f : ∀ t, ((M.L^N).fiber (P.jet (site t + z))).Frame) :
    (sample (P.cloud (fun t => site t + z)) f).range ⊔
      (Ideal.pi fun _ => aug ^ (m+1)).restrictScalars K = ⊤ := by
  have he : (M.L^a * ((M.L^(stride s ^ 2)).pull (M.G.translate (-z)))^m).cl = (M.L^N).cl := by
    rw [cl_mul, cl_pow, cl_pow, cl_pull, untwist _ _ _ (by rw [smul_neg, hz, neg_zero]),
      cl_pow, smul_comm m, cl_pow, ← hN, add_smul, mul_smul]
  obtain ⟨l⟩ := cl_eq.mp he
  choose e he hspan using fun t => P.params _ z (hp t)
  let π : 𝒮 →ₐ[K] K :=
    { (constantCoeff : 𝒮 →+* K) with commutes' := fun _ => by simp [MvPowerSeries.algebraMap_apply] }
  have hπ : aug = RingHom.ker π := aug_eq_ker
  rw [hπ]
  refine M.separates.interpolate π (P.cloud (fun t => site t + z)) ?_ e (P.param s z none) (funext he)
    (fun j => P.param s z (some j)) (fun t => (hspan t).trans hπ) a m ha l f
  have e' (t) : M.G.space.mapPts π (P.cloud (fun t => site t + z) t) = site t + z :=
    P.jet_center _
  simp_rw [e']
  exact fun _ _ h => hinj (add_right_cancel h)

private def extract (j : ℕ) : (I → 𝒮) →ₗ[K] (I × Idx g j → K) :=
  LinearMap.pi (fun r => (coeff r.2.val).comp (LinearMap.proj r.1))

private theorem all_coeffs {m : ℕ} (h : j ≤ m) (V : Submodule K (I → 𝒮))
    (hv : V ⊔ (Ideal.pi fun _ => aug ^ m).restrictScalars K = ⊤) :
    V.map (extract j) = ⊤ := by
  refine top_unique fun y _ => ?_
  let x : I → 𝒮 := fun t => Function.extend Subtype.val (fun a => y (t,a)) 0
  have hx : extract j x = y :=
    funext fun r => Subtype.val_injective.extend_apply (fun a => y (r.1,a)) 0 r.2
  obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp (hv.ge (Submodule.mem_top (x:=x)))
  have hz : extract j v = 0 := funext fun r =>
    mem_aug_pow_iff.mp (hv r.1) _ (r.2.property.trans_le h)
  exact ⟨u,hu,by rw [← hx, ← e, map_add, hz, add_zero]⟩

private theorem standard_frame (x : M.G.pt ι) (b : Fin n → K)
    (hb : M.Frame b (stride s • x)) (k j : ℕ) :
    ∃ f : ((M.L ^ (stride s ^ 2 * k + stride s ^ 2 * j)).fiber (P.jet x)).Frame,
      ∀ w : Word n s k j, P.taylor b w x = f.coord ((M.tile w).app _) := by
  let u : M.L.Total (C.comp ι) := ⟨P.jet x,Classical.ofNonempty⟩
  have h := P.jet_frame_nsmul hb
  have hd := (h.unit ((M.coords_total u).jump s)).pow (j+k)
  refine ⟨hd.unit • u.frame.pow _, ?_⟩
  intro w
  rw [LineMod.Frame.coord_smul]
  change _ = _ * u.read (M.tile w)
  rw [read_tile, ← column_mul h (M.coords_total u), mul_comm (M.column ..)]
  exact (Units.inv_mul_cancel_left hd.unit _).symm

private theorem gap {D k h c : ℕ} (hD : 0 < D) (hk : c+h ≤ k) (hh : 0 < h) (j : ℕ) :
    ∃ a m, c ≤ a ∧ j ≤ m + 1 ∧ h ∣ m ∧ a + D*m = D*k + D*j := by
  let m := h * (j / h + 1)
  have hm : m ≤ j + h ∧ j ≤ m+1 := by
    unfold m
    rw [mul_add,mul_one]
    have := Nat.mod_lt j hh
    have := Nat.mod_add_div j h
    omega
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show c+m ≤ k+j by omega)
  refine ⟨D*(c+l),m, (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ hD),hm.2,⟨_,rfl⟩,?_⟩
  rw [← mul_add D k, hl, ← mul_add]
  congr 1; omega

private theorem interpolate_special [Finite K] [Finite I]
    (s : ℕ)
    (site : I → M.G.pt ι) (hinj : Function.Injective site)
    (hp : ∀ t, ∃ a, stride s • site t = P.atPt ι a)
    (z : M.G.pt ι) (b : Fin n → K)
    (hb : ∀ t, M.Frame b (stride s • (site t + z))) :
    ∀ᶠ k in atTop, ∀ j : ℕ,
      Submodule.span K (Set.range fun w : Word n s k j => fun r : I × Idx g j =>
        MvPowerSeries.coeff r.2.val (P.taylor b w (site r.1 + z))) = ⊤ := by
  let := Fintype.ofFinite I
  have : Finite (M.G.pt ι) := Finite.of_injective M.coords fun x y h =>
    (M.coords_coords x).unique (h.symm ▸ M.coords_coords y)
  filter_upwards [M.eventually_tile s, eventually_ge_atTop (Fintype.card I + addOrderOf z)]
    with k hk hgap j
  choose f hf using fun t => P.standard_frame _ b (hb t) k j
  let v := sample (P.cloud (fun t => site t + z)) f
  have he (w : Word n s k j) :
      (fun r : I × Idx g j => coeff r.2.val (P.taylor b w (site r.1 + z))) =
      (extract j).comp v (M.tile w) := by
    funext r; rw [hf]; rfl
  rw [show _ = ((extract j).comp v) ∘ M.tile from funext he,
    Set.range_comp, ← Submodule.map_span, hk j, Submodule.map_top, LinearMap.range_comp]
  obtain ⟨a,m,ha,hj,hm,e⟩ := gap (D:=stride s ^ 2) (by unfold stride; positivity)
    hgap (addOrderOf_pos z) j
  exact all_coeffs hj _ (P.peaks site hinj hp z m a _
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp hm) e ha f)

end Pins
end Special

namespace Pins

variable {M : Sketch O n} (P : M.Pins g)

theorem exists_bounds_impl (i : O →+* K) :
    ∃ c, M.Bounds i g P.r c :=
  (P.bc i).bounds

theorem interpolate_impl [Finite K] {I : Type} [Finite I]
    (i : O →+* K) (s : ℕ)
    (site : I → M.G.pt i) (hinj : Function.Injective site)
    (hp : ∀ t, ∃ a, stride s • site t = P.atPt i a)
    (z : M.G.pt i) (b : Fin n → K)
    (hb : ∀ t, M.Frame b (stride s • (site t + z))) :
    ∀ᶠ k in atTop, ∀ j : ℕ,
      Submodule.span K (Set.range fun w : Word n s k j => fun r : I × Idx g j =>
        MvPowerSeries.coeff r.2.val (P.taylor b w (site r.1 + z))) = ⊤ := by
  have hp' (t) : ∃ a, stride s • site t = (P.bc i).atPt (.id K) a := by
    obtain ⟨a,ha⟩ := hp t
    refine ⟨a,ha.trans ?_⟩
    exact (M.G.map_id _).symm
  filter_upwards [(P.bc i).interpolate_special s site hinj hp' z b hb] with k hk j
  simpa only [taylor_bc] using! hk j

end Pins
end Blackboard.Sketch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
