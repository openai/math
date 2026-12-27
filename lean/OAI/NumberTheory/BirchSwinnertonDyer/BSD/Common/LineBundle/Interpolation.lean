module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Saturation

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace LineBundle

open Finset

variable {K : Type} [Field K] {Y : Sch K} {L M N : LineBundle Y} {ι I : Type}
variable {S : Type} [CommRing S] [Algebra K S]

/-- Samples at a family of test points, framed in L. -/
def sample (x : I → Y.pts S) (e : ∀ i, (L.fiber (x i)).Frame) :
    L.Section →ₗ[K] (I → S) where
  toFun y i := (e i).coord (y.app (x i))
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' a _ := funext fun i =>
    (map_smul (e i).coord (algebraMap K S a) _).trans (Algebra.smul_def ..).symm

@[simp] lemma sample_apply (x : I → Y.pts S) (e : ∀ i, (L.fiber (x i)).Frame)
    (y : L.Section) (i : I) : sample x e y i = (e i).coord (y.app (x i)) := rfl

lemma sample_mul (x : I → Y.pts S) (e : ∀ i, (L.fiber (x i)).Frame)
    (f : ∀ i, (M.fiber (x i)).Frame) :
    (sample x e).range * (sample x f).range ≤
      (sample (L := L*M) x (fun i => (e i).mul (f i))).range := by
  rw [Submodule.mul_le]
  rintro _ ⟨y,rfl⟩ _ ⟨z,rfl⟩
  exact ⟨y.mul z, funext fun i => (e i).coord_mul (f i) _ _⟩

lemma sample_pow (x : I → Y.pts S) (e : ∀ i, (L.fiber (x i)).Frame)
    (a : ℕ) : (sample x e).range ^ a ≤
      (sample (L := L^a) x (fun i => (e i).pow a)).range := by
  induction a with
  | zero =>
    rw [_root_.pow_zero, Submodule.one_le]
    exact ⟨.one, funext fun _ => LineMod.Frame.coord_o _⟩
  | succ a ih =>
    rw [_root_.pow_succ]
    exact (mul_le_mul_left ih _).trans (sample_mul ..)

lemma Separates.peak {s : ι → L.Section} (h : Separates s)
    (u v : L.Total (algebraMap K K)) (hne : u.point ≠ v.point) :
    ∃ y : L.Section, u.coord y ≠ 0 ∧ v.coord y = 0 := by
  by_contra! hn
  have h0 (z : L.Total (algebraMap K K)) : ∃ y : L.Section, z.coord y = 1 := by
    obtain ⟨i,hi⟩ := Generated.field h.generated z.point
    refine ⟨(z.coord (s i))⁻¹ • s i, ?_⟩
    have hx : z.coord (s i) ≠ 0 := (map_ne_zero_iff _ z.frame.coord.injective).mpr hi
    rw [Total.coord_smul]
    exact inv_mul_cancel₀ hx
  obtain ⟨y,hy⟩ := h0 v
  have huv (t : L.Section) : u.coord t = v.coord t * u.coord y := by
    have : u.coord (t - v.coord t • y) = 0 := by
      by_contra h
      apply hn _ h
      simp [hy]
    simpa [sub_eq_zero] using this

  obtain ⟨z,hz⟩ := h0 u
  rw [huv] at hz
  have hy' := right_ne_zero_of_mul_eq_one hz
  have : u = (Units.mk0 _ hy')⁻¹ • v :=
    h.ext _ _ (fun i => by rw [Total.smul_coord, huv, inv_inv, mul_comm]; rfl)
  exact hne (by rw [this]; rfl)

lemma Separates.sample_peak [Fintype I] {s : ι → L.Section} (h : Separates s)
    (x : I → Y.pts K) (hinj : Function.Injective x)
    (e : ∀ i, (L.fiber (x i)).Frame)
    (a : ℕ) (ha : Fintype.card I ≤ a) :
    (sample (L := L^a) x (fun i => (e i).pow a)).range = ⊤ := by
  classical
  let p := sample (L := L^a) x (fun i => (e i).pow a)
  let u (i : I) : L.Total (algebraMap K K) := ⟨x i,e i⟩
  have hp (i : I) : (Pi.single i 1 : I → K) ∈ p.range := by
    have : Nonempty I := ⟨i⟩
    let f : I → Fin a := Fin.castLE ha ∘ Fintype.equivFin I
    let g := Function.invFun f
    have hgf : Function.LeftInverse g f := Function.leftInverse_invFun
      ((Fin.castLE_injective ha).comp (Fintype.equivFin I).injective)
    have ht (k : Fin a) : ∃ y : L.Section,
        (u i).coord y ≠ 0 ∧ (g k ≠ i → (u (g k)).coord y = 0) := by
      by_cases hx : g k = i
      · obtain ⟨j,hj⟩ := Generated.field h.generated (x i)

        exact ⟨s j, (map_ne_zero_iff _ (e i).coord.injective).mpr hj, (· hx |>.elim)⟩
      · obtain ⟨y,hy,hy'⟩ := h.peak (u i) (u (g k)) (hinj.ne (Ne.symm hx))
        exact ⟨y,hy,fun _ => hy'⟩
    choose t ht₁ ht₂ using ht
    let y := word t id
    have r (j) : p y j = ∏ k, (u j).coord (t k) := (u j).read_word ..
    have hn : p y i ≠ 0 := by
      rw [r]
      exact prod_ne_zero_iff.mpr (fun k _ => ht₁ k)
    refine ⟨(p y i)⁻¹ • y, funext fun j => ?_⟩
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hji : j = i
    · rw [hji, Pi.single_eq_same, inv_mul_cancel₀ hn]
    · have h0 : p y j = 0 := by
        rw [r]
        apply prod_eq_zero (mem_univ (f j))
        simpa [hgf j] using ht₂ (f j) (by rwa [hgf j])
      simp [h0,hji]
  refine top_unique (fun v _ => ?_)
  have hv : v = ∑ i, v i • (Pi.single i 1 : I → K) := by
    ext j; simp [Pi.single_apply]
  rw [hv]
  exact Submodule.sum_mem _ (fun i _ => p.range.smul_mem _ (hp i))

open PowerSpan

variable {κ : Type} [Fintype κ]

private lemma grow (p : Ideal S) (W V : Submodule K (I → S)) (v : κ → I → S)
    (hW : W ⊔ (Ideal.pi fun _ => p).restrictScalars K = ⊤)
    (hV : 1 ∈ V)
    (hv : ∀ j, v j ∈ V)
    (hp : ∀ i, Ideal.span (Set.range (fun j => v j i)) = p)
    (n : ℕ) :
    W * V ^ n ⊔ (Ideal.pi fun _ => p ^ (n+1)).restrictScalars K = ⊤ := by
  let J (m : ℕ) : Submodule K (I → S) := (Ideal.pi fun _ => p ^ m).restrictScalars K
  let U := hull K v
  have hvp (j i) : v j i ∈ p := by
    rw [← hp i]; exact Ideal.subset_span ⟨_,rfl⟩
  have hJ (n : ℕ) : J n * U ≤ J (n+1) := by
    have : U ≤ (Ideal.pi fun _ => p).restrictScalars K := Submodule.span_le.mpr (by
      rintro _ ⟨j,rfl⟩
      exact hvp j)
    rw [Submodule.mul_le]
    intro a ha b hb i
    change a i * b i ∈ p ^ _
    rw [_root_.pow_succ]
    exact Ideal.mul_mem_mul (ha i) (this hb i)
  have e : (Ideal.pi fun _ => p).restrictScalars K ≤ ⊤ * U := by
    intro a ha
    have hc (i) : ∃ c : κ → S, (∑ j, c j * v j i) = a i := by
      have : a i ∈ p := ha i
      rw [← hp i] at this
      exact Ideal.mem_span_range_iff_exists_fun.mp this

    choose c hc using hc
    have : (∑ j, (fun i => c i j) * v j) = a := by
      ext i
      simp [hc]
    rw [← this]
    exact Submodule.sum_mem _ (fun j _ =>
      Submodule.mul_mem_mul Submodule.mem_top (PowerSpan.mem K v j))
  induction n with
  | zero => simpa using hW
  | succ n ih =>
    refine top_unique (hW.ge.trans (sup_le (le_sup_of_le_left ?_) (e.trans ?_)))
    · simpa using mul_le_mul_right (one_le_pow₀ (Submodule.one_le.mpr hV) (n := n+1)) W
    · rw [← ih, Submodule.sup_mul, _root_.pow_succ V, ← mul_assoc]
      exact sup_le_sup (mul_le_mul_right
        (Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hv _)) _) (hJ _)

variable [Fintype I]

private lemma lift_peak (π : S →ₐ[K] K) {s : ι → L.Section} (h : Separates s)
    (x : I → Y.pts S) (hinj : Function.Injective (fun i => Y.mapPts π (x i)))
    (e : ∀ i, (L.fiber (x i)).Frame)
    (a : ℕ) (ha : Fintype.card I ≤ a) :
    (sample (L := L^a) x (fun i => (e i).pow a)).range ⊔
      (Ideal.pi fun _ => RingHom.ker π).restrictScalars K = ⊤ := by
  refine top_unique (fun v _ => ?_)
  let u (i) : L.Total (algebraMap K S) := ⟨x i,e i⟩
  let w (i) := L.mapTotal π.toRingHom (RingHom.ext π.commutes) (u i)
  have he := h.sample_peak _ hinj (fun i => (w i).frame) a ha

  obtain ⟨y,hy⟩ := LinearMap.range_eq_top.mp he (π ∘ v)
  let z := sample (L := L^a) x (fun i => (e i).pow a) y
  refine Submodule.mem_sup.mpr ⟨z,⟨y,rfl⟩,v-z, ?_, add_sub_cancel ..⟩
  intro i
  rw [RingHom.mem_ker]
  change π (v i - (u i).read y) = 0
  rw [map_sub, sub_eq_zero]
  exact (congrFun hy i).symm.trans ((u i).map_read ..)

/-- Interpolation with parameters. At each of finitely many test points,
a family of sections of M generates the parameter ideal; there is also a
section of M framing at all points. Then using degree m in M we can interpolate
to order m+1 independently at all points, with a cost of a power of L sized
according to the number of points. -/
lemma Separates.interpolate [IsLocalRing S] (π : S →ₐ[K] K)
    {s : ι → L.Section} (h : Separates s)
    (x : I → Y.pts S) (hinj : Function.Injective (fun i => Y.mapPts π (x i)))
    (e : ∀ i, (M.fiber (x i)).Frame)
    (t₀ : M.Section) (h₀ : sample x e t₀ = 1)
    (t : κ → M.Section)
    (ht : ∀ i, Ideal.span (Set.range (fun j => sample x e (t j) i)) = RingHom.ker π)
    (a m : ℕ) (ha : Fintype.card I ≤ a) (l : Iso (L^a * M^m) N)
    (f : ∀ i, (N.fiber (x i)).Frame) :
    (sample x f).range ⊔ (Ideal.pi fun _ => RingHom.ker π ^ (m+1)).restrictScalars K = ⊤ := by

  let d (i) : (L.fiber (x i)).Frame := Classical.ofNonempty
  let g (i) : ((L^a * M^m).fiber (x i)).Frame := ((d i).pow a).mul ((e i).pow m)
  let r (i) : Sˣ := (f i).ratio ((g i).map (l.app (x i)))
  have hg := grow _ _ (sample x e).range (fun j => sample x e (t j))
    (lift_peak π h x hinj d a ha) ⟨_,h₀⟩ (fun _ => ⟨_,rfl⟩) ht m
  refine top_unique (fun v _ => ?_)
  obtain ⟨u,hu,z,hz,hv⟩ := Submodule.mem_sup.mp (hg.ge
    (Submodule.mem_top (x := fun i => r i * v i)))
  have hu' : u ∈ (sample x g).range :=
    ((mul_le_mul_right (sample_pow x e m) _).trans (sample_mul ..)) hu
  obtain ⟨y,rfl⟩ := hu'
  refine Submodule.mem_sup.mpr ⟨_, ⟨l.sections y,rfl⟩, _, ?_,
    add_sub_cancel (sample x f (l.sections y)) v⟩
  intro i
  change v i - (f i).coord (l.app _ (y.app _)) ∈ RingHom.ker π ^ (m+1)
  have he : f i = r i • ((g i).map (l.app _)) := ((f i).ratio_smul _).symm
  rw [he, LineMod.Frame.coord_smul, LineMod.Frame.coord_map,
    ← Units.inv_mul_cancel_left (r i) (v i), ← mul_sub]
  apply Ideal.mul_mem_left
  have : sample x g y i + z i = ↑(r i) * v i := congrFun hv i
  rw [← this, sample_apply, add_sub_cancel_left]
  exact hz i

end LineBundle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
