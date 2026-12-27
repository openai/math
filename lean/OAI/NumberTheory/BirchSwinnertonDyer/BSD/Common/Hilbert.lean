module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Normal

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open Filter Module MvPolynomial AlgebraicGeometry

namespace PowerSpan

variable {K E : Type} [Field K] [Field E] [Algebra K E]

private def Bound (V T : Submodule K E) (n r : ℕ) : Prop :=
  ∃ w : Fin r → E, V ^ (n+1) ≤ hull K w ⊔ T * V ^ n

variable {V T : Submodule K E} {n m g r r' : ℕ}

private lemma Bound.mono (h : Bound V T n r) (hle : r ≤ r') : Bound V T n r' := by
  obtain ⟨w,h⟩ := h

  obtain ⟨k,rfl⟩ := exists_add_of_le hle
  exact ⟨Fin.append w 0, h.trans (sup_le_sup
    (Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨_,Fin.append_left ..⟩)) le_rfl)⟩

private lemma step {x : E} (hx : x ∈ V)
    (h : Bound V (T ⊔ K ∙ x) (n+1) r)
    (h' : Bound V T n r') :
    Bound V T (n+1) (r+r') := by
  obtain ⟨w,h⟩ := h
  obtain ⟨w',h'⟩ := h'
  refine ⟨Fin.append w (fun j => x * w' j), h.trans
    (sup_le (le_sup_of_le_left (Submodule.span_mono ?_)) ?_)⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨_,Fin.append_left ..⟩
  rw [Submodule.sup_mul]
  refine sup_le le_sup_right ((mul_le_mul_right h' _).trans ?_)
  rw [Submodule.mul_sup, mul_left_comm _ T]
  refine sup_le (le_sup_of_le_left ?_) (le_sup_of_le_right (mul_le_mul_right ?_ _))
  · rw [hull, Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨_,rfl,_,⟨j,rfl⟩,rfl⟩
    exact ⟨_,Fin.append_right ..⟩
  · rw [pow_succ']
    exact mul_le_mul_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)) _

private def Growth (V T : Submodule K E) (r g : ℕ) : Prop :=
  ∃ c, ∀ᶠ n in atTop, Bound V T n (r * (n+c+g).choose g)

private lemma choose_lower (n g : ℕ) : n ≤ (n+(g+1)).choose (g+1) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [Nat.succ_add, Nat.choose]
    have : 0 < (n + (g+1)).choose g := Nat.choose_pos (by omega)
    omega

private lemma remove {x : E} (hx : x ∈ V) (hv : V.FG) (hr : 0 < r)
    (h : Growth V (T ⊔ K ∙ x) r g) : Growth V T r (g + 1) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨N,h⟩ := eventually_atTop.mp h
  obtain ⟨k,w,hw⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (hv.pow (N+1))
  refine ⟨c+k, eventually_atTop.mpr ⟨N,fun n hn => ?_⟩⟩
  induction n,hn using Nat.le_induction with
  | base =>
    have b : Bound V T N k := ⟨w, le_sup_of_le_left hw.symm.le⟩
    apply b.mono
    exact le_trans (le_trans (by omega) (choose_lower _ _)) (Nat.le_mul_of_pos_left _ hr)
  | succ n hn ih =>
    rw [show n + 1 + (c+k) + (g+1) = n + (c+k) + (g+1) + 1 by omega, Nat.choose,
        Nat.mul_add]
    exact step hx ((h _ (by omega)).mono
      (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega)))) ih

private lemma remove_all (t : Fin g → E) (ht : ∀ i, t i ∈ V)
    (hv : V.FG) (hr : 0 < r)
    (h : Growth V (hull K t) r m) : Growth V ⊥ r (m + g) := by
  induction g generalizing m with
  | zero =>
    simpa [hull] using h
  | succ g ih =>
    rw [show m + (g+1) = (m+1)+g by omega]
    apply ih (fun i => t (Fin.succ i)) (fun i => ht _)
    apply remove (ht 0) hv hr
    rw [hull, ← Submodule.span_union,
      show Set.range (fun i => t (Fin.succ i)) ∪ {t 0} = Set.range t from ?_]
    · exact h
    · refine le_antisymm (Set.union_subset (by
        rintro _ ⟨i,rfl⟩; exact ⟨_,rfl⟩) (Set.singleton_subset_iff.mpr ⟨_,rfl⟩)) ?_
      rintro _ ⟨i,rfl⟩
      exact Fin.cases (motive := fun i => t i ∈ _) (Or.inr rfl) (fun j => Or.inl ⟨_,rfl⟩) i

private lemma spans_smaller {x : E} (hx : x ∈ V) (hne : x ≠ 0)
    (h : Bound V ⊥ (n+m) r) : ∃ w : Fin r → E, hull K w = V ^ n := by
  obtain ⟨w,h⟩ := h
  rw [Submodule.bot_mul, sup_bot_eq] at h
  let M := V ^ n
  let f : M →ₗ[K] E := (LinearMap.mul K E (x^(m+1))).comp M.subtype
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr <| by
    intro a b h; exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero _ hne) h))

  refine ⟨(M.subtype.comp g) ∘ w, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (g (w i)).property
  rw [hull, Set.range_comp, ← Submodule.map_span]
  intro a ha
  let z : M := ⟨a,ha⟩
  refine ⟨f z, h ?_, congrArg Subtype.val (DFunLike.congr_fun hg z)⟩
  rw [show n+m+1 = (m+1) + n by omega, pow_add]
  exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ hx _) ha

lemma hilbert (t : Fin g → E) (ht : ∀ i, t i ∈ V)
    (hv : V.FG) (hne : ∃ x ∈ V, x ≠ (0:E)) (hr : 0 < r)
    (h : ∀ᶠ n in atTop, ∃ w : Fin r → E, V ^ (n+1) ≤ hull K w ⊔ hull K t * V ^ n) :
    ∃ c, ∀ n : ℕ, ∃ w : Fin (r * (n+c+g).choose g) → E, hull K w = V ^ n := by
  have h0 : Growth V (hull K t) r 0 := ⟨0, by simpa only [Nat.choose_zero_right, mul_one] using! h⟩
  obtain ⟨c,hc⟩ := remove_all t ht hv hr h0
  obtain ⟨N,hc⟩ := eventually_atTop.mp hc
  obtain ⟨x,hx,hne⟩ := hne
  refine ⟨N+c, fun n => spans_smaller (m := N) hx hne ?_⟩
  simpa [Nat.add_assoc] using hc (n+N) (by omega)

end PowerSpan

namespace LineBundle

open PowerSpan

variable {K : Type} [Field K] {Y : Sch K}
variable {L : LineBundle Y} {ι : Type} {s : ι → L.Section}
variable {g r : ℕ}

private lemma regular_inverse {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module K M] [Module K N] (f : M →ₗ[K] N) :
    ∃ g : N →ₗ[K] M, ∀ x, f (g (f x)) = f x := by
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective (by simp)
  obtain ⟨g,rfl⟩ := g.exists_extend
  exact ⟨g, fun x => congrArg Subtype.val (DFunLike.congr_fun hg (f.rangeRestrict x))⟩

section

variable (t : Fin g → L.Section) (pin : Fin r → Y.pts K)

/-- The test needed for a Hilbert upper bound: the simultaneous vanishing
locus of t consists scheme-theoretically of some of the given points. -/
def TestsZeros : Prop :=
  ∀ {S : Type} [CommRing S] [IsLocalRing S] {f : K →+* S} (u : L.Total f),
    (∀ i, u.coord (t i) = 0) →
      ∃ j, u.point = Y.map f rfl (pin j)

variable {t pin}

private lemma zeroOn_of_pin (h : TestsZeros t pin) {n : ℕ}
    (y : (L ^ n).Section) (hpin : ∀ i, y.app (pin i) = 0) :
    ZeroOn y (fun i => (t i).pow 1) := by
  intro _ _ _ f u hu
  obtain ⟨j,hj⟩ := h u (by simpa using hu)
  have hz : y.app u.point = 0 := by rw [hj]; exact y.zero_map (hpin j) f rfl
  exact (map_eq_zero_iff _ (u.frame.pow n).coord.injective).mpr hz

lemma Presents.hilbert [Finite ι] {D} (h : Presents s D) (hr : 0 < r)
    (ht : ∀ i, t i ∈ Submodule.span K (Set.range s))
    (hp : TestsZeros t pin) {E : Type} [Field E] [Algebra K E]
    (u : L.Total (algebraMap K E)) :
    ∃ c, ∀ n : ℕ, ∃ w : Fin (r * (n+c+g).choose g) → E,
      hull K w = hull K (fun i => u.coord (s i)) ^ n := by
  refine PowerSpan.hilbert (fun i => u.coord (t i)) ?_
    (Submodule.fg_span (Set.finite_range _)) ?_ hr ?_
  · intro i
    have hv := ht i
    generalize t i = z at *
    induction hv using Submodule.span_induction with
    | mem _ h => obtain ⟨j,rfl⟩ := h; exact PowerSpan.mem _ _ j
    | zero => rw [Total.coord_zero]; exact zero_mem _
    | add _ _ _ _ h h' => rw [Total.coord_add]; exact add_mem h h'
    | smul _ _ _ h => rw [Total.coord_smul, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ h

  · obtain ⟨j,hj⟩ := Generated.field h.generated u.point
    exact ⟨_, PowerSpan.mem _ _ j, (map_ne_zero_iff _ u.frame.coord.injective).mpr hj⟩
  · filter_upwards [h.saturation u (fun i => (t i).pow 1)] with n hn
    simp only [Total.read_pow, pow_one] at hn
    let v (i : Fin r) : L.Total (algebraMap K K) := ⟨pin i, Classical.ofNonempty⟩
    let f := LinearMap.pi (fun i => (v i).readLinear (1+n))
    obtain ⟨k,hk⟩ := regular_inverse f
    let b := Pi.basisFun K (Fin r)
    let l := (u.readLinear _).comp k
    refine ⟨l ∘ b, ?_⟩
    rw [add_comm n 1]
    intro z hz
    obtain ⟨y,rfl⟩ := u.pow_le s _ hz
    refine Submodule.mem_sup.mpr
      ⟨l (f y), ?_, _, hn (y - k (f y)) (zeroOn_of_pin hp _ ?_), ?_⟩
    · rw [hull, Set.range_comp, ← Submodule.map_span, b.span_eq]
      exact ⟨_, Submodule.mem_top, rfl⟩
    · intro i
      apply (map_eq_zero_iff _ ((v i).frame.pow (1+n)).coord.injective).mp
      exact congrFun (show f (y - k (f y)) = 0 by rw [map_sub,hk,sub_self]) i
    · simp [l]

/-- Polynomial Hilbert bound. The simultaneous zero scheme of g linear forms
is tested by r pins. Then the restrictions of degree-n forms are spanned by
a list of length r times "n+c+g choose g". -/
theorem Separates.hilbert [Finite ι] [IsProper Y.scheme.hom]
    [AlgebraicGeometry.IsIntegral Y.scheme.left]
    (h : Separates s) (hr : 0 < r)
    (ht : ∀ i, t i ∈ Submodule.span K (Set.range s))
    (hp : TestsZeros t pin) :
    ∃ c, ∀ n : ℕ, ∃ p : Fin (r * (n+c+g).choose g) → MvPolynomial ι K,
      (∀ i, (p i).IsHomogeneous n) ∧
      ∀ q : MvPolynomial ι K, q.IsHomogeneous n →
        ∃ b : Fin (r * (n+c+g).choose g) → K, ∀ {S : Type} [CommRing S]
          {f : K →+* S} (u : L.Total f),
          eval₂ f (fun j => u.coord (s j)) q =
            ∑ i, f (b i) * eval₂ f (fun j => u.coord (s j)) (p i) := by
  let v := L.etaFrame
  let x := fun i => v.coord (s i)
  obtain ⟨c,hc⟩ := h.presents.hilbert hr ht hp v
  refine ⟨c,fun n => ?_⟩
  obtain ⟨w,hw⟩ := hc n
  choose p hp he using fun i => (mem_pow_iff K x n (w i)).mp (hw ▸ PowerSpan.mem K w i)
  refine ⟨p,hp,fun q hq => ?_⟩
  have hy : aeval x q ∈ hull K w :=
    hw.symm ▸ (mem_pow_iff K x n _).mpr ⟨_, hq, rfl⟩

  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hy
  have H : realize s q hq = ∑ i, b i • realize s (p i) (hp i) := by
    apply L.eta_injective n
    have he' (i) : L.etaFrame.readLinear n (realize s (p i) (hp i)) = w i :=
      (v.read_realize ..).trans (he i)
    simp only [map_sum,map_smul,he',hb]
    exact v.read_realize ..
  exact ⟨b, fun u => by rw [← u.read_realize s _ hq, H]; simp⟩

end
end LineBundle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
