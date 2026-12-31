module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Peel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# The slit cone

Elementary geometry supporting homogeneous optics. We work quantitatively
on the band of momenta of price zero, but all our plate functions are truly
homogeneous on the entire slit cone, not just formally Euler-homogeneous
on the band. Normalizing to the unit sphere lets us extend estimates at a
single width, as well as extend realizations (real lifts).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Ultra Filter

variable [Zoom]
variable {z y : Pt K} {r : K} {w e : ℝ} {k : ℕ} {f g : Fn K}

/-! ## Momentum length and section of the ray cone -/

theorem exact_snd_disc (hz : ExactPrice e z.2) (hy : y ∈ disc e z) : ExactPrice e y.2 := by
  simpa only [Prod.snd_sub, add_sub_cancel] using hz.add (mem_disc.mp hy).snd

theorem nearZ_slit (hz : z ∈ slit) : NearZ z slit := by
  obtain ⟨e, he⟩ := exists_exact (show z.2 ≠ 0 from hz)
  exact ⟨e, fun _ hy => (exact_snd_disc he hy).low.ne_zero⟩

theorem eventually_slit (hz : z ∈ slit) : ∀ᶠ y in nhdsZ z, y ∈ slit := nearZ_slit hz

theorem len_nonneg (z : Pt K) : 0 ≤ len z := K.sqrt_nonneg _

theorem len_sq (z : Pt K) : len z ^ 2 = z.2 ⬝ᵥ z.2 :=
  K.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem abs_le_len (z : Pt K) (i : Fin 3) : |z.2 i| ≤ len z := by
  rw [← K.sqrt_sq_eq_abs]
  apply K.sqrt_mono
  rw [sq]
  exact Finset.single_le_sum (f:=fun j => z.2 j * z.2 j) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)

theorem price_dot_self (hz : Price e z.2) : Price (e+e) (z.2 ⬝ᵥ z.2) :=
  Price.sum fun i _ => (hz.apply i).mul (hz.apply i)

theorem price_len (hz : Price e z.2) : Price e (len z) := by
  have h := (price_dot_self hz).sqrt
  rwa [add_self_div_two] at h

theorem price_len_iff : Price e (len z) ↔ Price e z.2 :=
  ⟨fun h i => h.of_abs_le ((abs_le_len z i).trans (le_abs_self _)), price_len⟩

theorem exactPrice_len_iff : ExactPrice e (len z) ↔ ExactPrice e z.2 :=
  have hi : High e (len z) ↔ High e z.2 := by simp only [High, price_len_iff]
  ⟨fun h => ⟨price_len_iff.mp h.price, fun k => h.low (hi.mpr k)⟩,
   fun h => ⟨price_len h.price, fun k => h.low (hi.mp k)⟩⟩

theorem exactPrice_len (hz : z ∈ band) : ExactPrice 0 (len z) :=
  exactPrice_len_iff.mpr hz

theorem exactPrice_dot_self (hz : ExactPrice e z.2) :
    ExactPrice (e+e) (z.2 ⬝ᵥ z.2) := by
  rw [← len_sq, sq]
  exact (exactPrice_len_iff.mpr hz).mul (exactPrice_len_iff.mpr hz)

theorem len_pos (hz : z ∈ slit) : 0 < len z := by
  obtain ⟨e, he⟩ := exists_exact (show z.2 ≠ 0 from hz)
  exact lt_of_le_of_ne (len_nonneg _) (exactPrice_len_iff.mpr he).low.ne_zero.symm

theorem mem_sphere : z ∈ sphere ↔ len z = 1 := by
  show z.2 ⬝ᵥ z.2 = 1 ↔ _
  constructor
  · intro h
    rw [len, h, K.sqrt_one]
  · intro h
    rw [← len_sq, h, one_pow]

theorem sphere_subset_band : sphere ⊆ band := by
  intro z hz
  rw [mem_band, ← exactPrice_len_iff, mem_sphere.mp hz]
  exact .one

theorem len_zoom (z : Pt K) (hr : 0 ≤ r) :
    len (zoom r z) = r * len z := by
  apply K.sqrt_eq (mul_nonneg hr (len_nonneg _))
  rw [mul_pow, len_sq]
  change _ = (r • z.2) ⬝ᵥ (r • z.2)
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sq, mul_assoc]

theorem conic_len : Conic len :=
  fun {_} _ {_} hr => len_zoom _ hr.le

theorem len_shift (t : K) (z : Pt K) : len (shift t z) = len z := rfl

/-- Normalize to unit momentum length. -/
def snapUnit (z : Pt K) : Pt K := zoom (len z)⁻¹ z

theorem snapUnit_zoom (z : Pt K) (hr : 0 < r) :
    snapUnit (zoom r z) = snapUnit z := by
  unfold snapUnit
  rw [← zoom_mul, len_zoom z hr.le, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

theorem snapUnit_shift (t : K) (z : Pt K) : snapUnit (shift t z) = shift t (snapUnit z) := rfl

theorem zoom_snapUnit (hz : z ∈ slit) : zoom (len z) (snapUnit z) = z := by
  rw [snapUnit, ← zoom_mul, mul_inv_cancel₀ (len_pos hz).ne', zoom_one]

theorem snapUnit_mem_sphere (hz : z ∈ slit) : snapUnit z ∈ sphere := by
  rw [mem_sphere, snapUnit, len_zoom z (inv_nonneg.mpr (len_nonneg _)),
    inv_mul_cancel₀ (len_pos hz).ne']

theorem snapUnit_mem_band (hz : z ∈ slit) : snapUnit z ∈ band :=
  sphere_subset_band (snapUnit_mem_sphere hz)

theorem snapUnit_mem_slit (hz : z ∈ slit) : snapUnit z ∈ slit :=
  band_subset_slit (snapUnit_mem_band hz)

theorem snapUnit_sphere (hz : z ∈ sphere) : snapUnit z = z := by
  rw [snapUnit, mem_sphere.mp hz, inv_one, zoom_one]

/-! ## Rehanging homogeneous functions -/

def Degree (k : ℕ) (f : Fn K) : Prop :=
  ∀ ⦃z : Pt K⦄, z ∈ slit → ∀ {r}, 0 < r → f (zoom r z) = r ^ k * f z

theorem degree_one : Degree 1 f ↔ Conic f := by simp only [Degree, slit, Set.mem_ofPred,
  pow_one, Conic]

theorem degree_zero : Degree 0 f ↔ Conic0 f := by simp only [Degree, slit, Set.mem_ofPred,
  pow_zero, one_mul, Conic0]

alias ⟨Degree.conic, Conic.degree⟩ := degree_one
alias ⟨Degree.conic0, Conic0.degree⟩ := degree_zero

theorem Degree.congr (hf : Degree k f) (e : Set.EqOn f g slit) : Degree k g := by
  intro x hx s hs
  rw [← e hx, ← e (zoom_slit hx hs), hf hx hs]

/-- Extend a function homogeneously from the sphere. -/
def rehang (k : ℕ) (f : Fn K) (z : Pt K) : K := len z ^ k * f (snapUnit z)

theorem degree_rehang (k : ℕ) (f : Fn K) : Degree k (rehang k f) := by
  intro x _ s hs
  rw [rehang, rehang, snapUnit_zoom x hs, len_zoom x hs.le, mul_pow, mul_assoc]

theorem rehang_sphere (k : ℕ) (f : Fn K) (hz : z ∈ sphere) : rehang k f z = f z := by
  rw [rehang, mem_sphere.mp hz, snapUnit_sphere hz, one_pow, one_mul]

theorem Degree.rehang_eq (hf : Degree k f) (hz : z ∈ slit) : rehang k f z = f z := by
  rw [rehang, ← hf (snapUnit_mem_slit hz) (len_pos hz), zoom_snapUnit hz]

theorem Degree.eq_of_sphere (hf : Degree k f) (hg : Degree k g) (h : Set.EqOn f g sphere) :
    Set.EqOn f g slit := by
  intro x hx
  rw [← hf.rehang_eq hx, ← hg.rehang_eq hx, rehang, rehang, h (snapUnit_mem_sphere hx)]

theorem price_rehang (k : ℕ) (hz : z ∈ band) (h : Price e (f (snapUnit z))) :
    Price e (rehang k f z) := by
  have h0 : Price 0 (len z ^ k) := by simpa using (exactPrice_len hz).price.pow k
  exact zero_add e ▸ h0.mul h

theorem paid_rehang (k : ℕ) (h : ∀ z ∈ sphere, Price e (f z)) : Paid e (rehang k f) :=
  fun _ hz => price_rehang k hz (h _ (snapUnit_mem_sphere (band_subset_slit hz)))

theorem Degree.paid (hf : Degree k f) (h : ∀ z ∈ sphere, Price e (f z)) : Paid e f :=
  fun _ hz => hf.rehang_eq (band_subset_slit hz) ▸ paid_rehang k h _ hz

/-! ## Real lifts -/

def lenR (z : Pt ℝ) : ℝ := Real.sqrt (z.2 ⬝ᵥ z.2)

def snapUnitR (z : Pt ℝ) : Pt ℝ := zoom (lenR z)⁻¹ z

def rehangR (k : ℕ) (f : Fn ℝ) (z : Pt ℝ) : ℝ := lenR z ^ k * f (snapUnitR z)

variable {zR : Hy (Pt ℝ)} {rR : Hy ℝ}

theorem reads_zoom (hr : Reads r rR) (hz : Reads z zR) :
    Reads (zoom r z) (zoom rR zR) :=
  hz.fst.pair (hr.smul hz.snd)

theorem reads_len (hz : Reads z zR) : Reads (len z) (lenR zR) := by
  apply Reads.sqrt
  unfold dotProduct
  exact Reads.sum fun i _ => (hz.snd.apply i).mul (hz.snd.apply i)

theorem reads_snapUnit (hz : Reads z zR) (h : z ∈ slit) :
    Reads (snapUnit z) (snapUnitR zR) :=
  reads_zoom ((reads_len hz).inv (len_pos h).ne') hz

theorem lifts_len (U : Set (Pt K)) : LiftsOn len U :=
  (show ModelsOn len lenR U from fun _ _ _ => reads_len).lifts

theorem models_snapUnit : ModelsOn snapUnit snapUnitR slit :=
  fun _ h _ hz => reads_snapUnit hz h

theorem models_rehang {fR : Hy (Fn ℝ)} (h : ModelsOn f fR sphere) (k : ℕ) :
    ModelsOn (rehang k f) (rehangR k fR) slit :=
  fun _ hz _ hzR =>
    ((reads_len hzR).pow k).mul (h (snapUnit_mem_sphere hz) (reads_snapUnit hzR hz))

theorem lifts_snapUnit : LiftsOn snapUnit slit := models_snapUnit.lifts

theorem lifts_rehang (k : ℕ) (hf : LiftsOn f sphere) : LiftsOn (rehang k f) slit :=
  ((lifts_len slit).pow k).mul (hf.comp lifts_snapUnit (fun _ => snapUnit_mem_sphere))

theorem Degree.lifts_sphere (hf : Degree k f) (h : LiftsOn f sphere) : LiftsOn f slit :=
  (lifts_rehang k h).congr (fun _ => hf.rehang_eq)

theorem Degree.lifts (hf : Degree k f) (h : LiftsOn f band) : LiftsOn f slit :=
  hf.lifts_sphere (h.mono sphere_subset_band)

theorem Regular.lifts_slit (h : Regular w f) : LiftsOn f slit :=
  (Conic.degree h.conic).lifts h.lifts

theorem Regular0.lifts_slit (h : Regular0 w f) : LiftsOn f slit :=
  (Conic0.degree h.conic).lifts h.lifts

/-! ## Analyticity -/

section
variable [ArcTheory] [ElemTheory]

theorem hol_len_exact (hz : ExactPrice e z.2) : Hol len (disc e z) := by
  have hdot : Hol (fun y : Pt K => y.2 ⬝ᵥ y.2) (disc e z) :=
    Hol.sum fun i _ => (Hol.id.snd.apply i).mul (Hol.id.snd.apply i)
  exact (hol_sqrt (exactPrice_dot_self hz).low).comp hdot
    (hdot.mapsTo_disc fun _ hy => price_dot_self (exact_snd_disc hz hy).price)

theorem hol_len (hz : z ∈ band) : Hol len (disc 0 z) :=
  hol_len_exact hz

theorem hol_snapUnit_exact (hz : ExactPrice e z.2) : Hol snapUnit (disc e z) :=
  Hol.id.fst.pair (((hol_len_exact hz).inv (fun _ hy =>
    exactPrice_len_iff.mpr (exact_snd_disc hz hy))).smul Hol.id.snd)

theorem hol_snapUnit (hz : z ∈ band) : Hol snapUnit (disc 0 z) :=
  hol_snapUnit_exact hz

theorem holAt_len (hz : z ∈ slit) : HolAt len z :=
  let ⟨e, he⟩ := exists_exact (show z.2 ≠ 0 from hz)
  ⟨e, hol_len_exact he⟩

theorem holAt_snapUnit (hz : z ∈ slit) : HolAt snapUnit z :=
  let ⟨e, he⟩ := exists_exact (show z.2 ≠ 0 from hz)
  ⟨e, hol_snapUnit_exact he⟩

theorem len_mem_disc (hz : z ∈ band) (hw : 0 ≤ w) (hy : y ∈ disc w z) :
    len y ∈ disc w (len z) := by
  have h := (hol_len hz).high_sub_disc
    (fun _ hy => (exactPrice_len (disc_subset_band hz le_rfl hy)).price)
    (disc_anti hw hy) mem_disc_self (mem_disc.mp hy)
  simpa only [zero_add, sub_zero, mem_disc] using h

theorem snapUnit_mem_disc (hz : z ∈ band) (hw : 0 ≤ w) (hy : y ∈ disc w z) :
    snapUnit y ∈ disc w (snapUnit z) := by
  have h := (hol_snapUnit hz).snd.high_sub_disc (fun _ hx =>
    (mem_band.mp (snapUnit_mem_band (band_subset_slit (disc_subset_band hz le_rfl hx)))).price)
    (disc_anti hw hy) mem_disc_self (mem_disc.mp hy)
  rw [zero_add, sub_zero] at h
  rw [disc_prod]
  exact ⟨(mem_disc.mp hy).fst, h⟩

theorem hol_rehang_sphere (k : ℕ) (hz : z ∈ band) (hw : 0 ≤ w)
    (hf : Hol f (sphere ∩ disc w (snapUnit z))) : Hol (rehang k f) (disc w z) :=
  (((hol_len hz).mono (disc_anti hw)).pow k).mul
    (hf.comp ((hol_snapUnit hz).mono (disc_anti hw)) (fun _ hy =>
      ⟨snapUnit_mem_sphere (band_subset_slit (disc_subset_band hz hw hy)),
        snapUnit_mem_disc hz hw hy⟩))

theorem hol_rehang (k : ℕ) (hz : z ∈ band) (hw : 0 ≤ w)
    (hf : Hol f (disc w (snapUnit z))) : Hol (rehang k f) (disc w z) :=
  hol_rehang_sphere k hz hw (hf.mono Set.inter_subset_right)

theorem holAt_rehang (k : ℕ) (hz : z ∈ slit) (hf : HolAt f (snapUnit z)) :
    HolAt (rehang k f) z :=
  ((holAt_len hz).pow k).mul (hf.comp (holAt_snapUnit hz))

theorem Degree.holAt (hf : Degree k f) (h : ∀ y ∈ band, HolAt f y)
    (hz : z ∈ slit) : HolAt f z :=
  (holAt_rehang k hz (h _ (snapUnit_mem_band hz))).congr
    ((eventually_slit hz).mono (fun _ => hf.rehang_eq))

theorem Regular.holAt_slit (h : Regular w f) (hz : z ∈ slit) : HolAt f z :=
  (Conic.degree h.conic).holAt (fun _ => h.holAt) hz

theorem Regular0.holAt_slit (h : Regular0 w f) (hz : z ∈ slit) : HolAt f z :=
  (Conic0.degree h.conic).holAt (fun _ => h.holAt) hz

theorem regular_len : Regular 0 len where
  nonneg := le_rfl
  conic := conic_len
  hol _ := hol_len
  lifts := lifts_len _
  paid _ hz := by rw [neg_zero]; exact (exactPrice_len hz).price

end

/-! ## Rehanging with parameters -/

section
variable {A : Type} {U : Set A} {F : A → Fn K} {x : A}

section
variable {R : Type} [Reps A R]

theorem lifts_rehang_joint (k : ℕ)
    (hf : LiftsOn (Function.uncurry F) (U ×ˢ sphere)) :
    LiftsOn (fun p => rehang k (F p.1) p.2) (U ×ˢ slit) :=
  (((lifts_len slit).comp LiftsOn.id.snd (fun _ h => h.2)).pow k).mul
    (hf.comp (LiftsOn.id.fst.pair (lifts_snapUnit.comp LiftsOn.id.snd (fun _ h => h.2)))
      (fun _ h => ⟨h.1, snapUnit_mem_sphere h.2⟩))

theorem lifts_joint_slit (hf : ∀ a ∈ U, Degree k (F a))
    (hl : LiftsOn (Function.uncurry F) (U ×ˢ band)) :
    LiftsOn (Function.uncurry F) (U ×ˢ slit) :=
  (lifts_rehang_joint k (hl.mono (fun _ h => ⟨h.1, sphere_subset_band h.2⟩))).congr
    (fun _ h => (hf _ h.1).rehang_eq h.2)
end

variable [ArcTheory] [ElemTheory] [AddCommGroup A] [Prices A] [Arcs A]

theorem hol_rehang_joint (k : ℕ) (hz : z ∈ band) (hw : 0 ≤ w)
    (hf : Hol (Function.uncurry F) (disc w (x, snapUnit z))) :
    Hol (fun p => rehang k (F p.1) p.2) (disc w (x, z)) := by
  rw [disc_prod]
  rw [disc_prod] at hf
  exact (((hol_len hz).comp Hol.id.snd (fun _ h => disc_anti hw h.2)).pow k).mul
    (hf.comp (Hol.id.fst.pair ((hol_snapUnit hz).comp Hol.id.snd
      (fun _ h => disc_anti hw h.2))) (fun _ h => ⟨h.1, snapUnit_mem_disc hz hw h.2⟩))

variable [Module K A] [Cart A]

theorem holAt_rehang_joint (k : ℕ) (hz : z ∈ slit)
    (hf : HolAt (Function.uncurry F) (x, snapUnit z)) :
    HolAt (fun p => rehang k (F p.1) p.2) (x, z) := by
  have hn : HolAt (fun p => len p.2) (x, z) :=
    HolAt.comp (f := Prod.snd) (holAt_len hz) HolAt.id.snd
  have hs : HolAt (fun p => snapUnit p.2) (x, z) :=
    HolAt.comp (f := Prod.snd) (holAt_snapUnit hz) HolAt.id.snd
  have hsrc : HolAt (fun p => (p.1, snapUnit p.2)) (x, z) := HolAt.id.fst.pair hs
  have hh := HolAt.comp (x := (x,z)) (f := fun p => (p.1, snapUnit p.2)) hf hsrc
  exact (hn.pow k).mul hh

theorem holAt_joint_slit (hx : NearZ x U) (hz : z ∈ slit)
    (hf : ∀ a ∈ U, Degree k (F a))
    (hh : ∀ y ∈ band, HolAt (Function.uncurry F) (x, y)) :
    HolAt (Function.uncurry F) (x, z) :=
  (holAt_rehang_joint k hz (hh _ (snapUnit_mem_band hz))).congr
    ((hx.prod (nearZ_slit hz)).mono (fun _ h => (hf _ h.1).rehang_eq h.2))

end

section
variable {F : Family K} {m : ℝ}

theorem Stream.lifts_slit (h : Stream w m F) :
    LiftsOn (Function.uncurry F) ({s | Price 0 s} ×ˢ slit) :=
  lifts_joint_slit (fun s hs => Conic.degree (h.conic s hs)) h.lifts

theorem Stream.holAt_slit [ArcTheory] [ElemTheory] (h : Stream w m F)
    {s : K} (hs : Price 0 s) (hz : z ∈ slit) :
    HolAt (Function.uncurry F) (s, z) :=
  have hn : NearZ s {b | Price 0 b} := ⟨0, fun b hb => by
    simpa only [add_sub_cancel, Set.mem_ofPred] using hs.add (mem_disc.mp hb).price⟩
  holAt_joint_slit hn hz (fun a ha => Conic.degree (h.conic a ha))
    (fun _ hy => ⟨w, h.hol _ ⟨hs, hy⟩⟩)

theorem Joint0.lifts_slit (h : Joint0 w F) :
    LiftsOn (Function.uncurry F) (Set.univ ×ˢ slit) :=
  lifts_joint_slit (fun v _ => Conic0.degree (h.conic v)) (h.lifts.mono (fun _ hx => hx.2))

theorem Joint0.holAt_slit [ArcTheory] [ElemTheory] (h : Joint0 w F) (v : K) (hz : z ∈ slit) :
    HolAt (Function.uncurry F) (v, z) :=
  holAt_joint_slit NearZ.univ hz (fun a _ => Conic0.degree (h.conic a))
    (fun _ hy => ⟨w, h.hol _ hy⟩)

theorem Joint.lifts_slit (h : Joint w F) :
    LiftsOn (Function.uncurry F) (Set.univ ×ˢ slit) :=
  lifts_joint_slit (fun v _ => Conic.degree (h.conic v)) (h.lifts.mono (fun _ hx => hx.2))

theorem Joint.holAt_slit [ArcTheory] [ElemTheory] (h : Joint w F) (v : K) (hz : z ∈ slit) :
    HolAt (Function.uncurry F) (v, z) :=
  holAt_joint_slit NearZ.univ hz (fun a _ => Conic.degree (h.conic a))
    (fun _ hy => ⟨w, h.hol _ hy⟩)

end

/-! ## Scaling differentials -/

theorem hol_zoom (r : K) : Hol (zoom r) Set.univ :=
  Hol.id.fst.pair ((Hol.const r).smul Hol.id.snd)

theorem hasDifZ_zoom (r : K) (z v : Pt K) : HasDifZ (zoom r) z v (zoom r v) :=
  HasDifZ.id.fst.pair (HasDifZ.id.snd.const_smul r)

theorem zoom_inv (hr : r ≠ 0) (z : Pt K) : zoom r⁻¹ (zoom r z) = z := by
  rw [← zoom_mul, inv_mul_cancel₀ hr, zoom_one]

section
variable [ArcTheory]

theorem Degree.holAt_zoom (hf : Degree k f) (hz : z ∈ slit)
    (h : HolAt f z) (hr : 0 < r) : HolAt f (zoom r z) := by
  have hh : HolAt f (zoom r⁻¹ (zoom r z)) := (zoom_inv hr.ne' z).symm ▸ h
  refine ((HolAt.const (r^k)).mul (hh.comp (hol_zoom _).atZ_of_univ)).congr ?_
  filter_upwards [eventually_slit (zoom_slit hz hr)] with y hy
  rw [← hf (zoom_slit hy (inv_pos.mpr hr)) hr, ← zoom_mul, mul_inv_cancel₀ hr.ne', zoom_one]

theorem Degree.dif_zoom (hf : Degree k f) (hz : z ∈ slit)
    (h : HolAt f z) (hr : 0 < r) (v : Pt K) :
    difZ f (zoom r z) (zoom r v) = r^k * difZ f z v := by
  have e : (fun y => f (zoom r y)) =ᶠ[nhdsZ z] (fun y => r^k • f y) :=
    (eventually_slit hz).mono (fun _ hy => hf hy hr)
  rw [← ((hasDifZ_zoom r z v).comp (hf.holAt_zoom hz h hr)).difZ,
    difZ_congr e, h.difZ_const_smul, smul_eq_mul]

theorem dif_zoom (hf : Conic f) (hz : z ∈ slit)
    (h : HolAt f z) (hr : 0 < r) (v : Pt K) :
    difZ f (zoom r z) (zoom r v) = r * difZ f z v :=
  by simpa only [pow_one] using hf.degree.dif_zoom hz h hr v

theorem dt_zoom (hf : Conic f) (hz : z ∈ slit)
    (h : HolAt f z) (hr : 0 < r) :
    dt f (zoom r z) = r * dt f z := by
  unfold dt
  simpa only [zoom, smul_zero] using dif_zoom hf hz h hr (Pi.single 0 1, 0)

theorem dx_zoom (hf : Conic f) (hz : z ∈ slit)
    (h : HolAt f z) (hr : 0 < r) :
    dx f (zoom r z) = r • dx f z := by
  funext i
  simpa only [dx, Pi.smul_apply, smul_eq_mul, zoom, smul_zero] using
    dif_zoom hf hz h hr (Pi.single i.succ 1, 0)

theorem dp_zoom (hf : Conic f) (hz : z ∈ slit)
    (h : HolAt f z) (hr : 0 < r) :
    dp f (zoom r z) = dp f z := by
  funext i
  apply mul_left_cancel₀ hr.ne'
  unfold dp
  rw [← smul_eq_mul, ← (hf.degree.holAt_zoom hz h hr).difZ_dir_smul, ← dif_zoom hf hz h hr]
  congr 1
  exact Prod.ext (smul_zero _) rfl

theorem charVec_zoom (hf : Conic f) (hz : z ∈ slit)
    (h : HolAt f z) (hr : 0 < r) :
    charVec f (zoom r z) = zoom r (charVec f z) := by
  rw [charVec, charVec, dp_zoom hf hz h hr, dx_zoom hf hz h hr, ← smul_neg]
  rfl

theorem src_zoom (hf : Conic f) (hz : z ∈ slit)
    (h : HolAt f z) (hr : 0 < r) :
    src f (zoom r z) = zoom r (src f z) := by
  rw [src, dx_zoom hf hz h hr, src]
  simp only [zoom, smul_add]

theorem dst_zoom (hf : Conic f) (hz : z ∈ slit)
    (h : HolAt f z) (hr : 0 < r) :
    dst f (zoom r z) = zoom r (dst f z) := by
  rw [dst, dp_zoom hf hz h hr]
  rfl

theorem Degree.drift_zoom (hg : Degree k g) (hf : Conic f) (hz : z ∈ slit)
    (h : HolAt f z) (h' : HolAt g z) (hr : 0 < r) :
    drift f g (zoom r z) = r^k * drift f g z := by
  rw [drift, charVec_zoom hf hz h hr, hg.dif_zoom hz h' hr]
  rfl

theorem drift_zoom (hf : Conic f) (hg : Conic g) (hz : z ∈ slit)
    (h : HolAt f z) (h' : HolAt g z) (hr : 0 < r) :
    drift f g (zoom r z) = r * drift f g z := by
  simpa only [pow_one] using hg.degree.drift_zoom hf hz h h' hr

theorem Degree.euler (hf : Degree k f) (hz : z ∈ slit) (h : HolAt f z) :
    difZ f z (0, z.2) = k * f z := by
  have he : (fun t : K => f (zoom t z)) =ᶠ[nhdsZ 1] (fun t => t^k * f z) := by
    refine ⟨0, fun t ht => hf hz ?_⟩
    have hlt := (mem_disc.mp ht).abs_lt ExactPrice.one.low
    rw [abs_one, abs_lt] at hlt
    exact (neg_add_cancel _).symm.trans_lt (lt_sub_iff_add_lt.mp hlt.1)
  have hi : HasDifZ (fun t => t) (1:K) 1 1 := .id
  have hzoom : HasDifZ (fun t => zoom t z) 1 1 (0, z.2) :=
    (HasDifZ.const z.1).pair ((hi.smul (.const z.2)).congr_value (by simp))
  have hm : HolAt f (zoom 1 z) := by rwa [zoom_one]
  have hd := (hzoom.comp hm).difZ
  rw [difZ_congr he, zoom_one, ((hi.pow k).mul (.const (f z))).difZ] at hd
  simpa only [one_pow, mul_one, mul_zero, add_zero] using hd.symm

theorem Conic.euler (hf : Conic f) (hz : z ∈ slit) (h : HolAt f z) :
    difZ f z (0, z.2) = f z := by
  simpa only [Nat.cast_one, one_mul] using hf.degree.euler hz h

theorem ds_zoom {F : Family K} {s : K} (hf : ∀ᶠ b in nhdsZ s, Conic (F b)) (hz : z ∈ slit)
    (h : HolAt (fun b => F b z) s) (hr : 0 < r) :
    ds F s (zoom r z) = r * ds F s z := by
  have e : (fun b => F b (zoom r z)) =ᶠ[nhdsZ s] (fun b => r • F b z) :=
    hf.mono (fun _ hb => hb hz hr)
  unfold ds
  rw [difZ_congr e, h.difZ_const_smul, smul_eq_mul]

variable [ElemTheory] {F G : Family K} {m d : ℝ} {s : K}

theorem Stream.holAt_s (h : Stream w m F) (hs : Price 0 s) (hz : z ∈ slit) :
    HolAt (fun b => F b z) s :=
  HolAt.comp (f := fun b => (b,z)) (h.holAt_slit hs hz)
    (HolAt.id.pair (.const z))

theorem Stream.holAt_z (h : Stream w m F) (hs : Price 0 s) (hz : z ∈ slit) :
    HolAt (F s) z :=
  HolAt.comp (f := fun y => (s,y)) (h.holAt_slit hs hz)
    ((HolAt.const s).pair .id)

theorem Stream.conic_ds (h : Stream w m F) (hs : Price 0 s) : Conic (ds F s) := by
  have he : ∀ᶠ b in nhdsZ s, Conic (F b) := ⟨0, fun b hb => h.conic b
    (by simpa only [add_sub_cancel] using hs.add (mem_disc.mp hb).price)⟩
  intro x hx t ht
  exact ds_zoom he hx (h.holAt_s hs hx) ht

theorem Stream.conic_error (h : Stream w m F) (g : Stream e d G) (hs : Price 0 s) :
    Conic (error F G s) := by
  intro x hx t ht
  unfold error
  rw [h.conic_ds hs hx ht,
    drift_zoom (h.conic s hs) (g.conic s hs) hx (h.holAt_z hs hx) (g.holAt_z hs hx) ht,
    mul_sub]

end

/-! ## Dropping the temporal covariable -/

variable {u : Full K} {τ : K}

theorem hang_zero (z : Pt K) (τ : K) : (hang z τ).2 0 = τ := by simp [hang]
theorem hang_succ (z : Pt K) (τ : K) (i : Fin 3) : (hang z τ).2 i.succ = z.2 i := by simp [hang]

def dropLin : Full K →ₗ[K] Pt K where
  toFun := drop
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def hangLin : Pt K × K →ₗ[K] Full K where
  toFun x := hang x.1 x.2
  map_add' _ _ := Prod.ext rfl (ktx_add ..)
  map_smul' _ _ := Prod.ext rfl (ktx_smul ..)

theorem drop_sub (u v : Full K) : drop (u-v) = drop u - drop v := rfl
theorem hang_sub (z y : Pt K) (τ σ : K) : hang (z-y) (τ-σ) = hang z τ - hang y σ :=
  map_sub hangLin (z,τ) (y,σ)

theorem price_drop (hu : Price e u) : Price e (drop u) :=
  ⟨hu.fst, hu.snd.ksp⟩

theorem price_hang_snd (hz : Price e z.2) (hτ : Price e τ) : Price e (hang z τ).2 :=
  hτ.ktx hz

theorem price_hang (hz : Price e z) (hτ : Price e τ) : Price e (hang z τ) :=
  ⟨hz.fst, price_hang_snd hz.snd hτ⟩

theorem high_drop (hu : High e u) : High e (drop u) :=
  high_prod_iff.mpr ⟨hu.fst, hu.snd.ksp⟩

theorem high_hang (hz : High e z) (hτ : High e τ) : High e (hang z τ) :=
  high_prod_iff.mpr ⟨hz.fst, hτ.ktx hz.snd⟩

theorem drop_mem_disc {v : Full K} (h : v ∈ disc e u) :
    drop v ∈ disc e (drop u) := high_drop (mem_disc.mp h)

theorem hang_mem_disc {σ : K} (hy : y ∈ disc e z) (hσ : σ ∈ disc e τ) :
    hang y σ ∈ disc e (hang z τ) := by
  rw [mem_disc, ← hang_sub]
  exact high_hang (mem_disc.mp hy) (mem_disc.mp hσ)

theorem hang_mem_fullBand (hz : z ∈ band) (hτ : Price 0 τ) : hang z τ ∈ fullBand :=
  ⟨price_hang_snd (mem_band.mp hz).price hτ, fun h => (mem_band.mp hz).low
    (high_ktx.mp h).2⟩

theorem shell_mem_fullBand (hz : z ∈ band) (hf : Price 0 (f z)) : shell f z ∈ fullBand :=
  hang_mem_fullBand hz hf.neg

theorem disc_subset_fullBand (hu : u ∈ fullBand) (hw : 0 ≤ w) :
    disc w u ⊆ fullBand := by
  intro y hy
  have h := (mem_disc.mp hy).snd.mono hw
  change ExactPrice 0 y.2
  simpa only [Prod.snd_sub, add_sub_cancel] using (ExactPrice.add hu h)

theorem wideZ_fullBand : WideZ fullBand := ⟨0, fun _ h => disc_subset_fullBand h le_rfl⟩

def dropR (u : Full ℝ) : Pt ℝ := (u.1, fun i => u.2 i.succ)
def hangR (z : Pt ℝ) (τ : ℝ) : Full ℝ := (z.1, Fin.cons τ z.2)

theorem reads_drop {uR : Hy (Full ℝ)} (h : Reads u uR) :
    Reads (drop u) (dropR uR) :=
  h.fst.pair h.snd.ksp

theorem reads_hang {τR : Hy ℝ} (hz : Reads z zR) (hτ : Reads τ τR) :
    Reads (hang z τ) (hangR zR τR) :=
  hz.fst.pair (hτ.ktx hz.snd)

theorem liftsOn_drop {U} : LiftsOn drop U :=
  (show ModelsOn drop dropR U from fun _ _ _ => reads_drop).lifts

theorem liftsOn_hang {U} : LiftsOn (fun x : Pt K × K => hang x.1 x.2) U :=
  (show ModelsOn (Function.uncurry hang) (Function.uncurry hangR) U from
    fun _ _ _ h => reads_hang h.fst h.snd).lifts

theorem hol_drop {U} : Hol drop U := Hol.id.linear dropLin

theorem hol_hang {U} : Hol (fun x : Pt K × K => hang x.1 x.2) U := Hol.id.linear hangLin

theorem holAt_drop : HolAt drop u := ⟨0, hol_drop⟩

theorem hol_shell {U} (hf : Hol f U) : Hol (shell f) U :=
  (Hol.id.pair hf.neg).linear hangLin

theorem holAt_shell (hf : HolAt f z) : HolAt (shell f) z :=
  (HolAt.id.pair hf.neg).linear hangLin

theorem hasDifZ_drop (u v : Full K) : HasDifZ drop u v (drop v) :=
  HasDifZ.id.linear dropLin

theorem hasDifZ_hang (x v : Pt K × K) :
    HasDifZ (fun y => hang y.1 y.2) x v (hang v.1 v.2) :=
  HasDifZ.id.linear hangLin

theorem hasDifZ_shell [ArcTheory] (hf : HolAt f z) (v : Pt K) :
    HasDifZ (shell f) z v (hang v (-difZ f z v)) :=
  (HasDifZ.id.pair (hf.hasDifZ v).neg).linear hangLin

/-! ## Drift and suspended bracket -/

/-- Suspended Hamiltonian for the spatial graph. -/
def over (f : Fn K) (u : Full K) : K := u.2 0 + f (drop u)

theorem over_shell (f : Fn K) (z : Pt K) : over f (shell f z) = 0 := by
  rw [over, drop_shell, shell, hang_zero, neg_add_cancel]

theorem drop_τ : drop (0, Pi.single 0 1) = 0 := by
  refine Prod.ext rfl ?_
  funext i
  simp [drop]

theorem drop_p (i : Fin 3) : drop (0, Pi.single i.succ 1) = (0, Pi.single i 1) := by
  refine Prod.ext rfl ?_
  funext j
  simp [drop, Pi.single_apply]

section
variable [ArcTheory]

theorem holAt_over (hf : HolAt f (drop u)) : HolAt (over f) u :=
  (HolAt.id.snd.apply 0).add (hf.comp holAt_drop)

theorem dif_drop (hf : HolAt f (drop u)) (v : Full K) :
    difZ (f ∘ drop) u v = difZ f (drop u) (drop v) :=
  ((hasDifZ_drop u v).comp hf).difZ

theorem dif_over (hf : HolAt f (drop u)) (v : Full K) :
    difZ (over f) u v = v.2 0 + difZ f (drop u) (drop v) :=
  ((HasDifZ.id.snd.apply 0).add ((hasDifZ_drop u v).comp hf)).difZ

theorem dτ_over (hf : HolAt f (drop u)) : dτ (over f) u = 1 := by
  rw [dτ, OpticK.dp, dif_over hf, drop_τ, difZ_dir_zero, add_zero]
  simp

theorem X_over (hf : HolAt f (drop u)) :
    OpticK.X (over f) u = hang (charVec f (drop u)) (-dt f (drop u)) := by
  apply Prod.ext
  · funext i
    change OpticK.dp (over f) u i = (Fin.cons 1 (dp f (drop u)) : Fin 4 → K) i
    cases i using Fin.cases
    · rw [Fin.cons_zero]
      exact dτ_over hf
    · rw [Fin.cons_succ, OpticK.dp, dif_over hf, drop_p]
      dsimp only
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero _).symm, zero_add]
      rfl
  · funext i
    change -OpticK.dx (over f) u i = _
    rw [OpticK.dx, dif_over hf]
    simp only [Pi.zero_apply, zero_add]
    cases i using Fin.cases
    · rw [hang_zero]; rfl
    · rw [hang_succ]; rfl

theorem drop_X_over (hf : HolAt f (drop u)) :
    drop (OpticK.X (over f) u) = charVec f (drop u) := by rw [X_over hf, drop_hang]

theorem drift_drop (hf : HolAt f (drop u)) (hg : HolAt g (drop u)) :
    OpticK.br (over f) (g ∘ drop) u = drift f g (drop u) := by
  rw [OpticK.br, dif_drop hg, drop_X_over hf, drift]

end

/-! ## Symmetries

Here we only need spatial rotation algebra, not the polar or metric
dictionaries; to keep the API dependencies light we derive even the
angle addition formula directly on spatial triples.
-/

section
variable (θ φ : K) (x y : KV 3)

def rot3 (θ : K) (x : KV 3) : KV 3 := ksp (AxK.rot θ (ktx 0 x))

private theorem r0 : rot3 θ x 0 = θ.cos * x 0 - θ.sin * x 1 := rfl
private theorem r1 : rot3 θ x 1 = θ.sin * x 0 + θ.cos * x 1 := rfl
private theorem r2 : rot3 θ x 2 = x 2 := rfl

private theorem rEq {x y : KV 3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  funext i; fin_cases i
  exacts [h0, h1, h2]

theorem rot3_zero : rot3 0 x = x := by apply rEq <;> simp [r0, r1, r2]

theorem rot3_add : rot3 (θ + φ) x = rot3 θ (rot3 φ x) := by
  apply rEq <;> simp only [r0, r1, r2, K.cos_add, K.sin_add] <;> ring

theorem dot_rot3 : x ⬝ᵥ rot3 θ y = rot3 (-θ) x ⬝ᵥ y := by
  simp only [dotProduct, Fin.sum_univ_three, r0, r1, r2, K.cos_neg, K.sin_neg]
  ring

theorem dot_rot3_rot3 : rot3 θ x ⬝ᵥ rot3 θ y = x ⬝ᵥ y := by
  rw [dot_rot3, ← rot3_add, neg_add_cancel, rot3_zero]

def rot3Lin (θ : K) : KV 3 →ₗ[K] KV 3 where
  toFun := rot3 θ
  map_add' _ _ := by apply rEq <;> simp only [Pi.add_apply, r0, r1, r2] <;> ring
  map_smul' _ _ := by
    apply rEq <;> simp only [Pi.smul_apply, r0, r1, r2, smul_eq_mul, RingHom.id_apply] <;> ring

theorem rot3_add_apply : rot3 θ (x + y) = rot3 θ x + rot3 θ y :=
  (rot3Lin θ).map_add x y

theorem rot3_smul (a : K) : rot3 θ (a • x) = a • rot3 θ x :=
  (rot3Lin θ).map_smul a x

theorem price_rot3 {x : KV 3} (h : Price e x) : Price e (rot3 θ x) := by
  change Price e ((0 : KV 4),rot3 θ x).2
  rw [← price_len_iff, len]
  dsimp only
  rw [dot_rot3_rot3]
  exact price_len (z := (0,x)) h

variable (p : KV 4)

theorem ksp_rot : ksp (AxK.rot θ p) = rot3 θ (ksp p) :=
  rEq rfl rfl rfl

theorem rot_time : AxK.rot θ p 0 = p 0 := rfl

theorem rot_ktx (a : K) : AxK.rot θ (ktx a x) = ktx a (rot3 θ x) :=
  ktx_ext rfl (by rw [ksp_rot, ksp_ktx, ksp_ktx])

theorem price_rot4 {p : KV 4} (h : Price e p) : Price e (AxK.rot θ p) := by
  rw [← ktx_ksp p, rot_ktx]
  exact (h.apply 0).ktx (price_rot3 θ h.ksp)

theorem dot_rot4_rot4 (q : KV 4) : AxK.rot θ p ⬝ᵥ AxK.rot θ q = p ⬝ᵥ q := by
  rw [← ktx_ksp p, ← ktx_ksp q, rot_ktx, rot_ktx,
    ktx_dotProduct, ktx_dotProduct, dot_rot3_rot3]

def rot4Lin (θ : K) : KV 4 →ₗ[K] KV 4 where
  toFun := AxK.rot θ
  map_add' _ _ := ktx_ext rfl (by simp only [ksp_add, ksp_rot, rot3_add_apply])
  map_smul' _ _ := ktx_ext rfl (by simp only [ksp_smul, ksp_rot, rot3_smul, RingHom.id_apply])

def rotLin (θ : K) : Pt K →ₗ[K] Pt K := (rot4Lin θ).prodMap (rot3Lin θ)

theorem rotLin_apply (z : Pt K) : rotLin θ z = rot θ z := rfl
end

section
variable (t s θ φ : K)

theorem rot_snd (z : Pt K) : (rot θ z).2 = rot3 θ z.2 := rfl

theorem rigid_snd (z : Pt K) : (rigid t θ z).2 = rot3 θ z.2 := rfl

theorem rigid_time (z : Pt K) : (rigid t θ z).1 0 = z.1 0 + t := by
  simp [rigid, rot, shift, rot_time]

theorem rigid_ksp (z : Pt K) : ksp (rigid t θ z).1 = rot3 θ (ksp z.1) := by
  have h : ksp (Pi.single 0 t : KV 4) = 0 := by funext i; simp [ksp]
  simp only [rigid, Function.comp_apply, shift, rot, ksp_add, ksp_rot, h, add_zero]

theorem rigid_add (z : Pt K) :
    rigid (t+s) (θ+φ) z = rigid t θ (rigid s φ z) := by
  apply Prod.ext
  · apply ktx_ext
    · rw [rigid_time, rigid_time, rigid_time, add_comm t s, add_assoc]
    · rw [rigid_ksp, rigid_ksp, rigid_ksp, rot3_add]
  · rw [rigid_snd, rigid_snd, rigid_snd, rot3_add]

theorem rot_zero (z : Pt K) : rot 0 z = z :=
  Prod.ext (ktx_ext rfl ((ksp_rot 0 z.1).trans (rot3_zero _))) (rot3_zero _)

theorem shift_zero (z : Pt K) : shift 0 z = z := by simp [shift]

theorem rigid_rot (z : Pt K) : rigid 0 θ z = rot θ z := shift_zero _

theorem rigid_shift (z : Pt K) : rigid t 0 z = shift t z := congrArg _ (rot_zero z)

theorem rigid_zero (z : Pt K) : rigid 0 0 z = z := (rigid_rot _ z).trans (rot_zero z)

theorem rigid_neg (z : Pt K) : rigid (-t) (-θ) (rigid t θ z) = z := by
  rw [← rigid_add, neg_add_cancel, neg_add_cancel, rigid_zero]

theorem shift_add (z : Pt K) : shift (t+s) z = shift t (shift s z) := by
  simpa only [add_zero, rigid_shift] using rigid_add t s 0 0 z

theorem rot_add (z : Pt K) : rot (θ+φ) z = rot θ (rot φ z) := by
  simpa only [add_zero, rigid_rot] using rigid_add 0 0 θ φ z

theorem rot_shift (z : Pt K) : rot θ (shift t z) = shift t (rot θ z) := by
  rw [← rigid_rot, ← rigid_rot, ← rigid_shift, ← rigid_shift, ← rigid_add, ← rigid_add,
      zero_add, add_zero, zero_add, add_zero]

theorem rigid_zoom (r : K) (z : Pt K) : rigid t θ (zoom r z) = zoom r (rigid t θ z) :=
  Prod.ext rfl (rot3_smul _ _ _)

theorem rot_zoom (r : K) (z : Pt K) : rot θ (zoom r z) = zoom r (rot θ z) :=
  Prod.ext rfl (rot3_smul _ _ _)

theorem len_rot (z : Pt K) : len (rot θ z) = len z := by
  rw [len, rot_snd, dot_rot3_rot3]; rfl

theorem len_rigid (z : Pt K) : len (rigid t θ z) = len z := len_rot θ z

theorem snapUnit_rigid (z : Pt K) : snapUnit (rigid t θ z) = rigid t θ (snapUnit z) := by
  rw [snapUnit, len_rigid, ← rigid_zoom]; rfl

theorem rot_mem_band (hz : z ∈ band) : rot θ z ∈ band := by
  rw [mem_band, ← exactPrice_len_iff, len_rot]
  exact exactPrice_len hz

theorem rot_mem_sphere (hz : z ∈ sphere) : rot θ z ∈ sphere := by
  rw [mem_sphere, len_rot]; exact mem_sphere.mp hz

theorem rot_mem_slit (hz : z ∈ slit) : rot θ z ∈ slit := by
  obtain ⟨e, he⟩ := exists_exact (show z.2 ≠ 0 from hz)
  have h : ExactPrice e (rot θ z).2 := by
    rw [← exactPrice_len_iff, len_rot]
    exact exactPrice_len_iff.mpr he
  exact h.low.ne_zero

theorem rigid_mem_band (hz : z ∈ band) : rigid t θ z ∈ band := rot_mem_band θ hz

theorem rigid_mem_sphere (hz : z ∈ sphere) : rigid t θ z ∈ sphere := rot_mem_sphere θ hz

theorem rigid_mem_slit (hz : z ∈ slit) : rigid t θ z ∈ slit := rot_mem_slit θ hz

theorem price_rot (hz : Price e z) : Price e (rot θ z) :=
  ⟨price_rot4 θ hz.fst, price_rot3 θ hz.snd⟩

theorem high_rot (hz : High e z) : High e (rot θ z) :=
  let ⟨_, h, p⟩ := hz
  ⟨_, h, price_rot θ p⟩

theorem rigid_eq (z : Pt K) :
    rigid t θ z = rot θ z + (Pi.single 0 t, 0) :=
  Prod.ext rfl (add_zero _).symm

theorem rot_sub (z y : Pt K) : rot θ (z-y) = rot θ z - rot θ y :=
  map_sub (rotLin θ) _ _

theorem rigid_sub (z y : Pt K) : rigid t θ z - rigid t θ y = rot θ (z-y) := by
  rw [rigid_eq, rigid_eq, rot_sub, add_sub_add_right_eq_sub]

theorem rigid_mem_disc (hy : y ∈ disc e z) : rigid t θ y ∈ disc e (rigid t θ z) := by
  rw [mem_disc, rigid_sub]
  exact high_rot θ (mem_disc.mp hy)

theorem rot_mem_disc (hy : y ∈ disc e z) : rot θ y ∈ disc e (rot θ z) := by
  rw [mem_disc, ← rot_sub]
  exact high_rot θ (mem_disc.mp hy)

theorem hol_rot {U} : Hol (rot θ) U := Hol.id.linear (rotLin θ)

theorem hol_rigid {U} : Hol (rigid t θ) U := by
  rw [funext (rigid_eq t θ)]
  exact (hol_rot θ).add (Hol.const _)

theorem holAt_rigid : HolAt (rigid t θ) z := ⟨0, hol_rigid t θ⟩

theorem lifts_rot {U} : LiftsOn (rot θ) U := LiftsOn.id.linear (rotLin θ)

theorem lifts_rigid {U} : LiftsOn (rigid t θ) U := by
  rw [funext (rigid_eq t θ)]
  exact (lifts_rot θ).add (LiftsOn.const _)

theorem hasDifZ_rot (z v : Pt K) : HasDifZ (rot θ) z v (rot θ v) :=
  HasDifZ.id.linear (rotLin θ)

theorem hasDifZ_rigid (z v : Pt K) : HasDifZ (rigid t θ) z v (rot θ v) := by
  rw [funext (rigid_eq t θ)]
  exact ((hasDifZ_rot θ z v).add (.const _)).congr_value (add_zero _)

theorem Degree.rigid_comp (hf : Degree k f) : Degree k (f ∘ rigid t θ) := by
  intro z hz r hr
  rw [Function.comp_apply, rigid_zoom]
  exact hf (rigid_mem_slit _ _ hz) hr

theorem Regular.rigid_comp (hf : Regular w f) : Regular w (f ∘ rigid t θ) where
  nonneg := hf.nonneg
  conic := ((Conic.degree hf.conic).rigid_comp t θ).conic
  hol _ hz := (hf.hol _ (rigid_mem_band t θ hz)).comp (hol_rigid t θ)
    (fun _ => rigid_mem_disc t θ)
  lifts := hf.lifts.comp (lifts_rigid t θ) (fun _ => rigid_mem_band t θ)
  paid _ hz := hf.paid _ (rigid_mem_band t θ hz)

end

/-! ## Agreement up to rigid motions -/

section
variable {t s θ φ : K} {h : Fn K}

theorem Like.trans (hl : Like t θ f g) (hk : Like s φ g h) :
    Like (s+t) (φ+θ) f h := by
  intro x hx
  rw [rigid_add, hk _ (rigid_mem_slit _ _ hx), hl _ hx]

theorem Like.symm (hl : Like t θ f g) : Like (-t) (-θ) g f := by
  intro x hx
  rw [← hl _ (rigid_mem_slit _ _ hx), ← rigid_add, add_neg_cancel, add_neg_cancel, rigid_zero]

theorem like_zero : Like 0 0 f g ↔ Set.EqOn f g slit :=
  ⟨fun h x hx => by rw [← h _ hx, rigid_zero],
   fun h x hx => by rw [rigid_zero, h hx]⟩

theorem Like.of_band (hf : Degree k f) (hg : Degree k g)
    (h : ∀ z ∈ band, g (rigid t θ z) = f z) : Like t θ f g :=
  fun _ hx => (hg.rigid_comp t θ).eq_of_sphere hf (fun _ hz => h _ (sphere_subset_band hz)) hx

theorem Like.rehang (hl : Like t θ f g) (k : ℕ) :
    Like t θ (Plate.rehang k f) (Plate.rehang k g) := by
  intro x hx
  rw [Plate.rehang, Plate.rehang, len_rigid, snapUnit_rigid, hl _ (snapUnit_mem_slit hx)]

variable [ArcTheory]

theorem dif_eq_dot (hf : HolAt f z) (v : Pt K) :
    difZ f z v = dt f z * v.1 0 + dx f z ⬝ᵥ ksp v.1 + dp f z ⬝ᵥ v.2 := by
  have h := OpticK.map_eq_dot (hf.difZLinear.comp dropLin) (hang v 0)
  have d : ⇑dropLin = drop := rfl
  simp only [LinearMap.comp_apply, d, drop_hang, dotProduct] at h
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => _ * (hang v 0).2 i)] at h
  simp only [hang_zero, hang_succ, mul_zero, zero_add, drop_p] at h
  exact h

theorem Like.holAt (hl : Like t θ f g) (hz : z ∈ slit)
    (hg : HolAt g (rigid t θ z)) : HolAt f z :=
  (hg.comp (holAt_rigid t θ)).congr ((eventually_slit hz).mono hl)

theorem Like.dif (hl : Like t θ f g) (hz : z ∈ slit)
    (hg : HolAt g (rigid t θ z)) (v : Pt K) :
    difZ g (rigid t θ z) (rot θ v) = difZ f z v := by
  rw [← ((hasDifZ_rigid t θ z v).comp hg).difZ]
  exact difZ_congr ((eventually_slit hz).mono hl) _

theorem Like.partials (hl : Like t θ f g) (hz : z ∈ slit)
    (hg : HolAt g (rigid t θ z)) :
    dt g (rigid t θ z) = dt f z ∧
    dx g (rigid t θ z) = rot3 θ (dx f z) ∧
    dp g (rigid t θ z) = rot3 θ (dp f z) := by
  have h (a : K) (x p : KV 3) := hl.dif hz hg (ktx a x, p)
  simp only [dif_eq_dot hg, dif_eq_dot (hl.holAt hz hg), rot_snd] at h
  simp only [rot, rot_time, ksp_rot, ktx_zero, ksp_ktx, dot_rot3] at h
  have key {x y : KV 3} (he : rot3 (-θ) x = y) : x = rot3 θ y := by
    rw [← he, ← rot3_add, add_neg_cancel, rot3_zero]
  refine ⟨?_, key (funext fun i => ?_), key (funext fun i => ?_)⟩
  · simpa using h 1 0 0
  · simpa using h 0 (Pi.single i 1) 0
  · simpa using h 0 0 (Pi.single i 1)

theorem Like.src (hl : Like t θ f g) (hz : z ∈ slit)
    (hg : HolAt g (rigid t θ z)) :
    src g (rigid t θ z) = rigid t θ (src f z) := by
  refine Prod.ext rfl ?_
  rw [rigid_snd, Plate.src, (hl.partials hz hg).2.1]
  exact (rot3_add_apply θ z.2 (dx f z)).symm

theorem Like.dst (hl : Like t θ f g) (hz : z ∈ slit)
    (hg : HolAt g (rigid t θ z)) :
    dst g (rigid t θ z) = rigid t θ (dst f z) := by
  refine Prod.ext ?_ rfl
  rw [Plate.dst, (hl.partials hz hg).2.2]
  change AxK.rot θ z.1 + Pi.single 0 t + ktx 0 (rot3 θ (dp f z)) =
    rot4Lin θ (z.1 + ktx 0 (dp f z)) + Pi.single 0 t
  rw [map_add, ← rot_ktx, add_right_comm]
  rfl

theorem Like.charVec (hl : Like t θ f g) (hz : z ∈ slit)
    (hg : HolAt g (rigid t θ z)) :
    charVec g (rigid t θ z) = rot θ (charVec f z) := by
  obtain ⟨_, hx, hp⟩ := hl.partials hz hg
  rw [Plate.charVec, hx, hp]
  exact Prod.ext (rot_ktx θ (dp f z) 1).symm
    (map_neg (rot3Lin θ) (dx f z)).symm

theorem Like.drift {f' g' : Fn K}
    (hl : Like t θ f g) (hk : Like t θ f' g') (hz : z ∈ slit)
    (hg : HolAt g (rigid t θ z)) (hg' : HolAt g' (rigid t θ z)) :
    drift g g' (rigid t θ z) = drift f f' z := by
  rw [Plate.drift, hl.charVec hz hg, hk.dif hz hg']
  rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate
