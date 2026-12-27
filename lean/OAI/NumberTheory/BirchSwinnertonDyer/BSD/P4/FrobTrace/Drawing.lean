module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrobTrace.Picture
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Crossing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.LevelTopology

/-!
# Drawing the picture

Same method as `P4/Fax/Crossing`, also controlling times after contact.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrobTrace

open P2 P3 SharedCat
open scoped SharedCat.Cut
open Real

variable {p : Nat.Primes} {F : Level}

/-- Tile based at h to precision F. -/
def Based (U : Tile p) (h : GalAbs ℚ) (F : Level) : Prop :=
  ∀ z ∈ U.sector, ∃ k : GalAbs ℚ,
    F.res k = 1 ∧ (k * h) • PlaceOver.origin (.finite p) = z

lemma based_tile (p : Nat.Primes) (h : GalAbs ℚ) (F : Level) :
    ∃ U : Tile p, Based U h F := by
  let r := Phase.of p ⟨0,h⟩
  refine ⟨⟨Fax.basin p (F.res r.place.transport),r,rfl⟩,?_⟩
  intro z hz
  change F.res z.transport = F.res r.place.transport at hz
  let k := z.transport * r.place.transport⁻¹
  have hk : (k * h) • PlaceOver.origin (.finite p) = z := by
    have hr : r.place = h • PlaceOver.origin (.finite p) := Phase.place_of _
    rw [mul_smul,← hr,mul_smul]
    rw [inv_smul_eq_iff.mpr (Phase.transport_smul_origin r.place).symm,
      Phase.transport_smul_origin]
  exact ⟨k,by simp [k,hz],hk⟩

lemma change_local (w : WeilGroup p) (d : GalAbs ℚ_[p]) :
    ∃ i : WeilGroup p, i.deg = w.deg ∧ WeilGroup.gal i = d * WeilGroup.gal w * d⁻¹ := by
  refine ⟨WeilGroup.mk (d * WeilGroup.gal w * d⁻¹) w.deg
    ((WeilGroup.degree_iff _ _).mp ?_),rfl,rfl⟩
  rw [map_mul,map_mul,map_inv,WeilGroup.degree_gal]
  rw [mul_comm _ (_ ^ _),mul_assoc,mul_inv_cancel,mul_one]

variable {U : Tile p} {h : GalAbs ℚ}

/-- Read the relative deck transformation at contact. -/
lemma Based.contact (b : Based U h F) {u v} (c : U.Contact u v) :
    ∃ (k : GalAbs ℚ) (i : WeilGroup p), F.res k = 1 ∧
      u.t = v.t + i.deg * Phase.period p ∧ v.g⁻¹ * u.g = k * path h i * k⁻¹ := by
  obtain ⟨q,hq,e⟩ := c
  obtain ⟨k,hk,base⟩ := b q.place hq
  obtain ⟨r,rfl⟩ := Phase.of_surjective q
  have : (k * h)⁻¹ * r.g ∈ (Place.finite p).decomp := by
    rw [← PlaceOver.stabilizer_origin,MulAction.mem_stabilizer_iff,
      mul_smul,inv_smul_eq_iff,base,Phase.place_of]
  obtain ⟨d,hd⟩ := this
  have g : r.g = k * h * (ratPlace p).loc d := (eq_inv_mul_iff_mul_eq.mp hd).symm
  rw [Phase.smul_of,Phase.smul_of] at e
  obtain ⟨w,hw⟩ := Phase.of_eq.mp e.symm
  obtain ⟨i,s,t⟩ := change_local w d
  refine ⟨k,i,hk,?_,?_⟩
  · rw [s]
    have := congrArg TimeType.t hw
    simp only [TimeType.mul_t,WeilGroup.deck_t] at this
    linarith
  · have := congrArg TimeType.g hw
    simp only [TimeType.mul_g,WeilGroup.deck_g,g] at this
    rw [← eq_mul_inv_iff_mul_eq] at this
    rw [this,path,t,map_mul,map_mul,map_inv]
    group

lemma rev_pos {R : Cut Seam} {z} (h : 0 < (revCut R).val z) : 0 < R.val z⁻¹ :=
  (mul_pos_iff_of_pos_left (inv_pos.mpr z.R_pos)).mp
    (by rw [← Profile.transpose_apply]; exact h)

/-! Work first in the opposite orientation. Seam R is supported
at times in (-3P/8,-P/8); B in (-P/2,0) shifted by dP. -/

def band (p : Nat.Primes) (d : ℤ) : Set ℝ :=
  Set.Ioo (d * Phase.period p - Phase.period p/2) (d * Phase.period p)

lemma separate {z t} {a b n : ℤ} (hz : z ∈ band p a) (ht : t ∈ band p b)
    (e : t = z + n * Phase.period p) : n = b - a := by
  have hp := Phase.period_pos p
  rcases hz with ⟨zl,zu⟩
  rcases ht with ⟨tl,tu⟩
  have l : b - a - 1 < n := by
    rw [← Int.cast_lt (R := ℝ),← mul_lt_mul_iff_of_pos_right hp]
    push_cast
    linarith
  have r : n < b - a + 1 := by
    rw [← Int.cast_lt (R := ℝ),← mul_lt_mul_iff_of_pos_right hp]
    push_cast
    linarith
  omega

lemma lower {f : ℤ} (hf : 0 < f) :
    0 < f * Phase.period p - Phase.period p/2 := by
  have : (1:ℝ) ≤ f := by exact_mod_cast hf
  nlinarith [Phase.period_pos p]

def inner (p : Nat.Primes) : Set ℝ :=
  Set.Ioo (-3 * Phase.period p / 8) (-(Phase.period p)/8)

lemma inner_subset : inner p ⊆ band p 0 := by
  have hp := Phase.period_pos p
  rintro z ⟨l,u⟩
  constructor <;> push_cast <;> linarith

structure Trace (A : Cut Seam) (g : F.G) (s : Set ℝ) : Prop where
  compact : A.val.Compact
  color : ∀ u : TimeAxis, 0 < A.val u → F.res u.g = g
  support : ∀ u : TimeAxis, 0 < A.val u → u.t ∈ s

lemma red (p : Nat.Primes) (F : Level) :
    ∃ R : Cut Seam, R.val ≠ 0 ∧ Trace (F := F) R 1 (inner p) := by
  let P := Phase.period p
  refine ⟨⟨_,Seam.colBump_nonneg F 1 (-P/4) (P/8)⟩,?_,
    Seam.colBump_compact ..,fun _ h => (Seam.colBump_support h.ne').2,?_⟩
  · have m := Seam.colBump_mu F 1 (-P/4)
      (div_pos (Phase.period_pos p) (by norm_num : (0:ℝ)<8))
    intro h
    change Seam.colBump _ _ _ _ = 0 at h
    rw [h] at m
    simp at m
  · intro u h
    obtain ⟨l,r⟩ := (Seam.colBump_support h.ne').1
    constructor <;> linarith

lemma blue (p : Nat.Primes) (f : ℤ) (g : F.G) (m : ℝ) :
    ∃ B : Cut Seam, Trace B g (band p f) ∧
      ∀ u : TimeAxis, F.res u.g = g → u.t - f * Phase.period p ∈ inner p → m ≤ B.val u := by
  let t := f * Phase.period p
  let k := max m 0
  let A := Seam.colPlateau F g (t - Phase.period p/2) (t - 3 * Phase.period p/8)
    (t - Phase.period p/8) t
  have ac : A.Compact := Seam.colPlateau_compact ..
  have an : 0 ≤ A := Seam.colPlateau_nonneg _ _ _ _ _ _
  have n (u) (h : 0 < (k • A) u) : A u ≠ 0 := by
    intro e
    simp [e] at h
  refine ⟨⟨k • A, smul_nonneg le_sup_right an⟩,
    ⟨ac.smul _,fun _ h => (Seam.colPlateau_support (n _ h)).2,
      fun _ h => (Seam.colPlateau_support (n _ h)).1⟩,?_⟩
  rintro u e ⟨l,r⟩
  have a : A u = 1 := by
    have hp := Phase.period_pos p
    unfold A
    rw [Seam.colPlateau_apply,ite_eq_left e,← Seam.plateau_apply]
    exact Seam.plateau_one (by linarith) (by linarith) ⟨by linarith, by linarith⟩
  simp [a,k]

lemma incident (b : Based U h F) (w : WeilGroup p)
    {R : Cut Seam} (r : Trace (F := F) R 1 (inner p)) :
    ∃ B : Cut Seam, Trace B (F.res (path h w)) (band p w.deg) ∧
      Through U (revCut R) (revCut B) := by
  have light : Fax.Beacon U.sector w (F.res (path h w)) := by
    intro z hz
    obtain ⟨k,hk,base⟩ := b z hz
    refine ⟨_,base,?_⟩
    rw [path,map_mul,hk,one_mul,map_mul,map_mul,map_inv]
    rfl
  obtain ⟨M,height⟩ := light.height r.color zero_le_one
  obtain ⟨B,c,m⟩ := blue p w.deg (F.res (path h w)) M
  refine ⟨B,c,?_⟩
  intro _ _ _ S
  unfold edge
  rw [LegTwist.edgeCut_rev,LegTwist.edgeCut_rev]
  refine S.killed_bounds_sector xy p R B r.compact c.compact 1 U.sector _ rfl ?_
  refine height _ (fun u v hu t col => m v col ?_)
  rw [t,add_sub_cancel_right]
  exact r.support _ hu

variable {H : OpenSubgroup (GalAbs ℚ)}

lemma stamp {K : Set GQ} (sub : (F.res.ker : Set GQ) ⊆ K) (z : Based U h F)
    {A B : Cut Seam} {a b : ℤ} {i j : F.G}
    (r : Trace A i (band p a)) (s : Trace B j (band p b)) :
    Stamp K h U (revCut A) (revCut B) (b - a) := by
  intro u v hu hv c
  obtain ⟨k,w,hk,t,e⟩ := z.contact c
  refine ⟨k,w,sub hk,separate (r.support _ (rev_pos hu)) (s.support _ (rev_pos hv)) ?_,e⟩
  rw [TimeType.inv_t,TimeType.inv_t,t]
  ring

lemma paint (sub : (F.res.ker : Set GQ) ⊆ H)
    {A : Cut Seam} {g : GQ} (mem : g ∈ H)
    {s} (r : Trace A (F.res g) s) :
    ∀ u : TimeAxis, 0 < (revCut A).val u → u.g ∈ H := by
  intro u hu
  have c := r.color _ (rev_pos hu)
  rw [TimeType.inv_g] at c
  have : u.g⁻¹ / g ∈ H := by
    apply sub
    change F.res _ = 1
    rw [map_div,div_eq_one,c]
  simpa using H.inv_mem (H.mul_mem this mem)

public theorem draw (w : WeilGroup p) (pos : 0 < w.deg) (mem : path h w ∈ H)
    (K : Set GQ) (near : K ∈ nhds 1) (small : K ⊆ H) :
    ∃ Z : Picture p, Good Z H K h w.deg := by
  obtain ⟨F,sub⟩ := Level.exists_ker_res_subset near
  obtain ⟨U,b⟩ := based_tile p h F
  obtain ⟨R,m,r⟩ := red p F
  obtain ⟨B,s,cross⟩ := incident b w r
  have t : Trace R (F.res 1) (band p 0) := by
    rw [map_one]
    exact ⟨r.compact, r.color, fun _ hv => inner_subset (r.support _ hv)⟩
  refine ⟨⟨U, revCut R, revCut B, r.compact.transpose, s.compact.transpose,
    ?_, ?_, ?_, cross⟩, ?_⟩
  · intro u hu
    have := (t.support _ (rev_pos hu)).2
    simpa using this
  · intro u hu
    have := (lower pos).trans (s.support _ (rev_pos hu)).1
    simpa using this
  · exact fun e => m (rev_injective (e.trans (map_zero rev).symm))
  · refine ⟨paint (sub.trans small) H.one_mem t,paint (sub.trans small) mem s,?_,?_,?_⟩
    · simpa only [sub_self] using stamp sub b t t
    · simpa only [sub_self] using stamp sub b s s
    · simpa only [sub_zero] using stamp sub b t s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrobTrace
