module
public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Bands
public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Catch
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.OneTest
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Primitive
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Sector
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Reduction

/-!
# One criterion across all vertical slots

Build by one early test with fixed score. Its kernel:

* small generically on the slots of interest;
* contains the vertical origin packet at the first place;
* crosses;
* remains small on each fixed slot for all long enough durations,
  uniformly across places, by charging kernel excess.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Compare
open Sheet Coh C14 OAI.NumberTheory.HeckeWeil.AR Filter
attribute [local instance] Coh.blFrac

variable {W : Coh} [W.Zonal] {E : Curve}

/-- A single family of testing arrows. -/
public structure Criterion (P : Packets W 1 E) (d : ℝ) where
  target : W.C.Ob
  f : Box → W.C.Back.Arr
  neutral : W.Neutral target
  on (B) : f B :ₒ (P.D.S B (width d)).back ⟶ target.back
  small {B : Box} : B.mass ≤ width d →
    len (W.Harr (f B)).ker ≤ 0.0012 * W.r (P.D.S B (width d))
  receive {B : Box} {h} : 0 ≤ h → h ≤ B.lowDepth P.D.p (1.01*d) →
    ((P.wing B (width d)).bar P.D.v h).pkt 0 0.00105 ≤ (P.D.v.bredArr h (f B)).ker
  down {q h A B} : P.D.Down q h A B →
    (W.place q).bredArr h (f B) ⊚ P.D.cross q h A B (width d) =
      (W.place q).bredArr h (f A)

variable [BackAPI] {P : Packets W 1 E} {C d : ℝ}

private theorem origin_coherent (g : P.Good 1) :
    P.D.Coherent (P.thread 0 0 0.00105) 0.00105 where
  toStitched := by
    simpa only [show min (1 : ℝ) (max 0 0.00105) / 1 = 0.00105 by norm_num] using
      g.stitched 0 0 0.00105
  low := g.low _ _ _
  crossing := Eventually.of_forall fun r => by
    intro h A B l w
    have k := g.cross l (S := ⊤) (g := 0) (g' := 0) (by intro v _; simp) w 0 0.00105
    rw [W.bpjt_top (by rw [Place.front_bred]; exact (W.place r).local_red l.nonneg _),
      Ob.map_id, inf_eq_left.mpr (by exact (W.place r).bar_le ..)] at k
    exact k

public theorem criterion [OneTest] [DrumAPI] (l : Large C d) (g : P.Good 1) :
    Nonempty (Criterion P d) := by
  have gd := g.drum
  obtain ⟨X,x,sm,rc⟩ := OneTest.tape gd (origin_coherent g)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1.01) l.pos.le) l.width_pos
  refine ⟨⟨_, (fun B => W.bproj _ X ⊚ P.D.bev B (width d)),
    x.neutral_bpost, (fun B => (W.bproj_on _ _).comp (gd.bev_on ..)), ?_, ?_, ?_⟩⟩
  · intro B h
    rw [W.Harr_comp (by rw [gd.tgt_bev, W.src_bproj]),
      Arr.ker_comp (by rw [W.tgt_Harr, W.src_Harr, gd.tgt_bev, W.src_bproj]),
      x.ker_Harr_bproj]
    refine (sm B h).trans ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (W.r_nonneg _)
    apply (div_le_iff₀ l.width_pos).mpr
    unfold width
    linarith [l.pos]
  · intro B h hh he
    rw [P.D.v.bredArr_comp _ (by rw [gd.tgt_bev, W.src_bproj]),
      Arr.ker_comp (by
        rw [Place.tgt_bredArr, Place.src_bredArr, gd.tgt_bev, W.src_bproj]),
      P.D.v.ker_bredArr_bproj hh x.toRegular]
    refine (Arr.map_le_iff_le_comap ?_).mp (rc B h hh he)
    rw [(P.D.v.bredArr_on h (gd.bev_on ..)).src]
    exact P.D.v.bar_le ..
  · intro q h A B dn
    rw [Place.bredArr_comp _ _ (by rw [gd.tgt_bev, W.src_bproj]),
        Place.bredArr_comp _ _ (by rw [gd.tgt_bev, W.src_bproj]),
        Arr.comp_assoc, gd.ev_cross dn.mem dn.nonneg dn.align.cross]

namespace Criterion

variable (K : Criterion P d)

@[expose] public def cut (q : Nat.Primes) (h : ℝ) (B : Box) :=
  ((W.place q).bredArr h (K.f B)).ker

public theorem le (q h B) :
    K.cut q h B ≤ ((W.place q).bred h (P.D.S B (width d))).full := by
  rw [← ((W.place q).bredArr_on h (K.on B)).src]
  exact Arr.ker_le_full _

public theorem map {q h A B} (dn : P.D.Down q h A B) :
    (P.D.cross q h A B (width d)).map (K.cut q h A) ≤ K.cut q h B := by
  apply (Arr.map_le_iff_le_comap (by rw [P.D.src_cross]; exact K.le ..)).mpr
  unfold cut
  rw [← Arr.ker_comp (by rw [P.D.tgt_cross, ((W.place q).bredArr_on h (K.on B)).src]),
    K.down dn]

private theorem bound [BackLocal] {A B : W.C.Ob} {f : W.C.Back.Arr}
    (a : Positive A) (b : W.Neutral B) (hf : f :ₒ A.back ⟶ B.back)
    (hs : len (W.Harr f).ker ≤ 0.0012 * W.r A)
    {ρ : ℝ} (hp : 0 < ρ) :
    ∀ᶠ q : Nat.Primes in cofinite,
      len ((W.place q).bredArr (ρ * logPrime q) f).ker ≤ 0.0013 := by
  let c := W.cost A (W.H A).full - W.cost A (W.Harr f).ker
  have lim : Tendsto (fun q => (ρ * logPrime q) * (0.0001 * W.r A)) cofinite atTop :=
    (tendsto_logPrime.const_mul_atTop hp).atTop_mul_const
      (mul_pos (by norm_num) a.pos)
  filter_upwards [lim.eventually (eventually_ge_atTop c)] with q hq
  have hh := mul_pos hp (logPrime_pos q)
  have n := Drum.normal (W := W) q
  have l := a.bred n hh
  have le : ((W.place q).bredArr (ρ * logPrime q) f).ker ≤
      ((W.place q).bred (ρ * logPrime q) A).full := by
    rw [← ((W.place q).bredArr_on _ hf).src]
    exact Arr.ker_le_full _
  have g := kernel_charge n hh.le hf a.bundle.regular_full b
    (by rwa [(W.place q).bar_full hh.le a.bundle]) le_rfl
  rw [inf_eq_right.mpr (by rw [← (W.Harr_on hf).src]; exact Arr.ker_le_full _)] at g
  rw [l.len_eq le, div_le_iff₀ l.bmass_pos, n.bmass_bred hh.le a.bundle]
  change c ≤ _ at hq
  dsimp only [c] at hq
  linarith only [mul_le_mul_of_nonneg_left hs hh.le,g,hq]

public theorem eventually [BackLocal] {B} (a : Positive (P.D.S B (width d)))
    (h : B.mass ≤ width d) {ρ : ℝ} (hp : 0 < ρ) :
    ∀ᶠ q : Nat.Primes in cofinite, len (K.cut q (ρ * logPrime q) B) ≤ 0.0013 :=
  bound a K.neutral (K.on B) (K.small h) hp

end Criterion

omit [BackAPI] in
public theorem Trim.positive {n B} (t : Trim P.D d n B) (g : P.Good 1) :
    Positive (P.D.S B (width d)) :=
  ⟨g.drum.bundle_S .., by rw [g.drum.rank_S]; exact mul_pos g.drum.pos (B.mass_pos.mpr t.pos)⟩

end OAI.NumberTheory.BSD.RADCOM.Compare
