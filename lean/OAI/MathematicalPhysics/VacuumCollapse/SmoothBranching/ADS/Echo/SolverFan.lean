module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverTow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverWeld
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.FluxTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.WaveWBaseActionMap

/-!
# Forced chiral fields for the filling solver

This is the launch step of the undisturbed linearized solve
(ADS qecho). We go between disk and half-cylinder frames. We want
a chiral solution for a periodic source. Before mapping the source to
the right hand sides of the Dirac system we unwind it: make it the
**slope** of a secular source (one affine in time with periodic
coefficients). This respects the compatibility condition.

Now weld the two chiralities by the scalar parametrix. Since differencing
at the period gives back our data, we get secular solutions for the
periodic right hand sides. We show the equations and seam condition
and also control for palettes and families, to be brought into a
Cartan recovery.

The actual secular fields in this file, with their two coefficients,
are all given in disk coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab
open Matrix WCart

variable [Request] [Design] [Block] [Loom]
variable {X R : Type} [Reps X R] {F : Family X} {p : ℝ}

local notation "ι" => algebraMap K KC

omit [Request] [Design] [Block] [Loom] in
theorem incl_base_inv [Zoom] (x : KV 4) :
    (FG.base KC x)⁻¹ = ((FG.base K x)⁻¹).map ι :=
  Ext.EE.Spot.inv_map_field ..

namespace Fan

def bounce (x : KV 4) := ktx (x 0) (-ksp x)

def O (x : KV 4) : M3 KC :=
  TT.kFlipO (KESU.unstereo x).2

def mirrorB (b : KV 4 → RHS KC) (x) :=
  pullB (O x) (b (bounce x))

def mirrorC (b : KV 4 → M3 KC) (x) :=
  pullC (O x) (b (bounce x))

def back (b : KV 4 → RHS KC) (x : KV 4) :=
  D2.back KC.I (b x) (fdB b x)

omit [Loom] in
theorem transform (x : KV 4) : Hyp.transform 0 (-1) x = bounce x := by
  rw [Hyp.transform, add_zero, neg_mulVec, one_mulVec]; rfl

end Fan

namespace Family

open Fan

/-! ## Secular field operations -/

variable [PhasePaletteTheory]

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem Secular.linear {u v : X → TField A}
    (h : F.Secular p u v) (L : A →ₗ[K] B)
    (j : ∀ x, Price 0 x → Price 0 (L x)) :
    F.Secular p (fun a θ x => L (u a θ x)) (fun a θ x => L (v a θ x)) := by
  refine ⟨h.slope.linear L j, ?_⟩
  simpa only [intercept, map_sub, map_smul] using! h.start.linear L j

theorem Secular.ofK {u v : X → TField K} (h : F.Secular p u v) :
    F.Secular p (fun a θ x => ι (u a θ x)) (fun a θ x => ι (v a θ x)) :=
  h.linear (Algebra.linearMap K KC) (fun _ => Price.ofK)

theorem Secular.re {u v : X → TField KC} (h : F.Secular p u v) :
    F.Secular p (fun a θ x => (u a θ x).re) (fun a θ x => (v a θ x).re) :=
  h.linear KC.reₗ (fun _ => Price.re)

variable {m n : Type} [Fintype m] [Fintype n]

theorem Bulk.ofK {u : X → TField K} (h : F.Bulk p u) :
    F.Bulk p (fun a θ x => ι (u a θ x)) :=
  h.linear (Algebra.linearMap K KC) (fun _ => Price.ofK)

theorem Bulk.incl {u : X → TField (Matrix m n K)} (h : F.Bulk p u) :
    F.Bulk p (fun a θ x => (u a θ x).map ι) :=
  matrix fun i j => (h.entry i j).ofK

omit [PhasePaletteTheory] in
theorem Bulk.tr {u : X → TField (Matrix m n A)} (h : F.Bulk p u) :
    F.Bulk p (fun a θ x => (u a θ x)ᵀ) :=
  matrix fun i j => h.entry j i

section
variable {E : Type} [Ring E] [Algebra K E] [Prices E] [Arcs E] [Cart E] [PriceMul E]

theorem Bulk.lmv {u : X → TField (Matrix m n E)} {v w : X → TField (n → E)}
    (h : F.Bulk 0 u) (j : F.Secular p v w) (d : F.Valid) :
    F.Secular p (fun a θ x => u a θ x *ᵥ v a θ x) (fun a θ x => u a θ x *ᵥ w a θ x) :=
  .pi fun i => .sum fun k _ => (h.entry i k).lm (j.apply k) d

theorem Secular.rmv {u v : X → TField (Matrix m n E)} {w : X → TField (n → E)}
    (h : F.Secular p u v) (j : F.Bulk 0 w) (d : F.Valid) :
    F.Secular p (fun a θ x => u a θ x *ᵥ w a θ x) (fun a θ x => v a θ x *ᵥ w a θ x) :=
  .pi fun i => .sum fun k _ => (h.entry i k).rm (j.apply k) d

end

theorem Secular.quo {u v : X → TField KC} (h : F.Secular p u v) (d : F.Valid)
    {c : KC} (hc : Price 0 c⁻¹) :
    F.Secular p (fun a θ x => u a θ x / c) (fun a θ x => v a θ x / c) := by
  simp only [div_eq_mul_inv]
  exact h.rm (Bulk.const d hc) d

omit [Request] [Design] [Block] [Loom] [PhasePaletteTheory] in
theorem recip [Zoom] (n : ℕ) [n.AtLeastTwo] : Price 0 (OfNat.ofNat n : KC)⁻¹ := by
  rw [← map_ofNat ι, ← map_inv₀]
  exact (small_ratio (show (1 : K) ≤ n by exact_mod_cast (Nat.AtLeastTwo.one_lt : 1 < n).le)).ofK

/-! ## Coefficients -/

theorem Bulk.border {u : X → TField (M3 K)} (h : F.Bulk 0 u) (d : F.Valid) :
    F.Bulk 0 (fun a θ x => Collar.border (u a θ x)) := by
  refine matrix fun i j => ?_
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Collar.border, Collar.block_zero, Collar.block_succ,
      Collar.put_zero, Collar.put_succ]
  · exact one d
  · exact zero
  · exact zero
  · exact h.entry _ _

namespace Valid

variable (d : F.Valid)
include d

theorem η : F.Bulk 0 (fun _ _ _ => (Hyp.η4 : Collar.M4 KC)) := by
  refine Bulk.matrix fun i j => ?_
  simp only [Hyp.η4, diagonal_apply]
  split
  · cases i using Fin.cases
    · exact (Bulk.one d).neg
    · simp only [Collar.put_succ]; exact Bulk.one d
  · exact Bulk.zero

theorem conn (k) : F.Bulk 0 (fun _ _ _ => (WCart.conn k : Collar.M4 KC)) := by
  cases k using Fin.cases
  · exact Bulk.zero
  refine Bulk.matrix fun i j => ?_
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [WCart.conn, Fin.cases_succ, Collar.block_zero, Collar.block_succ,
      Collar.put_zero, Collar.put_succ]
  · exact Bulk.zero
  · exact Bulk.zero
  · exact Bulk.zero
  · refine Bulk.neg ?_
    simp only [xGen, of_apply]
    split_ifs
    · exact Bulk.one d
    · exact (Bulk.one d).neg
    · exact Bulk.zero

variable [PaletteTheory] [KmanTheory]

theorem axes : F.Bulk 0 (fun _ _ => Hyp.axes) := by
  refine (d.z.lsmul (Bulk.one d) d).add
    (d.factor.lsmul ((d.tail.louter d.tail d).add (Bulk.matrix fun i j => ?_)) d)
  have h := d.tail.cross (Bulk.const d (show Price 0 (Pi.single j 1 : KV 3) by
    intro k
    simp only [Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero)) d
  rw [add_zero] at h
  exact h.apply i

theorem coframe : F.Bulk 0 (fun _ _ => Hyp.coframe) :=
  (d.factor.lsmul d.axes d).border d

theorem frame : F.Bulk 0 (fun _ _ => Hyp.frame) := by
  refine (Bulk.lsmul ?_ d.axes.transp d).border d
  simp only [Collar.factor, inv_div]
  exact ((Bulk.one d).add (d.tail.ldot d.tail d)).scale d (small_ratio (by norm_num))

theorem flip [Hyp.ZoomAPI] : F.Bulk 0 (fun _ _ => O) := by
  have g : F.Bulk 0 (fun _ _ => Hyp.frameRot (-1)) := by
    unfold Hyp.frameRot
    simp only [Fan.transform]
    exact ((d.coframe.inversion d).lmat ((Bulk.one d).neg.border d) d).lmat d.frame d
  refine Bulk.matrix fun i j => ?_
  have h := g.entry i.succ j.succ
  simp only [Hyp.frameRot_inv_k, KESU.mirrorRot, KESU.spatialBlock, of_apply,
    vecT_succ] at h
  exact h.ofK

end Valid

/-! ## Operators for the chiral solve -/

omit [Request] [Design] [Block] [Loom] [PhasePaletteTheory] in
private theorem half_price [Zoom] {χ : KC} (h : Price 0 χ) : Price 0 (χ / 2) := by
  simpa only [div_eq_mul_inv, add_zero] using h.mul (recip 2)

namespace Secular

theorem biv {u v a b : X → TField (V3 KC)} (h : F.Secular p u v)
    (j : F.Secular p a b) (k l) :
    F.Secular p (fun i θ x => WCart.biv (u i θ x) (a i θ x) k l)
      (fun i θ x => WCart.biv (v i θ x) (b i θ x) k l) := by
  cases k using Fin.cases <;> cases l using Fin.cases <;>
    simp only [WCart.biv, Fin.cases_zero, Fin.cases_succ]
  · exact zero
  · exact h.apply _
  · exact (h.apply _).neg
  · split_ifs
    · exact j.apply _
    · exact (j.apply _).neg
    · exact zero

section
variable {u v a b : X → TField (M3 KC)}

omit [PhasePaletteTheory] in
private theorem row (h : F.Secular p u v) (k) :
    F.Secular p (fun i θ x => u i θ x k) (fun i θ x => v i θ x k) :=
  pi fun l => h.entry k l

theorem pack (h : F.Secular p u v) (j : F.Secular p a b) :
    F.Secular p (fun i θ x => WCart.pack (u i θ x) (a i θ x))
      (fun i θ x => WCart.pack (v i θ x) (b i θ x)) :=
  pi fun r => pi fun s => pi fun k => pi fun l =>
    biv (pi fun i => biv (h.row i) (j.row i) k l)
      (pi fun i => biv (j.row i) (h.row i).neg k l) r s

theorem both (h : F.Secular p u v) (j : F.Secular p a b) (d : F.Valid) :
    F.Secular p (fun i θ x => WCart.both KC.I (u i θ x) (a i θ x))
      (fun i θ x => WCart.both KC.I (v i θ x) (b i θ x)) :=
  ((Bulk.const d (recip 2)).ls (h.add j) d).pack
    ((Bulk.const d (half_price Price.I)).ls (h.sub j) d)

end

variable [PaletteTheory]

omit [PhasePaletteTheory] in
theorem inversion {u v : X → TField A} (h : F.Secular p u v) (d : F.Valid) :
    F.Secular p (fun a θ x => u a θ (bounce x)) (fun a θ x => v a θ (bounce x)) :=
  ⟨h.slope.inversion d, h.start.inversion d⟩

variable [KmanTheory]

theorem mirrorC [Hyp.ZoomAPI] {u v : X → TField (M3 KC)}
    (h : F.Secular p u v) (d : F.Valid) :
    F.Secular p (fun a θ => Fan.mirrorC (u a θ)) (fun a θ => Fan.mirrorC (v a θ)) :=
  (d.flip.tr.lm (h.inversion d) d).rm d.flip d

theorem mirrorB [Hyp.ZoomAPI] {u v : X → TField (RHS KC)}
    (h : F.Secular p u v) (d : F.Valid) :
    F.Secular p (fun a θ => Fan.mirrorB (u a θ)) (fun a θ => Fan.mirrorB (v a θ)) :=
  (h.fst.mirrorC d).pair (d.flip.tr.lmv (h.snd.inversion d) d)

variable [ArcTheory]

theorem fd {u v : X → TField KC} (h : F.Secular p u v) (d : F.Valid) (i) :
    F.Secular (p - 2 * F.k) (fun a θ x => WCart.fd (u a θ) x i)
      (fun a θ x => WCart.fd (v a θ) x i) :=
  sum fun j _ => (d.frame.entry j i).ls (h.D d j) d

theorem back {u v : X → TField (RHS KC)} (h : F.Secular p u v) (d : F.Valid) :
    F.Secular (p - 2 * F.k) (fun a θ => Fan.back (u a θ)) (fun a θ => Fan.back (v a θ)) := by
  have e i : F.Secular (p - 2 * F.k) (fun a θ x => fdB (u a θ) x i)
      (fun a θ x => fdB (v a θ) x i) :=
    (matrix fun j k => (h.fst.entry j k).fd d i).pair (pi fun j => (h.snd.apply j).fd d i)
  have b := (h.mono (show p - 2 * F.k ≤ p by linarith only [echo_cost d.lower])).fst
  have m := Bulk.const d (Price.ofNat (A := KC) 3)
  have w := Bulk.const d (show Price 0 (2 * KC.I) by
    simpa only [add_zero] using (Price.ofNat 2).mul Price.I)
  refine (((e 0).fst.add (w.ls b d)).add ((Bulk.const d Price.I.neg).ls ?_ d)).add
    ((Bulk.const d (half_price (Price.ofNat 3)).neg).ls ?_ d)
  · refine (matrix fun i j => ?_).sub ((Bulk.const d (Price.ofNat 2)).ls b d)
    have skew i j := ((e (fstC i).succ).fst.entry (sndC i) j).sub
      ((e (sndC i).succ).fst.entry (fstC i) j)
    exact (((skew i j).add (skew j i)).quo d (recip 2)).add (m.lm (b.entry i j) d)
  · refine matrix fun i j => ?_
    have a i j := (e (Fin.succ i)).snd.apply j
    exact (((a i j).add (a j i)).quo d (recip 2)).sub
      ((Bulk.const d (by split; exact Price.one; exact Price.zero)).lm
        ((sum fun k _ => a k k).quo d (recip 3)) d)

variable {u v : X → TField (Collar.M4 KC)}

omit [ArcTheory] in
theorem schFrame (h : F.Secular p u v) (d : F.Valid) :
    F.Secular p (fun a θ => WCart.schFrame (u a θ)) (fun a θ => WCart.schFrame (v a θ)) := by
  have g : F.Bulk 0 (fun _ _ x => (FG.base KC x)⁻¹) := by
    simp only [incl_base_inv]; exact d.base_inv.incl
  exact (d.frame.incl.tr.lm (((Bulk.const d (recip 2)).ls h d).sub
    (((sum fun i _ => sum fun j _ => (g.entry i j).lm (h.entry i j) d).quo d
      (recip 6)).rs d.base.incl d)) d).rm d.frame.incl d

theorem cd (h : F.Secular p u v) (d : F.Valid) (i) :
    F.Secular (p - 2 * F.k) (fun a θ x => WCart.cd (u a θ) x i)
      (fun a θ x => WCart.cd (v a θ) x i) :=
  have b := h.mono (show p - 2 * F.k ≤ p by linarith only [echo_cost d.lower])
  ((matrix fun j k => (h.entry j k).fd d i).sub ((d.conn i).tr.lm b d)).sub
    (b.rm (d.conn i) d)

theorem srcCurl (h : F.Secular p u v) (d : F.Valid) (r i j) :
    F.Secular (p - 2 * F.k) (fun a θ x => WCart.srcCurl (u a θ) x r i j)
      (fun a θ x => WCart.srcCurl (v a θ) x r i j) := by
  have e := h.schFrame d
  have b := e.mono (show p - 2 * F.k ≤ p by linarith only [echo_cost d.lower])
  have y i := ((d.frame.tr.rmv d.v d).apply i).ofK
  have l i j := (y i).lm (b.entry r j) d
  refine ((d.z.ofK.lm (((e.cd d i).entry r j).sub ((e.cd d j).entry r i)) d).add
    ((Bulk.const d (Price.ofNat 3)).lm ((l i j).sub (l j i)) d)).sub ?_
  have t := b.rmv (Bulk.pi fun i => Bulk.sum (s := Finset.univ) fun j _ =>
    (d.η.entry i j).rmul (y j) d) d
  exact ((d.η.entry r i).lm (t.apply j) d).sub ((d.η.entry r j).lm (t.apply i) d)

theorem current (h : F.Secular p u v) (d : F.Valid) (r s i j k) :
    F.Secular (p - 2 * F.k) (fun a θ x => WCart.current (u a θ) x r s i j k)
      (fun a θ x => WCart.current (v a θ) x r s i j k) := by
  have m r s i j k := (d.η.entry r i).lm (h.srcCurl d s j k) d
  have n r s := ((m r s i j k).add (m r s j k i)).add (m r s k i j)
  exact (n s r).sub (n r s)

theorem source (h : F.Secular p u v) (d : F.Valid) {χ} (hc : Price 0 χ) :
    F.Secular (p - 2 * F.k) (fun a θ => WCart.source χ (u a θ))
      (fun a θ => WCart.source χ (v a θ)) := by
  have m (r : Fin 3) i j k := (h.current d 0 r.succ i j k).sub ((Bulk.const d hc).lm
    (h.current d (fstC r).succ (sndC r).succ i j k) d)
  have a := matrix fun r s => m r 0 (fstC s).succ (sndC s).succ
  exact ((Bulk.const d (half_price hc)).ls (a.add a.transp) d).pair
    (pi fun r => (Bulk.const d hc).lm (m r 1 2 3) d)

end Secular
end Family

namespace Fan

/-! ## Frame comparison

Calculations are particularly short going *from* disk coordinates
(`unstereo`).
-/

open Cal ChimeK Filter

abbrev InputD := KV 4 → RHS KC
abbrev ChordD := KV 4 → M3 KC

section
omit [Loom]

variable {x : KV 4}

theorem bounced (hx : x ∈ kTube) : bounce x ∈ kTube := by
  change space (bounce x) ⬝ᵥ space (bounce x) ≤ 1
  rw [bounce, ktx_vec, space_vecT, neg_dotProduct, dotProduct_neg, neg_neg]
  exact hx

theorem mirror_opposite (y : KESU) :
    KESU.mirror (KESU.opposite y) = KESU.inversion y := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change -(kconjQ (-y.2.1)) = kconjQ y.2.1
  funext i
  fin_cases i <;> exact neg_neg _

theorem opposite_mirror (y : KESU) :
    KESU.opposite (KESU.mirror y) = KESU.inversion y :=
  Prod.ext rfl (Subtype.ext (neg_neg _))

theorem flip_neg (q : KS3) : TT.kFlipO (-q) = TT.kFlipO q := by
  have e : KS3.rotate (-q)⁻¹ = KS3.rotate q⁻¹ := by
    ext i j
    have h (r : S3) : S3.rotate (-r)⁻¹ = S3.rotate r⁻¹ := by
      rw [S3.rotate_inv, S3.rotate_inv, S3.rotate_neg]
    exact ((Reads.rep q).ksph_neg.ks3_inv.rotate_entry i j).eq
      ((Reads.rep q).ks3_inv.rotate_entry i j) (.of_forall (congrFun (congrFun (h _) i) j))
  rw [TT.kFlipO, e, TT.kFlipO]

variable [Hyp.ZoomAPI]

theorem inversion_unstereo (x : KV 4) :
    KESU.inversion (KESU.unstereo x) = KESU.unstereo (bounce x) := by
  rw [← Hyp.kUnstereo_inversion, transform]

theorem mirrorB_unstereo (b : InputD) (x : KV 4) :
    reflect (b ∘ KESU.stereo) (KESU.unstereo x) = mirrorB b x := by
  rw [reflect, Function.comp_apply, TT.kFlipB, mirror_opposite, inversion_unstereo,
    Function.comp_apply, KESU.stereo_unstereo, KESU.opposite, flip_neg]
  rfl

theorem normal_unstereo (hx : kZ x = 0) :
    normal (KESU.unstereo x) = ι ∘ Collar.tail x := by
  have g : Collar.factor (Collar.tail x) = 1 := sub_eq_zero.mp hx
  rw [normal, KS3.xyz, Hyp.val_kUnstereo, imQ_packQ, Hyp.spatial, g, one_smul]; rfl

variable [ZoomTheory] [ArcTheory]

omit [Hyp.ZoomAPI] [ArcTheory] in
theorem dif_fd {f : KV 4 → KC} (h : HolAt f x) (i) :
    difZ f x ((Hyp.frame x).col i) = fd f x i :=
  difZ_eq_sum_D h _

omit [Hyp.ZoomAPI] in
theorem dif_fdM {c : ChordD} (h : HolAt c x) (i) :
    difZ c x ((Hyp.frame x).col i) = fdM c x i := by
  ext a b : 1
  have g : HolAt (fun x i j => c x i j) x := h
  change difZ (fun x i j => c x i j) x _ a b = _
  rw [← g.difZ_apply a, ← (g.apply a).difZ_apply b]
  exact dif_fd ((g.apply a).apply b) i

theorem fdB_stereo {b : InputD} (h : HolAt b x) :
    TT.kJet (b ∘ KESU.stereo) (KESU.unstereo x) = fdB b x := by
  have e : (b ∘ KESU.stereo) ∘ KESU.unstereo = b :=
    funext fun y => congrArg b (KESU.stereo_unstereo y)
  funext i
  rw [TT.kJet, Hyp.kEderiv_unstereo (by rwa [e]), e]
  apply Prod.ext
  · rw [← h.difZ_fst]
    exact dif_fdM h.fst i
  · funext a
    rw [← h.difZ_snd, ← h.snd.difZ_apply a]
    exact dif_fd (h.snd.apply a) i

theorem plus_unstereo {b : InputD} (h : HolAt b x) :
    plus (b ∘ KESU.stereo) (KESU.unstereo x) = back b x := by
  rw [plus, fdB_stereo h, Function.comp_apply, KESU.stereo_unstereo]; rfl

theorem minus_unstereo {b : InputD} (h : HolAt b (bounce x)) :
    minus (b ∘ KESU.stereo) (KESU.unstereo x) = mirrorC (back b) x := by
  rw [minus, TT.kFlip, Function.comp_apply, opposite_mirror, inversion_unstereo, plus_unstereo h]
  rfl

variable [KmanTheory]

theorem kD_unstereo {cp : Chord} {c : ChordD} (h : HolAt c x)
    (j : SmoothZ cp KESU.half) (e : Set.EqOn (cp ∘ KESU.unstereo) c kTube)
    (hx : x ∈ kTube) (χ : KC) :
    TT.kD χ cp (KESU.unstereo x) = dirac χ (c x) (fdM c x) := by
  obtain ⟨p,n⟩ := j.pre tightZ_kesu_unstereo KESU.mapsTo_unstereo
  have k : HolAt (cp ∘ KESU.unstereo) x := ⟨_, n.hol x hx⟩
  refine congrArg₂ (dirac χ) (e hx) (funext fun i => ?_)
  rw [TT.kJet, Hyp.kEderiv_unstereo k, difZ_congr
    (tube_eq hx k h (Eventually.of_forall fun _ hy => e hy)), dif_fdM h]

end

/-! ## Source compatibility -/

section
omit [Loom]
variable {H : FG.Disk K KC} {x : KV 4}

structure LicensedC (H : FG.Disk K KC) : Prop where
  hol : ∀ x ∈ kTube, HolAt H x
  symm : ∀ x ∈ kTube, (H x).IsSymm
  div : ∀ x ∈ kTube, WAction.divC kZ (FG.base KC) H x = 0

theorem in_tube : ∀ᶠ y in FG.side x, y ∈ kTube :=
  FG.side_pos.mono fun _ h => (kTube_iff _).mpr h.le

theorem LicensedC.side (h : LicensedC H) (hx : x ∈ kTube) : FG.SymSide H x :=
  ⟨niceM_zoom.mpr (h.hol x hx), in_tube.mono (fun y hy => h.symm y hy)⟩

variable [KmanTheory] [Hyp.ZoomAPI] [ZoomTheory] [ArcTheory] [FluxTheory]

theorem LicensedC.source (h : LicensedC H)
    (p : SmoothZ (WCart.source KC.I H) kTube)
    (m : SmoothZ (WCart.source (-KC.I) H) kTube) :
    ChimeK.Source (WCart.source KC.I H ∘ KESU.stereo) (WCart.source (-KC.I) H ∘ KESU.stereo) := by
  have each χ (hc : χ ^ 2 = -1) (n : SmoothZ (WCart.source χ H) kTube)
      (y) (hy : y ∈ KESU.half) :
      Stf (WCart.source χ H (KESU.stereo y)).1 ∧
      TT.kQ χ (WCart.source χ H ∘ KESU.stereo) y = 0 := by
    let x := KESU.stereo y
    have hx : x ∈ kTube := KESU.mapsTo_stereo hy
    have ex : y = KESU.unstereo x :=
      (KESU.unstereo_stereo _ (KESU.low_denom hy).ne_zero).symm
    obtain ⟨_,n⟩ := n
    rw [ex, TT.kQ, fdB_stereo ⟨_,n.hol x hx⟩, Function.comp_apply, KESU.stereo_unstereo]
    exact FluxTheory.compat_source hc ((kTube_iff x).mp hx) (h.side hx)
      (in_tube.mono (fun z hz => h.div z hz))
  refine ⟨p.pre tightZ_kesu_stereo KESU.mapsTo_stereo,
    m.pre tightZ_kesu_stereo KESU.mapsTo_stereo, each _ KC.I_sq p,
    each _ (by rw [neg_sq, KC.I_sq]) m, fun y hy => ?_⟩
  let x := KESU.stereo y
  have ex : y = KESU.unstereo x :=
    (KESU.unstereo_stereo _ (KESU.low_denom hy.ge).ne_zero).symm
  rw [ex, KESU.z_unstereo] at hy
  have hx := (kTube_iff x).mpr hy.ge
  simp only [ex, normal_unstereo hy, Function.comp_apply, KESU.stereo_unstereo]
  exact FluxTheory.fluxMatch_source KC.I_sq hy (h.side hx) (h.div x hx)

end

/-! ## Weld and launch -/

section
omit [Loom]

/-- Second input depends only on the germ around the half. -/
theorem second_congr {bp bm b vp vm}
    (h : Sound bp bm vp vm) (e : Set.EqOn bm b (kThick 0 KESU.half)) :
    Sound bp b vp vm where
  plus := h.plus
  minus := h.minus.congr e
  vplus := h.vplus
  vminus := h.vminus
  seam := h.seam
  weak := by
    have r : probe bp bm = probe bp b := by
      funext t φ
      refine integralZ_congr fun q hq => ?_
      rw [e (subset_kThick (show (t,q) ∈ KESU.half from hq))]
    intro t φ hφ
    rw [h.weak t φ hφ, r]

theorem reflected [Hyp.ZoomAPI] [KmanTheory] {bm : InputD} {bp vp vm : Input}
    (h : SoundVec bp (mirrorB bm ∘ KESU.stereo) vp vm) :
    SoundVec bp (reflect (bm ∘ KESU.stereo)) vp vm := by
  have e y (hy : y ∈ kThick 0 KESU.half) :=
    (mirrorB_unstereo bm (KESU.stereo y)).symm.trans
      (congrArg _ (KESU.unstereo_stereo y (KESU.low_denom_thick le_rfl hy).ne_zero))
  exact ⟨fun i j => second_congr (h.matrix i j)
      (fun y hy => congrArg (fun m => m.1 i j) (e y hy)),
    fun i => second_congr (h.vector i) (fun y hy => congrArg (fun m => m.2 i) (e y hy))⟩

end

open Welding

abbrev Ends := Bool → KV 4 → KC

def pair (u v : Ends) : Two :=
  fun i x => (intercept (u i) (v i) x, v i x)

omit [Loom] in
theorem evaluate_pair (u v : Ends) (i) :
    evaluate (pair u v i) = u i ∘ KESU.stereo := by
  funext y; exact sub_add_cancel _ _

section
variable [WeldTheory]

/-- For these outputs, first parameter `s` selects whole (false)
or slope (true). -/
def sew (u v : Ends) (s : Bool) : Ends :=
  let w := WeldTheory.weld (pair u v)
  if s then fun i x => (w i x).2 else fun i x => rampAt (x 0) (w i x)

theorem sewing {u v : X → Phase → Ends} (d : F.Valid)
    (h : ∀ i, F.Secular p (fun a θ => u a θ i) (fun a θ => v a θ i)) :
    (∀ i, F.Secular p (fun a θ => sew (u a θ) (v a θ) false i)
      (fun a θ => sew (u a θ) (v a θ) true i)) ∧
    ∀ a ∈ F.dom, ∀ θ, Sound (u a θ true ∘ KESU.stereo) (u a θ false ∘ KESU.stereo)
      (sew (u a θ) (v a θ) false true ∘ KESU.stereo)
      (sew (u a θ) (v a θ) false false ∘ KESU.stereo) := by
  obtain ⟨b,e⟩ := WeldTheory.works (u := fun a θ => pair (u a θ) (v a θ)) d
    (fun i => (h i).start.pair (h i).slope)
  simp only [evaluate_pair] at e
  exact ⟨fun i => (b i).fst.growth (b i).snd, e⟩

abbrev EndsD := Bool → InputD

def joint (u v : EndsD) (s : Bool) : EndsD :=
  fun i x =>
    (of (fun r t => sew (fun j y => (u j y).1 r t) (fun j y => (v j y).1 r t) s i x),
    fun r => sew (fun j y => (u j y).2 r) (fun j y => (v j y).2 r) s i x)

theorem jointly {u v : X → Phase → EndsD} (d : F.Valid)
    (h : ∀ i, F.Secular p (fun a θ => u a θ i) (fun a θ => v a θ i)) :
    (∀ i, F.Secular p (fun a θ => joint (u a θ) (v a θ) false i)
      (fun a θ => joint (u a θ) (v a θ) true i)) ∧
    ∀ a ∈ F.dom, ∀ θ, SoundVec (u a θ true ∘ KESU.stereo) (u a θ false ∘ KESU.stereo)
      (joint (u a θ) (v a θ) false true ∘ KESU.stereo)
      (joint (u a θ) (v a θ) false false ∘ KESU.stereo) := by
  have m r t := sewing d (fun i => (h i).fst.entry r t)
  have n r := sewing d (fun i => (h i).snd.apply r)
  refine ⟨fun i => .pair (.matrix (fun r t => (m r t).1 i))
    (.pi (fun r => (n r).1 i)), ?_⟩
  exact fun a ha θ => ⟨fun r t => (m r t).2 a ha θ, fun r => (n r).2 a ha θ⟩

end

theorem difference_sec {u v : X → Phase → InputD} (h : F.Secular p u v)
    {a} (ha : a ∈ F.dom) (θ x) (hx : x ∈ kTube) :
    difference (u a θ ∘ KESU.stereo) (KESU.unstereo x) = v a θ x := by
  have e : KESU.stereo (KESU.shift (-(2*K.pi)) (KESU.unstereo x)) =
      ktx (x 0 + 2*K.pi*(-1)) (space x) := by
    simp only [ktx_vec, mul_neg_one, KESU.stereo, KESU.shift, KESU.unstereo, KSph.stereo_unstereo]
  rw [difference, Function.comp_apply, Function.comp_apply, KESU.stereo_unstereo,
    e, h.turn ha θ hx IntK.one.neg, mul_neg_one, neg_smul, ← sub_eq_add_neg,
    sub_sub_cancel, inv_smul_smul₀ (mul_ne_zero (by norm_num) K.pi_pos.ne')]

/-- Desired disk Weyl solution conditions for periodic forcing H. -/
structure Forced (H : FG.Disk K KC) (W : KV 4 → R4 KC) : Prop where
  weyl : ∀ x ∈ kTube, IsW (W x)
  plus : ∀ x ∈ kTube, ChiralEq KC.I H W x
  minus : ∀ x ∈ kTube, ChiralEq (-KC.I) H W x
  seam : ∀ x, kZ x = 0 → Reflects (ι ∘ Collar.tail x) (W x)

variable [KmanTheory] [Hyp.ZoomAPI] [ZoomTheory] [ArcTheory] [FluxTheory] [DiracTheory]

omit [Loom] in
theorem launched {bp bm : Input} {cp cm : Chord} {p m : ChordD}
    {H : FG.Disk K KC} (h : Solution bp bm cp cm)
    (hp : ∀ x ∈ kTube, HolAt p x) (hm : ∀ x ∈ kTube, HolAt m x)
    (dp : ∀ x ∈ kTube, difference bp (KESU.unstereo x) = WCart.source KC.I H x)
    (dm : ∀ x ∈ kTube, difference bm (KESU.unstereo x) = WCart.source (-KC.I) H x)
    (ep : ∀ x ∈ kTube, cp (KESU.unstereo x) = p x)
    (em : ∀ x ∈ kTube, cm (KESU.unstereo x) = m x) :
    Forced H (fun x => WCart.both KC.I (p x) (m x)) := by
  have w x hx := DiracTheory.isW_both
    ((ep x hx) ▸ (h.plus _ (KESU.mapsTo_unstereo hx)).1)
    ((em x hx) ▸ (h.minus _ (KESU.mapsTo_unstereo hx)).1) KC.I
  refine ⟨w, fun x hx => ?_, fun x hx => ?_, fun x hz => ?_⟩
  · simp only [ChiralEq, chiral_both KC.I_sq]
    rw [← kD_unstereo (hp x hx) h.smoothPlus (fun y => ep y) hx,
      (h.plus _ (KESU.mapsTo_unstereo hx)).2, dp x hx]
  · simp only [ChiralEq, neg_chiral_both KC.I_sq]
    rw [← kD_unstereo (hm x hx) h.smoothMinus (fun y => em y) hx,
      (h.minus _ (KESU.mapsTo_unstereo hx)).2, dm x hx]
  · have hx := (kTube_iff x).mpr hz.ge
    rw [FluxTheory.reflects_iff KC.I_sq _ (w x hx),
      chiral_both KC.I_sq, neg_chiral_both KC.I_sq,
      ← normal_unstereo hz, ← ep x hx, ← em x hx]
    · exact h.seam _ ((KESU.z_unstereo _).trans hz)
    · simpa only [dotProduct, map_sum, map_mul, map_one, Function.comp_apply] using
        congrArg ι (FG.z_eq_zero.mp hz)

def feed (G : FG.Disk K KC) : EndsD :=
  fun i => if i then WCart.source KC.I G else mirrorB (WCart.source (-KC.I) G)

variable [WeldTheory] [PhasePaletteTheory] [PaletteTheory] [ScalarTheory]

/-- Launch for periodic source H, using compatible secular source G. -/
def launch (G H : FG.Disk K KC) (s : Bool) (x : KV 4) : R4 KC :=
  let v := joint (feed G) (feed H) s
  WCart.both KC.I (back (v true) x) (mirrorC (back (v false)) x)

theorem works {G H : X → Phase → FG.Disk K KC} (h : F.Secular p G H) (d : F.Valid)
    (lic : ∀ a ∈ F.dom, ∀ θ, LicensedC (G a θ)) :
    F.Secular (p - 4 * F.k)
      (fun a θ => launch (G a θ) (H a θ) false)
      (fun a θ => launch (G a θ) (H a θ) true) ∧
    ∀ a ∈ F.dom, ∀ θ, Forced (H a θ) (launch (G a θ) (H a θ) false) := by
  have hp := h.source d Price.I
  have hm := h.source d Price.I.neg
  obtain ⟨b,sound⟩ := jointly (p := p - 2 * F.k)
    (u := fun a θ => feed (G a θ)) (v := fun a θ => feed (H a θ)) d
    (fun i => by cases i; exact hm.mirrorB d; exact hp)
  have t := (b true).back d
  have u := ((b false).back d).mirrorC d
  rw [show p - 4 * F.k = p - 2 * F.k - 2 * F.k by ring]
  refine ⟨t.both u d, ?_⟩
  intro a ha θ
  exact launched
    (ScalarTheory.chiral ((lic a ha θ).source
      (hp.fixed ha θ).smoothZ (hm.fixed ha θ).smoothZ)
      (reflected (sound a ha θ)))
    (fun _ => t.hol ha θ) (fun _ => u.hol ha θ)
    (difference_sec hp ha θ) (difference_sec hm ha θ)
    (fun _ hx => plus_unstereo ((b true).hol ha θ hx))
    (fun _ hx => minus_unstereo ((b false).hol ha θ (bounced hx)))

end Fan

/-! ## Going real

We do the launch and frame conversions in complex notation. With a real
source, to return to real variables for the Cartan construction we can
simply take the real part (no uniqueness argument needed). The real
part of the flux is closed with zero tangential trace.
-/

namespace Fan

open Cal
open Collar (M4)

omit [Loom]
local notation "r" => KC.reₗ

def white (w : R4 KC) : R4 K :=
  fun i j k l => r (w i j k l)

theorem white_weyl {w} (h : IsW w) : IsW (white w) where
  skew₁ i j k l := by unfold white; rw [h.skew₁ i, map_neg]
  skew₂ i j k l := by unfold white; rw [h.skew₂ i, map_neg]
  swap i j k l := congrArg r (h.swap ..)
  cyclic i j k l := by unfold white; rw [← map_add, ← map_add, h.cyclic, map_zero]
  trace j l := by unfold white; rw [← map_neg, ← map_sum, ← map_add, h.trace, map_zero]

def addColor (H : FG.Disk K K) : FG.Disk K KC :=
  fun x => (H x).map ι

theorem sch_incl (x : KV 4) (m : M4 K) :
    sch x (m.map ι) = (sch x m).map ι := by
  ext i j : 1
  simp only [sch, incl_base_inv, Ext.EE.pair, Matrix.sub_apply, Matrix.smul_apply, map_apply,
    smul_eq_mul, map_sub, map_mul, map_ofNat, map_inv₀, map_div₀, map_sum]
  rfl

private theorem left (a : K) (b) : r (ι a * b) = a * r b := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

private theorem right (a : K) (b) : r (b * ι a) = r b * a := by
  rw [mul_comm, left, mul_comm]

theorem white_full (x : KV 4) (m : M4 K) (w : R4 KC) :
    full x m (white w) = white (full x (m.map ι) w) := by
  funext i j k l
  have g : FG.base KC x = (FG.base K x).map ι := rfl
  have e a : r (ι a) = a := KC.ofK_re _
  simp only [full, WCart.disk, WCart.pull, white, ricBlock, g, sch_incl, map_apply,
    Pi.add_apply, Pi.smul_apply, map_add, map_sum, map_smul,
    map_sub, ← map_mul, left, e]
  rfl

theorem white_push (x : KV 4) (m : M4 KC) :
    WCart.push x (m.map r) = (WCart.push x m).map r := by
  let N := Hyp.eta *ᵥ Hyp.n x
  let U := Hyp.eta (F := K) * Hyp.dn x * (FG.base K x)⁻¹
  let V := (kZ x / 2) • U - vecMulVec N (Hyp.vsharp x)
  have e : (Hyp.eta (F := K)).map ι = Hyp.eta := by
    ext i j : 1
    simp only [Hyp.eta, map_apply, diagonal_apply]
    split
    · fin_cases i
      all_goals first | exact map_one ι | exact (map_neg ι 1).trans (congrArg Neg.neg (map_one ι))
    · exact map_zero _
  have hn : Hyp.eta *ᵥ (ι ∘ Hyp.n x) = ι ∘ N := by
    rw [← e]
    funext i; simp only [N, mulVec, dotProduct, map_apply, Function.comp_apply, map_sum, map_mul]
  have hu : Hyp.eta (F := KC) * (Hyp.dn x).map ι * (FG.base KC x)⁻¹ = U.map ι := by
    unfold U; rw [incl_base_inv, Matrix.map_mul, Matrix.map_mul, e]
  have hv : (ι (Collar.z x) / 2) • U.map ι - vecMulVec (ι ∘ N) (ι ∘ Hyp.vsharp x)
      = V.map ι := by
    ext i j : 1
    simp only [V, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, map_apply,
      Function.comp_apply, map_sub, map_mul, map_div₀, map_ofNat]
    rfl
  simp only [WCart.push, hu, hn, hv]
  have q : V * m.map r * Uᵀ = (V.map ι * m * (U.map ι)ᵀ).map r := by
    ext i j
    simp only [mul_apply, map_apply, transpose_apply, map_sum, right, left]
  change V * m.map r * Uᵀ - (V * m.map r * Uᵀ)ᵀ = _
  rw [q]; ext i j; exact (map_sub r _ _).symm

theorem white_flux (H W x i j) :
    flux H (white ∘ W) x i j = (flux (addColor H) W x i j).map r := by
  simp only [flux, fluxAt, of_apply, addColor, Function.comp_apply, white_full, ← white_push]
  rfl

/-- Real Weyl solution conditions. -/
structure Feathers (H : FG.Disk K K) (W : KV 4 → R4 K) : Prop where
  weyl : ∀ x ∈ kTube, IsW (W x)
  closed : ∀ x ∈ kTube, Closed (flux H W) x
  trace : ∀ x, kZ x = 0 → TraceZero (Collar.tail x) (flux H W x)

variable [ArcTheory] [ZoomTheory] [Hyp.ZoomAPI]
variable [Hyp.API] [Collar.Theory] [FluxTheory]

theorem Forced.feathers {H W} (h : Forced (addColor H) W) (j : LicensedC (addColor H))
    (hw : ∀ x ∈ kTube, HolAt W x) :
    Feathers H (white ∘ W) where
  weyl x hx := white_weyl (h.weyl x hx)
  closed x hx := by
    have s := j.side hx
    have w : niceR W x := fun i p k l => ((((hw x hx).apply i).apply p).apply k).apply l
    have g := nice_flux s.nice w
    have c := closed_flux ((kTube_iff _).mp hx) s
      (in_tube.mono fun y hy => j.div y hy) w
      (in_tube.mono fun y hy => h.weyl y hy) KC.I_sq
      (in_tube.mono fun y hy => h.plus y hy) (in_tube.mono fun y hy => h.minus y hy)
    intro i p k
    ext a b
    have d i p k :
        d0 (fun y => flux H (white ∘ W) y p k) x i a b =
        r (d0 (fun y => flux (addColor H) W y p k) x i a b) := by
      simp only [white_flux]
      exact (nice_zoom.mp (g p k a b)).difZ_linear r _
    rw [Matrix.add_apply, Matrix.add_apply, d, d, d, ← map_add, ← map_add,
      ← Matrix.add_apply, ← Matrix.add_apply, c, Matrix.zero_apply, map_zero, Matrix.zero_apply]
  trace x hz := by
    have g := FluxTheory.fluxAt_trace (addColor H x) hz
      (h.weyl x ((kTube_iff x).mpr hz.ge)) (h.seam x hz)
    intro v z hv hz
    have e : eval2 (flux (addColor H) W x) v z = 0 := g v z hv hz
    ext a b
    simpa only [eval2, Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, white_flux,
      map_apply, map_sum, map_smul, map_zero] using congrArg (fun m => r (m a b)) e

end Fan

/-! ## With density input -/

namespace Fan

open Cal

def feathers [GaugeTheory] [WeldTheory] (s : Strip) (f : FG.Disk K K) (b : Bool) :
    KV 4 → R4 K :=
  white ∘ launch (addColor (asTensor (Tow.unwinding s f))) (addColor (asTensor f)) b

variable [KmanTheory] [ZoomTheory] [Collar.Theory]
variable [FG.Theory] [WAction.Theory]

omit [Loom] in
theorem lic {f : FG.Disk K K} (i : Licensed f)
    (h : ∀ x ∈ kTube, HolAt f x)
    (g : ∀ x ∈ kTube, HolAt (asTensor f) x) :
    LicensedC (addColor (asTensor f)) := by
  have e x hx := i.asTensor hx (niceM_zoom.mpr (h x hx))
  refine ⟨fun x hx => niceM_zoom.mp (fun i j => nice_map (niceM_zoom.mpr (g x hx) i j)),
    fun x hx => (e x hx).1.map _, fun x hx => ?_⟩
  have m := (Ext.EE.Spot.scalarMap_algebraMap K KC).divC_map
    (show nice kZ x from Collar.nice_z x)
    (metric_bg x).nice (niceM_zoom.mpr (g x hx))
  rw [(e x hx).2] at m
  exact m.trans (funext fun _ => map_zero _)

variable [Hyp.API] [Hyp.ZoomAPI] [FluxTheory] [ArcTheory] [ElemTheory] [DiracTheory]
variable [WeldTheory] [PhasePaletteTheory] [PaletteTheory] [ScalarTheory]
variable [GaugeTheory] [TractorTheory]

theorem feathered {f : X → LabTen} (d : F.Valid) (h : F.Bulk p f)
    (i : ∀ a ∈ F.dom, ∀ θ, Licensed (f a θ)) :
    F.Secular (p - 1008 * F.k) (fun a θ => feathers (F.strip a) (f a θ) false)
      (fun a θ => feathers (F.strip a) (f a θ) true) ∧
    ∀ a ∈ F.dom, ∀ θ, Feathers (asTensor (f a θ)) (feathers (F.strip a) (f a θ) false) := by
  obtain ⟨u,e⟩ := Tow.unwinding_works d h i
  have g := u.asTensor d
  obtain ⟨w,r⟩ := works (Family.Secular.matrix fun j k => (g.entry j k).ofK) d (fun a ha θ =>
    lic (e a ha θ) (fun _ => u.hol ha θ) (fun _ => g.hol ha θ))
  rw [show p - 1008 * F.k = p - 1004 * F.k - 4 * F.k by ring]
  exact ⟨.pi (fun j => .pi fun k => .pi fun l => .pi fun m =>
      ((((w.apply j).apply k).apply l).apply m).re),
    fun a ha θ => (r a ha θ).feathers
      (lic (i a ha θ) (fun _ => h.hol ha θ) (fun _ => g.slope.hol ha θ))
      (fun _ => w.hol ha θ)⟩

end Fan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
