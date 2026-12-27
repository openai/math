module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Disp.Correction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Phase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.GJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BddFamilies
public import Mathlib.Topology.ContinuousMap.Compact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Disp
open Common PathBand Ops

local notation "Ω" => AlgebraicClosure ℚ


open Hodge

variable (p : Nat.Primes)

def res : GJet p 2 →ₐ[ℚ] C(GalAbs ℚ,Cp p) := (GJet.res p 2).toRingHom.toRatAlgHom

def phase : Ω →ₐ[ℚ] C(GalAbs ℚ,Cp p) := (res p).comp (GJet.embed p 2)


theorem phase_apply (x g) : phase p x g =
    algebraMap (PadicAlgCl p) _ ((ratPlace p).prolong ((g⁻¹) x)) :=
  GJet.res_embed p 2 x g

private theorem phase_lc (x) : IsLocallyConstant (phase p x) := by
  rw [show ⇑(phase p x) = _ from funext (phase_apply p x)]
  exact ((gal_isLocallyConstant x).comp_continuous continuous_inv).comp
    (fun y => algebraMap (PadicAlgCl p) (Cp p) ((ratPlace p).prolong y))

private theorem res_sq : (RingHom.ker (res p))^2 = ⊥ := by
  rw [sq, ← le_bot_iff, Ideal.mul_le]
  exact fun x hx y hy => GJet.square_zero le_rfl x y hx hy

variable {I : Type}

private theorem lift (x : I → Ω) (hx : BoundedArray.IsBounded x) :
    ∃ z : I → GJet p 2, (∀ i, res p (z i) = phase p (x i)) ∧ ∃ C, ∀ i, ‖z i‖ ≤ C := by
  obtain ⟨d,hd,h⟩ := hx.2
  have hd' : 0 < ‖(d : Cp p)‖ := norm_pos_iff.mpr (by exact_mod_cast hd)
  have hle i g : ‖phase p (x i) g‖ ≤ 1 / ‖(d : Cp p)‖ := by
    rw [le_div_iff₀' hd',← norm_mul]
    let f := ((ContinuousMap.evalAlgHom ℚ _ g).comp (phase p)).restrictScalars ℤ
    have := (h i).map f
    rw [map_mul,map_intCast] at this
    exact norm_le_one_of_integral_int this
  let θ : Jet p 2 →L[ℚ_[p]] Cp p :=
    ⟨(Jet.θ.restrictScalars ℚ_[p]).toLinearMap,Jet.continuous_θ p⟩
  obtain ⟨C,hC,hh⟩ := θ.exists_preimage_norm_le (Jet.θ_surjective p)
  choose f hf hf' using hh
  let z (i : I) : GJet p 2 :=
    ⟨f ∘ phase p (x i), ((phase_lc p _).comp f).continuous⟩
  refine ⟨z,fun i => ContinuousMap.ext (fun g => hf _),
    C*(1/‖(d : Cp p)‖), fun i => (ContinuousMap.norm_le _ (by positivity)).mpr (fun g => ?_)⟩
  exact (hf' _).trans (mul_le_mul_of_nonneg_left (hle i g) hC.le)

variable {G : GS ℚ} {s : Set (G.pts Ω)}

structure Reading (D : Stage G s) where
  read (i : Spot G s) : D.Z →ₐ[ℚ] GJet p 2
  match' (i) : (res p).comp (read i) = (phase p).comp (D.y i)
  bound (a : D.Z) : ∃ C, ∀ i, ‖read i a‖ ≤ C

theorem Stage.reading (D : Stage G s) : Nonempty (Reading p D) := by
  choose z hz hb using fun v => Disp.lift p _ (D.bounded (D.X v))
  choose f hf hf' using fun i => D.lift i _ (res_sq p) _ _ (fun v => hz v i)
  refine ⟨⟨f,hf,fun a => ?_⟩⟩
  let A := bddArrays.subalgebra ℚ (Spot G s) (GJet p 2)
  change (fun i => f i a) ∈ A
  induction a using D.induction with
  | cast c => simp only [AlgHom.commutes]; exact A.algebraMap_mem c
  | add a b ia ib => simp only [map_add]; exact A.add_mem ia ib
  | mul a v ia => simp only [map_mul,hf']; exact A.mul_mem ia (hb v)

variable {p}

namespace Reading
variable {D : Stage G s} (r : Reading p D)

def pt (i : Spot G s) := G.mapPts (r.read i) D.pt

theorem res_pt (i) : G.mapPts (res p) (r.pt i) = G.mapPts (phase p) i.1 := by
  rw [pt,GS.mapPts_mapPts,r.match',←GS.mapPts_mapPts,D.point]

open scoped bddArrays in
theorem bounded (x : I → Spot G s) (g : I → GalAbs ℚ) :
    (fun i => G.mapPts (ContinuousMap.evalAlgHom ℚ _ (g i)) (r.pt (x i))) ∈
      G.bddFamiliesOver (Jet p 2) I := by
  let v i := (ContinuousMap.evalAlgHom ℚ _ (g i)).comp (r.read (x i))
  have hv (a) : ∃ C, ∀ i, ‖v i a‖ ≤ C := by
    obtain ⟨C,h⟩ := r.bound a
    exact ⟨C, fun i => (ContinuousMap.norm_coe_le_norm ..).trans (h _)⟩
  let f : D.Z →ₐ[ℚ] bddArrays I (Jet p 2) := {
    toFun := fun a => ⟨_,hv a⟩
    map_one' := bddArrays.ext fun _ => map_one _
    map_mul' _ _ := bddArrays.ext fun _ => map_mul ..
    map_zero' := bddArrays.ext fun _ => map_zero _
    map_add' _ _ := bddArrays.ext fun _ => map_add ..
    commutes' _ := bddArrays.ext fun _ => AlgHom.commutes ..
  }
  refine (G.mem_bddFamiliesOver _).mpr ⟨G.mapPts f D.pt, fun i => ?_⟩
  rw [GS.mapPts_mapPts,pt,GS.mapPts_mapPts]
  rfl

end Reading

variable {O : Ops p} {V : Shape}


/-- Compatible phase-jet and formal lift actions. -/
structure Match (B : PathBand O V) where
  jet : GJet p 2 →ₙₐ[ℚ] Matrix B.s B.s O.F
  ph : FormalPhase (res p) (GJet.embed p 2)
  rep : ph.R →ₙₐ[ℚ] Matrix B.s B.s O.F
  formal (x) : rep (ph.ofFormal x) = O.Fm (B.act.arith x)
  localize (y) : rep (ph.ofJet y) = jet y
  clear {I : Type} (x : I → GJet p 2) (h : ∃ C, ∀ i, ‖x i‖ ≤ C) :
    O.PClear (fun i => jet (x i))

namespace Match

variable {B : PathBand O V} (L : Match B)
variable {D : Stage G s} (r : Reading p D)

private def hLift (D : Stage G s) (x : Spot G s) := L.ph.ofFormal.comp (D.hat x)
private def jLift (x : Spot G s) := L.ph.ofJet.comp (r.read x)

private theorem hLift_res (D : Stage G s) (x) :
    L.ph.proj.comp (L.hLift D x) = (phase p).comp (D.y x) := by
  ext a : 1
  rw [hLift,AlgHom.comp_apply,AlgHom.comp_apply,L.ph.proj_ofFormal,
    ←AlgHom.comp_apply Formal.res,D.res_hat]; rfl

private theorem jLift_res (x) :
    L.ph.proj.comp (L.jLift r x) = (phase p).comp (D.y x) := by
  ext a : 1
  rw [jLift,AlgHom.comp_apply,AlgHom.comp_apply,L.ph.proj_ofJet]
  exact DFunLike.congr_fun (r.match' x) a


private theorem split [G.Separated] (d : Differential G)
    (x : Spot G s) (m : ℕ) (h : m • x.1 = 0) :
    L.ph.ofJet (d.val (m • r.pt x)) - L.ph.ofFormal (D.bill d m x) =
      m • twin (L.hLift D x) (L.jLift r x) (D.Q d) := by
  have sq : (RingHom.ker L.ph.proj)^2 = ⊥ := by
    rw [_root_.sq,←le_bot_iff,Ideal.mul_le]
    exact fun _ hx _ hy => L.ph.square_zero hx hy
  have van f (hf : L.ph.proj.comp f = (phase p).comp (D.y x)) :
      fault G (m • G.mapPts f D.pt) ≤ RingHom.ker L.ph.proj := by
    apply fault_le_ker
    rw [map_nsmul,GS.mapPts_mapPts,hf,←GS.mapPts_mapPts,D.point,←map_nsmul,h,map_zero]
  have hf := van _ (L.hLift_res D x)
  have hg := van _ (L.jLift_res r x)
  rw [Reading.pt,Stage.bill, Stage.dm, d.travel, d.travel _ L.ph.ofFormal]
  all_goals simp only [map_nsmul,GS.mapPts_mapPts]
  · refine sub_eq_iff_eq_add'.mpr (D.dm_compare d (L.hLift D x) (L.jLift r x) sq ?_ m hf)
    intro a
    rw [RingHom.mem_ker,map_sub,←AlgHom.comp_apply, ←AlgHom.comp_apply L.ph.proj,
      hLift_res,jLift_res, sub_self]
  · exact small_fault sq hf
  · exact small_fault sq hg


variable [O.Background]

private theorem clear_split (hs : B.ScalarLaws) (b : D.Duo) :
    O.PClear (fun x => L.rep (twin (L.hLift D x) (L.jLift r x) b)) := by
  induction b using _root_.TensorProduct.inductionOn with
  | tmul a b =>
    simp only [twin_pure,map_mul,hLift,jLift,AlgHom.comp_apply,L.formal,L.localize]
    exact (D.hat_clear hs a).finite.mul (L.clear _ (r.bound b))
  | add a b ia ib => simp only [map_add]; exact ia.add ib

variable [G.Separated]

omit [O.Background] in
private theorem cancel_mord (n : I → ℕ) (X : I → Matrix B.s B.s O.F)
    (h : O.PClear X) : O.Cong n (fun i => mord p (n i) • X i) := by
  rw [Cong.iff]
  have nz (k) : (mord p k : ℚ) ≠ 0 := by exact_mod_cast (mord_pos p _).ne'
  simp_rw [← Nat.cast_smul_eq_nsmul ℚ (mord p _) (X _),
    inv_smul_smul₀ (nz _)]
  exact h

theorem bill_cong (hs : B.ScalarLaws) (d : Differential G)
    (n : I → ℕ) (x : I → Spot G s) (h : ∀ i, mord p (n i) • (x i).1 = 0) :
    O.Cong n (fun i => L.jet (d.val (mord p (n i) • r.pt (x i))) -
      O.Fm (B.act.arith (D.bill d (mord p (n i)) (x i)))) := by
  simp only [← L.localize,← L.formal,← map_sub, L.split r d _ _ (h _),map_nsmul]
  exact cancel_mord n _ ((L.clear_split r hs _).reindex x)


end Match

variable [G.IsSplitSemiAV] [G.Separated] {a : Shape}
    (M : OneMotive G a) {B : PathBand O M.shape}

/-- Bounded error in the division formula (on any family
of lifted endpoints). -/
def DivisionBound (l : Module.Dual ℚ G.Lie) (col : M.shape → GJet p 2) : Prop :=
  ∀ {s} {D : Stage G s} (r : Reading p D)
    {I : Type} (n : I → ℕ) (lam : I → M.shape → ℤ)
    (x : I → Spot G s),
    (∀ i, (x i).1 = M.endpoint (mord p (n i)) (lam i)) →
    ∃ C, ∀ i,
      ‖(mord p (n i) : ℚ)⁻¹ •
        ((∑ j, lam i j • col j) + (diffLog l).val (mord p (n i) • r.pt (x i)))‖ ≤ C

variable {M} {l : Module.Dual ℚ G.Lie} {col : M.shape → GJet p 2}
variable (L : Match B) [O.Background]

private theorem Match.charge (hs : B.ScalarLaws) (h : M.points = 0)
    (hb : DivisionBound M l col)
    (D : Stage G s) (n : I → ℕ) (lam : I → M.shape → ℤ)
    (x : I → Spot G s) (hx : ∀ i, (x i).1 = M.endpoint (mord p (n i)) (lam i)) :
    O.Cong n (fun i => (∑ j, lam i j • L.jet (col j)) +
      O.Fm (B.act.arith (D.bill (diffLog l) (mord p (n i)) (x i)))) := by
  obtain ⟨r⟩ := D.reading p
  have h₁ := L.bill_cong r hs (diffLog l) n x (fun i => by
    rw [hx,M.smul_endpoint (mord_pos ..).ne',h,LinearMap.zero_apply,map_zero])
  have h₂ := L.clear _ (hb r n lam x hx)
  simp only [map_smul,map_add,map_sum,map_zsmul] at h₂
  simpa only [sub_sub_eq_add_sub, add_right_comm _ _ (O.Fm _),add_sub_cancel_right] using (Cong.iff.mpr h₂).sub h₁

theorem thick_correct [O.Complete] (hs : B.ScalarLaws) {e} (he : B.Separates e)
    (hc : B.CheapPsi) (h : M.points = 0)
    (hb : DivisionBound M l col) :
    B.Correct M.labelRules B.support (fun j => L.jet (col j)) (B.row (q M l)) := by
  obtain ⟨D⟩ := exists_stage G (Set.finite_singleton 0)
  apply correct_thick hs hc
  intro I n P v d k hp
  obtain ⟨S⟩ := stops M hp (Set.mem_singleton 0) (by simp [h])
  refine ⟨S.weights D l, S.weights_echo D hp hs he h l, S.weights_clear D hs rfl h l, ?_⟩
  let nn (r : Pairs P) := n r.1.1
  have h₁ := L.charge hs h hb D nn _ _ (fun r => S.a_eq r.1.1 r.1.2)
  have h₂ := L.charge hs h hb D nn _ _ (fun r => S.b_eq r.1.1 r.2)
  have h₃ := Match.cancel_mord (B := B) nn _ (D.pair_clear hs (fun r : Pairs P => S.a r.1.1 r.1.2)
    (fun r => S.b r.1.1 r.2) (D.Q (diffLog l))).finite
  simp only [unc,Stops.weights,Stage.z,map_sub,map_nsmul,label,Chunk.lam,Pi.sub_apply,
    sub_smul, Finset.sum_sub_distrib]
  convert (h₂.sub h₁).sub h₃ using 1
  funext r
  dsimp only [nn]
  abel


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Disp
