module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Ultra

/-!
# Witt matrices in ultrapowers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.P4.Disk.Pairs

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type} [CommRing R] [CommRing S]
variable {C : Type} [Field C]
variable {ι J : Type} (u : Ultrafilter J)

private def interleave (M : J → Matrix ι ι (W p R)) : Matrix ι ι (W p (J → R)) :=
  Matrix.of fun i j => WittVector.mk p fun n k => (M k i j).coeff n

private abbrev ev (k : J) : W p (J → R) →+* W p R := wm (Pi.evalRingHom _ k)

private lemma at_interleave (M : J → Matrix ι ι (W p R)) (k : J) :
    (interleave M).map (ev k) = M k := rfl

private lemma ext_ev {M N : Matrix ι ι (W p (J → R))}
    (h : ∀ k, M.map (ev k) = N.map (ev k)) : M = N :=
  Matrix.ext fun i j => WittVector.ext fun n => funext fun k =>
    congrArg (fun m => (m i j).coeff n) (h k)

/-- Coefficientwise ultraproduct. -/
def pack (M : J → Matrix ι ι (W p R)) : Matrix ι ι (W p (Up u R)) :=
  Matrix.of fun i j => WittVector.mk p fun n => (fun k => (M k i j).coeff n)

private lemma pack_rewrite (M : J → Matrix ι ι (W p R)) :
    pack u M = (interleave M).map (wm (Germ.coeRingHom u.toFilter)) := rfl

omit [Fact p.Prime] [CommRing R] in
lemma pack_coeff (M : J → Matrix ι ι (W p R)) (i j : ι) (n : ℕ) :
    (pack u M i j).coeff n = (fun k => (M k i j).coeff n) := rfl

omit [Fact p.Prime] [CommRing R] in
lemma pack_congr {M N : J → Matrix ι ι (W p R)} (h : M =ᶠ[u.toFilter] N) :
    pack u M = pack u N :=
  Matrix.ext fun i j => WittVector.ext fun n => Germ.coe_eq.mpr
    (h.mono fun _ hk => congrArg (fun m => (m i j).coeff n) hk)

lemma pack_const (M : Matrix ι ι (W p R)) : pack u (fun _ => M) = M.map (wm (diag u)) := rfl

lemma pack_map (f : R →+* S) (M : J → Matrix ι ι (W p R)) :
    pack u (fun k => (M k).map (wm f)) = (pack u M).map (wm (upMap u f)) := rfl

omit [Fact p.Prime] [CommRing R] in
lemma pack_surj (M : Matrix ι ι (W p (Up u R))) :
    ∃ N : J → Matrix ι ι (W p R), pack u N = M := by
  have sur (x : Up u R) : ∃ f : J → R, (f : Up u R) = x := by
    obtain ⟨f⟩ := x; exact ⟨f,rfl⟩
  choose f hf using fun i j n => sur ((M i j).coeff n)
  exact ⟨fun k => Matrix.of fun i j => WittVector.mk p fun n => f i j n k,
    Matrix.ext fun i j => WittVector.ext fun n => hf i j n⟩

lemma pack_desc (O : ValuationSubring C) (M : J → Matrix ι ι (W p C))
    (h : ∀ᶠ k in u.toFilter, (M k).Descends (wi O)) :
    (pack u M).Descends (wi (upVal u O)) :=
  (descW ..).mpr fun i j n => (mem_up ..).mpr (h.mono fun _ hk => (descW ..).mp hk i j n)

lemma pack_mul [Fintype ι] (M N : J → Matrix ι ι (W p R)) :
    pack u (fun k => M k * N k) = pack u M * pack u N := by
  have : interleave (fun k => M k * N k) = interleave M * interleave N :=
    ext_ev fun k => by rw [Matrix.map_mul, at_interleave, at_interleave, at_interleave]
  rw [pack_rewrite, this, Matrix.map_mul]
  rfl

lemma pack_one [DecidableEq ι] : pack u (fun _ => (1 : Matrix ι ι (W p R))) = 1 := by
  rw [pack_const]
  exact Matrix.map_one _ (map_zero _) (map_one _)

variable [Fintype ι] [DecidableEq ι]

lemma pack_smul (c : W p R) (M : J → Matrix ι ι (W p R)) :
    pack u (fun k => c • M k) = wm (diag u) c • pack u M := by
  let f := wm (p := p) (diag u (R := R))
  have h : (c • (1 : Matrix ι ι (W p R))).map f = f c • 1 := by
    calc
      _ = f c • (1 : Matrix ι ι (W p R)).map f := Matrix.ext fun _ _ => map_mul f ..
      _ = _ := by rw [Matrix.map_one f (map_zero _) (map_one _)]
  have j := pack_mul u (fun _ => c • 1) M
  rw [pack_const, h] at j
  simpa only [Matrix.smul_mul, Matrix.one_mul] using j

def packIso (B : J → MIso ι ι (W p R)) : MIso ι ι (W p (Up u R)) where
  val := pack u fun k => (B k).val
  inv := pack u fun k => (B k).inv
  val_inv := by simp only [← pack_mul, MIso.val_inv, pack_one]
  inv_val := by simp only [← pack_mul, MIso.inv_val, pack_one]

lemma pack_val (B : J → MIso ι ι (W p R)) :
    (packIso u B).val = pack u fun k => (B k).val := rfl

lemma pack_inv (B : J → MIso ι ι (W p R)) :
    (packIso u B).inv = pack u fun k => (B k).inv := rfl

lemma packIso_const (B : MIso ι ι (W p R)) :
    packIso u (fun _ => B) = B.map (wm (diag u)) := rfl

lemma pack_same (O : ValuationSubring C) (A B : J → MIso ι ι (W p C))
    (h : ∀ k, (A k).SameLattice (wi O) (B k)) :
    (packIso u A).SameLattice (wi (upVal u O)) (packIso u B) := by
  apply sameW <;> rw [pack_inv, pack_val, ← pack_mul]
  · exact pack_desc _ _ _ (Eventually.of_forall fun k => (h k).val)
  · exact pack_desc _ _ _ (Eventually.of_forall fun k => (h k).symm.val)

/-- Lifting an invertible matrix: only a finite test on coefficient zero. -/
lemma packIso_surj [CharP R p] (T : MIso ι ι (W p (Up u R))) :
    ∃ S, packIso u S = T := by
  classical
  obtain ⟨M,hM⟩ := pack_surj u T.val
  obtain ⟨N,hN⟩ := pack_surj u T.inv
  have hm : pack u (fun k => M k * N k) = pack u fun _ => 1 := by
    rw [pack_mul, hM, hN, MIso.val_inv, pack_one]
  let f : W p R →+* R := WittVector.constantCoeff
  have e : ∀ᶠ k in u.toFilter, ∀ i j,
      f ((M k * N k) i j) = f ((1 : Matrix ι ι (W p R)) i j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      Germ.coe_eq.mp (congrArg (fun m => (m i j).coeff 0) hm)
  have hu : ∀ᶠ k in u.toFilter, IsUnit (M k) := by
    filter_upwards [e] with k hk
    rw [Matrix.isUnit_iff_isUnit_det, wUnit]
    change IsUnit (f _)
    rw [RingHom.map_det, ← Matrix.isUnit_iff_isUnit_det]
    refine IsUnit.of_mul_eq_one (f.mapMatrix (N k)) ?_
    rw [← map_mul]
    exact (show f.mapMatrix _ = f.mapMatrix (1 : Matrix ι ι (W p R)) from
      Matrix.ext hk).trans (map_one _)
  let S k := if h : IsUnit (M k) then MIso.ofIsUnit (M k) h else 1
  refine ⟨S, MIso.ext ((pack_congr u ?_).trans hM)⟩
  exact hu.mono fun k hk => by simp [S,hk,MIso.val_ofIsUnit]

lemma packIso_integral [CharP C p] (O : ValuationSubring C)
    (T : MIso ι ι (W p (Up u C))) (h : T.Descends (wi (upVal u O))) :
    ∃ B, packIso u B = T ∧ ∀ k, (B k).Descends (wi O) := by
  let f := upMap u (incl O)
  have descend {M : Matrix ι ι (W p (Up u C))} (d : M.Descends (wi (upVal u O))) :
      M.Descends (wm f) :=
    Matrix.Descends.of_entry fun i j => (mem_wm ..).mpr ((descW ..).mp d i j)
  have d : T.Descends (wm f) := MIso.Descends.of_injective
    (WittVector.map_injective f (upMap_inj u _ Subtype.val_injective)) (descend h.val) (descend h.inv)
  have : CharP O p := (incl O).charP Subtype.val_injective _
  obtain ⟨S,hS⟩ := packIso_surj u d.lift
  refine ⟨fun k => (S k).map (wi O), ?_, fun _ => MIso.Descends.of_map ..⟩
  exact show (packIso u S).map (wm f) = T from hS.symm ▸ d.map_lift

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs
