module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor.Bears
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.KeepsMacro
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Chamber.MistAccessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Header.HeaderRead
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardTraceBoth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Step.FiStep

/-!
# Reading a coefficient through column comparison

Pointwise scalar comparison at a leg, reading it in a chamber,
and transferring scalars through any header.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

/-! ## Pointwise -/

namespace BSD.P5.Libra

open Common Hodge P3 P4 Disk Vapor

variable {p : Nat.Primes} {a b : ℝ} {τ : ℕ} {I J : Type} {x y : Wrd I}

private lemma map_scale {R S F : Type} [CommRing R] [CommRing S]
    [FunLike F R S] [RingHomClass F R S] (f : F) (c : R) (M : Matrix I J R) :
    (c • M).map f = f c • M.map f := Matrix.ext fun _ _ => map_mul f _ _

-- Compare `P4.Vapor.Bears.map` (an equivariant coefficient map).
-- Keep both actions instead of cancelling.
private lemma panel_scale (q : Phase p) (i : ℤ)
    (v : Matrix y.ι x.ι ℤ) (T : Matrix y.ι x.ι (Brume p)) (h : Brume.Dew p x y v T) :
    ((T.map (Brume.eval q)).map (legPlus p i)).map (incPlus p) =
      (panel y q i).inv *
        (y.coeff.act p q.rep.g⁻¹ * v.castInt ℤ_[p] * x.coeff.act p q.rep.g).map
          (algebraMap _ (BDR p)) * (panel x q i).val := by
  convert_to ((T.map (Brume.eval q)).map (Mer.of p)).map (Mer.eval p i) = _
  · exact Matrix.ext fun _ _ => (Mer.eval_of ..).symm
  have k (M : Matrix y.ι x.ι ℤ_[p]) :
      (M.map (algebraMap _ _)).map (Mer.eval p i) = M.map (algebraMap _ _) :=
    Matrix.ext fun _ _ => Mer.eval_algebraMap ..
  rw [h, WW.atlas_transition, Matrix.map_mul, Matrix.map_mul, k]
  rfl

lemma scalar_compare
    {D : Matrix x.ι J (BDR p)} {X : Matrix x.ι J (Vapor p a b τ)}
    {E : Matrix y.ι J (BDR p)} {Y : Matrix y.ι J (Vapor p a b τ)}
    (hD : Bears x D X) (hE : Bears y E Y)
    {v : Matrix y.ι x.ι ℤ} {T : Matrix y.ι x.ι (Brume p)} (h : Brume.Dew p x y v T)
    (z : GJet p τ) (Z : GalAbs ℚ → BDRPlus p)
    (hz : ∀ g, z g = algebraMap _ _ (Z g))
    (c : ∀ g, (y.coeff.act p g⁻¹ * v.castInt ℤ_[p] * x.coeff.act p g).map
        (algebraMap _ (BDR p)) * D = incPlus p (Z g) • E) :
    T.map (Vapor.of p a b τ) * X = ofG p a b τ z • Y := by
  refine Vapor.matrix_ext fun q i hi => ?_
  obtain ⟨d, d₁, d₂⟩ := hD q i hi
  obtain ⟨e, e₁, e₂⟩ := hE q i hi
  have k : (T.map (Brume.eval q)).map (legPlus p i) * d = Z q.rep.g • e := by
    apply Matrix.map_injective (BDRPlus.inj p)
    dsimp only
    rw [Matrix.map_mul, panel_scale q i v T h, d₁, Matrix.mul_assoc, MIso.val_inv_mul,
      Matrix.mul_assoc, c, Matrix.mul_smul, map_scale, e₁]
  rw [Matrix.map_mul, map_scale, eval_ofG, hz, ← d₂, ← e₂, ← map_scale, ← k, Matrix.map_mul]
  congr 1
  exact Matrix.ext fun _ _ => Vapor.eval_of ..

end BSD.P5.Libra

/-! ## Chamber -/

namespace BSD.P5.Libra

open Common Hodge P2 P4 WX Vapor SharedCat
open scoped ObjLinear

variable {C : Context} {W : WX C} {ps : List (Cut W.T)} {x : W.I} {a b : ℝ} {τ : ℕ}
  (h : W.Chamber ps x a b τ)

include h in
lemma solid_drop (X : Primary) : (W.shelf ps (W.voice X x b)).Solid :=
  h.toHolster.solid (W.voice_ok X x b h.toHolster.light)

variable (X Y : Primary) (p : Nat.Primes)
  (v : Matrix Y.obj.ι X.obj.ι ℤ)
  (w : W.ZeroKeys (fun _ => (WAtom.coeff (.ins (.plus X) x b) (.ins (.plus Y) x b) v).op))
  (f : W.stageF p ps (W.voice X x b) ⟶ W.stageF p ps (W.voice Y x b))
  (hf : (solid_drop h X).TraceF (solid_drop h Y) f (w.tip ps p))

include hf

open Leg.Card in
private lemma reads_drop
    (T : Matrix Y.obj.ι X.obj.ι (Brume p))
    (ht : Brume.Dew p (.ins (.plus X) x b) (.ins (.plus Y) x b) v T) :
    Reads (h.action p .solo) (h.pos p .solo X b) (h.pos p .solo Y b)
      f (T.map (Vapor.of p a b τ)) := by
  refine h.reads_solo p hf fun i n => ?_
  let s := probe% W p i n
  exact (s.sense.dyed_dew (by simp) (by simp) ht).coeff _ ((w s).avail.ready _)

-- See `P4.WX.Chamber.geo_drizzle` for the analogous
-- step with a geometric map.
lemma drip {lo mid hi : ℤ}
    (hx : X.obj.DRWeights lo mid) (hy : Y.obj.DRWeights mid hi)
    (d : X.dR p) (e : Y.dR p) (z : GJet p τ) (Z : GalAbs ℚ → BDRPlus p)
    (hz : ∀ g, z g = algebraMap _ _ (Z g))
    (c : ∀ g, (Y.obj.act p g⁻¹ * v.castInt ℤ_[p] * X.obj.act p g).map (algebraMap _ (BDR p)) *
        X.periodCol d = algebraMap _ (BDR p) (Z g) • Y.periodCol e) :
    (h.ward.jet X p).col d ≫ f =
      (h.mist p z).coeHom ≫ (h.ward.jet Y p).col e := by
  have dew : Brume.Dew p (.ins (.plus X) x b) (.ins (.plus Y) x b) v _ :=
    Brume.Dew.wash_of_keeps (Keeps.weights p
      (.atom (.plus X) ()) (.atom (.plus Y) ()) x b hx hy v) x (by simp) (by simp)
  rw [h.mist_eq]
  have l := (h.ward.reads_col h p .solo X d).comp (reads_drop h X Y p v w f hf _ dew)
  refine l.eq ((h.reads_drizzle p z).comp (h.ward.reads_col h p .solo Y e)) ?_
  rw [Matrix.mul_smul, Matrix.mul_one]
  exact scalar_compare (Bears.single X le_rfl d x) (Bears.single Y le_rfl e x) dew z Z hz c

end BSD.P5.Libra

/-! ## Header -/

namespace BSD.P4.WX

open CategoryTheory P2 SharedCat Log Common Hodge

variable {C : Context} {W : WX C}
variable {ps : List (Cut W.T)} {x : W.I} {a b : ℝ} {τ : ℕ}

-- Adapting the step argument of `P4.WX.Ward.step_neg`
-- to the mist traces there.
private lemma follows (h : W.Chamber ps x a b τ)
    (p : Nat.Primes) (z : GJet p τ)
    {U : WX C} (s : W.Step U) {rs}
    (k : U.Chamber rs (s.e x) a b τ) (m : (ps.map s.tm.cut).Perm rs) :
    let t := s.slotTxnG (h.orderly.blank W.one_ok (.towerPlus _ p))
      (k.orderly.blank U.one_ok _) ⟨rfl, m⟩
    t.NatRel t (h.mist p z).coeHom (k.mist p z).coeHom := by
  obtain ⟨n, u, hu⟩ := Vapor.clear (Vapor.ofG p a b τ z)
  have d : Vapor.ofG p a b τ (p.val ^ n • z) = Vapor.of p a b τ u := by
    rw [map_nsmul, nsmul_eq_mul, Nat.cast_pow, hu]
  have th := h.trace_mist p _ _ d
  have tk := k.trace_mist p _ _ d
  rw [map_nsmul] at th tk
  refine s.of_traceF ⟨rfl, m⟩ ⟨rfl, m⟩ (pow_ne_zero n p.2.ne_zero) th tk fun i r => ?_
  let t := probe% U p i r
  have S := h.toHolster.solid W.one_ok
  have T := k.toHolster.solid U.one_ok
  have D := s.descends_probe S T ⟨rfl, m⟩ t
  exact (s.probe t).sense.tints_grow s.e (s.probe_sub t) (S.regSense _) D D
    (T.regSense _) (S.regSense _) (T.regSense _) (h.moored _) (k.moored _) .brume .brume

variable (H : W.Header) (p : Nat.Primes)

lemma Header.bead_jet (i : W.α) (z : GJet p τ) :
    ((H.bead i).jet p τ z).coeHom = (H.eval p i).map
      (H.record (H.G p) (H.S τ) (H.S τ) (H.mist p τ z)) := by
  rw [Bead.jet_eq]
  exact congrArg (H.eval p i).map (H.step_record (H.G p) (H.S τ) (H.S τ)
    (follows (H.head.chamber τ) p z H.step (H.chamber τ) (H.matches_key (H.S τ)).ps))

end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
