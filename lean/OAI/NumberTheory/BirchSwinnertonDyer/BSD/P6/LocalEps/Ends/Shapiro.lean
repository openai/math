module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ends.PermPeriods
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ends.Count
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Exp

/-!
# Shapiro frames

Transfer the Kummer count and split off the augmentation component.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ends

open Common Hodge _root_.CategoryTheory CategoryTheory Module ZWeight CRep
open scoped Site BSD.ModuleTop

variable {p : Nat.Primes} (K : Base p)

section
variable {X Y : CRep ℚ_[p] (Gp p)} [Module.Finite ℚ_[p] X] [Module.Finite ℚ_[p] Y]
  [IsModuleTopology ℚ_[p] X] [IsModuleTopology ℚ_[p] Y]

private lemma rest (d : DR (base p) X) :
    X.restH1 K.iota (bkExp (base p) X (Tangent.mk _ _ d)) =
      bkExp K _ (Tangent.mk K _ (D.resBase .dr K X d)) := by
  obtain ⟨z,e⟩ := H1.mk_surjective (bkExp (base p) X (Tangent.mk _ _ d))
  symm
  rw [← e, restH1_mk, bkExp_mk_eq_iff]
  obtain ⟨b,hb,f,r⟩ := (bkExp_mk_eq_iff d z).mp e.symm
  exact ⟨b, ⟨hb.coeff, fun _ => hb.coboundary _⟩, f, r⟩

private def expTw (d : DR (base p) X) : (X.tateTwist p 1).H1 :=
  bkExp (base p) _ (Tangent.mk _ _ (DR.twist (base p) X 1 d))

private lemma expTw_map (f : X ⟶ Y) (d : DR (base p) X) :
    expTw (D.map .dr (base p) f d) = (f.tateTwist p 1).H1 (expTw d) := by
  have e : DR.twist (base p) Y 1 (D.map .dr (base p) f d) =
      D.map .dr (base p) (f.tateTwist p 1) (DR.twist (base p) X 1 d) := by
    apply D.ext
    rw [D.val_map, DR.twist, DR.twist, D.val_twist, D.val_twist, D.val_map, map_smul]
  rw [expTw, expTw, e, ← bkExp_map (K := base p), Tangent.map_mk]

end

private lemma eval_tate (d : DR (base p) (P K)) :
    DR.map K (eval K ℚ_[p] 1) (D.resBase .dr K _ (DR.twist (base p) (P K) 1 d)) =
      (DR.tate K 1).symm (evalDR K d) := by
  apply D.ext
  apply Periods.ext_line
  rw [DR.map, D.val_map, Periods.map_apply, DR.tate, D.val_tate_symm]
  change (D.twist .dr (base p) (P K) 1 d).val (pr K (center K)) = _
  rw [D.val_twist, Periods.smul_apply, evalDR, algebraMap_evalD K d, smul_eq_mul, mul_comm]

private lemma shapiro_exp (d : DR (base p) (P K)) :
    shapiro K ℚ_[p] 1 (expTw d) = expLine K (evalDR K d) := by
  rw [shapiro_apply, mapH1_eq, LinearMap.comp_apply, expTw, rest, ← bkExp_map,
    Tangent.map_mk, eval_tate]
  rfl

variable {ι κ : Type}

private abbrev lat := (lattice K).tateTwist 1

private lemma shapiro_lat (x : (lat K).T.H1) :
    shapiro K ℚ_[p] 1 ((lat K).inc.H1 x) =
      (tateZ.inc K p 1).H1 (shapiro K ℤ_[p] 1 x) := by
  obtain ⟨z,rfl⟩ := H1.mk_surjective x
  rw [shapiro_apply, shapiro_apply]
  rfl

private def unif (π : Additive Kˣ) : ((P K).tateTwist p 1).H1 :=
  (shapiro K ℚ_[p] 1).symm (tateQ.kummer p K.orientation π)

private def shFrame (π : Additive Kˣ) (d : Basis ι ℚ_[p] (DR (base p) (P K))) :=
  Sum.elim (fun _ : Unit => unif K π) (expTw ∘ d)

private lemma frame_transfer (π : Additive Kˣ) (d : Basis ι ℚ_[p] (DR (base p) (P K))) :
    shFrame K π d =
      (shapiro K ℚ_[p] 1).symm.toLinearMap ∘ frame K π (d.map (evalDR K)) := by
  ext i
  cases i with
  | inl => rfl
  | inr j =>
    change expTw (d j) = (shapiro K ℚ_[p] 1).symm (expLine K ((d.map (evalDR K)) j))
    rw [Basis.map_apply, ← shapiro_exp]
    exact ((shapiro K ℚ_[p] 1).symm_apply_apply _).symm

private lemma sh_count [Fintype ι] [DecidableEq ι] (π : Additive Kˣ)
    (hπ : (LocalFld.ord K π.toMul).toAdd = 1) (d : Basis ι ℚ_[p] (DR (base p) (P K))) :
    Based p (lat K).inc.H1 (shFrame K π d) ∧
      (gram (pairDR (dot K ℚ_[p])) d).valuation -
        2 * weight p (lat K).inc.H1 (shFrame K π d) =
      K.discVal + 2 * localDeg ℚ_[p] K := by
  rw [frame_transfer, gram_dot]
  obtain ⟨hb,hw⟩ := count K π hπ (d.map (evalDR K))
  let u := (shapiro K ℚ_[p] 1).symm.toLinearMap
  have hu x : (lat K).inc.H1 ((shapiro K ℤ_[p] 1).symm x) =
      u ((tateZ.inc K p 1).H1 x) := by
    apply (shapiro K ℚ_[p] 1).injective
    rw [shapiro_lat, LinearEquiv.apply_symm_apply]
    exact ((shapiro K ℚ_[p] 1).apply_symm_apply _).symm
  have hi := hb.indep.map' u (LinearMap.ker_eq_bot.mpr (shapiro K ℚ_[p] 1).symm.injective)
  refine ⟨hb.transport _ u hu hi, ?_⟩
  rw [hb.weight_transport _ u hu hi]
  exact hw

variable (L : Base p) [NormedAlgebra K L] [IsScalarTower K L (PadicAlgCl p)]

private abbrev extend (π : Additive Kˣ) : Additive Lˣ :=
  .ofMul (Units.map (algebraMap K L).toMonoidHom π.toMul)

private lemma orient :
    (K.prolong L).toRingHom.comp K.orientation = L.orientation := by
  ext x
  apply L.clos.injective
  change L.clos (K.prolong L (K.clos.symm _)) = L.clos (L.clos.symm _)
  rw [K.clos_prolong, K.clos.apply_symm_apply, L.clos.apply_symm_apply]

private lemma pull_unif (π : Additive Kˣ) :
    ((pull ℚ_[p] (K.le L)).tateTwist p 1).H1 (unif K π) = unif L (extend K L π) := by
  apply (shapiro L ℚ_[p] 1).injective
  have h g : K.iota (GalAbs.restrict (K.prolong L) g) = L.iota g := by
    rw [K.restrict_prolong, K.iota_res]
  rw [shapiro_pull _ _ _ _ h (tateQ.restrict p (K.prolong L) 1).hom (fun _ => rfl),
    unif, unif, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact (tateQ.resH1_kummer p _ _ π).trans (by rw [orient])

variable {K L}

private lemma frame_split (hw : Wide K L) (π : Additive Kˣ)
    (d : Basis ι ℚ_[p] (DR (base p) (P K)))
    (a : Basis κ ℚ_[p] (DR (base p) (A K L)))
    (v : Basis κ ℚ_[p] ((A K L).tateTwist p 1).H1)
    (hv : IsBK (V := (A K L).tateTwist p 1) (a.map (DR.twist (base p) (A K L) 1))
      (fun _ => 1) v) :
    shFrame L (extend K L π) (hw.drSum.basis d a) ∘ Equiv.sumAssoc _ _ _ =
      Sum.elim
        (((pull ℚ_[p] (K.le L)).tateTwist p 1).H1 ∘ shFrame K π d)
        (((incl K L ℚ_[p]).tateTwist p 1).H1 ∘ v) := by
  ext ((i|i)|j)
  · exact (pull_unif K L π).symm
  · change expTw ((hw.drSum.basis d a) (.inl i)) = _
    rw [IsSum.basis_apply]
    exact expTw_map (pull ℚ_[p] (K.le L)) (d i)
  · change expTw ((hw.drSum.basis d a) (.inr j)) = ((incl K L ℚ_[p]).tateTwist p 1).H1 (v j)
    rw [IsSum.basis_apply, ← hv.pos j (by decide), Basis.map_apply]
    exact expTw_map (incl K L ℚ_[p]) (a j)

private lemma weight_split (hw : Wide K L)
    [Finite ι] [Finite κ]
    (u : ι → ((P K).tateTwist p 1).H1)
    (hu : Based p (lat K).inc.H1 u)
    (v : Basis κ ℚ_[p] ((A K L).tateTwist p 1).H1) :
    weight p (lat L).inc.H1
        (Sum.elim (((pull ℚ_[p] (K.le L)).tateTwist p 1).H1 ∘ u)
          (((incl K L ℚ_[p]).tateTwist p 1).H1 ∘ v)) =
      weight p (lat K).inc.H1 u +
      weight p ((latticeA K L).tateTwist 1).inc.H1 v := by
  have := ((latticeA K L).tateTwist 1).T.fg_H1_nonarch
  refine ((hw.split ℚ_[p]).twist (p := p) 1).H1.weight_add
    ((hw.split ℤ_[p]).twist (p := p) 1).H1 _ ?_ ?_ hu
    (based ((latticeA K L).tateTwist 1).invertsP_H1 v)
  · intro x
    obtain ⟨z,rfl⟩ := H1.mk_surjective x
    rfl
  · intro x
    obtain ⟨z,rfl⟩ := H1.mk_surjective x
    rfl

theorem Wide.aug_count (hw : Wide K L) [Fintype κ] [DecidableEq κ]
    (a : Basis κ ℚ_[p] (DR (base p) (A K L)))
    (v : Basis κ ℚ_[p] ((A K L).tateTwist p 1).H1)
    (hv : IsBK (V := (A K L).tateTwist p 1) (a.map (DR.twist (base p) (A K L) 1))
      (fun _ => 1) v) :
    (Ends.gram (pairDR (dotA K L ℚ_[p])) a).valuation -
      2 * weight p ((latticeA K L).tateTwist 1).inc.H1 v =
    L.discVal - K.discVal + 2 * ((localDeg ℚ_[p] L : ℤ) - localDeg ℚ_[p] K) := by
  let d := (finBasis ℚ_[p] K).map (evalDR K).symm
  obtain ⟨z,hz⟩ := LocalFld.ord_surjective K (.ofAdd 1)
  let π := Additive.ofMul z
  obtain ⟨hb,hK⟩ := sh_count K π (congrArg _ hz) d
  have hz' : (LocalFld.ord L (extend K L π).toMul).toAdd = 1 := by
    change (LocalFld.ord L (Units.map (algebraMap K L).toMonoidHom z)).toAdd = 1
    rw [LocalFld.ord_algebraMap, hz, hw.ram, pow_one]
    rfl
  obtain ⟨hb',hL⟩ := sh_count L _ hz' (hw.drSum.basis d a)
  rw [hw.gram, ← hb'.weight_reindex (Equiv.sumAssoc _ _ _),
    frame_split hw π d a v hv, weight_split hw _ hb v] at hL
  omega

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ends
