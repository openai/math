module

public import OAI.AlgebraicGeometry.Langlands.Betti.Z.Diamond
public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Positivity
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Lens
import OAI.AlgebraicGeometry.Langlands.Betti.Pieces
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.HRTransfer

/-!
# Hodge consequences of the seal argument
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti
open EtaleTheory HTheory CategoryTheory NumberTheory.Langlands.AG Space

variable {X : Over (spec ℂ)} {d : ℕ}

/-- Analytic geometry and harmonic theory on CSP. -/
structure World : Prop where
  nice {X : Over (spec ℂ)} : SP X → Nice (An X)
  compact {X : Over (spec ℂ)} : SP X → CompactSpace (An X)
  pure {X : Over (spec ℂ)} {d : ℕ} : Square X d → Betti.PureDim (An X) d
  cusp {X : Over (spec ℂ)} {d : ℕ} : Square X d → Cusp (An X) d
  analytic : AnalyticClaim
  geometry : Forms ℂ


lemma World.square (w : World) (hx : CSP X) (hd : dim X.left = d) :
    Nonempty (Square X d) := by
  obtain ⟨d',⟨S⟩⟩ := w.geometry.square hx
  have : d' = d := by exact_mod_cast S.dim_eq.symm.trans hd
  subst d'
  exact ⟨S⟩

lemma World.output (w : World) (S : Square X d) :
    ∃ tr : Form (An X) →ₗ[ℂ] ℂ, Form.AnalyticOutput d tr := by
  have := w.nice S.spX
  have := w.compact S.spX
  have := w.pure S
  exact w.analytic (An X) d

lemma point (S : Square X d) : Nonempty (An X) :=
  ⟨(An.pointEquiv X).symm S.pt⟩

namespace Bt

lemma decomposition_pieces {ι : Type} {Y : ι → Over (spec ℂ)} {f : ∀ i, Y i ⟶ X}
    (h : Pieces f) (hY : ∀ i, Form.Decomposition (An (Y i))) : Form.Decomposition (An X) := by
  apply Form.decomposition
  intro n a
  apply Opposed.isCompl_of_pieces (theory.piecesMap f n) (pieces h n) _ _
    (fun i => (hY i n).compl a)
  · exact fun x => pieces_fil h x
  intro x
  rw [Form.mem_barF]
  refine (pieces_fil h _).trans ?_
  apply forall_congr'
  intro i
  rw [Form.mem_barF]
  unfold pull
  rw [Form.pullH_ccH]
  rfl

end Bt

namespace Z.Duality

lemma paired (du : Duality Bt.fil) (S : Square X d) : Form.Paired (An X) d := by
  obtain ⟨_,pd⟩ := du.pd S
  unfold PD at pd
  let L := LinearEquiv.ofBijective _ pd.orientation_bijective
  refine ⟨⟨L, fun {i j} e => ?_⟩, ?_⟩
  · have H : Form.topPair _ L e = ((-1 : ℤ)^(i*j)) • pd.pairing e := by
      apply LinearMap.ext; intro x
      apply LinearMap.ext; intro y
      change L ((Bt X).cup e x y) = _
      rw [GAlg.cup_comm, map_zsmul]
      rfl
    rw [H]
    rcases neg_one_pow_eq_or ℤ (i*j) with h | h
    · rw [h,one_smul]
      exact pd.perfect e
    · rw [h,neg_smul,one_smul]
      exact neg_bijective.comp (pd.perfect e)
  intro i j p q e g x hx
  apply (du.opposite S.csp S.dim_eq i p x).mpr
  rw [show d+1-p=q by omega]
  intro j' e' y hy
  have : j'=j := by omega
  subst j'
  change (Bt X).cup e' y x = 0
  rw [GAlg.cup_comm, show (Bt X).cup e x y = 0 from hx y hy,smul_zero]

lemma csp (du : Duality Bt.fil) (w : World) (hx : CSP X) :
    Form.Decomposition (An X) := by
  obtain ⟨d,⟨S⟩⟩ := w.geometry.square hx
  obtain ⟨_,h⟩ := w.output S
  have := point S
  have := w.pure S
  exact Form.decomposition_of_analytic (du.paired S) h (.inl (w.cusp S))

lemma sp (du : Duality Bt.fil) (w : World) (hx : SP X) :
    Form.Decomposition (An X) := by
  obtain ⟨C⟩ := w.geometry.components hx
  exact Bt.decomposition_pieces C.pieces (fun i => du.csp w (C.csp i))

end Z.Duality

namespace Bt
open Classical in
/-- Replacing dummy Chern map by actual classes (on SP). -/
abbrev chern (c : Z.Classes theory) : HTheory ℂ ℂ :=
  { theory with c := fun X => if h : SP X then c h else 0 }

lemma chern_c (c : Z.Classes theory) (hx : SP X) : (chern c).c X = c hx :=
  dite_eq_left hx

end Bt

namespace Z.Diamond

variable {T E : HTheory ℂ ℂ} {F : T.Filtration}
    {f : Map T Bt.theory} (Δ : Diamond F f) (w : World)

include Δ w

theorem hr : (Bt.chern (normalized f)).HR := by
  refine ⟨⟨(fun hx => (Δ.duality.sp w hx).J), ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro X Y hx hy f i x
    exact Form.Decomposition.J_pull _ _ (An.holo f) x
  · intro X hx
    exact Form.Decomposition.J_one _
  · intro X hx i j k e x y
    exact Form.Decomposition.J_cup _ _ x y
  · intro X hx l
    rw [Bt.chern_c _ hx]
    exact Form.Decomposition.J_fix_two _ (Δ.real hx l) (Δ.fil hx l)
  · rintro X hx hc d hd l ⟨n,g,hg,rfl⟩ k ho hk x hp hne
    have hs : CSP X := ⟨hx,hc⟩
    obtain ⟨ω,hω,e⟩ := Δ.fs hs g hg
    obtain ⟨S⟩ := w.square hs hd
    obtain ⟨_,t⟩ := w.output S
    have := point S
    have := w.pure S
    rw [Bt.chern_c _ hx] at hp ⊢
    exact Form.positive _ (Δ.duality.paired S) t hω _ e ho hk x hp hne

theorem transfer {η : Map E Bt.theory}
    (hn : Natural η) (h : ScaleComparison (normalized f) η) : E.HR := by
  obtain ⟨_,hc,e⟩ := h.scale
  refine (Δ.hr w).of_scaled (fun hx => η hx) (fun hx i => h.bijective hx i) hc ?_
    (fun hx hy g _ x => hn hx hy g x)
  intro X hx l
  rw [Bt.chern_c _ hx]
  exact e hx l

end Z.Diamond
end OAI.AlgebraicGeometry.Langlands.Betti
