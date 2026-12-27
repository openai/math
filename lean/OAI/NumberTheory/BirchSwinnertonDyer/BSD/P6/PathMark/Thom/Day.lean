module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang.Column
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Lower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Fuse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Rail

/-!
# Cell cohomology
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
open Common Plate M

open CategoryTheory Character Mesh Cord

variable {X Y : Obj} {r : ℕ}

/-- Pure Tate-class generators at half-degree. -/
def Light (X : Obj) : Prop :=
  ∀ ⦃n x⦄, X.BQ.Deg n x → ∃ f : M X point, f.Pure n (n/2) ∧ f.eval = x

lemma Light.roof (h : Light X) (b : Balcony X Y r) : Light Y := by
  intro n x d
  choose f p e using fun i => h ((b.pure_β i).pull_deg d)
  refine ⟨∑ i, b.pick i ≫ᵐ f i, ?_, ?_⟩
  · exact Deg.sum (fun i _ => ((b.pure_pick i).comp (p i)).rez (by ext <;> dsimp <;> omega))
  · simp only [eval_sum, eval_comp,e]
    exact b.pb.pull_sum_incl x

lemma photon {n w} {f : M X point} (p : f.Pure n w) :
    ∃ g, (tate meshQ (-w)).HomQ (X.cordNQ n) g ∧ (g (1:ℚ)).val = f.eval := by
  have j := ((p.evalPiece_fixed n).hom.twist (-w))
  have j' := ((over_twist_zero _).comp (over_twist_twist (X.cordNQ n) w (-w) 0 (by omega))).comp j
  refine ⟨LinearMap.toSpanSingleton ℚ _ (f.evalPiece n), j', ?_⟩
  change ((1 : ℚ) • f.evalPiece n).val = _
  rw [one_smul,p.evalPiece_val]

lemma Light.dim (h : Light X) {n w : ℤ} (l : n < 2*w) : NoRay (X.cordNQ n) () w := by
  refine NoRay.of_single_color (show n/2 ≠ w by omega) fun x => ?_
  obtain ⟨_,p,e⟩ := h x.2
  obtain ⟨g,s,b⟩ := photon p
  exact ⟨_,s,Subtype.ext (b.trans e)⟩

variable (k r : ℕ)

lemma whiteB : Light (Dia.of (B0 k)) := by
  intro n x d
  by_cases e : x = 0
  · exact ⟨0,.zero,eval_zero.trans e.symm⟩
  obtain ⟨i,h,rfl⟩ := Space.sparse d e
  have p := Space.pure_slice (k+1) i
  obtain ⟨c,rfl⟩ := Space.thin p.eval_deg (Space.eval_slice_ne h) d
  rw [show 2*(i:ℤ)/2 = i by omega]
  exact ⟨_,p.smul c,eval_smul ..⟩

lemma whiteH : Light (Dia.of (H0 k r)) :=
  (whiteB k).roof (Hang.balcony (Hang.trivialRank_ok _ _))

lemma whiteQ : Light (Dia.of (Q0 k r)) :=
  (whiteB k).roof (Hang.balcony ((Hang.trivialRank_ok _ _).prod (VB.ps_rank _)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
