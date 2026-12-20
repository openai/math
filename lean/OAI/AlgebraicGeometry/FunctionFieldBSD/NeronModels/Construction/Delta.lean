module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Function
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Sample

/-! Nonvanishing of the evaluation determinant on the power. -/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

variable {B : Base} {X : SFT B.X} [IsIntegral X.X] [Smooth X.π] {n : ℕ}
variable [IsIntegral (X.power n).X]

open SFT

private lemma generic_reads (X : SFT B.X) [IsIntegral X.X] [Smooth X.π]
    (n : ℕ) [IsIntegral (X.power n).X] :
    ∃ φ : Fin n → Fr X →+* Fr (X.power n), Reads (gPt _) (z := genericPoint X.X) φ := by
  apply exists_reads
  intro i
  rw [loc_pt, loc_gPt, generic_flat]

omit [Smooth X.π] [IsIntegral X.X] in
private lemma reads_gPt {z : X.X} {a : (X.power n).X}
    {f : Fin n → X.X.Os z →+* (X.power n).X.Os a}
    (v : Reads (osPt a) f) :
    Reads (gPt _) (fun i => (toFr a).comp (f i)) := by
  rw [show gPt (X.power n) = mv _ (toFr_base a) (osPt a) from
    (Subtype.ext (toFr_val a)).symm]
  exact v.map _ (toFr_base a)

private lemma generic_delta {φ : Fin n → Fr X →+* Fr (X.power n)}
    (r : Reads (gPt _) (z := genericPoint X.X) φ)
    (w : Fin n → Fr X) (lin : LinearIndependent B.K w) : delta φ w ≠ 0 := by
  obtain ⟨T,_,_,c,f,d,p⟩ := exists_delta lin
  let s := B.η.map c
  have hf (i) : (gBase X).map (f i) = s := by
    rw [← eta_Fr, Scheme.pt.map_map,p]
  obtain ⟨x,u⟩ := reads_make (z := genericPoint X.X) (φ := f) (s := s) hf
  have tz : FibTop X.π (genericPoint X.X) := fun _ e _ =>
    (Specializes.antisymm e (genericPoint_specializes _)).eq
  have e : s.support = X.π (genericPoint X.X) := by
    rw [generic_flat]
    exact horiz_iff_support.mp ((horiz_eta B).map c)
  obtain ⟨g,v,p⟩ := u.stalk tz e rfl
  have ng : delta g w ≠ 0 := fun e0 => d ((p w).symm.trans (by rw [e0,map_zero]))
  have ng' := (map_ne_zero_iff _ (toFr_injective (loc x))).mpr ng
  have hm := map_delta g w (toFr (loc x))
  have he := congrArg (fun ψ => delta ψ w) ((reads_gPt v).unique r)
  exact fun h => ng' (hm.trans (he.trans h))

lemma exists_generic_delta (w : Fin n → Fr X) (lin : LinearIndependent B.K w) :
    ∃ D : Fr (X.power n), D ≠ 0 ∧
      ∀ (z : X.X) (g : Fin n → X.X.Os z), (∀ j, toFr z (g j) = w j) →
      ∀ (a : (X.power n).X) (ψ : Fin n → X.X.Os z →+* (X.power n).X.Os a),
        Reads (osPt a) ψ → toFr a (delta ψ g) = D := by
  obtain ⟨φ,r⟩ := generic_reads X n
  refine ⟨_,generic_delta r w lin,?_⟩
  intro z g h a ψ u
  have t : Reads (gPt _) (fun i => (φ i).comp (toFr z)) := by
    intro i
    rw [← Scheme.pt.map_map,toFr_val]
    exact r i
  rw [map_delta,(reads_gPt u).unique t]
  rw [← funext h]
  rfl

def Adapted (z : X.X) (w : Fin n → Fr X) : Prop :=
  ∃ g : Fin n → X.X.Os z, (∀ i, toFr z (g i) = w i) ∧ Sample z g

open Filter

theorem eventually_adapted (w : Fin n → Fr X) (lin : LinearIndependent B.K w) :
    ∀ᶠ v : B.V in cofinite, ∀ z, X.π z = v.x → FibTop X.π z → Adapted z w := by
  obtain ⟨D,d,h⟩ := exists_generic_delta w lin
  filter_upwards [eventually_toFr (D⁻¹), eventually_all.mpr (fun i => eventually_toFr (w i))]
    with v hD hw z hz tz
  choose g hg using fun i => hw i z hz tz
  obtain ⟨a,e,t,ψ,r⟩ := top_sample tz n
  obtain ⟨y,hy⟩ := hD _ (e.trans hz) t
  refine ⟨g,hg,a,e,ψ,r,isUnit_iff_exists_inv.mpr ⟨y,?_⟩⟩
  apply toFr_injective
  rw [map_mul,h z g hg a ψ r,hy,map_one,mul_inv_cancel₀ d]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
