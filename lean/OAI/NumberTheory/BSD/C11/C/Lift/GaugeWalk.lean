module

public import OAI.NumberTheory.BSD.C11.C.Lift.Framed
public import OAI.NumberTheory.BSD.C11.C.Lift.TransverseRep
import OAI.NumberTheory.BSD.Cat.Form.ChartOps

/-!
# Gauges at torsion parameters

After lifting a transverse representation, extrinsic step correspondences
known integral at transverse probes show all gauges are isometries.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11.Gauge

open AG AuxGeom ShaFiniteness ShaFiniteness.Stage Function
open scoped Matrix AuxFast

variable {ι : Type} [Fintype ι]

/-- Reach all torsion parameters by steps, where each step can be written as
a walk in each of two primitive directions. -/
lemma all_steps {P : (ι × Fin 2 → Tors) → Prop} (h : P 0)
    (hs : ∀ t, P t → ∀ t' i u v r, Prim u → Prim v →
      t' = walk t (oneRow i u) r → t' = walk t (oneRow i v) r →
      ∀ j, oneRow i u j = 0 → oneRow i v j ≠ 0 → P t') :
    ∀ t, P t := by
  classical
  suffices H : ∀ t, P t → ∀ j r, P (t + Pi.single j r) by
    intro x
    have hl (s : Finset (ι × Fin 2)) : P (∑ j ∈ s, Pi.single j (x j)) := by
      induction s using Finset.induction_on with
      | empty => simpa
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj,add_comm]
        exact H _ ih _ _
    convert hl Finset.univ
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  rintro t ht ⟨i,k⟩ r
  obtain ⟨n,hn,hr⟩ := r.exists_grid
  rw [Tors.mem_grid] at hr
  let v (a : ℕ) (j : Fin 2) : ℤ := if j = k then 1 else a
  have hp (a) : Prim (v a) := by
    fin_cases k
    · exact ⟨1,0,by simp [v]⟩
    · exact ⟨0,1,by simp [v]⟩
  have eq (a : ℕ) (har : a • r = 0) :
      t + Pi.single (i,k) r = walk t (oneRow i (v a)) r := by
    funext ⟨i',k'⟩
    by_cases hi : i' = i <;> by_cases hk : k' = k <;>
      simp [walk,oneRow_apply,v,hi,hk,har]
  have hk : k.rev ≠ k := by fin_cases k <;> decide
  apply hs t ht _ i (v 0) (v n) r (hp _) (hp _) (eq _ (zero_smul ..)) (eq n hr) (i,k.rev)
  · simp [oneRow_apply,v,hk]
  · simp [oneRow_apply,v,hk,hn.ne']

variable {C : Stage} [C.Full] {P : Palette C} {R : P.Domain} {W : C.Obj}
  {G : Gauge W (ι × Fin 2)}
  {D : QChart (ι × Fin 2) R.palette} {b : R.Win W}

def SpanStep (G : Gauge W (ι × Fin 2))
    (D : Chart R.palette) (b : R.Win W) (L : Line (pow (ι × Fin 2)).sp)
    (t u : ι × Fin 2 → Tors) : Prop :=
  ∃ (f : (taut t - L).vb ⟶ᵥ (taut t).vb) (g : (taut t - L).vb ⟶ᵥ (taut u).vb)
    (e : W ≅ₒ W),
    Bijective (G.F.hom f) ∧ Bijective (G.F.hom g) ∧ D.Isom b.expr b.expr e ∧
      e.hom ∘ₒ (G.gauge t).hom ∘ₒ G.F.hom f = (G.gauge u).hom ∘ₒ G.F.hom g

omit [C.Full] in
private lemma isoSquare {U V X : C.Obj} (F : U ≅ₒ V) (K : U ≅ₒ X)
    (f : V ≅ₒ W) (g : X ≅ₒ W) (e : W ≅ₒ W)
    (eq : e.hom ∘ₒ f.hom ∘ₒ F.hom = g.hom ∘ₒ K.hom) :
    g = K.symm.trans (F.trans (f.trans e)) := by
  apply Obj.Iso.ext
  intro x
  change g.hom x = (e.hom ∘ₒ f.hom ∘ₒ F.hom) (K.symm x)
  rw [eq]
  exact congrArg g (K.apply_symm_apply x).symm

namespace SpanStep

variable {D' : Chart R.palette} {A : G.F.Rep R}
  {L : Line (pow (ι × Fin 2)).sp} {t u : ι × Fin 2 → Tors}
  (ha : A.Valid D')
  (hd : ∀ H, (D'.d (A.sec H).expr).d ⊤ ≤ (D'.d (A.sec (H-L)).expr).d ⊤)
include ha hd

omit hd in
private lemma isom_of_le {H H' : Line (pow (ι × Fin 2)).sp} (f : H.vb ⟶ᵥ H'.vb)
    (hf : Bijective (G.F.hom f))
    (hle : (D'.d (A.sec H').expr).d ⊤ ≤ (D'.d (A.sec H).expr).d ⊤) :
    D'.Isom (A.sec H).expr (A.sec H').expr ⟨_,hf⟩ := by
  apply Chart.Integral.isom_of_le _ hle
  exact ha.integral_hom f

lemma le (h : G.SpanStep D' b L t u) :
    (D'.d (A.sec (taut t)).expr).d ⊤ ≤ (D'.d (A.sec (taut u)).expr).d ⊤ := by
  obtain ⟨_,g,_,_,hg,_⟩ := h
  exact (hd (taut t)).trans ((ha.integral_hom g).top_le (e := ⟨_,hg⟩))

lemma step (h : G.SpanStep D' b L t u) (h' : G.SpanStep D' b L u t)
    (ht : D'.Isom (A.sec (taut t)).expr b.expr (G.gauge t)) :
    D'.Isom (A.sec (taut u)).expr b.expr (G.gauge u) := by
  obtain ⟨f,g,e,hf,hg,he,eq⟩ := h
  let F := Obj.Iso.mk _ hf
  let K := Obj.Iso.mk _ hg
  have hF := isom_of_le ha f hf (hd (taut t))
  have hK := isom_of_le ha g hg ((h'.le ha hd).trans (hd (taut t)))
  rewrite [isoSquare F K (G.gauge t) (G.gauge u) e eq]
  exact hK.symm.trans (hF.trans (ht.trans he))

end SpanStep

lemma qFramed_of_span {A : G.F.Rep R} (ha : TransverseRep D A)
    (hs : ∀ t i w, Prim w → ∀ z : QCol (ι × Fin 2), zᴴ * QCol.ofInt (oneRow i w) = 0 →
      ∀ r, G.SpanStep (D.probe z) b (θ (Map.row (oneRow i w))) t
        (walk t (oneRow i w) r))
    (h0 : ∀ z, (D.probe z).Isom (A.sec (taut 0)).expr b.expr (G.gauge 0)) :
    G.QFramed A b D := by
  suffices ∀ t z, (D.probe z).Isom (A.sec (taut t)).expr b.expr (G.gauge t) from
    fun z => ⟨ha.valid z,fun t => this t z⟩
  refine all_steps h0 ?_
  intro t ht t' i u v r hu hv eu ev j ju jv
  have hs' w (hw : Prim w) (ew : t' = walk t (oneRow i w) r)
      (z : QCol (ι × Fin 2)) (hz : zᴴ * QCol.ofInt (oneRow i w) = 0) :
      (D.probe z).Isom (A.sec (taut t')).expr b.expr (G.gauge t') := by
    have he := hs t i w hw z hz r
    have he' := hs t' i w hw z hz (-r)
    rw [← ew] at he
    rw [show walk t' (oneRow i w) (-r) = t by ext; simp [ew,walk]] at he'
    apply he.step (ha.valid z) _ he' (ht z)
    intro H
    apply le_of_eq
    let d (L : Line (pow (ι × Fin 2)).sp) := ((D.probe z).d (A.sec L).expr).d ⊤
    exact (congrArg d (sub_add_cancel H (θ (Map.row (oneRow i w))))).symm.trans
      (ha.transverse i w hw z hz (H - θ (Map.row (oneRow i w))))
  intro z
  constructor
  · exact QChart.TransIntegral.integral_of_second (D := D)
      (fun y hy => (hs' u hu eu y hy).hom)
      (fun y hy => (hs' v hv ev y hy).hom) j ju jv z
  · exact QChart.TransIntegral.integral_of_second (D := D)
      (fun y hy => (hs' u hu eu y hy).symm_hom)
      (fun y hy => (hs' v hv ev y hy).symm_hom) j ju jv z

end OAI.NumberTheory.BSD.C11.Gauge
