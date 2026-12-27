module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Coordinate

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Sketch.Pins.Locus

/-!
# The universal formal parametrization at the identity
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard

open BSD.Common

namespace Sketch.Pins

variable {O R S : Type} [CommRing O] [CommRing R] [CommRing S]
variable {n g : ℕ} {M : Sketch O n} (P : M.Pins g)
variable {i : O →+* R} {i' : O →+* S}
variable [IsLocalRing R] [IsLocalRing S]

open MvPowerSeries

lemma exists_delta (i : O →+* R) : ∃ y, P.IsDelta i y := by
  exact P.exists_delta_impl i

lemma coord_inj_at_zero {x y : M.G.pt i}
    (f : R →+* S) [IsLocalHom f]
    (hx : M.G.map (g := f.comp i) f rfl x = 0)
    (hy : M.G.map (g := f.comp i) f rfl y = 0)
    (hc : P.coord x = P.coord y) : x = y := by
  exact inj_zero_impl f rfl hx hy hc

def delta (i : O →+* R) : M.G.pt ((C (σ := Fin g)).comp i) :=
  (P.exists_delta i).choose

lemma isDelta_delta (i : O →+* R) : P.IsDelta i (P.delta i) := (P.exists_delta i).choose_spec

lemma delta_center (i : O →+* R) :
    M.G.map (g := i) constantCoeff (by ext; simp) (P.delta i) = 0 :=
  (P.isDelta_delta i).center

lemma delta_eq {y} (hy : P.IsDelta i y) : y = P.delta i := by
  refine P.coord_inj_at_zero constantCoeff ?_ ?_ ?_
  · exact hy.center
  · exact P.delta_center i
  · rw [hy.eqn, (P.isDelta_delta i).eqn]


lemma map_delta_zero (φ : MvPowerSeries (Fin g) R →+* S)
    (h : φ.comp (C.comp i) = i')
    (hz : M.G.map φ h (P.delta i) = 0) (j : Fin g) :
    φ (X j) = 0 := by
  rw [← (P.isDelta_delta i).eqn, map_coord (P.isDelta_delta i).here φ h, hz,
    P.coord_zero, Pi.zero_apply]

omit [IsLocalRing S] in
lemma zero_map_delta (φ : MvPowerSeries (Fin g) R →+* S)
    (h : φ.comp (C.comp i) = i') (hz : ∀ j, φ (X j) = 0) :
    M.G.map φ h (P.delta i) = 0 := by
  have h' : (φ.comp C).comp i = i' := h
  have hp : φ = (φ.comp C).comp constantCoeff := by
    refine ext_nil (I := ⊥) ⟨1,by simp⟩ (fun j => hz j) ?_ ?_
    · simp
    · simp [hz]
  rw [← map_zero (M.G.map _ h'), ← P.delta_center i, GS.map_map]
  exact M.G.map_congr hp _

lemma delta_universal (f : R →+* S) (h : f.comp i = i') (y : M.G.pt i')
    (I : Ideal S) (hI : IsNilpotent I)
    (hy : M.G.map (g := (Ideal.Quotient.mk I).comp i') (Ideal.Quotient.mk I) rfl y = 0) :
    ∃ (ev : MvPowerSeries (Fin g) R →+* S) (he : ev.comp (C.comp i) = i'),
      (∀ r, ev (C r) = f r) ∧ (∀ j, ev (X j) ∈ I) ∧ M.G.map ev he (P.delta i) = y := by

  have : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (by
    rintro rfl
    obtain ⟨j,hj⟩ := hI
    rw [←Ideal.one_eq_top] at hj
    exact one_ne_zero ((one_pow j).symm.trans hj))
  let q := Ideal.Quotient.mk I
  have : IsLocalRing (S ⧸ I) := .of_surjective' q Ideal.Quotient.mk_surjective
  have : IsLocalHom q := .of_surjective q Ideal.Quotient.mk_surjective
  have hpara (j) : P.coord y j ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_coord (P.here_of_zero y q hy) _ rfl,
      hy,P.coord_zero,Pi.zero_apply]
  obtain ⟨ev,hC,hX⟩ := exists_nilEval f _ hI hpara
  refine ⟨ev, by ext; simp [←h,hC], hC, fun j => hX j ▸ hpara j, ?_⟩
  refine P.coord_inj_at_zero q ?_ hy ?_
  · rw [GS.map_map]
    refine P.zero_map_delta _ _ fun j => ?_
    rw [RingHom.comp_apply,hX]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hpara j)
  · funext j
    rw [← map_coord (P.isDelta_delta i).here, (P.isDelta_delta i).eqn,hX]


omit [IsLocalRing R] [IsLocalRing S] in
lemma map_triangle {g : ℕ} (f : R →+* S) (h : f.comp i = i') :
    (MvPowerSeries.map (σ := Fin g) f).comp (C.comp i) = C.comp i' := by
  ext; simp [←h]

lemma map_delta (f : R →+* S) (h : f.comp i = i') :
    M.G.map (MvPowerSeries.map f) (map_triangle f h) (P.delta i) = P.delta i' := by
  refine P.delta_eq ⟨(P.isDelta_delta i).here.map _ _, ?_, ?_⟩
  · funext j
    rw [← map_coord (P.isDelta_delta i).here, (P.isDelta_delta i).eqn]
    simp
  · rw [GS.map_map]
    refine P.zero_map_delta _ _ ?_
    simp

omit [IsLocalRing R] in
lemma delta_bc (a : O →+* R) (b : R →+* S) :
    (P.bc a).delta b = P.delta (b.comp a) := by
  refine P.delta_eq (i := b.comp a) ?_
  have eh := (P.bc a).isDelta_delta b
  refine ⟨?_, ?_, eh.center⟩
  all_goals
    have he : (P.bc a).atPt ((C (σ := Fin g)).comp b) (P.bc a).first =
        P.atPt (C.comp (b.comp a)) P.first := by
      rw [atPt]
      exact P.map_atPt _ rfl _
  · have hh := eh.here
    rw [Here, he] at hh
    exact hh
  · funext j
    have hh := congrFun eh.eqn j
    rw [coord,he] at hh
    exact hh


/-- Add the universal formal parameter δ to the given point. -/
def jet (x : M.G.pt i) : M.G.pt ((C (σ := Fin g)).comp i) :=
  M.G.map C rfl x + P.delta i

lemma jet_center (x : M.G.pt i) :
    M.G.map (g := i) constantCoeff (by ext; simp) (P.jet x) = x := by
  rw [jet, map_add, P.delta_center, add_zero, GS.map_map]
  trans M.G.map (g := i) (RingHom.id R) rfl x
  · apply M.G.map_congr
    ext
    simp
  · rw [GS.map_id]

lemma map_jet (x : M.G.pt i) (f : R →+* S) (h : f.comp i = i') :
    M.G.map (MvPowerSeries.map f) (map_triangle f h) (P.jet x) =
    P.jet (M.G.map f h x) := by
  rw [jet,jet,map_add,P.map_delta f h,GS.map_map,GS.map_map]
  exact congrArg (· + P.delta i') (M.G.map_congr (by ext; simp) _)

omit [IsLocalRing R] in
lemma jet_bc (a : O →+* R) {b : R →+* S} (x : (M.bc a).G.pt b) :
    (P.bc a).jet x = P.jet (i := b.comp a) x := by
  rw [jet,delta_bc]; rfl

lemma jet_frame {x : M.G.pt i} {b : Fin n → R} (hb : M.Frame b x) :
    M.Frame (C ∘ b) (P.jet x) := by
  refine (frame_map_iff constantCoeff (i' := i) (by ext; simp)).mp ?_
  rw [P.jet_center,show constantCoeff ∘ (C (σ := Fin g)) ∘ b = b by ext;simp]
  exact hb


lemma jet_frame_nsmul {x : M.G.pt i} {k : ℕ} {b : Fin n → R} (hb : M.Frame b (k • x)) :
    M.Frame (C ∘ b) (k • P.jet x) := by
  refine (frame_map_iff constantCoeff (i' := i) (by ext; simp)).mp ?_
  rw [map_nsmul,P.jet_center,show constantCoeff ∘ (C (σ := Fin g)) ∘ b = b by ext; simp]
  exact hb

variable {s k j : ℕ}

/-- Column Taylor development in the chosen coordinates. -/
def taylor (b : Fin n → R) (w : Word n s k j) (x : M.G.pt i) :
    MvPowerSeries (Fin g) R :=
  M.column (C ∘ b) w (P.jet x)

/-- Ratio Taylor development in the chosen coordinates. -/
def lens (L b : Fin n → R) (x : M.G.pt i) :
    MvPowerSeries (Fin g) R :=
  M.ratio (C ∘ L) (C ∘ b) (P.jet x)

variable {x : M.G.pt i} {b : Fin n → R}

lemma map_taylor (hb : M.Frame b (stride s • x)) (w : Word n s k j)
    (f : R →+* S) (h : f.comp i = i') :
    (MvPowerSeries.map f) (P.taylor b w x) =
      P.taylor (f ∘ b) w (M.G.map f h x) := by
  rw [taylor,taylor,map_column (P.jet_frame_nsmul hb) _ (map_triangle f h),P.map_jet x f h]
  congr 1; ext; simp


lemma map_lens (hb : M.Frame b x) (L : Fin n → R)
    (f : R →+* S) (h : f.comp i = i') :
    (MvPowerSeries.map f) (P.lens L b x) =
      P.lens (f ∘ L) (f ∘ b) (M.G.map f h x) := by
  rw [lens,lens,map_ratio (P.jet_frame hb) _ (map_triangle f h),P.map_jet x f h]
  congr 1 <;> ext <;> simp

omit [IsLocalRing R] in
lemma taylor_bc (a : O →+* R) {b : R →+* S} (x : (M.bc a).G.pt b)
    (L : Fin n → S) (w : Word n s k j) :
    (P.bc a).taylor L w x = P.taylor (i := b.comp a) L w x := by
  rw [taylor,M.bc_column,P.jet_bc]
  rfl


/-- Vary the center infinitesimally. When y reduces to x modulo a nilpotent
ideal I, evaluate Taylor columns at an I-tuple to obtain the columns at y. -/
lemma taylor_universal (hb : M.Frame b (stride s • x))
    (f : R →+* S) (h : f.comp i = i')
    (y : M.G.pt i') (I : Ideal S) (hI : IsNilpotent I)
    (hy : M.G.map (g := (Ideal.Quotient.mk I).comp i') (Ideal.Quotient.mk I) rfl y =
      M.G.map (Ideal.Quotient.mk I) rfl (M.G.map f h x)) :
    ∃ ev : MvPowerSeries (Fin g) R →+* S,
      (∀ r, ev (C r) = f r) ∧ (∀ j, ev (X j) ∈ I) ∧
      ∀ {k j} (w : Word n s k j), ev (P.taylor b w x) = M.column (f ∘ b) w y := by
  obtain ⟨ev,he,hC,hX,hδ⟩ :=
    P.delta_universal f h (y - M.G.map f h x) I hI (by rw [map_sub,hy,sub_self])
  have hy' : M.G.map ev he (P.jet x) = y := by
    rw [jet,map_add,hδ,GS.map_map,
      M.G.map_congr (j := f) (hj := h) (RingHom.ext hC),add_sub_cancel]
  refine ⟨ev,hC,hX,fun w => ?_⟩
  rw [taylor,map_column (P.jet_frame_nsmul hb) _ he,hy']
  congr 1
  ext; apply hC

end Sketch.Pins
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
