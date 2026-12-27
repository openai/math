module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Sketch.Pins.Locus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Visit

/-!
# Connecting points by chart lines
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


open PowerSeries

structure Line (u : Visit M i) (a : Fin g → R) : Prop where
  good : P.Good u.center
  here : P.Here u.arc
  line (j) : P.coord u.arc j = C (P.coord u.center j) + X * C (a j)

lemma exists_line {x : M.G.pt i} (hx : P.Good x) (a : Fin g → R) :
    ∃ u : Visit M i, u.center = x ∧ P.Line u a := by
  obtain ⟨y,e,h,t⟩ := Good.lift (i := C.comp i) constantCoeff (by ext; simp)
    (henselCC (σ := Unit)) hx (fun j => C (P.coord x j) + X * C (a j)) (by simp)
  exact ⟨⟨x,y,e⟩,rfl,hx,h,congrFun t⟩

variable {P} {a : Fin g → R} {u u' : Visit M i}

lemma Line.map (hu : P.Line u a)
    (f : R →+* S) (h : f.comp i = i') (s : S) :
    P.Line (u.map f h s) (fun j => s * f (a j)) := by
  refine ⟨hu.good.map f h, hu.here.map _ _,fun j => ?_⟩
  simp only [Visit.map]
  rw [← map_coord hu.here, hu.line]
  simp [map_coord hu.good.here f h]
  ring

def slide (u : Visit M i) (x : M.G.pt i) : Visit M i :=
  ⟨x + u.center, u.loc x, u.center_loc x⟩


open IsLocalRing

omit [IsLocalRing R] in
lemma arc_reduces (φ : PowerSeries R →+* S)
    (hφ : φ.comp (C.comp i) = i') (hX : φ X ∈ maximalIdeal S) (u : Visit M i) :
    M.G.map (g := (residue S).comp i') (residue S) rfl (M.G.map φ hφ u.arc) =
    M.G.map (((residue S).comp φ).comp C) (by subst i'; rfl) u.center := by
  have h : ((residue S).comp φ) X = 0 := (residue_eq_zero_iff _).mpr hX
  rw [← u.spec,GS.map_map,GS.map_map]
  apply M.G.map_congr
  refine ext_nil1 (by rw [h]; exact IsNilpotent.zero) (by simp) ?_
  rw [h]
  simp


lemma drifts_of_lines (hu : P.Line u a) (hu' : P.Line u' a)
    (π : R) (hu0 : u.center = 0)
    (hu'0 : ∀ {T : Type} [CommRing T] [IsLocalRing T]
      (f : R →+* T), f π = 0 → M.G.map (g := f.comp i) f rfl u'.center = 0)
    (ha : ∀ j, P.coord u'.center j = π * a j) :
    u.Drifts u' π := by
  intro T _ _ i' φ ψ hφ hψ hC h₁ h₂ hX
  apply P.coord_inj_at_zero (residue T)
  · rw [arc_reduces φ hφ h₁,hu0,map_zero]
  · rw [arc_reduces ψ hψ h₂]
    clear hφ
    subst i'
    apply hu'0 (((residue T).comp ψ).comp C)
    refine (residue_eq_zero_iff _).mpr ?_
    rw [hX] at h₁
    exact (Ideal.add_mem_iff_right _ h₂).mp h₁
  · ext j
    rw [← map_coord hu.here, ← map_coord hu'.here, hu.line, hu'.line,ha,hu0]
    simp [coord_zero,hC,hX]
    ring

lemma coord_dvd {w : M.G.pt i} {π : R} (hπ : residue R π = 0)
    (hw : ∀ {T : Type} [CommRing T] [IsLocalRing T]
      (f : R →+* T), f π = 0 → M.G.map (g := f.comp i) f rfl w = 0) :
    P.Good w ∧ ∀ j, π ∣ P.coord w j := by
  have hg : P.Good w := by
    rw [← good_map_iff (residue R) rfl, hw _ hπ]
    exact P.good_zero _
  refine ⟨hg, fun j => ?_⟩
  let I := Ideal.span {π}
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr fun ht =>
    (notMem_maximalIdeal.mpr (Ideal.span_singleton_eq_top.mp ht))
      ((residue_eq_zero_iff π).mp hπ)
  have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := I))
  have h : Ideal.Quotient.mk I π = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,
    map_coord hg.here (Ideal.Quotient.mk I) rfl, hw _ h, coord_zero,Pi.zero_apply]


variable {K : Type} [Field K] [NumberField K] [Places K]
    {i : O →+* K} {v : FPlace K} {hv : Fits i v} {w : M.G.pt i}

lemma good_lift (hw : M.reduction hv w = 0) :
    P.Good (M.lift hv w) := by
  rw [← good_map_iff (res v) rfl]
  change P.Good (M.reduction hv w)
  rw [hw]
  exact P.good_zero _

lemma good_of_reduction (hw : M.reduction hv w = 0) : P.Good w := by
  rw [← M.map_inc_lift hv w]
  exact (good_lift hw).map (inc v) hv.compat

lemma Line.cheap_slide {u : Visit M hv.base} {a : Fin g → ringAt v}
    (hu : P.Line u a) (hw : M.reduction hv w = 0) (π : ringAt v)
    (ha : ∀ j, P.coord (M.lift hv w) j = π * a j)
    (hc : u.center = 0 ∨ u.center = M.lift hv w) (x : M.G.pt hv.base) :
    P.Cheap w ((slide u x).map (inc v) hv.compat (inc v π)) := by
  have hl := hu.map (inc v) hv.compat (inc v π)
  have hdir : P.coord w = fun j => inc v π * inc v (a j) := funext fun j => by
    rw [← M.map_inc_lift hv w, ← map_coord (good_lift hw).here,ha,map_mul]
  rw [← hdir] at hl
  refine Or.inr ⟨v,hv,hw,_,?_,?_,hl.here,hl.line⟩
  · rcases hc with h|h <;> simp [Visit.map,h]
  · simp only [Visit.map,slide,map_add,add_sub_cancel_right]
    exact u.map_loc x (inc v) hv.compat _

lemma exists_walk_impl (P : M.Pins g) (hv : Fits i v)
    (π : ringAt v) (hπ : res v π = 0)
    (z z' : M.G.pt i) (hc : M.Congr hv π z z') :
    ∃ u u' : Visit M hv.base,
      u.center = M.lift hv z ∧
      u'.center = M.lift hv z' ∧
      P.Cheap (z'-z) (u.map (inc v) hv.compat (inc v π)) ∧
      P.Cheap (z'-z) (u'.map (inc v) hv.compat (inc v π)) ∧
      u.Drifts u' π := by
  have hw {T : Type} [CommRing T] [IsLocalRing T] (f : ringAt v →+* T) (hf : f π = 0) :
      M.G.map (g := f.comp hv.base) f rfl (M.lift hv (z'-z)) = 0 := by
    rw [map_sub,map_sub,hc f hf,sub_self]
  have hr : M.reduction hv (z'-z) = 0 := hw (res v) hπ
  obtain ⟨h,dvd⟩ := coord_dvd (P := P) hπ hw
  choose a ha using dvd
  obtain ⟨u,e,l⟩ := P.exists_line (P.good_zero hv.base) a
  obtain ⟨u',e',l'⟩ := P.exists_line h a
  refine ⟨slide u (M.lift hv z), slide u' (M.lift hv z), ?_,?_,
    l.cheap_slide hr π ha (.inl e) _, l'.cheap_slide hr π ha (.inr e') _, ?_⟩
  · simp [slide,e]
  · simp [slide,e']
  · have drift : u.Drifts u' π := drifts_of_lines l l' π e
      (by rw [e']; exact hw) (by rw [e']; exact ha)
    intro _ _ _ _
    exact drift.loc (M.lift hv z)


lemma Cheap.split {u : Visit M i} (hu : P.Cheap w u) :
    P.Good w ∧ ∃ (t : Visit M i), (t.center = 0 ∨ t.center = w) ∧
      u.arc = M.G.map C rfl (u.center - t.center) + t.arc ∧
      P.Line t (P.coord w) := by
  rcases hu with ⟨h,rfl⟩ | ⟨v,hv,hw,t,e,eq,h₁,h₂⟩
  · refine ⟨P.good_zero _, ⟨0,0,map_zero _⟩, .inl rfl, ?_, P.good_zero _,P.here_zero _,?_⟩
    · rw [h]
      simp [Visit.still]
    · simp [coord_zero]
  · have good : P.Good w := good_of_reduction hw
    refine ⟨good,t,e,eq,?_,h₁,h₂⟩
    rcases e with e|e <;> rw [e]
    · exact P.good_zero _
    · exact good

end Sketch.Pins
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
