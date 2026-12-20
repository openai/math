module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.SteinerBundles.Gauge
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.SteinerBundles.Triangle
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pi
public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB

/-! Realize triangular transition matrices as bundles. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Matrix

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner

variable {X : Scheme.{0}}

open ModSh

variable {n : Type} [Fintype n] [DecidableEq n]

def atMat (p : X) : Matrix n n X.Raw →+* Matrix n n (X.𝒪 p) :=
  (Pi.evalRingHom _ p).mapMatrix

abbrev Fn (X : Scheme.{0}) (n : Type) [Fintype n] : X.Mod :=
  ModSh.pi fun _ : n ↦ X.𝒪.self

def linAt : ∀ p : X, Matrix n n X.Raw →+* Module.End (X.𝒪 p) (Fn X n p) :=
  fun p ↦ Matrix.toLinAlgEquiv'.toAlgHom.toRingHom.comp (atMat p)

lemma RMat.lin {U : X.Opens} {A : Matrix n n X.Raw} (h : RMat 1 U A) :
    (Fn X n).HomRegOn (Fn X n) U (fun p ↦ linAt p A) := by
  intro p hp s rs
  refine regAt_pi_iff.mpr fun i ↦ ?_
  let v (j : n) : X.Raw := fun y ↦ s y j
  have : X.𝒪.RegAt p (∑ j, A i j * v j) := by
    apply Sheets.regAt_sum
    intro j _
    have ha : X.𝒪.RegAt p (A i j) := h i j hp
    have hs : X.𝒪.RegAt p (v j) := regAt_pi_iff.mp rs j
    exact ha.mul hs
  convert this using 1
  funext y
  rw [Finset.sum_apply]
  rfl

/-- Frame changes relative to the first chart. -/
def w (g : Fin 3 → Matrix n n X.Raw) : Fin 3 → Matrix n n X.Raw :=
  ![1, g 1 * g 2, g 2]

def coeff (A : Matrix n n X.Raw) (s : (Fn X n).Raw) : (Fn X n).Raw :=
  fun p ↦ linAt p A (s p)

namespace Cocycle

variable {U : Fin 3 → X.Opens} {g : Fin 3 → Matrix n n X.Raw} (cg : Cocycle U g)

include cg

lemma w_next (i) : w g i = g i * w g (i + 1) := by
  fin_cases i
  · exact (mul_assoc _ _ _).symm.trans cg.mul |>.symm
  · rfl
  · exact (mul_one _).symm

lemma unit (i) : IsUnit (g i) := by
  have := (IsUnit.mul_iff.mp (cg.mul.symm ▸ isUnit_one : IsUnit (g 0 * g 1 * g 2)))
  have hh := IsUnit.mul_iff.mp this.1
  fin_cases i
  · exact hh.1
  · exact hh.2
  · exact this.2

lemma unit_w (i) : IsUnit (w g i) := by
  fin_cases i
  · exact isUnit_one
  · exact (cg.unit _).mul (cg.unit _)
  · exact cg.unit _

lemma reg_iff {p} (i) (hp : p ∈ edge U i) (s : (Fn X n).Raw) :
    (Fn X n).RegAt p (coeff (w g i) s) ↔ (Fn X n).RegAt p (coeff (w g (i + 1)) s) := by
  have e : coeff (w g i) s = coeff (g i) (coeff (w g (i + 1)) s) := by
    funext y
    rw [cg.w_next i, coeff, map_mul]
    rfl
  rw [e]
  have h := (cg.reg i).lin
  exact ⟨h.reflect hp (.of_forall fun _ ↦
    ((Module.End.isUnit_iff _).mp ((cg.unit i).map _)).injective), fun a ↦ h hp a⟩

variable (hc : ∀ p, ∃ i, p ∈ U i)

def gauges : Gauges U (Fn X n) where
  cover := hc
  chart i p := LinearEquiv.ofBijective (linAt p (w g i))
    ((Module.End.isUnit_iff _).mp ((cg.unit_w i).map _))
  overlap i j s hi hj := by
    have h3 : ∀ a b : Fin 3, a=b ∨ b=a + 1 ∨ a=b + 1 := by decide
    rcases h3 i j with rfl|rfl|rfl
    · exact id
    · exact (cg.reg_iff i ⟨hi, hj⟩ s).mp
    · exact (cg.reg_iff j ⟨hj, hi⟩ s).mpr

@[implicit_reducible] def bundle : X.Mod := (cg.gauges hc).realize

lemma bundle_regAt {p i} {s : (Fn X n).Raw} (hp : p ∈ U i) :
    (cg.bundle hc).RegAt p s ↔ (Fn X n).RegAt p (coeff (w g i) s) :=
  (cg.gauges hc).regAt hp

lemma vb : (cg.bundle hc).VBOfRank (Fintype.card n) := by
  have vf : (Fn X n).VBOfRank (Fintype.card n) :=
    (X.𝒪.vbOfRank_free (Nat.card_eq_fintype_card (α:=n))).of_equiv (freePi X n)
  intro p
  obtain ⟨i, hp⟩ := hc p
  let e := (cg.gauges hc).chart i
  have h : (cg.bundle hc).HomRegOn (Fn X n) (U i) (fun y ↦ (e y).toLinearMap) :=
    fun _ hy _ r ↦ (cg.bundle_regAt hc hy).mp r
  exact (vf p).of_bijective (h.symm.homRegAt ((U i).isOpen.mem_nhds hp))
    (.of_forall fun y ↦ (e y).symm.bijective)

end Cocycle

lemma pb_bundle {Y : Scheme.{0}} {U : Fin 3 → X.Opens} {V : Fin 3 → Y.Opens}
    {g : Fin 3 → Matrix n n X.Raw} {h : Fin 3 → Matrix n n Y.Raw}
    (cg : Cocycle U g) (ch : Cocycle V h)
    (hc : ∀ p, ∃ i, p ∈ U i) (kc : ∀ p, ∃ i, p ∈ V i)
    (f : Y ⟶ X) (le : ∀ i, V i ≤ f ⁻¹ᵁ U i)
    (map : ∀ i, f.rawMap.mapMatrix (g i) = h i) :
    Nonempty (((cg.bundle hc).pb f).Equiv (ch.bundle kc)) := by
  let v : ModSh.Map f.map𝒪 (Fn X n) (Fn Y n) := Map.piMap fun _ ↦ f.map𝒪.toMod
  have mapw (i) : f.rawMap.mapMatrix (w g i) = w h i := by
    fin_cases i
    · exact map_one _
    · exact (map_mul _ _ _).trans (congrArg₂ _ (map _) (map _))
    · exact map _
  let u : ModSh.Map f.map𝒪 (cg.bundle hc) (ch.bundle kc) := ⟨v.stalk, by
    refine Sheets.map_pull_iff.mpr fun p s rs ↦ ?_
    obtain ⟨i, hp⟩ := kc p
    have rv := v.regAt (x := p) ((cg.bundle_regAt hc (le i hp)).mp rs)
    apply (ch.bundle_regAt kc hp).mpr
    rw [← mapw]
    convert rv using 1
    funext y a
    let z (j : n) : X.Os (f y) := s (f y) j
    change (∑ j, f.map𝒪 y ((w g i) a j (f y)) * f.map𝒪 y (z j)) =
      f.map𝒪 y (∑ j, (w g i) a j (f y) * z j)
    rw [map_sum]; simp⟩
  have bc : u.IsBC := fun p ↦ IsBC.pi fun _ ↦ f.map𝒪.isBC_toMod p
  exact ⟨bc.pbEquiv⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner
