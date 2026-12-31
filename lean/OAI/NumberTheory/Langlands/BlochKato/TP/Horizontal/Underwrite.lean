module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Stadium
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Tariff
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Floorplan.Settle

/-!
# Core proof of the horizontal defect
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio Scale Y Fabric Pixel Filter ED Floorplan

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {J : Type} [Fintype J] {I : Batch}
    {A : Aura K} {R : Rates K} (h : A.StageLights R) (Q : QBatch I)

variable {d : Type} [Fintype d]

variable {s : Stadium A R d}
    {S : Finset (Place ℚ)} {x y : ℕ}
    {E : Set (HD I K)} (ok : (A.dust I).Good E)

variable (Z : ∀ n, (s.setting n).table.Moves)
    (t : A.T.Obj (PacketsOf I (actor A)))
    {pm : J → d → GaussRat}

/-- Finite rays which must be represented (input to the move). -/
def beam (axis : ℕ) (p : d → GaussRat) (v : Place ℚ) (a : HB I) : A.Tracing I :=
  fun ω i => Z _ axis p (flash (A.T.idx ω)) v (reps a _ i) (A.T.rep t ω i)

def Points (k : ℕ) {axis : ℕ}
    (p : d → GaussRat) (n : Needle (A.dust I).X S berth axis) : Prop :=
  ∀ v a, 1 ≤ a → Presenter h Q ok (Tariff.inScale k) (n.pivot v a)
    (beam Z t axis p v a)

abbrev stickerFee (S : Finset (Place ℚ)) (x : ℕ) : HD I K :=
  mark x (sticker S)

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma sticker_nonneg : 0 ≤ stickerFee (I := I) (K := K) S x :=
  mark_nonneg.mpr (HP.stamp_nonneg _ (pow_nonneg HB.natScale_nonneg _))

variable {Z}
    {nx : Needle (A.dust I).X S berth x}
    {ny : J → Needle (A.dust I).X S berth y}
    {M : Option J → Op (A.dust I).X (A.dust I).X E (stickerFee S x)}

/-- The horizontal defect. The contract assumption asks for two
evaluations on the scan: move arbitrary presented pivot readings (any
matching pulses at critical input to stand output); and pay all low readings.
This will come from the MUL rule on the scan. -/
theorem underwrite
    (era : EraAPI K) (ne : S.Nonempty)
    (ink : ∀ n, (s.setting n).Inked)
    (usex : x ≠ s.z ∧ A.b x = 1) (usey : y ≠ s.z ∧ A.b y = 1) (xy : x ≠ y)
    {knobs : Knobs} (laws : ∀ n, (s.setting n).table.Laws knobs (Z n))
    {U} (pass : MarkerPass s.χ U pm) (i : J)
    {scan : Scanner K I J} {e} (read : scan.Scans R S e (fun j z => U z i j))
    (one : M none = (1 : Op (A.dust I).X (A.dust I).X E 0).pay sticker_nonneg)
    (k : ℕ)
    (small : ∀ᶠ ω in A.T.env, ∀ i, A.T.rep t ω i ∈ s.lamp.thin _
      (liftD k (A.T.idx ω) * (q (A.T.idx ω) : ℝ)))
    (root : Points h Q ok Z t k (pm i) nx)
    (leaf : ∀ j, Points h Q ok Z t k (pm j) (ny j))
    (contract : ∀ {G H B m}
      (a : Floorplan.Safe (K := K) (I := I) ⟨S,x,y,G,H,B,m⟩),
      Contract h Q ok scan a M (Tariff.cap J k)
        (Tariff.inScale k) (Tariff.outScale J k)) :
    Defect ok (fun j => M (some j)) nx ny := by
  obtain ⟨F,aim⟩ := read.aim era ne xy I.first
  refine aim.mono fun G aim => aim.mono fun H aim => aim.mono fun B aim => ?_
  let p : Floorplan K I := ⟨S,x,y,G,H,B,F.moment⟩
  let ed : Edition s.setting I J := ⟨p,scan,pm,i,Z,Tariff.cap J k⟩
  have lic : ed.Licensed R F U knobs :=
    ⟨fun _ => rfl, fun _ => rfl, ink, fun _ => ⟨usex,usey⟩, laws,
     fun _ => pass, aim, Tariff.cap_one J k⟩
  have ok' : ed.Passes := ⟨_,_,_,_,lic⟩
  have funds : ed.Funds (fun n => (liftD k n : ℝ)) t :=
    ⟨Tariff.lift_one k, .of_forall fun _ => le_rfl, small⟩
  exact settle (p := ed.p) (ray := ed.ray t) (nx := nx) (ny := ny)
    (contract ok'.safe) one (ok'.imprint h Q funds)
      (fun v => root v H aim.safe.A)
      (fun j v => leaf j v B aim.safe.B)

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
