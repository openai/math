module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Underwrite
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.YLease
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Kit
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rectangular.Screen

/-!
# Contract and consignment for a Rotor row
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio Scale Light Y Pixel MUL Fabric ED Floorplan

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {J : Type} [Fintype J] {I : Batch}
    {A : Aura K} {R : Rates K} {h : A.StageLights R} {q : QBatch I}

section

private theorem stitch {E : Point} {X : Rectangular K E} (ok : X.OK R.catalog.pulse)
    (api : MatchAPI R)
    {x y} (xy : x ≠ y) {c : Comb K} (hc : c.OK R)
    (side : c.side = false) (D)
    (wx : c.r < (X.weight D).w x) (wy : c.r < (X.weight D).w y)
    (f : c.I → X.A)
    (mem : ∀ i, f i ∈ X.W (D - Finsupp.single x (Pole.pin K c.fee))) :
    ∃ y' ∈ X.W D, ∀ i, y' - f i ∈ grate X.W (c.F i) x y D := by
  have pay : (X.film x y).cut c.bill = Finsupp.single x (Pole.pin K c.fee) := by
    unfold Film.cut Comb.bill
    simp [side]
    rfl
  refine (api (ok.litPulse xy)).stitch (d := D) hc ⟨wx,wy⟩ f ?_
  rw [pay]
  exact mem

lemma Stadium.ink {d : Type} [Fintype d] {A : Aura K}
    (s : Stadium A R d) (h : A.StageLights R) (api : MatchAPI R) (n) :
    (s.setting n).Inked := by
  have ok := h.fixture.equipped.rect (dark n)
  obtain ⟨_,c⟩ := h.ok
  refine ⟨A.D.pos, ⟨_,c (mg n)⟩, ok.mono, ?_⟩
  intro x y xy c hc side D wx wy f mem
  exact stitch ok api xy hc side D wx wy f mem

end

section

variable {p : Floorplan K I} {e : Seam K}
    (ok : (A.dust I).Good {seam p.x p.y (HS.const I e)})
    {l : LieQuotient K}
    {s : Scanner K I J} {f : J → TimeGroup K → ℝ}

abbrev plusOne (f : J → TimeGroup K → ℝ) (j : Option J) :=
  j.elim (fun _ => 1) f

theorem sublease
    {M : Fleet (A.dust I).X} (lease : YLease h q l p.S M)
    (ticket : Envoy p.S p.x p.y (HS.const I e) p.fee)
    (scan : s.Scans R p.S e f) (letter : ∀ j, Letter l (f j))
    (a : p.Safe) (k : ℕ) :
    Contract h q ok s a (fun j => M.move (plusOne f j) p.x p.y (HS.const I e) p.fee)
      (Tariff.cap J k) (Tariff.inScale k) (Tariff.outScale J k) := by
  let row : MUL.Entry I K := ⟨s.b,p.x,p.y,HS.const I e,false,sticker p.S⟩
  have good : row.Valid R := ⟨ticket.ne,scan.etches⟩
  refine ⟨Tariff.den_out J k, ?_, ?_⟩
  · intro v y hy
    exact lease.low good ok.toOK (a.stand A v)
      (Tariff.den_out J k).one_le (Tariff.cap_one J k) (Tariff.qp J k) hy
  · intro v j t le x ray hx y hy
    obtain ⟨_,T,x₀,tr,pay⟩ := hx
    have L : Letter l (plusOne f j) := by
      cases j with
      | none => exact Letter.const l 1
      | some j => exact letter j
    have r : s.b.Reads (fun _ _ => plusOne f j) := by
      cases j with
      | none => exact s.reads_one
      | some j => exact scan.reads j
    have price : (s.tagAt j).val = s.b.sample (fun _ _ => plusOne f j) := by
      cases j with
      | none => rfl
      | some j => exact scan.sample j
    have tags : row.Exhibits (s.tagAt j) (fun _ _ => plusOne f j) :=
      ⟨r, .of_forall fun n t => congrFun (congrFun price n) t⟩
    refine lease.move good ok ticket le_rfl L (Trial.Q_le_baton J) (s.round j) tags
      le T (a.stand A v) ?_ (Tariff.den_in k) pay
    filter_upwards [hy,tr] with ω hy tr n i it
    unfold Aura.StageLights.etched
    rw [tr i]
    exact hy i it

end

open Studio.Twist Filter

variable {d : Type} [Fintype d]
    {s : Stadium A R d}
    {Z : ∀ n, (s.setting n).table.Moves}
    {t : A.T.Obj (PacketsOf I (actor A))}
    {S : Finset (Place ℚ)} {l : LieQuotient K}
    {x y : ℕ} {e : Seam K} {M : Fleet (A.dust I).X}
    {ok : (A.dust I).Good {seam x y (HS.const I e)}}
    {pm : J → d → GaussRat}

/-- Shipping a row over a qualified seam. -/
theorem consign
    (kit : Kit R) (ne : S.Nonempty)
    (usex : x ≠ s.z ∧ A.b x = 1) (usey : y ≠ s.z ∧ A.b y = 1)
    {knobs : Knobs} (laws : ∀ n, (s.setting n).table.Laws knobs (Z n))
    {p : ℕ} [Fact p.Prime] {r : Rotor K p J}
    (pass : MarkerPass s.χ r.X pm) (i : J)
    (ticket : Envoy S x y (HS.const I e) (stickerFee S x))
    (budget : Budget l (HS.const I e) false (sticker S))
    (letter : ∀ j, Letter l (fun z => r.X z i j))
    (one : M.move (fun _ => 1) x y (HS.const I e) (stickerFee S x) =
      (1 : Op (A.dust I).X (A.dust I).X _ 0).pay sticker_nonneg)
    (lease : YLease h q l S M) {k : ℕ}
    (small : ∀ᶠ ω in A.T.env, ∀ i, A.T.rep t ω i ∈ s.lamp.thin _
      (liftD k (A.T.idx ω) * (Scale.q (A.T.idx ω) : ℝ)))
    {nx : Needle (A.dust I).X S berth x}
    {ny : J → Needle (A.dust I).X S berth y}
    (root : Points h q ok Z t k (pm i) nx)
    (leaf : ∀ j, Points h q ok Z t k (pm j) (ny j)) :
    Defect ok ((M.roll r).move x y (HS.const I e) (stickerFee S x) i) nx ny := by
  obtain ⟨scan,read⟩ := Scanner.available kit.splash budget letter
  exact underwrite h q ok t kit.era ne (s.ink h kit.packet)
    usex usey ticket.ne laws pass i read one k small root leaf
    (M := fun j => M.move (plusOne (fun j z => r.X z i j) j) _ _ _ _)
    (fun a => sublease ok lease ticket read letter a k)

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
