module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.ReadTable
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spread
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Transfer.PairRead
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Ball.Change.PortalIso
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Transfer.Slip

/-!
# Table reading in the Cadre pigment
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Aura.StageLights

variable {A : Aura K} {R : Rates K} (h : A.StageLights R)
include h

variable {I : ℕ → Type} {d : HD I K} {f : ∀ n, I n → Paint K}

variable (q : QBatch I) (t : A.Tableau d f)

lemma etch_flare (n : ℕ) {d} (hd : Quarto A.P A.b d) {r} (hr : 1 ≤ r)
    (x : A.D.X (dark n) d.1) :
    x.val ∈ A.dye.low (mg n) d.1 r ↔ A.glyph _ x ∈ A.flare (mg n) d r := by
  constructor
  · exact Set.mem_image_of_mem _
  · rintro ⟨y,hy,e⟩
    have m := (h.ok.choose_spec (mg n)).mem hd.high hr hy
    exact (h.glyph _).inj d.1 m x.property e ▸ hy

lemma glyph_zsmul {U} {d} (x : A.D.X U d) (z : ℤ) :
    A.glyph U (z • x.val) = z • A.glyph U x.val :=
  congrArg Subtype.val (map_zsmul ((h.glyph _).equiv d) z x)

include t

theorem slit :
    ∃ e : A.T.Obj (A.etch f) ≃ₗ[A.Z.R] A.T.Obj (A.plates f),
      (∀ x, ∀ᶠ ω in A.T.env, ∀ i, A.glyph _ (A.T.rep x ω i).val =
        (A.T.rep (e x) ω i).val) ∧
      (∀ (a : HZ) x, e (A.T.hz _ a x) = A.T.hz _ a (e x)) := by
  refine A.T.slip (V := A.etch f) (W := A.plates f)
    (fun _ x y => ∀ i, A.glyph _ (x i).val = (y i).val) ?_
  filter_upwards [t.quarto] with n g
  have kid {d} (k : Quarto A.P A.b d) :
      ∃ e : A.D.X (dark n) d.1 ≃ₗ[A.E.R] (A.canvas (mg n)).W d,
        ∀ x, A.glyph _ x.val = (e x).val := by
    obtain ⟨d,rfl⟩ := exists_rect_of_snd k.1
    exact ⟨(h.glyph _).equiv d,fun _ => rfl⟩
  exact ⟨LinearEquiv.piCongrRight (fun i => (kid (g i)).choose),
    fun x i => (kid (g i)).choose_spec (x i)⟩

def etchToPlate : A.T.Obj (A.etch f) ≃ₗ[A.Z.R] A.T.Obj (A.plates f) :=
  (h.slit t).choose

lemma etchToPlate_ambient (x) :
    ∀ᶠ ω in A.T.env, ∀ i, A.glyph _ (A.T.rep x ω i).val =
      (A.T.rep (h.etchToPlate t x) ω i).val :=
  (h.slit t).choose_spec.1 x

lemma etchRead (x) :
    A.T.PairRead (A.etching f) (A.plate f) x (h.etchToPlate t x) := by
  filter_upwards [h.etchToPlate_ambient t x, A.T.eventually t.quarto]
    with ω e g a r hr
  apply forall_congr'
  intro i
  rw [h.etch_flare _ (g i) hr]
  exact iff_of_eq (congrArg (· ∈ _) ((h.glyph_zsmul _ _).trans (congrArg (a • ·) (e i))))

lemma same_etch (hf : Sheet A.P A.b f) :
    Ball.Change ((h.gauge_etch hf).ball A.T) ((h.gauge_plate hf).ball A.T) (h.etchToPlate t) :=
  ⟨fun _ _ => (h.etchRead t _).b (h.gauge_etch hf) (h.gauge_plate hf) _, (h.slit t).choose_spec.2⟩

def readEtch : (A.ink.F I).W d ≃ₗ[A.Z.R] A.T.Obj (A.etch f) :=
  (h.readTable q t.draw).trans (h.etchToPlate t).symm

variable (x : (A.ink.F I).W d)

lemma etch_table :
    h.etchToPlate t (h.readEtch q t x) = h.readTable q t.draw x :=
  (h.etchToPlate t).apply_symm_apply _

abbrev etched (ω : A.T.Ω) : A.etch f (A.T.idx ω) :=
  A.T.rep (h.readEtch q t x) ω

lemma readEtch_table :
    ∀ᶠ ω in A.T.env, ∀ i,
      A.glyph _ (A.T.rep (h.readEtch q t x) ω i).val =
        (A.T.rep (h.readTable q t.draw x) ω i).val := by
  rw [← h.etch_table]
  exact h.etchToPlate_ambient t _

lemma readEtch_ambient :
    ∀ᶠ ω in A.T.env, ∀ i,
      A.glyph _ (A.T.rep (h.readEtch q t x) ω i).val =
        A.T.rep ((A.ink.migrate I).f x.val) ω i := by
  filter_upwards [h.readEtch_table q t x, h.readTable_ambient q t.draw x] with ω g e i
  exact (g i).trans (e i)


lemma readEtch_compat {z : A.ink.ambient I} (hx : x.val = Lens.eta _ _ z) :
    ∀ᶠ ω in A.T.env, ∀ i, A.L.ink _ (A.T.rep (h.readEtch q t x) ω i).val =
      A.T.rep z ω i := by
  filter_upwards [h.readEtch_table q t x, h.readTable_eta q t.draw x hx] with ω g e i
  exact Lens.eta_inj _ _ ((g i).trans (e i))

omit t in
lemma glyph_inj (U) {d d'} {x y} (hx : x ∈ A.D.X U d) (hy : y ∈ A.D.X U d')
    (eq : A.glyph U x = A.glyph U y) : x = y :=
  (h.glyph U).inj (d ⊔ d') (h.mono _ le_sup_left hx) (h.mono _ le_sup_right hy) eq

lemma readEtch_eq {d' f'} (t' : A.Tableau d' f') (y : (A.ink.F I).W d') :
    x.val = y.val ↔ ∀ᶠ ω in A.T.env, ∀ i,
      (A.T.rep (h.readEtch q t x) ω i).val =
        (A.T.rep (h.readEtch q t' y) ω i).val := by
  constructor
  · intro eq
    filter_upwards [h.readEtch_ambient q t x,h.readEtch_ambient q t' y] with ω g e i
    refine h.glyph_inj _ (Subtype.property _) (Subtype.property _) ?_
    rw [g,e,eq]
  · intro eq
    apply A.ink.migrate_injective I
    apply A.T.ext
    filter_upwards [h.readEtch_ambient q t x,h.readEtch_ambient q t' y,eq] with ω g e k
    funext i; rw [← g,← e,k]

end Aura.StageLights

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
