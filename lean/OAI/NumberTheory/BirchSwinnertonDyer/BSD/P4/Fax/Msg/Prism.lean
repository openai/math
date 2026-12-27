module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Visible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess

/-!
# Transmission at higher cutoff and projection
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory P2 P3 Common Hodge SharedCat

abbrev beacon := Primary.triv .one

abbrev lamp {I : Type} (i : I) (c : ℝ) := Wrd.ins (.plus beacon) i c

variable {I : Type} (m : Msg)

abbrev cutMatrix := (1 : Matrix m.shape m.shape ℤ)
abbrev cutOp (i : I) (c b : ℝ) :=
  coeffOp (m.word i c) (m.word i b) m.cutMatrix

abbrev ToUnit.πOp {m : Msg} (a : m.ToUnit) (i : I) (c : ℝ) :=
  coeffOp (m.word i c) (lamp i c) a.πMatrix

abbrev bulbMatrix (d : ℕ) : Matrix Shape.one Shape.one ℤ := .of fun _ _ => d
abbrev bulbOp (i : I) (c : ℝ) (d : ℕ) :=
  coeffOp 1 (lamp i c) (bulbMatrix d)


lemma cutAvail (i : I) {c b} (h : c ≤ b) : (m.cutOp i c b).Avail :=
  WOp.coeffHom_avail (A := m.A) (B := m.A) (𝟙 _) i h

lemma ToUnit.πAvail {m : Msg} (a : m.ToUnit) (i : I) (c) : (a.πOp i c).Avail :=
  WOp.coeffHom_avail (A := m.A) (B := beacon) a.projection i (c := c) le_rfl

lemma bulb_put (i : I) (c) (d) : bulbMatrix d = (lamp i c).putVec none (fun _ => (d:ℤ)) :=
  Matrix.ext fun x y => (WW.putVec_none_apply (lamp i c) (fun _ => (d:ℤ)) x y).symm

lemma bulbAvail (i : I) (c) (d) : (bulbOp i c d).Avail := by
  rw [bulbOp,bulb_put i c]
  exact WOp.primary_putVec_avail beacon i c _ none

lemma ToUnit.bulb_period {m : Msg} (a : m.ToUnit) (d : ℕ) :
    (Cris.map (base m.p) (a.projection.localV m.p) (m.period d)).val =
      Periods.pure m.p _ (fun _ => ((d : ℤ) : ℚ_[m.p])) := by
  rw [period,map_nsmul]
  change d • (Cris.map _ (a.projection.localV m.p) (m.input.period)).val = _
  rw [a.unit.period_proj]
  erw [← map_nsmul (Periods.pure m.p (Unit → ℚ_[m.p]))]
  congr 1
  funext ⟨⟩
  simp


variable [Finite I] [LinearOrder I] {R : Realization} [R.World]

section Here
open scoped _root_.Matrix
variable {m} {S : Sense R m.p I} {ps : List (Cut (STw m.p I))} {i : I}
  {s : Cut ℝ} {c b : ℝ} {d : ℕ}

/-- Use of the crystal coefficient law. -/
private lemma prism {A : Primary} (f : m.A.obj ⟶ A.obj)
    (le : c ≤ b) (h : m.Loaded s c d) (k : m.Dials S ps i s) :
    let y := Wrd.ins (.plus A) i b
    ∃ u, (A.obj.localRep m.p).Shines b (m.depth s)
      (Cris.map (base m.p) (f.localV m.p) (m.period d)) u ∧
      m.send S ps i c d ≫ readCoeff S ps _ y f.matrix =
        S.puff y none (by simp [y]) k.flood.moored (Brume.ofMist m.p ∘ u) := by
  obtain ⟨v,p⟩ := h.clear
  have e := f.isEquivariant.atPrime m.p m.p
  have a := (A.height_spec.localRep m.p).isDR
  obtain ⟨F,g⟩ := e.exists_prism (m.A.height_spec.localRep m.p) a le
  refine ⟨_,g.shines e a p,?_⟩
  rw [send_here k.flood p]
  exact S.puff_prism _ f le g none _


end Here

variable {m} {ℓ : Nat.Primes} {S : Sense R ℓ I} {ps : List (Cut (STw ℓ I))} {i : I}
  {s : Cut ℝ} {c b : ℝ} {d : ℕ}

open scoped _root_.Matrix in
lemma send_align {B} {y : FormIn B m.p} {j : y.Safe} {f}
    (a : m.input.Align y f) (le : c ≤ b)
    (h : m.Loaded s c d) (pay : (y.msg j).Paid d) (k : m.Dials S ps i s) :
    m.send S ps i c d ≫ readCoeff S ps (m.word i c) ((y.msg j).word i b) f.matrix =
      (y.msg j).send S ps i b d := by
  have t : (y.msg j).Dials S ps i s := k
  by_cases e : ℓ = m.p
  · subst ℓ
    obtain ⟨u,z,w⟩ := prism (A := B) f le h k
    rw [period,map_nsmul,a.here] at z
    exact w.trans (send_here (m := y.msg j) (d := d) t.flood z).symm
  · have g : (coeffOp (m.word i c) ((y.msg j).word i b) f.matrix).Avail :=
      WOp.coeffHom_avail (A := m.A) (B := B) f i le
    apply Visible.eq (accurate e k.listens)
      ((visible_send h.paid e k.listens c (scene_pin ..)).comp
        (Visible.coeff g (.inl rfl)))
      (visible_send pay e t.listens b (scene_pin ..))
    intro r _
    have u (i) : ((y.msg j).vi ℓ d i : ℚ_[ℓ]) = d * (f.matrix.castInt _ *ᵥ m.v ℓ) i := by
      rw [a.away ℓ e]
      exact pay.coe_vi e i
    have eq : f.matrix.castInt ℤ_[ℓ] * m.column ℓ d (r i) = (y.msg j).column ℓ d (r i) :=
      Matrix.ext fun i _ => h.paid.column_map e f u _ i
    have z : (f.matrix.castInt ℤ_[ℓ]).map (PadicInt.toZModPow S.n) =
        f.matrix.castInt _ := Matrix.ext fun _ _ => map_intCast (PadicInt.toZModPow S.n) _
    rw [← z,← Matrix.map_mul,eq]

lemma send_cut (h : m.Loaded s c d) (k : m.Dials S ps i s) (le : c ≤ b) :
    m.send S ps i c d ≫ readCoeff S ps (m.word i c) (m.word i b) m.cutMatrix =
      m.send S ps i b d := by
  have a : m.input.Align m.input (𝟙 _) := by
    constructor
    · intro ℓ _
      change ((1 : Matrix m.shape m.shape ℤ).castInt _).mulVec _ = _
      rw [Matrix.castInt_one,Matrix.one_mulVec]
    · rw [Coeff.id_localV]; rfl
  have e := send_align (m := m) (j := m.safe) a le h h.paid k
  exact e

lemma ToUnit.send_π (a : m.ToUnit) (h : m.Loaded s c d) (k : m.Dials S ps i s) :
    m.send S ps i c d ≫ readCoeff S ps (m.word i c) (lamp i c) a.πMatrix =
      readCoeff S ps 1 (lamp i c) (bulbMatrix d) := by
  by_cases e : ℓ = m.p
  · subst ℓ
    obtain ⟨u,z,w⟩ := prism (A := beacon) a.projection le_rfl h k
    refine w.trans ((S.puff_shines_eq (A := beacon) none k.flood z
      (beacon.shines_alb m.p c (fun _ => d) _ (a.bulb_period d))).trans ?_)
    rw [bulb_put i c]
    refine S.puff_alb k.flood.moored beacon _ _ (fun g => ?_) none
    exact Matrix.one_mulVec _
  · apply Visible.eq (accurate e k.listens)
      ((visible_send h.paid e k.listens c (scene_pin ..)).comp
        (Visible.coeff (a.πAvail i c) (.inl rfl)))
      (Visible.coeff (bulbAvail i c d) (.inl rfl))
    intro g _
    ext ⟨⟩ ⟨⟩
    have r : (a.πMatrix.castInt ℤ_[ℓ]).map (PadicInt.toZModPow S.n) =
        a.πMatrix.castInt _ := Matrix.ext fun _ _ => map_intCast (PadicInt.toZModPow S.n) _
    rw [← r,← Matrix.map_mul,Matrix.map_apply,h.paid.column_proj a e]
    simp [bulbMatrix]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg
