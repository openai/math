module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Wavelength
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# Families: matching through a depth bounds the leg error

Application of Telegraph in the setting of Wavelength, by going
to unary windows.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory Log P3.Vol P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth DSeq Shore Read WX.Radio

variable {C : Context} (B : Bead C)

abbrev songFee := B.toSpec.beamCost C

lemma songFee_pos : 0 < B.songFee := B.toSpec.beamCost_pos _

variable {I : Type} {u v : I → ℝ} {k : I → ℤ}

abbrev radio (v : I → ℝ) : WX C where
  α := I
  I := Unit
  b := .basic v
  B _ := (hub C).B B.x
  allows _ := (hub C).allows B.x

abbrev set (d : ExpLin v fun i => k i) : (B.radio v).Device where
  light := Budget.light_basic _
  one := Nat.card_unique
  x := ()
  s := B.toSpec
  k := ⟨_, d.mono (B.radio v).b.v_lin⟩

abbrev channel (d : ExpLin v fun i => k i)
    {X : Wide (Place ℚ) (Raw C.R.A)} (p : I → Page X) (m : PoleCtrl v fun i => (p i).a) :
    (B.radio v).Airwave where
  toDevice := B.set d
  a := ⟨_, m.mono (B.radio v).b.v_lin⟩
  nonneg i := (p i).nonneg
  sky := by ext i; exact (p i).sky

open Filter
variable {B}

/-- In a boosted window, reception at any paid duration using a
common evaluation map. -/
def Broadcast (u : I → ℝ) (g : I → B.Gram) : Prop :=
  ∀ᶠ v in boost u,
    ∀ {k : I → ℤ} (d : ExpLin v fun i => k i)
      {N} (_ : (B.radio v).Radiant N)
      {τ f}, (B.set d).Voucher N τ f →
        Predicts (B.radio v) N (echo f) (fun i => (g i).message (k i))
          (fun i => (g i).receive τ)

lemma scalarBroadcast {p : I → B.PageS}
    (m : SmallPole Place.sizeR u fun i => (p i).a) :
    Broadcast u (fun i => B.scalarGram (p i)) := by
  filter_upwards [m.boost] with v mv k d N r τ f z
  exact (B.channel d p mv).predicts (fun i => (p i).high) z

lemma letterBroadcast (Y : Primary) (j : Y.obj.ι) {c} (e : B.hi ≤ c)
    (p : B.PageY Y c) (u : I → ℝ) :
    Broadcast u (fun _ => B.letterGram Y j e p) := by
  apply Eventually.of_forall
  intro v k d N r τ f z
  let t : (B.radio v).Transmitter := {
    B.channel d (fun _ => p) (.const ..) with
    Y := Y
    q := fun _ => c
    lin := .const ..
    under := fun _ => e }
  exact t.predicts (fun _ => p.high) j r z

lemma Broadcast.compare {g g' : I → B.Gram} (b : Broadcast u g) (b' : Broadcast u g')
    (τ : ℕ) {Z : I → Ban ℝ C.R.sat} {e : ∀ i, Z i ⟶ (g i).floor}
    {e' : ∀ i, Z i ⟶ (g' i).floor}
    (h : (weightSys _).Good u (fun _ => ()) (fun _ => 0) e)
    (h' : (weightSys _).Good u (fun _ => ()) (fun _ => 0) e')
    {n : I → ℤ} (mn : Moderate u fun i => n i)
    (m : ∀ i, Through (n i) (pre (e i) (g i).lines) (pre (e' i) (g' i).lines)) :
    (weightSys _).Good u (fun _ => ()) (fun i => decay 0 B.songFee (n i))
      (fun i => e i ≫ (g i).receive τ - e' i ≫ (g' i).receive τ) := by
  let k i := max (n i) 0
  have mk : Moderate u fun i => k i := mn.int_max (.const ..)
  obtain ⟨v, mv, l, d, b, b'⟩ := ((boost_poly u).and ((boost_lin u).and
    (mk.boost.and (Eventually.and b b')))).exists
  let N i := (k i : ℝ) / B.songFee
  have r : (B.radio v).Radiant N := by
    refine ⟨Budget.light_basic _, fun i => div_nonneg
      (Int.cast_nonneg (le_max_right ..)) B.songFee_pos.le, ?_⟩
    simp only [N, div_eq_mul_inv]
    exact (d.mono (B.radio v).b.v_lin).mul (.const ..)
  have long i : B.songFee * N i ≤ k i := (mul_div_cancel₀ _ B.songFee_pos.ne').le
  obtain ⟨f, z⟩ := (B.set d).available r long τ
  have t := ((b d r z).along (h.weight.mono l.poly)).compare
    ((b' d r z).along (h'.weight.mono l.poly)) (fun i => Gram.matched (m i))
  have de : (fun i => decay 0 B.songFee (n i)) = -N := by
    ext; simp [N, k, decay, neg_div]
  rw [de]
  exact of_weight (t.mono mv)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
