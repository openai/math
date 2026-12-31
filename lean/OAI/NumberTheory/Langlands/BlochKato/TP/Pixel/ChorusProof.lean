module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Leaf
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Sing
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.SealLaw

/-!
# Pixel: chorus construction

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Studio Scale Real  Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open scoped Slices
variable {I : ℕ → Type}

open Light

variable (R : Rates K) [R.Valid]

def sails (m : LieQuotient K) (A : Allowance) (q : Bells I) (n : ℕ) (i : I n) :=
  sail R m (A n) (gain n) (pier (q n i))

lemma sails_off (m : LieQuotient K) (A : Allowance) (q : Bells I) :
    ∀ᶠ n in uf.f, ∀ i, Off (pier (q n i)) (Pole.pin K (sails R m A q n i)) := by
  filter_upwards [gain_large] with n g i
  refine Off.of ⟨sail_nn R m _ (A.one_le n) (by linarith), le_rfl⟩ (sail_off R m _)

lemma sails_fee (m : LieQuotient K) (A : Allowance) (q : Bells I) :
    ∃ fee : HP I K, Draw fee (fun n i => Pole.pin K (sails R m A q n i)) ∧
      fee.IsPin ∧ ∀ {a x}, 0 ≤ a → RingsCoin q a x → fee ⊓ x = 0 := by
  have o := sails_off R m A q
  have pf : PoleFit (fun n i => Pole.pin K (sails R m A q n i)) := by
    refine .of_nonneg (o.mono fun _ h i => (h i).nonneg) ?_
    have a := A.rows (I := I)
    have b : RowQP (fun n (_ : I n) =>
        2 * (max 1 (R.price m) * (A n^2)^6 * A n * (10*gain n))) :=
      (RowQP.const 2).mul ((((RowQP.const _).mul ((a.pow _).pow _)).mul a).mul
        ((RowQP.const _).mul (.uniform gain_qp)))
    apply b.of_abs_le
    filter_upwards [o,gain_large] with n h t i
    rw [abs_of_nonneg (Pole.width_nonneg (h i).nonneg),Pole.width_pin]
    exact sail_width R m _ (A.one_le n) (by linarith)
  have d := HP.draw_mk _ pf
  refine ⟨_,d,(Studio.Slices.reel_pin d).mpr (o.mono
    (fun _ h i => ⟨(h i).nonneg,rfl⟩)), ?_⟩
  intro a x nn dx
  rw [inf_comm]
  apply ((Draw.inf dx d).eq draw_zero).mpr
  filter_upwards [(draw_zero.le (draw a)).mp nn,o] with n h g i using
    (g i).coin_inf (h i)


lemma tower_echo {B : Type} [Fintype B] {l : LieQuotient K} {q : Bells I}
    {α : B → TimeGroup K → ℝ} (g : Soundings l q) (r : ∀ b, Letter l (α b))
    {c : HT I} {E} (t : Tower q c E) :
    ∀ᶠ m : LieQuotient K in atTop, ∀ᶠ A : Allowance in atTop,
      ∃ e : ∀ n, I n → Echo K, ∀ᶠ n in uf.f, ∀ i,
        Pod R (q n i) (reps c n i) α (blur n) (e n i) ∧
        Leaf R m n (A n) false (sails R m A q n i) (reps E n i)
          (fun b => cuffed (reps c n i) (α b)) (e n i).toComb := by
  filter_upwards [allow_fit R r t.nn t.short] with m h
  filter_upwards [h] with A h
  apply choice_array (blank K) (p := fun n i e =>
    Pod R (q n i) (reps c n i) α (blur n) e ∧
    Leaf R m n (A n) false (sails R m A q n i) (reps E n i)
      (fun b => cuffed (reps c n i) (α b)) e.toComb)
  filter_upwards [h,g.good,t.support] with n h g t i
  obtain ⟨P,p,f⟩ := h i
  have u (x) (px : 0 < P x) : InPort (q n i) (reps c n i) x :=
    t i x ((p.eqn x) ▸ px)
  exact ⟨_,f.pod R u (g i) r
    (by rw [gain_err]; exact half_le_self (blur_pos n).le),
    f.leaf _ p (Stock.sail_pays _ R (f.clear u (g i) r))⟩

theorem chorus [HaveEdgeGeometry] : ChorusAPI R where
  stage {l I q B J} _ _ {c P α} g r a t := by
    let := Fintype.ofFinite B
    obtain ⟨m,h⟩ := (eventually_all.mpr (fun k => tower_echo R g r (t k))).exists
    obtain ⟨A,h⟩ := (eventually_all.mpr h).exists
    choose e h using h
    have he := eventually_all.mpr h
    let o : Chorus I K J := ⟨fun n i k => e k n i⟩
    obtain ⟨fee,d,pin,apart⟩ := sails_fee R m A q
    have et (k) := etches_leaves (b := o.brush k)
      (α := fun j n i => cuffed (reps (c k) n i) (α j))
      (t k).nn (t k).short d ((h k).mono fun _ u i => (u i).2)
    refine ⟨o,fee,fun k => (et k).1,fun k => (et k).2,apart,?_,pin,?_,?_⟩
    · filter_upwards [he,sails_off R m A q] with n h off i k
      change Away _ (e k n i).bill
      rw [Comb.bill,(h k i).2.fee]
      exact (off i).single _
    · exact he.mono fun _ h i k => (h k i).1.chamber
    · filter_upwards [he,a,g.good] with n h a good i
      exact sing (sealLaw R) (good i) (a i) r (fun k => (h k i).1)


end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
