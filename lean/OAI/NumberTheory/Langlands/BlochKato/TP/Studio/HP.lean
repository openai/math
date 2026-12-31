module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.ReelTape
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pole.Basic

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

open scoped Slices ReelTape

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

def PoleFit (f : RowSeq I (Pole K)) : Prop :=
  RowQP (fun n i => Pole.width |f n i|)

namespace PoleFit

variable {f g : RowSeq I (Pole K)}

lemma of_nonneg (h : ∀ᶠ n in uf.f, ∀ i, 0 ≤ f n i)
    (hw : RowQP fun n i => Pole.width (f n i)) : PoleFit f :=
  hw.congr (by filter_upwards [h] with _ hn i; rw [abs_of_nonneg (hn i)])

lemma width (h : PoleFit f) : RowQP fun n i => Pole.width (f n i) := by
  apply RowQP.of_abs_le h
  filter_upwards with n i
  rw [abs_le', ← map_neg]
  exact ⟨Pole.width_mono (le_abs_self _), Pole.width_mono (neg_le_abs _)⟩

lemma of_abs_le (hq : RowQP fun n i => Pole.width (g n i))
    (h : ∀ᶠ n in uf.f, ∀ i, |f n i| ≤ g n i) : PoleFit f := by
  apply hq.of_abs_le
  filter_upwards [h] with n hn i
  rw [abs_of_nonneg (Pole.width_nonneg (abs_nonneg _))]
  exact Pole.width_mono (hn i)

lemma of_two (hf : PoleFit f) (hg : PoleFit g) {r : RowSeq I (Pole K)}
    (h : ∀ᶠ n in uf.f, ∀ i, |r n i| ≤ |f n i| + |g n i|) : PoleFit r :=
  of_abs_le (g := fun n i => |f n i| + |g n i|)
    (by simp only [map_add]; exact RowQP.add hf hg) h

lemma sup (hf : PoleFit f) (hg : PoleFit g) : PoleFit (fun n i => f n i ⊔ g n i) := by
  apply of_two hf hg
  filter_upwards with n i
  have h := le_add_of_nonneg_right (a := |f n i|) (abs_nonneg (g n i))
  exact sup_le
    (sup_le ((le_abs_self _).trans h)
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))))
    ((neg_le_neg le_sup_left).trans ((neg_le_abs _).trans h))

lemma neg (hf : PoleFit f) : PoleFit (fun n i => -f n i) := by simpa [PoleFit]

lemma inf (hf : PoleFit f) (hg : PoleFit g) : PoleFit (fun n i => f n i ⊓ g n i) := by
  simpa [neg_sup] using (hf.neg.sup hg.neg).neg

end PoleFit

lemma pole_abs_smul (p : Pole K) (r : ℝ) : |r • p| = |r| • |p| := by
  ext <;> exact abs_mul _ _

variable (I K)

def poleTape : ReelTape I (Pole K) where
  ok := PoleFit
  congr hf h := RowQP.congr hf (by filter_upwards [h] with _ hn i; rw [hn])
  const p := RowQP.const _
  add hf hg := PoleFit.of_two hf hg (Eventually.of_forall fun _ _ => abs_add_le ..)
  smul hf h := by
    simp only [PoleFit, pole_abs_smul, map_smul, smul_eq_mul]
    exact h.abs.mul hf

/-- Hyper poles of QP absolute width. -/
def HP := ↥(poleTape I K).sub
  deriving AddCommGroup, Module (HB I)

variable {I K}

instance : Lattice (HP I K) :=
  Subtype.lattice
    (by rintro _ _ ⟨_,rfl,h⟩ ⟨_,rfl,k⟩; exact ⟨_,rfl,PoleFit.sup h k⟩)
    (by rintro _ _ ⟨_,rfl,h⟩ ⟨_,rfl,k⟩; exact ⟨_,rfl,PoleFit.inf h k⟩)

instance : Reel (HP I K) I (Pole K) where
  rows x := x.1
  rows_injective := Subtype.val_injective

instance : ReelAdd (HP I K) I (Pole K) := ⟨fun _ _ => rfl⟩
instance : ReelAct (HP I K) I (Pole K) := ⟨fun _ _ => rfl⟩
instance : ReelOrd (HP I K) I (Pole K) := ⟨Iff.rfl⟩
instance : ReelLat (HP I K) I (Pole K) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

instance : IsOrderedAddMonoid (HP I K) where
  add_le_add_left _ _ h _ := by ultra [h] with n h i; exact add_le_add_left (h i) _

instance : PosSMulMono (HB I) (HP I K) where
  smul_le_smul_of_nonneg_left _ hr _ _ h := by
    ultra [hr,h] with n hr h i
    exact smul_le_smul_of_nonneg_left (h i) (hr i)

lemma Draw.poleFit {x : HP I K} {f} (h : Draw x f) : PoleFit f :=
  (poleTape I K).sub_ok (by rw [← h.rows_eq]; exact x.2)

namespace HP

def mk (f : RowSeq I (Pole K)) (h : PoleFit f) : HP I K :=
  ⟨uf.cls f,f,rfl,h⟩

lemma draw_mk (f : RowSeq I (Pole K)) (h : PoleFit f) : Draw (mk f h) f := rfl

lemma fit (x : HP I K) : PoleFit (reps x) := (draw x).poleFit

def const (I) : Pole K →+ HP I K where
  toFun p := mk _ ((poleTape I K).const p)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma draw_const (p : Pole K) : Draw (const I p) (fun _ _ => p) := rfl

private def widthVal (x : HP I K) : HB I :=
  HB.mk _ x.fit.width

private lemma draw_widthVal {x : HP I K} {f} (h : Draw x f) :
    Draw (widthVal x) (fun n i => Pole.width (f n i)) :=
  (HB.draw_mk _ x.fit.width).iff.mpr <| h.eventually.mono fun n hn i => by rw [hn]

@[no_expose]
def width : HP I K →ₗ[HB I] HB I where
  toFun := widthVal
  map_add' x y := by
    apply ((draw_widthVal ((draw x).add (draw y))).eq
      ((draw_widthVal (draw x)).add (draw_widthVal (draw y)))).mpr
    simp
  map_smul' c x := by
    apply ((draw_widthVal ((draw c).smul (draw x))).eq
      ((draw c).smul (draw_widthVal (draw x)))).mpr
    simp

end HP

lemma Draw.width {x : HP I K} {f} (h : Draw x f) :
    Draw x.width (fun n i => Pole.width (f n i)) := HP.draw_widthVal h

namespace Slices

@[scoped ultra_rule] lemma reel_p {f : RowSeq I (Pole K)} (h : PoleFit f) :
    HP.mk f h = reel (HP.draw_mk f h) := rfl

@[scoped ultra_rule] lemma reel_pconst (p : Pole K) :
    HP.const I p = reel (HP.draw_const p) := rfl

@[scoped ultra_rule] lemma reel_width {x : HP I K} {f} (h : Draw x f) :
    HP.width (reel h) = reel h.width := rfl

end Slices

namespace HP

lemma width_mono : Monotone (width (I := I) (K := K)) := by
  intro x y h
  ultra [h] with n h i
  exact Pole.width_mono (h i)

@[simp] lemma width_const (p : Pole K) :
    width (const I p) = HB.const I (Pole.width p) := by
  ultra with n i; rfl

/-- Nonnegative on pin coordinate only. -/
def IsPin (x : HP I K) : Prop :=
  ∀ᶠ n in uf.f, ∀ i, 0 ≤ reps x n i ∧ (reps x n i).2 = 0

end HP

namespace Slices

@[scoped ultra_rule] lemma reel_pin {x : HP I K} {f} (h : Draw x f) :
    (reel h).IsPin ↔ ∀ᶠ n in uf.f, ∀ i, 0 ≤ f n i ∧ (f n i).2 = 0 :=
  eventually_congr (h.eventually.mono fun n hn => by simp only [reel, hn])

end Slices

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
