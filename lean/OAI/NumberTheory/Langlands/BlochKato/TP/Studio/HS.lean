module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.ReelTape
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

open scoped Slices ReelTape

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K]

structure SeamFit (f : RowSeq I (Seam K)) : Prop where
  weight (j : ℕ) : RowQP (fun n i => (f n i).weight j)
  level : ∃ U : OpenNormalSubgroup K, ∀ᶠ n in uf.f, ∀ i, (f n i).Level U

lemma SeamFit.turn {f : RowSeq I (Seam K)} (hf : SeamFit f) :
    SeamFit (fun n i => turn (f n i)) where
  weight j := by simpa [Seam.turn_eq_flip] using hf.weight j
  level := by
    obtain ⟨U,h⟩ := hf.level
    exact ⟨U,h.mono fun n hn i => (hn i).flip⟩

variable (I K)

def seamTape : ReelTape I (Seam K) where
  ok := SeamFit
  congr hf h := {
    weight := fun j => (hf.weight j).congr (by filter_upwards [h] with _ hn i; rw [hn])
    level := by
      obtain ⟨U,hu⟩ := hf.level
      refine ⟨U,?_⟩
      filter_upwards [hu,h] with _ hu hn i
      rw [← hn]; exact hu i
  }
  const p := ⟨fun _ => RowQP.const _, by
    obtain ⟨U,hu⟩ := p.exists_level
    exact ⟨U,Eventually.of_forall fun _ _ => hu⟩⟩
  add hf hg := {
    weight := fun j => ((hf.weight j).add (hg.weight j)).of_abs_le (by
      filter_upwards with n i
      rw [abs_of_nonneg (Seam.weight_nonneg ..)]
      exact Seam.weight_add_le ..)
    level := by
      obtain ⟨U,h⟩ := hf.level
      obtain ⟨V,k⟩ := hg.level
      refine ⟨U ⊓ V,?_⟩
      filter_upwards [h,k] with n hn kn i
      exact ((hn i).mono inf_le_left).add ((kn i).mono inf_le_right)
  }
  smul hf h := {
    weight := fun j => (h.abs.mul (hf.weight j)).of_abs_le (by
      filter_upwards with n i
      rw [abs_of_nonneg (Seam.weight_nonneg ..)]
      exact Seam.weight_smul_le ..)
    level := by
      obtain ⟨U,k⟩ := hf.level
      exact ⟨U,k.mono fun n kn i => (kn i).smul _⟩
  }

/-- Hyper seams, of fixed-level descent and QP weight at every fixed order. -/
def HS := ↥(seamTape I K).sub
  deriving AddCommGroup, Module (HB I), PartialOrder

variable {I K}

instance : Reel (HS I K) I (Seam K) where
  rows x := x.1
  rows_injective := Subtype.val_injective

instance : ReelAdd (HS I K) I (Seam K) := ⟨fun _ _ => rfl⟩
instance : ReelAct (HS I K) I (Seam K) := ⟨fun _ _ => rfl⟩
instance : ReelOrd (HS I K) I (Seam K) := ⟨Iff.rfl⟩

instance : IsOrderedAddMonoid (HS I K) where
  add_le_add_left _ _ h _ := by ultra [h] with n h i; exact add_le_add_left (h i) _

instance : PosSMulMono (HB I) (HS I K) where
  smul_le_smul_of_nonneg_left _ hr _ _ h := by
    ultra [hr,h] with n hr h i
    exact smul_le_smul_of_nonneg_left (h i) (hr i)

lemma Draw.seamFit {x : HS I K} {f} (h : Draw x f) : SeamFit f :=
  (seamTape I K).sub_ok (by rw [← h.rows_eq]; exact x.2)

namespace HS

def mk (f : RowSeq I (Seam K)) (h : SeamFit f) : HS I K :=
  ⟨uf.cls f,f,rfl,h⟩

lemma draw_mk (f : RowSeq I (Seam K)) (h : SeamFit f) : Draw (mk f h) f := rfl

lemma fit (x : HS I K) : SeamFit (reps x) := (draw x).seamFit

def const (I) : Seam K →+ HS I K where
  toFun p := mk _ ((seamTape I K).const p)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma draw_const (p : Seam K) : Draw (const I p) (fun _ _ => p) := rfl

/-- Uniform level of descent. -/
def Level (x : HS I K) (U : OpenNormalSubgroup K) : Prop :=
  ∀ᶠ n in uf.f, ∀ i, (reps x n i).Level U

lemma exists_level (x : HS I K) : ∃ U, x.Level U := x.fit.level

/-- Order-j weight as scalar. -/
def weight (x : HS I K) (j : ℕ) : HB I :=
  HB.mk _ (x.fit.weight j)

/-- Uniform box of QP exponential radius. -/
def Short (x : HS I K) : Prop :=
  ∃ T : ℕ → ℝ, QP' (fun n => Real.exp (T n)) ∧ ∀ᶠ n in uf.f, ∀ i, (reps x n i).InBox (T n)

def Apart (x y : HS I K) : Prop :=
  ∀ᶠ n in uf.f, ∀ i, (reps x n i).Apart 1 (reps y n i)

end HS

variable {x y : HS I K} {f g : RowSeq I (Seam K)}

lemma Draw.weight (h : Draw x f) (j : ℕ) :
    Draw (x.weight j) (fun n i => (f n i).weight j) :=
  (HB.draw_mk _ (x.fit.weight j)).iff.mpr (h.eventually.mono fun n hn i => by rw [hn])

lemma Draw.short (h : Draw x f) :
    x.Short ↔ ∃ T : ℕ → ℝ, QP' (fun n => Real.exp (T n)) ∧
      ∀ᶠ n in uf.f, ∀ i, (f n i).InBox (T n) :=
  exists_congr fun _ => and_congr_right fun _ =>
    eventually_congr (h.eventually.mono fun n hn => by simp only [hn])

namespace Slices

@[scoped ultra_rule] lemma reel_s (h : SeamFit f) :
    HS.mk f h = reel (HS.draw_mk f h) := rfl

@[scoped ultra_rule] lemma reel_sconst (p : Seam K) :
    HS.const I p = reel (HS.draw_const p) := rfl

@[scoped ultra_rule] lemma reel_weight (h : Draw x f) (j : ℕ) :
    (reel h).weight j = reel (h.weight j) := rfl

@[scoped ultra_rule] lemma reel_level (h : Draw x f) (U) :
    (reel h).Level U ↔ ∀ᶠ n in uf.f, ∀ i, (f n i).Level U :=
  eventually_congr (h.eventually.mono fun n hn => by simp only [reel, hn])

@[scoped ultra_rule] lemma reel_apart (h : Draw x f) (k : Draw y g) :
    (reel h).Apart (reel k) ↔ ∀ᶠ n in uf.f, ∀ i, (f n i).Apart 1 (g n i) :=
  eventually_congr (by filter_upwards [h.eventually,k.eventually] with n hn kn
                       simp only [reel, hn, kn])

end Slices

private def turnVal (x : HS I K) : HS I K :=
  HS.mk _ x.fit.turn

private lemma drawTurn (h : Draw x f) : Draw (turnVal x) (fun n i => turn (f n i)) :=
  (HS.draw_mk _ x.fit.turn).iff.mpr (h.eventually.mono fun n hn i => by rw [hn])

@[no_expose]
instance : Turn (HS I K) where
  turn := AddMonoidHom.mk' turnVal fun x y => by
    apply ((drawTurn ((draw x).add (draw y))).eq
      ((drawTurn (draw x)).add (drawTurn (draw y)))).mpr
    simp
  turn_turn x := by
    apply ((drawTurn (drawTurn (draw x))).eq (draw x)).mpr
    simp
  turn_mono x y h :=
    ((drawTurn (draw x)).le (drawTurn (draw y))).mpr
      (((draw x).le (draw y)).mp h |>.mono fun _ hn i => turn_mono (hn i))

lemma Draw.turn (h : Draw x f) : Draw (turn x) (fun n i => turn (f n i)) :=
  drawTurn h

namespace Slices

@[scoped ultra_rule] lemma reel_turn (h : Draw x f) :
    turn (reel h) = reel h.turn := rfl

end Slices

@[simp] lemma HS.turn_const (p : Seam K) : turn (const I p) = const I (turn p) := by
  ultra with n i; rfl

@[simp] lemma HS.weight_turn (x : HS I K) (j : ℕ) :
    (turn x).weight j = x.weight j := by
  ultra with n i; exact Seam.weight_flip ..

@[simp] lemma HS.weight_const (p : Seam K) (j : ℕ) :
    (const I p).weight j = HB.const I (p.weight j) := by
  ultra with n i; rfl

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

lemma SeamFit.mass (hf : SeamFit f) : RowQP (fun n i => Seam.mass (f n i)) :=
  (hf.weight 0).of_abs_le (Eventually.of_forall fun _ _ => Seam.abs_mass_le ..)

namespace HS

private def massVal (x : HS I K) : HB I :=
  HB.mk _ x.fit.mass

private lemma draw_massVal {x : HS I K} {f} (h : Draw x f) :
    Draw (massVal x) (fun n i => Seam.mass (f n i)) :=
  (HB.draw_mk _ x.fit.mass).iff.mpr <| h.eventually.mono fun n hn i => by rw [hn]

@[no_expose]
def mass : HS I K →ₗ[HB I] HB I where
  toFun := massVal
  map_add' x y := by
    apply ((draw_massVal ((draw x).add (draw y))).eq
      ((draw_massVal (draw x)).add (draw_massVal (draw y)))).mpr
    simp
  map_smul' c x := by
    apply ((draw_massVal ((draw c).smul (draw x))).eq
      ((draw c).smul (draw_massVal (draw x)))).mpr
    simp

end HS

lemma Draw.mass {x : HS I K} {f} (h : Draw x f) :
    Draw x.mass (fun n i => Seam.mass (f n i)) := HS.draw_massVal h

namespace Slices

@[scoped ultra_rule] lemma reel_mass {x : HS I K} {f} (h : Draw x f) :
    HS.mass (reel h) = reel h.mass := rfl

end Slices

namespace HS

lemma mass_mono : Monotone (mass (I := I) (K := K)) := by
  intro x y h
  ultra [h] with n h i
  exact Seam.mass_mono (h i)

@[simp] lemma mass_const (p : Seam K) :
    mass (const I p) = HB.const I (Seam.mass p) := by
  ultra with n i; rfl

end HS

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
