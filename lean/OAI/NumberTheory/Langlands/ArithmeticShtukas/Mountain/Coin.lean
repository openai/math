module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Headwind
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Outlook
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Firefly

/-!
# Light from coins

To realize a particular pair of fees, a coin witnesses compactly relit
terms as neighborhoods shrink.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Sweep FieldSetup MGL Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F) {X Y : Dial}

def Coin (u : Parcel (Worth.Mask S) X Y)
    (x : X.C.Obj → ℂ) (y : Y.C.Obj → ℂ) : Prop :=
  ∃ (w : S.Space) (vx : S.Space → X.C.Obj → ℂ) (vy : S.Space → Y.C.Obj → ℂ),
    x = vx w ∧ y = vy w ∧
    ∀ A : Set (AutoSpace S.n F), IsCompact A →
      ∃ V ∈ 𝓝 (1 : Offset S.n F), ∃ r, CargoLot u (S.outlook A V) r vx vy

variable {S} {u : Parcel (Worth.Mask S) X Y}
    {x : X.C.Obj → ℂ} {y : Y.C.Obj → ℂ}

lemma Coin.left (h : Coin S u x y) :
    IsCharge (C := X.C.triCat) x := by
  obtain ⟨_,_,_,rfl,_,s⟩ := h
  obtain ⟨_,_,_,c⟩ := s _ isCompact_empty
  exact c.left.charge trivial

lemma Coin.right (h : Coin S u x y) :
    IsCharge (C := Y.C.triCat) y := by
  obtain ⟨_,_,_,_,rfl,s⟩ := h
  obtain ⟨_,_,_,c⟩ := s _ isCompact_empty
  exact c.right.charge trivial

private lemma snug {G W : Type} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (t : Stitch.Climate G W) (w : W) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U ∈ 𝓝 (1 : G), ∀ Ω : Set G, Ω ⊆ U → ∀ v, t.Average Ω v → dist (v w) w < δ := by
  let U := (fun g => t.shift g w) ⁻¹' Metric.closedBall w (δ/2)
  have hu : U ∈ 𝓝 1 :=
    (t.continuous w).tendsto 1
      (by rw [t.one]; exact Metric.closedBall_mem_nhds _ (half_pos hδ))
  refine ⟨U,hu, fun _ h _ hv => lt_of_le_of_lt ?_ (half_lt_self hδ)⟩
  exact Metric.mem_closedBall.mp (closedConvexHull_min (Set.image_subset_iff.mpr h)
    (convex_closedBall ..) Metric.isClosed_closedBall (hv w))

lemma headwind_avg (q : ℚ) (w : S.Space) (A V) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ τ in S.headwind q, ∃ v, (S.outlook A V).avg τ.mask w v ∧ dist v w < δ := by
  obtain ⟨U,hu,k⟩ := snug (Space.climate S) w hδ
  filter_upwards [S.headwind_sold q hu] with τ hτ
  obtain ⟨v,hv,eq⟩ := S.outlook_avg A V τ.mask
    (by simpa only [Worth.mass, inf_idem] using hτ.1.2)
  exact ⟨_, eq w, k _ hτ.2 v hv⟩

/-- Compact supports are dense (to be supplied via Palette). -/
def PackedSpace (S : FieldSetup F) : Prop :=
  Dense {w : S.Space | ∃ A : Set (AutoSpace S.n F), IsCompact A ∧ ∀ d ∉ A, w.val d = 0}

lemma Wet_headwind {bx by' : ℚ} (q : ℚ) {m : Meter}
    (pair : ∀ τ, τ.Priced S → Wet.Pair u m bx by' τ)
    (A) {V} (hv : V ∈ 𝓝 (1 : Offset S.n F)) :
    Wet u (S.outlook A V).domain bx by' (S.headwind q) := by
  refine Wet.of_pair (m := m) (S.tends_headwind q) (show (0:ℚ) < 1 from zero_lt_one) ?_
  filter_upwards [S.headwind_sold q hv] with τ h a ha
  have p : Task.Priced S {τ with a := a} := ⟨ha,h.1.2⟩
  exact ⟨⟨p,h.2⟩, pair _ p⟩

private lemma through_re (f : ℂ →L[ℝ] ℝ) :
    ∃ c : ℂ, ∀ z, f z = (c * z).re := by
  refine ⟨⟨f 1, -f Complex.I⟩, fun z => ?_⟩
  calc
    f z = f (z.re • (1 : ℂ) + z.im • Complex.I) := by
      rw [Complex.real_smul, mul_one, Complex.real_smul, Complex.re_add_im]
    _ = _ := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Complex.mul_re]
      change _ = f 1 * z.re - (-f Complex.I) * z.im
      ring

lemma Coin.scintillates {bx by' : ℚ} {m : Meter}
    (h : Coin S u x y) (pair : ∀ τ, τ.Priced S → Wet.Pair u m bx by' τ)
    (packed : PackedSpace S) (q : ℚ) (f : ℂ →L[ℝ] ℝ) :
    Scintillates u S.summerGrid bx by' (S.headwind q) (f ∘ x) (f ∘ y) := by
  obtain ⟨w,vx,vy,rfl,rfl,t⟩ := h
  obtain ⟨V,hv,r,s⟩ := t ∅ isCompact_empty
  obtain ⟨c,fc⟩ := through_re f
  have xx : f ∘ vx w = fun a => (vx (c • w) a).re := by
    funext a
    rw [Function.comp_apply, fc, s.left.scalar _ trivial trivial]
  have yy : f ∘ vy w = fun a => (vy (c • w) a).re := by
    funext a
    rw [Function.comp_apply, fc, s.right.scalar _ trivial trivial]
  rw [xx, yy]
  refine s.scintillates (B := ⊤) (Wet_headwind q pair _ hv) rfl trivial ?_ ?_
  · intro δ hδ
    filter_upwards [headwind_avg q (c • w) ∅ V δ hδ] with τ h
    obtain ⟨v,h⟩ := h
    exact ⟨v,trivial,h⟩
  apply closure_mono _ (packed (c • w))
  rintro b ⟨A,hA,g⟩
  obtain ⟨_,hV,_,j⟩ := t A hA
  exact ⟨trivial, (S.headwind_sold q hV).mono fun _ h => j.cargo.flare h trivial g⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
