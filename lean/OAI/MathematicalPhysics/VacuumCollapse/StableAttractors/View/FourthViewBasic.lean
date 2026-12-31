module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

/-!
# Testing in views

Restricting the test domain and weakening growth and cap.
Low and Band properties via pointwise derivative bounds.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View

set_option autoImplicit false

variable {K : Scale} {E F : Type} {d d' d'' : View K E} {b b' : ℝ}

/-! ## Changing view -/

lemma Sub.refl : d.Sub d := fun _ h => ⟨h, .refl⟩

lemma Sub.trans (h : d.Sub d') (h' : d'.Sub d'') : d.Sub d'' := by
  intro y hy
  obtain ⟨hy', h1⟩ := h y hy
  obtain ⟨hy'', h2⟩ := h' y hy'
  exact ⟨hy'', h2.trans h1⟩

lemma restrict_sub {p : (ℋ E) → Prop} : (d.restrict p).Sub d :=
  fun _ h => ⟨h.1, .refl⟩

lemma Sub.bare (h : d.Sub d') : d.bare.Sub d'.bare :=
  fun y hy => ⟨(h y hy).1, .refl⟩

lemma bare_sub_all : d.bare.Sub (all K E) := fun _ _ => ⟨trivial, .refl⟩

lemma of_sub_all {s : ℋ (Set E)} : (of K s).Sub (all K E) := bare_sub_all (d := of K s)

lemma of_sub {s t : ℋ (Set E)} (h : Ev (s ⊆ t)) : (of K s).Sub (of K t) :=
  fun _ hy => ⟨(h.and hy).mono fun h => h.1 h.2, .refl⟩

/-! ## Values -/

section
variable [Norm F] {f g : ℋ (E → F)}

lemma Bd.restrict (h : d.Bd b f) (hs : d'.Sub d) : d'.Bd b f :=
  fun y hy => (h y (hs y hy).1).trans ((hs y hy).2.mul_right _)

lemma Bd.mono (h : d.Bd b f) (hb : b ≤ b') : d.Bd b' f :=
  fun y hy => (h y hy).trans (((K.pow_mag b).bd.mono hb).dom.mul_left _)

lemma Bd.weaken (h : d.Bd b f) (hs : d'.Sub d) (hb : b ≤ b') : d'.Bd b' f :=
  (h.mono hb).restrict hs

lemma Bd.congr (h : d.Bd b f) (he : Ev (f = g)) : d.Bd b g :=
  fun y hy => (h y hy).congr (he.mono fun h => congrFun h y)

lemma Bd.bare_val (h : d.bare.Bd b f) (y : ℋ E) (hy : d.has y) : K.Bd b (f y) :=
  .of_dom <| (h y hy).congr_right <| Ev.all (one_mul _)

lemma bd_bare : d.bare.Bd b f ↔ ∀ y : ℋ E, d.has y → K.Bd b (f y) :=
  ⟨Bd.bare_val, fun h y hy => (h y hy).dom.congr_right <| Ev.all (one_mul _).symm⟩

lemma bd_all : (all K E).Bd b f ↔ ∀ y : ℋ E, K.Bd b (f y) :=
  (bd_bare (d := all K E)).trans ⟨fun h y => h y trivial, fun h y _ => h y⟩

lemma Bd.all_val (h : (all K E).Bd b f) (y : ℋ E) : K.Bd b (f y) := bd_all.mp h y

lemma bd_of {s : ℋ (Set E)} :
    (of K s).Bd b f ↔ ∀ y : ℋ E, Ev (y ∈ s) → K.Bd b (f y) := bd_bare (d := of K s)

lemma Bd.of_val {s : ℋ (Set E)} (h : (of K s).Bd b f)
    (y : ℋ E) (hy : Ev (y ∈ s)) : K.Bd b (f y) := bd_of.mp h y hy

end

/-! ## Through fixed order -/

variable {ι : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {f : ℋ (E → F)} {n n' : ℕ} {x x' : ℝ}

lemma Low.uc (h : d.Low n b f) (y : ℋ E) (hy : d.has y) : UCAt n f y := (h y hy).uc

lemma Low.jet (h : d.Low n b f) (w : List ι) (hw : w.length ≤ n) :
    d.Bd b (pds w f) :=
  fun y hy => ((h y hy).bound w (by exact_mod_cast hw)).congr_right (by evt []; simp)

lemma Low.intro (h : ∀ y : ℋ E, d.has y → UCAt n f y)
    (hb : ∀ w : List ι, w.length ≤ n → d.Bd b (pds w f)) :
    d.Low n b f :=
  fun y hy => ⟨h y hy, fun w hw _ =>
    (hb w (by exact_mod_cast hw) y hy).congr_right (by evt []; simp)⟩

lemma Low.bd (h : d.Low n b f) : d.Bd b f := h.jet [] n.zero_le

lemma Low.restrict (h : d.Low n b f) (hs : d'.Sub d) : d'.Low n b f :=
  .intro (fun y hy => h.uc y (hs y hy).1) fun w hw => (h.jet w hw).restrict hs

lemma Low.mono (h : d.Low n b f) (hn : n' ≤ n) (hb : b ≤ b') : d.Low n' b' f :=
  .intro (fun y hy i hi => h.uc y hy i (hi.trans (by exact_mod_cast hn)))
    fun w hw => (h.jet w (hw.trans hn)).mono hb

lemma Low.weaken (h : d.Low n b f) (hs : d'.Sub d) (hn : n' ≤ n) (hb : b ≤ b') :
    d'.Low n' b' f := (h.mono hn hb).restrict hs

lemma Low.lower (h : d.Low n b f) (hn : n' ≤ n) : d.Low n' b f :=
  h.mono hn le_rfl

lemma Low.grow (h : d.Low n b f) (hb : b ≤ b') : d.Low n b' f :=
  h.mono le_rfl hb

/-! ## The whole band -/

lemma Band.uc (h : d.Band n x b f) (y : ℋ E) (hy : d.has y) : UCAt ⊤ f y :=
  fun i _ => (h i).uc y hy i le_rfl

lemma Band.low (h : d.Band n x b f) : d.Low n b f := by
  simpa only [tsub_self, Nat.cast_zero, zero_mul, add_zero] using h n

lemma Band.bd (h : d.Band n x b f) : d.Bd b f := h.low.bd

lemma Band.jet (h : d.Band n x b f) (w : List ι) :
    d.Bd (b + ((w.length - n : ℕ) : ℝ) * max x 0) (pds w f) :=
  (h _).jet w le_rfl

lemma Band.intro (h : ∀ y : ℋ E, d.has y → UCAt ⊤ f y)
    (hb : ∀ w : List ι,
      d.Bd (b + ((w.length - n : ℕ) : ℝ) * max x 0) (pds w f)) :
    d.Band n x b f := by
  refine fun m => .intro (fun y hy i _ => h y hy i le_top)
    fun w hw => (hb w).mono ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr <| Nat.sub_le_sub_right hw n) (le_max_right _ _))

lemma Band.restrict (h : d.Band n x b f) (hs : d'.Sub d) : d'.Band n x b f :=
  fun m => (h m).restrict hs

lemma Band.weaken (h : d.Band n x b f) (hs : d'.Sub d)
    (hn : n' ≤ n) (hx : max x 0 ≤ max x' 0) (hb : b ≤ b') :
    d'.Band n' x' b' f :=
  fun m => (h m).weaken hs le_rfl <| add_le_add hb
    (mul_le_mul (Nat.cast_le.mpr <| Nat.sub_le_sub_left hn m)
      hx (le_max_right _ _) (Nat.cast_nonneg _))

lemma Band.mono (h : d.Band n x b f)
    (hn : n' ≤ n) (hx : x ≤ x') (hb : b ≤ b') :
    d.Band n' x' b' f :=
  h.weaken .refl hn (max_le_max hx le_rfl) hb

lemma Band.lower (h : d.Band n x b f) (hn : n' ≤ n) : d.Band n' x b f :=
  h.mono hn le_rfl le_rfl

lemma Band.widen (h : d.Band n x b f) (hx : x ≤ x') : d.Band n x' b f :=
  h.mono le_rfl hx le_rfl

lemma Band.grow (h : d.Band n x b f) (hb : b ≤ b') : d.Band n x b' f :=
  h.mono le_rfl le_rfl hb

lemma Band.floor (h : d.Band n x b f) : d.Band n (max x 0) b f :=
  h.widen (le_max_left _ _)

/-- Transfer the estimate to a new order of derivative reserve. -/
lemma Band.trade (h : d.Band n x b f) (n' : ℕ) :
    d.Band n' x (b + ((n' - n : ℕ) : ℝ) * max x 0) f := by
  refine fun m => (h m).grow ?_
  rw [add_assoc, ← add_mul, ← Nat.cast_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (by omega)) (le_max_right _ _))

/-! ## Cap and null -/

lemma Band.cap (h : d.Band n x b f) : d.Cap x f :=
  ⟨_, h.lower n.zero_le⟩

lemma Cap.uc (h : d.Cap x f) (y : ℋ E) (hy : d.has y) : UCAt ⊤ f y := by
  obtain ⟨_, hb⟩ := h
  exact hb.uc y hy

lemma Cap.weaken (h : d.Cap x f) (hs : d'.Sub d)
    (hx : max x 0 ≤ max x' 0) : d'.Cap x' f := by
  obtain ⟨_, hb⟩ := h
  exact (hb.weaken hs le_rfl hx le_rfl).cap

lemma Cap.restrict (h : d.Cap x f) (hs : d'.Sub d) : d'.Cap x f :=
  h.weaken hs le_rfl

lemma Cap.mono (h : d.Cap x f) (hx : x ≤ x') : d.Cap x' f :=
  h.weaken .refl (max_le_max hx le_rfl)

lemma Null.bd (h : d.Null f) (b : ℝ) : d.Bd b f := (h 0 b).bd

lemma Null.band (h : d.Null f) : d.Band n x b f := fun m => h m _

lemma Null.cap (h : d.Null f) : d.Cap x f := ⟨0, h.band⟩

lemma Null.uc (h : d.Null f) (y : ℋ E) (hy : d.has y) : UCAt ⊤ f y :=
  (h.cap (x := 0)).uc y hy

lemma Null.restrict (h : d.Null f) (hs : d'.Sub d) : d'.Null f :=
  fun n b => (h n b).restrict hs

lemma null_iff_band (n : ℕ) (x : ℝ) :
    d.Null f ↔ ∀ b, d.Band n x b f := by
  refine ⟨fun h _ => h.band, fun h m b => ?_⟩
  simpa only [sub_add_cancel] using h (b - ((m - n : ℕ) : ℝ) * max x 0) m

/-! ## Pointwise symbols

Band estimates on a view give symbol estimates with price `K^x` at
each point (if `x ≥ 0`), and conversely at zero reserve.
-/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] in
private lemma scale_eq (y : ℋ E) (w : List ι) :
    Ev (d.w y * K.val ^ (b + w.length * x)
        = d.w y * K.val ^ b * (w.map (fun _ => K.val ^ x)).prod) := by
  evt []
  rw [List.map_const', List.prod_replicate, Real.rpow_add K.pos, mul_comm _ x,
    Real.rpow_mul_natCast K.pos.le, mul_assoc]

lemma sym_iff_jet {k : ℕ∞} :
    (∀ y : ℋ E, d.has y →
      K.g.Sym k f y (fun _ => K.val ^ x) (d.w y * K.val ^ b)) ↔
    (∀ y : ℋ E, d.has y → UCAt k f y) ∧
      ∀ w : List ι, w.length ≤ k → d.Bd (b + w.length * x) (pds w f) := by
  refine ⟨fun h => ⟨fun y hy => (h y hy).uc, fun w hw y hy =>
    ((h y hy).bound w hw).congr_right ?_⟩, fun h y hy =>
    ⟨h.1 y hy, fun w hw _ => (h.2 w hw y hy).congr_right (scale_eq y w)⟩⟩
  exact (scale_eq y w).mono fun h => h.symm

lemma Band.sym (h : d.Band n x b f) (hx : 0 ≤ x) :
    ∀ y : ℋ E, d.has y → K.g.Sym ⊤ f y (fun _ => K.val ^ x) (d.w y * K.val ^ b) := by
  refine sym_iff_jet.mpr ⟨h.uc, fun w _ => ?_⟩
  simpa only [Nat.sub_zero, max_eq_left hx] using (h.lower n.zero_le).jet w

lemma Band.sym_max (h : d.Band n x b f) :
    ∀ y : ℋ E, d.has y →
      K.g.Sym ⊤ f y (fun _ => K.val ^ max x 0) (d.w y * K.val ^ b) :=
  h.floor.sym (le_max_right _ _)

lemma Band.of_sym (h : ∀ y : ℋ E, d.has y →
    K.g.Sym ⊤ f y (fun _ => K.val ^ x) (d.w y * K.val ^ b)) : d.Band 0 x b f := by
  obtain ⟨h, hj⟩ := sym_iff_jet.mp h
  refine Band.intro h fun w => (hj w le_top).mono ?_
  rw [Nat.sub_zero]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_max_left _ _) (Nat.cast_nonneg _))

lemma band_zero_iff (hx : 0 ≤ x) :
    d.Band 0 x b f ↔
      ∀ y : ℋ E, d.has y →
        K.g.Sym ⊤ f y (fun _ => K.val ^ x) (d.w y * K.val ^ b) :=
  ⟨fun h => h.sym hx, Band.of_sym⟩

/-! ## Unweighted variants -/

lemma Band.bare_sym (h : d.bare.Band n x b f) (hx : 0 ≤ x) (y : ℋ E) (hy : d.has y) :
    K.g.Sym ⊤ f y (fun _ => K.val ^ x) (K.val ^ b) := by
  simpa only [bare, weigh, one_mul] using h.sym hx y hy

lemma Band.all_sym (h : (all K E).Band n x b f) (hx : 0 ≤ x) (y : ℋ E) :
    K.g.Sym ⊤ f y (fun _ => K.val ^ x) (K.val ^ b) :=
  bare_sym (d := all K E) h hx y trivial

lemma Band.set_sym {s : ℋ (Set E)} (h : (of K s).Band n x b f) (hx : 0 ≤ x)
    (y : ℋ E) (hy : Ev (y ∈ s)) :
    K.g.Sym ⊤ f y (fun _ => K.val ^ x) (K.val ^ b) :=
  bare_sym (d := of K s) h hx y hy

lemma band_zero_bare (hx : 0 ≤ x) :
    d.bare.Band 0 x b f ↔
      ∀ y : ℋ E, d.has y → K.g.Sym ⊤ f y (fun _ => K.val ^ x) (K.val ^ b) := by
  rw [band_zero_iff hx]
  simp only [bare, weigh, one_mul]

lemma band_zero_all (hx : 0 ≤ x) :
    (all K E).Band 0 x b f ↔
      ∀ y : ℋ E, K.g.Sym ⊤ f y (fun _ => K.val ^ x) (K.val ^ b) := by
  rw [band_zero_iff hx]
  simp only [all, one_mul, true_implies]

lemma band_zero_of {s : ℋ (Set E)} (hx : 0 ≤ x) :
    (of K s).Band 0 x b f ↔
      ∀ y : ℋ E, Ev (y ∈ s) → K.g.Sym ⊤ f y (fun _ => K.val ^ x) (K.val ^ b) :=
  band_zero_bare (d := of K s) hx

lemma low_bare :
    d.bare.Low n b f ↔
      ∀ y : ℋ E, d.has y → K.g.Sym n f y (fun _ => 1) (K.val ^ b) := by
  simp only [Low, bare, weigh, one_mul]

lemma low_all :
    (all K E).Low n b f ↔
      ∀ y : ℋ E, K.g.Sym n f y (fun _ => 1) (K.val ^ b) := by
  simp only [Low, all, one_mul, true_implies]

lemma low_of {s : ℋ (Set E)} :
    (of K s).Low n b f ↔
      ∀ y : ℋ E, Ev (y ∈ s) → K.g.Sym n f y (fun _ => 1) (K.val ^ b) :=
  low_bare (d := of K s)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View
