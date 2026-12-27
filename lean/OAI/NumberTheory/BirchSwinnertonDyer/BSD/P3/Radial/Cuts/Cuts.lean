module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Bounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Defs

/-!
# Cuts, support calculus and subdivision lemmas
-/

@[expose] public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial
open CategoryTheory SharedCat FM Filter

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type} {L : C}

namespace Cuts

variable (S : Cuts ι L) {s t : Zone ι} {u v : El L}
variable {f : Form ι} {a b : ℝ} {p : (ι → ℝ) → Prop}

attribute [simp] top

@[simp] lemma bot : S.P ⊥ = 0 := by simpa using S.compl ⊤

lemma comm (s t) : S.P s ≫ S.P t = S.P t ≫ S.P s := by rw [S.comp, S.comp, inf_comm]

lemma idempotent (s) : S.P s ≫ S.P s = S.P s := by rw [S.comp, inf_idem]

lemma ap_comm (s t u) : ap (S.P t) (ap (S.P s) u) = ap (S.P s) (ap (S.P t) u) := by
  rw [← ap_comp, S.comm, ap_comp]

lemma ap_proj (s u) : ap (S.P s) (ap (S.P s) u) = ap (S.P s) u := by
  rw [← ap_comp, S.idempotent]

lemma ap_compl (s u) : ap (S.P sᶜ) u = u - ap (S.P s) u := by
  rw [S.compl, ap_sub, ap_id]

lemma split (s u) : ap (S.P s) u + ap (S.P sᶜ) u = u := by
  rw [S.ap_compl, add_sub_cancel]

lemma zone : (∀ᶠ x in S.supp u, x ∈ s) ↔ ap (S.P s) u = u := by
  constructor
  · rintro ⟨t, h, ht⟩
    have : t ≤ s := ht
    rw [← h, ← ap_comp, S.comp, inf_eq_left.mpr this]
  · exact fun h => ⟨s, h, fun _ hx => hx⟩

lemma outside : (∀ᶠ x in S.supp u, x ∉ s) ↔ ap (S.P s) u = 0 := by
  change (∀ᶠ x in S.supp u, x ∈ sᶜ) ↔ _
  rw [S.zone, S.ap_compl, sub_eq_self]

lemma high_iff : (∀ᶠ x in S.supp u, a ≤ f x) ↔ ap (S.P (high f a)) u = u :=
  S.zone (s := high f a)

lemma low_iff : (∀ᶠ x in S.supp u, f x < a) ↔ ap (S.P (high f a)) u = 0 := by
  simp [← S.outside]

lemma band_iff {I : Band} : (∀ᶠ x in S.supp u, f x ∈ I) ↔ ap (S.P (I.cut f)) u = u := by
  simp [← S.zone]

lemma blind_zone (h : S.P s = S.P t) :
    ∀ᶠ x in S.supp u, x ∈ s ↔ x ∈ t := by
  have h' {s t} (h : S.P s = S.P t) : ∀ᶠ x in S.supp u, x ∈ s → x ∈ t := by
    have : ∀ᶠ x in S.supp u, x ∉ s ⊓ tᶜ := by
      rw [S.outside, ← S.comp, h, S.comp]
      simp
    simpa using this
  exact ((h' h).and (h' h.symm)).mono fun _ hx => ⟨hx.1, hx.2⟩

lemma ne (hf : f ≠ 0) (a u) : ∀ᶠ x in S.supp u, f x ≠ a := by
  filter_upwards [S.blind_zone (S.neg f a hf) (u := u)] with x hx h
  simp [h] at hx

lemma ne_ax (i : ι) (a u) : ∀ᶠ x in S.supp u, x i ≠ a := S.ne (ax_ne_zero i) a u

@[simp] lemma supp_bot : S.supp u = ⊥ ↔ u = 0 := by
  rw [← eventually_false_iff_eq_bot]
  change (∀ᶠ x in S.supp u, x ∈ (⊥ : Zone ι)) ↔ _
  rw [S.zone, S.bot, ap_zero, eq_comm]

lemma eq_zero (h : ∀ᶠ _ in S.supp u, False) : u = 0 :=
  S.supp_bot.mp (eventually_false_iff_eq_bot.mp h)

lemma neBot (h : u ≠ 0) : (S.supp u).NeBot := by simpa [neBot_iff] using h

@[simp] lemma supp_zero : S.supp 0 = ⊥ := S.supp_bot.mpr rfl

lemma supp_test {F : Filter (ι → ℝ)}
    (h : ∀ s : Zone ι, ap (S.P s) u = u → ∀ᶠ x in F, x ∈ s) : F ≤ S.supp u :=
  fun _ ⟨_, hs, hs'⟩ => (h _ hs).mono hs'

@[simp] lemma supp_neg (u) : S.supp (-u) = S.supp u := by
  apply le_antisymm <;> apply S.supp_test <;> simp [S.zone]

lemma ev_add (h : ∀ᶠ x in S.supp u, p x) (k : ∀ᶠ x in S.supp v, p x) :
    ∀ᶠ x in S.supp (u + v), p x := by
  obtain ⟨s, h, hs⟩ := h; obtain ⟨t, k, ht⟩ := k
  have h' : ∀ᶠ x in S.supp u, x ∈ s ⊔ t := (S.zone.mpr h).mono (fun _ => Or.inl)
  have k' : ∀ᶠ x in S.supp v, x ∈ s ⊔ t := (S.zone.mpr k).mono (fun _ => Or.inr)
  exact ⟨s ⊔ t, by rw [map_add, S.zone.mp h', S.zone.mp k'],
    fun _ hx => Or.elim hx (fun h => hs h) (fun h => ht h)⟩

lemma ev_sub (h : ∀ᶠ x in S.supp u, p x) (k : ∀ᶠ x in S.supp v, p x) :
    ∀ᶠ x in S.supp (u - v), p x := by
  rw [sub_eq_add_neg]; exact S.ev_add h (by rwa [S.supp_neg])

lemma cut (s u) : ∀ᶠ x in S.supp (ap (S.P s) u), x ∈ s := S.zone.mpr (S.ap_proj s u)

lemma cut_le (s u) : S.supp (ap (S.P s) u) ≤ S.supp u := by
  apply S.supp_test; intro t h
  rw [S.zone, S.ap_comm, h]

lemma ev_cut (s) (h : ∀ᶠ x in S.supp u, p x) : ∀ᶠ x in S.supp (ap (S.P s) u), p x :=
  h.filter_mono (S.cut_le ..)

lemma cut_iff : (∀ᶠ x in S.supp (ap (S.P s) u), p x) ↔ ∀ᶠ x in S.supp u, x ∈ s → p x := by
  constructor
  · intro h
    rw [← S.split s u]
    exact S.ev_add (h.mono fun _ hx _ => hx)
      ((S.cut sᶜ u).mono fun _ hx k => (Zone.mem_compl.mp hx k).elim)
  · intro h
    exact ((S.ev_cut s h).and (S.cut s u)).mono fun _ hx => hx.1 hx.2

lemma cut_eq (h : ∀ᶠ x in S.supp u, x ∈ s ↔ x ∈ t) :
    ap (S.P s) u = ap (S.P t) u := by
  rw [← S.zone.mp (S.cut_iff.mpr (h.mono fun _ => Iff.mp)), S.ap_comm]
  exact S.zone.mp (S.cut_iff.mpr (h.mono fun _ => Iff.mpr))

lemma cut_high (f a u) : ∀ᶠ x in S.supp (ap (S.P (high f a)) u), a ≤ f x :=
  S.cut (high f a) u

lemma cut_low (f a u) : ∀ᶠ x in S.supp (ap (S.P (high f a)ᶜ) u), f x < a := by
  simpa using S.cut (high f a)ᶜ u

lemma cut_band (I : Band) (f u) : ∀ᶠ x in S.supp (ap (S.P (I.cut f)) u), f x ∈ I := by
  simpa using S.cut (I.cut f) u

lemma ev_zero : ∀ᶠ x in S.supp 0, p x := by simp

lemma bdd_zero : S.Bdd 0 := ⟨_, Zone.bdd_bot, ev_zero _⟩

lemma bdd_cut (h : s.Bdd) (u) : S.Bdd (ap (S.P s) u) := ⟨_, h, S.cut ..⟩

variable {S}

lemma Bdd.cut (h : S.Bdd u) (s) : S.Bdd (ap (S.P s) u) :=
  let ⟨_, ht, h⟩ := h; ⟨_, ht, S.ev_cut s h⟩

lemma Bdd.neg (h : S.Bdd u) : S.Bdd (-u) := by simpa only [Bdd, S.supp_neg] using h

lemma Bdd.add (h : S.Bdd u) (k : S.Bdd v) : S.Bdd (u + v) :=
  let ⟨_, hs, h⟩ := h; let ⟨_, ht, k⟩ := k
  ⟨_, hs.sup ht, S.ev_add (h.mono fun _ => Or.inl) (k.mono fun _ => Or.inr)⟩

lemma Bdd.sub (h : S.Bdd u) (k : S.Bdd v) : S.Bdd (u - v) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma bdd_iff [Fintype ι] : S.Bdd u ↔ ∀ i, Tight (S.supp u) (ax i) := tight_axes

lemma Bdd.tight [Fintype ι] (h : S.Bdd u) (f : Form ι) : Tight (S.supp u) f :=
  Tight.of_ax fun i _ => bdd_iff.mp h i

variable (S)

lemma slab_sub (f : Form ι) (hab : a ≤ b) :
    S.P (slab f a b) = S.P (high f a) - S.P (high f b) := by
  rw [slab, sdiff_eq, ← S.comp, S.compl, Preadditive.comp_sub, Category.comp_id,
    S.comp, inf_eq_right.mpr (high_anti f hab)]

lemma band_sub (I : Band) (f) :
    S.P (I.cut f) = S.P (high f I.lo) - S.P (high f I.hi) :=
  S.slab_sub _ (le_add_of_nonneg_right I.pos.le)

/-- To prove an additive property on a bounded element, one may assume its support
lies in a narrow band (obtained by a projection). -/
lemma narrow (hf : Tight (S.supp u) f) {w : ℝ} (hw : 0 < w) {q : El L → Prop}
    (zero : q 0) (add : ∀ y z, q y → q z → q (y + z))
    (band : ∀ I : Band, I.width = w → q (ap (S.P (I.cut f)) u)) : q u := by
  obtain ⟨a,b,hf⟩ := hf
  let t (n : ℕ) := b - n * w
  have h (n : ℕ) : q (ap (S.P (high f (t n))) u) := by
    induction n with
    | zero =>
      rw [S.low_iff.mp (by simpa [t] using hf.mono (fun _ => And.right))]
      exact zero
    | succ n ih =>
      let I : Band := ⟨t (n+1), w, hw⟩
      have k := add _ _ (band I rfl) ih
      have ht : I.hi = t n := by simp [Band.hi, I, t]; ring
      rw [S.band_sub, ht, ap_sub, sub_add_cancel] at k
      exact k
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/w)
  have k : t n ≤ a := by rw [div_lt_iff₀ hw] at hn; unfold t; linarith
  rw [← S.high_iff.mp (hf.mono fun _ hx => k.trans hx.1)]
  exact h n

lemma exists_narrow (hf : Tight (S.supp u) f) {w : ℝ} (hw : 0 < w) (hu : u ≠ 0) :
    ∃ I : Band, I.width = w ∧ ap (S.P (I.cut f)) u ≠ 0 := by
  by_contra! h
  exact hu (S.narrow hf hw (q := fun y => y = 0) rfl
    (by rintro _ _ rfl rfl; exact zero_add _) h)

lemma narrow_zero (hf : Tight (S.supp u) f) {w : ℝ} (hw : 0 < w)
    (band : ∀ I : Band, I.width = w → ap (S.P (I.cut f)) u = 0) : u = 0 :=
  S.narrow hf hw (q := fun y => y = 0) rfl (by rintro _ _ rfl rfl; exact zero_add _) band

/-- Triangularity for a form. -/
def Raises (w : L ⟶ L) (f : Form ι) : Prop :=
  ∀ ⦃u a⦄, (∀ᶠ x in S.supp u, a ≤ f x) → (∀ᶠ x in S.supp (ap w u), a ≤ f x)

/-- Commutation with high cuts, tested on `u`. -/
def LevelAt (w : L ⟶ L) (f : Form ι) (u : El L) : Prop :=
  ∀ a, ap w (ap (S.P (high f a)) u) = ap (S.P (high f a)) (ap w u)

def Level (w : L ⟶ L) (f : Form ι) : Prop := ∀ u, S.LevelAt w f u

variable {S} {w : L ⟶ L}

lemma LevelAt.band_comm (h : S.LevelAt w f u) (I : Band) :
    ap w (ap (S.P (I.cut f)) u) = ap (S.P (I.cut f)) (ap w u) := by
  rw [S.band_sub, ap_sub, map_sub, h, h, ap_sub]

lemma LevelAt.low_comm (h : S.LevelAt w f u) (a) :
    ap w (ap (S.P (high f a)ᶜ) u) = ap (S.P (high f a)ᶜ) (ap w u) := by
  rw [S.ap_compl, map_sub, h, S.ap_compl]

lemma LevelAt.high (h : S.LevelAt w f u) (k : ∀ᶠ x in S.supp u, a ≤ f x) :
    ∀ᶠ x in S.supp (ap w u), a ≤ f x := by
  rw [S.high_iff, ← h, S.high_iff.mp k]

lemma LevelAt.low (h : S.LevelAt w f u) (k : ∀ᶠ x in S.supp u, f x < a) :
    ∀ᶠ x in S.supp (ap w u), f x < a := by
  rw [S.low_iff, ← h, S.low_iff.mp k, map_zero]

lemma LevelAt.range (h : S.LevelAt w f u) (k : ∀ᶠ x in S.supp u, a ≤ f x ∧ f x < b) :
    ∀ᶠ x in S.supp (ap w u), a ≤ f x ∧ f x < b :=
  (h.high (k.mono fun _ => And.left)).and (h.low (k.mono fun _ => And.right))

lemma LevelAt.band (h : S.LevelAt w f u) {I : Band} (k : ∀ᶠ x in S.supp u, f x ∈ I) :
    ∀ᶠ x in S.supp (ap w u), f x ∈ I := by
  rw [S.band_iff, ← h.band_comm, S.band_iff.mp k]

lemma LevelAt.outside (h : S.LevelAt w f u) {I : Band} (k : ∀ᶠ x in S.supp u, f x ∉ I) :
    ∀ᶠ x in S.supp (ap w u), f x ∉ I := by
  simp only [← Band.mem_cut, S.outside] at *
  rw [← h.band_comm, k, map_zero]

lemma LevelAt.tight (h : S.LevelAt w f u) (k : Tight (S.supp u) f) :
    Tight (S.supp (ap w u)) f :=
  let ⟨_, _, k⟩ := k; ⟨_, _, h.range k⟩

lemma Level.raises (h : S.Level w f) : S.Raises w f := fun {_ _} => (h _).high

lemma level_iff : S.Level w f ↔ ∀ a, w ≫ S.P (high f a) = S.P (high f a) ≫ w := by
  constructor
  · intro h a; apply ap_ext; intro u; rw [ap_comp, ap_comp, h]
  · intro h u a; rw [← ap_comp, ← h, ap_comp]

lemma raises_iff :
    S.Raises w f ↔ ∀ a, S.P (high f a) ≫ w ≫ S.P (high f a) = S.P (high f a) ≫ w := by
  constructor
  · intro h a
    apply ap_ext; intro u; simp only [ap_comp]
    exact S.high_iff.mp (h (S.cut_high ..))
  · intro h u a k
    apply S.high_iff.mpr
    simpa [S.high_iff.mp k] using ap_congr (h a) u

lemma Level.crop (h : S.Level w f) (s) : S.Level (w ≫ S.P s) f := by
  intro u a; rw [ap_comp, ap_comp, h, S.ap_comm]

lemma Raises.crop (h : S.Raises w f) (s) : S.Raises (w ≫ S.P s) f := by
  intro u a k; rw [ap_comp]; exact S.ev_cut _ (h k)

lemma level_zero (S : Cuts ι L) (w) : S.Level w 0 := by
  rw [level_iff]; intro a
  by_cases ha : a ≤ 0
  · have : high (0 : Form ι) a = ⊤ := by ext; simp [ha]
    simp [this]
  · have : high (0 : Form ι) a = ⊥ := by ext; simp [ha]
    simp [this]

lemma Level.neg (h : S.Level w f) : S.Level w (-f) := by
  by_cases hf : f = 0
  · simpa [hf] using h
  intro u a
  obtain ⟨a, rfl⟩ := neg_surjective a
  rw [S.neg _ _ hf, (h u).low_comm]

lemma Level.smul (h : S.Level w f) (r : ℝ) : S.Level w (r • f) := by
  have k (r : ℝ) (hr : 0 < r) : S.Level w (r • f) := by
    intro u a
    have : high (r • f) a = high f (a/r) := by ext; simp [div_le_iff₀' hr]
    rw [this, h]
  rcases lt_trichotomy 0 r with hr|rfl|hr
  · exact k _ hr
  · rw [zero_smul]; exact S.level_zero w
  · rw [← neg_neg r, neg_smul (-r) f]
    exact (k (-r) (neg_pos.mpr hr)).neg

lemma level_of_raises (h : S.Raises w f) (k : S.Raises w (-f)) : S.Level w f := by
  by_cases hf : f = 0
  · rw [hf]; exact S.level_zero w
  intro u a
  let s := high f a
  let u₀ := ap (S.P s) u
  let u₁ := ap (S.P sᶜ) u
  have h₀ := S.high_iff.mp (h (S.cut_high f a u))
  have h₁ : ap (S.P s) (ap w u₁) = 0 := by
    have t := k (S.cut_high (-f) (-a) u)
    rw [S.high_iff, S.neg _ _ hf] at t
    rw [S.ap_compl, sub_eq_self] at t
    exact t
  change ap w u₀ = ap (S.P s) (ap w u)
  conv => rhs; rw [← S.split s u, map_add, map_add, h₁, add_zero]
  exact h₀.symm

end Cuts

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial
