module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Event

/-!
# Finite-grid functional calculus by atoms
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore

open SharedCat
open scoped Classical

variable {L K : Type*} [Lattice L] [BoundedOrder L] [Lattice K] [BoundedOrder K]
variable (f g : SimpleScore L)

private lemma grid_sup_top :
    (f.jumps ×ˢ g.jumps).sup (fun z => f.level z.1 ⊓ g.level z.2) = ⊤ := by
  obtain ⟨a,ha⟩ := f.exhaustive
  obtain ⟨b,hb⟩ := g.exhaustive
  by_cases h : (⊤ : L) = ⊥
  · exact top_unique (h.le.trans bot_le)
  obtain ⟨x,hx,_,hx'⟩ := f.capture_jump (by rwa [ha])
  obtain ⟨y,hy,_,hy'⟩ := g.capture_jump (by rwa [hb])
  exact top_unique (Finset.le_sup_of_le (b := (x,y))
    (Finset.mem_product.mpr ⟨hx,hy⟩) (le_inf (ha.ge.trans hx'.le) (hb.ge.trans hy'.le)))

variable (φ : ℝ × ℝ → ℝ)

/-- Functional calculus (intended for functions monotone on the grid). -/
def apply₂ : SimpleScore L :=
  atoms (f.jumps ×ˢ g.jumps) φ (fun z => f.level z.1 ⊓ g.level z.2) (grid_sup_top ..)

lemma apply₂_le {u : SimpleScore L}
    (h : ∀ x ∈ f.jumps, ∀ y ∈ g.jumps, f.level x ⊓ g.level y ≤ u.level (φ (x,y))) :
    f.apply₂ g φ ≤ u :=
  atoms_le_iff.mpr fun _ hz => h _ (Finset.mem_product.mp hz).1 _ (Finset.mem_product.mp hz).2

lemma le_apply₂_level {x y} (hx : x ∈ f.jumps) (hy : y ∈ g.jumps) :
    f.level x ⊓ g.level y ≤ (f.apply₂ g φ).level (φ (x,y)) :=
  by
    unfold apply₂
    exact le_level_atoms (h := grid_sup_top f g) (i := (x,y)) (Finset.mem_product.mpr ⟨hx,hy⟩) le_rfl

variable {φ}

lemma reads_apply₂_of
    (h : ∀ x ∈ f.jumps, ∀ y ∈ g.jumps, ∀ x' ∈ f.jumps, ∀ y' ∈ g.jumps,
      x ≤ x' → y ≤ y' → φ (x,y) ≤ φ (x',y')) :
    Reads f g (f.apply₂ g φ) φ where
  low _ hx _ hy := le_apply₂_level _ _ _ hx hy
  high x hx y hy := by
    rw [apply₂,strict_atoms]
    refine Finset.sup_le ?_
    rintro ⟨x',y'⟩ hm
    obtain ⟨hxy,hlt⟩ := Finset.mem_filter.mp hm
    rcases lt_or_ge x x' with hl|hl
    · exact inf_le_left.trans ((f.level_le_strict hl).trans le_sup_left)
    rcases lt_or_ge y y' with hr|hr
    · exact inf_le_right.trans ((g.level_le_strict hr).trans le_sup_right)
    obtain ⟨hx',hy'⟩ := Finset.mem_product.mp hxy
    exact (hlt.not_ge (h _ hx' _ hy' _ hx _ hy hl hr)).elim

lemma reads_apply₂ (h : Monotone φ) : Reads f g (f.apply₂ g φ) φ :=
  reads_apply₂_of _ _ fun _ _ _ _ _ _ _ _ hx hy => h ⟨hx,hy⟩

variable {f g}

lemma apply₂_mono {f' g' : SimpleScore L} {ψ : ℝ × ℝ → ℝ}
    (hf : f ≤ f') (hg : g ≤ g')
    (h : ∀ x ∈ f.jumps, ∀ y ∈ g.jumps, ∀ x' ∈ f'.jumps, ∀ y' ∈ g'.jumps,
      x ≤ x' → y ≤ y' → φ (x,y) ≤ ψ (x',y')) :
    f.apply₂ g φ ≤ f'.apply₂ g' ψ := by
  apply apply₂_le
  intro x hx y hy
  obtain ⟨x',hx',hxx,he⟩ := f'.capture_jump (a := x)
    (fun hx' => f.jump_ne_bot hx (bot_unique ((hf x).trans hx'.le)))
  obtain ⟨y',hy',hyy,he'⟩ := g'.capture_jump (a := y)
    (fun hy' => g.jump_ne_bot hy (bot_unique ((hg y).trans hy'.le)))
  exact (inf_le_inf ((hf x).trans he.le) ((hg y).trans he'.le)).trans
    ((le_apply₂_level f' g' ψ hx' hy').trans
      ((f'.apply₂ g' ψ).antitone (h _ hx _ hy _ hx' _ hy' hxx hyy)))

lemma Reads.eq_apply₂_of [IsModularLattice L] {u : SimpleScore L}
    (hu : Reads f g u φ)
    (h : ∀ x ∈ f.jumps, ∀ y ∈ g.jumps, ∀ x' ∈ f.jumps, ∀ y' ∈ g.jumps,
      x ≤ x' → y ≤ y' → φ (x,y) ≤ φ (x',y')) :
    u = f.apply₂ g φ := hu.unique (reads_apply₂_of _ _ h)

section Unary
variable (f)

private lemma jumps_sup_top : f.jumps.sup f.level = ⊤ := by
  obtain ⟨a,ha⟩ := f.exhaustive
  by_cases h : (⊤ : L) = ⊥
  · exact top_unique (h.le.trans bot_le)
  obtain ⟨x,hx,_,hx'⟩ := f.capture_jump (a := a) (by rwa [ha])
  exact top_unique (Finset.le_sup_of_le hx (ha.ge.trans hx'.le))

/-- Change of scale (intended for monotone functions). -/
def apply (d : ℝ → ℝ) : SimpleScore L :=
  atoms f.jumps d f.level f.jumps_sup_top

variable {d : ℝ → ℝ}

lemma le_apply_level (hd : Monotone d) (x : ℝ) :
    f.level x ≤ (f.apply d).level (d x) := by
  by_cases h : f.level x = ⊥
  · rw [h]; exact bot_le
  obtain ⟨y,hy,hxy,he⟩ := f.capture_jump h
  rw [he,apply]
  exact le_level_atoms hy (hd hxy)

lemma apply_strict_le (hd : Monotone d) (x : ℝ) :
    (f.apply d).strict (d x) ≤ f.strict x := by
  rw [apply,strict_atoms]
  refine Finset.sup_le fun y hy => f.level_le_strict ?_
  exact lt_of_not_ge fun h => (Finset.mem_filter.mp hy).2.not_ge (hd h)

lemma Reads.apply {f g u : SimpleScore L} (hu : Reads f g u φ) (hd : Monotone d) :
    Reads f g (u.apply d) (fun z => d (φ z)) where
  low _ hx _ hy := (hu.low _ hx _ hy).trans (u.le_apply_level hd _)
  high _ hx _ hy := (u.apply_strict_le hd _).trans (hu.high _ hx _ hy)

lemma apply_mono (hd : Monotone d) {f g : SimpleScore L} (h : f ≤ g) :
    f.apply d ≤ g.apply d :=
  atoms_le_iff.mpr fun x _ => (h x).trans (g.le_apply_level hd x)

lemma level_apply_le (a) (v) (h : ∀ x ∈ f.jumps, a ≤ d x → f.level x ≤ v) :
    (f.apply d).level a ≤ v := level_atoms_le_iff.mpr h

lemma level_apply_spec (hd : Monotone d) (a) :
    ∃ t, (f.apply d).level a = f.level t ∧ ∀ x ∈ f.jumps, a ≤ d x ↔ t ≤ x := by
  let s := f.jumps.filter (a ≤ d ·)
  by_cases h : s.Nonempty
  · obtain ⟨-,ht⟩ := Finset.mem_filter.mp (s.min'_mem h)
    refine ⟨s.min' h, le_antisymm (f.level_apply_le _ _ ?_) ((f.le_apply_level hd _).trans
      ((f.apply d).antitone ht)), fun x hx => ⟨?_,fun hx' => ht.trans (hd hx')⟩⟩
    · exact fun x hx had => f.antitone (s.min'_le x (Finset.mem_filter.mpr ⟨hx,had⟩))
    · exact fun had => s.min'_le x (Finset.mem_filter.mpr ⟨hx,had⟩)
  obtain ⟨t,ht⟩ := f.separates
  have hn : ∀ x ∈ f.jumps, ¬ a ≤ d x := fun _ hx had =>
    h ⟨_,Finset.mem_filter.mpr ⟨hx,had⟩⟩
  refine ⟨t,le_antisymm (f.level_apply_le _ _ fun x hx had => (hn x hx had).elim)
    (ht.le.trans bot_le),fun x hx => iff_of_false (hn x hx) ?_⟩
  exact fun htx => f.jump_ne_bot hx (bot_unique ((f.antitone htx).trans ht.le))

lemma level_apply_of (hd : Monotone d) {a t} (ht : ∀ x ∈ f.jumps, a ≤ d x ↔ t ≤ x) :
    (f.apply d).level a = f.level t := by
  refine le_antisymm (f.level_apply_le _ _ fun x hx h => f.antitone ((ht x hx).mp h)) ?_
  by_cases h : f.level t = ⊥
  · exact h.le.trans bot_le
  obtain ⟨x,hx,htx,he⟩ := f.capture_jump h
  exact he.le.trans ((f.le_apply_level hd x).trans ((f.apply d).antitone ((ht x hx).mpr htx)))

lemma map_apply_of (hd : Monotone d) (i : L → K) (h) :
    (f.apply d).map i h = (f.map i h).apply d := by
  ext a
  obtain ⟨t,he,ht⟩ := f.level_apply_spec hd a
  rw [level_map,he,(f.map i h).level_apply_of hd (t := t)
      (fun x hx => ht x (f.jumps_map i h hx)), level_map]

lemma law_apply (hd : Monotone d) (b : L → ℝ) :
    (f.apply d).law b = (f.law b).map d := by
  apply FiniteLaw.ext_tail
  intro a
  obtain ⟨t,he,ht⟩ := f.level_apply_spec hd a
  rw [law_tail,he,← law_tail,FiniteLaw.map_apply]
  exact f.law_on b fun x hx => if_congr (ht x hx).symm rfl rfl

lemma deg_apply (hd : Monotone d) (b : L → ℝ) (u : L) :
    (f.apply d).deg b u = f.localLaw b u d := by
  rw [← localLaw_id,localLaw,law_apply _ hd,FiniteLaw.map_apply]
  rfl

end Unary

section Linear
variable [IsModularLattice L] (f g)
variable {b : L → ℝ}

lemma scale_add_scalar {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    f.scale (a+c) = f.scale a + f.scale c :=
  ((Reads.fst (f := f) (g := f)).scale (add_nonneg ha hc)).eq
    ((Reads.fst.scale ha).add (Reads.fst.scale hc)) fun _ _ _ _ => add_mul ..

lemma scale_scale {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (f.scale a).scale c = f.scale (c*a) :=
  (((Reads.fst (f := f) (g := f)).scale ha).scale hc).eq
    (Reads.fst.scale (mul_nonneg hc ha)) fun _ _ _ _ => (mul_assoc ..).symm

lemma law_add (hb : IsMod b) :
    (f+g).law b = (f.pair g b).map fun z => z.1+z.2 :=
  (Reads.fst.add Reads.snd).law hb

lemma sq_add (hb : IsMod b) :
    (f+g).sq b = f.sq b + g.sq b + 2*f.inner g b := by
  unfold SimpleScore.sq SimpleScore.inner
  rw [law_add _ _ hb,FiniteLaw.map_apply,← pair_fst_eval f g b,← pair_snd_eval f g b,
    ← FiniteLaw.eval_const_mul,← FiniteLaw.eval_add,← FiniteLaw.eval_add]
  exact FiniteLaw.eval_congr _ fun _ => by ring

omit [IsModularLattice L] in
lemma sq_scale {a : ℝ} (ha : 0 ≤ a) :
    (f.scale a).sq b = a^2 * f.sq b := by
  unfold SimpleScore.sq
  rw [law_scale _ _ ha,FiniteLaw.map_apply,← FiniteLaw.eval_const_mul]
  exact FiniteLaw.eval_congr _ fun _ => mul_pow ..

lemma sq_linear (hb : IsMod b) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (f.scale a + g.scale c).sq b = a^2*f.sq b + c^2*g.sq b + 2*a*c*f.inner g b := by
  rw [sq_add _ _ hb,sq_scale _ ha,sq_scale _ hc,
      inner_scale_left _ _ _ ha, inner_scale_right _ _ _ hc]
  ring

lemma sq_affine (hb : IsMod b) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (he : a+c = 1) :
    (f.scale a + g.scale c).sq b = a*f.sq b + c*g.sq b - a*c*f.dsq g b := by
  obtain rfl : c = 1-a := by linarith
  rw [sq_linear _ _ hb ha hc,dsq_expand]
  ring

lemma dsq_affine (hb : IsMod b) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (he : a+c = 1) :
    f.dsq (f.scale a + g.scale c) b = c^2*f.dsq g b := by
  obtain rfl : a = 1-c := by linarith
  rw [(Reads.fst.dsq ((Reads.fst.scale ha).add (Reads.snd.scale hc)) hb),
    SimpleScore.dsq, ← FiniteLaw.eval_const_mul]
  exact FiniteLaw.eval_congr _ fun _ => by ring

lemma inner_linear (hb : IsMod b) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    f.inner (f.scale a + g.scale c) b = a*f.sq b + c*f.inner g b := by
  rw [Reads.fst.inner ((Reads.fst.scale ha).add (Reads.snd.scale hc)) hb,
    SimpleScore.sq, SimpleScore.inner, ← pair_fst_eval f g b,
    ← FiniteLaw.eval_const_mul, ← FiniteLaw.eval_const_mul,← FiniteLaw.eval_add]
  exact FiniteLaw.eval_congr _ fun _ => by ring

lemma linear_linear {a c e k : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (he : 0 ≤ e) (hk : 0 ≤ k) :
    (f.scale a + g.scale c).scale e + f.scale k =
      f.scale (e*a+k) + g.scale (e*c) :=
  ((((Reads.fst.scale ha).add (Reads.snd.scale hc)).scale he).add
    (Reads.fst.scale hk)).eq ((Reads.fst.scale (by positivity)).add
      (Reads.snd.scale (by positivity))) fun _ _ _ _ => by ring

end Linear

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
