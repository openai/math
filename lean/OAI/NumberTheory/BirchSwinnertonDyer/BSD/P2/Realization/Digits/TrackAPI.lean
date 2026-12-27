module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Motion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Viewport.Pair


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Opposite
open Filter Topology

namespace BSD.P2.Realization.Digits

open P3 P3.Support SharedCat Viewport

namespace Track

/-! ## Block slices of PP systems

Suppose we have a family of PP systems on a tower that respects
pushforwards along reduction. Then it also respects pullbacks along
the reverse-direction block insertions, since reduction followed by
insertion is a scalar.
-/

section

variable {C : Type*} [Category* C] [Abelian C]

attribute [local instance] Abelian.hasFiniteBiproducts

lemma photo_eq_graphRel {X : C} (f : X ⟶ X) : photo (fun _ => X) f = graphRel f := by
  unfold photo graphRel
  congr 1
  apply biproduct.hom_ext
  rintro (_|_) <;> simp

variable {p : ℕ} {V : ℕᵒᵖ ⥤ C} (hv : Adic.FlatTower p V)

/-- Two copies for graph relations. -/
abbrev sidecar : Screen (fun n => Power (V.obj (op n)) Bool) :=
  mount (fun _ => V) (fun _ => hv)

lemma graphs_pure (g : V ⟶ V) :
    PureBlocks (sidecar hv) (fun n => graphRel (g.app (op n))) := by
  simp_rw [← photo_eq_graphRel]
  exact photo_pure (fun _ => V) (fun _ => hv) g

variable [SubobjectComplete C]

lemma systems_stable (P : ∀ n, PPSystem (V.obj (op n)))
    (push : ∀ i j (le : j ≤ i), ∀ a : Subobject (Power (V.obj (op i)) Bool), (P i).Good a →
      (P j).Good (a.push (powerMap Bool (V.map (homOfLE le).op)))) :
    Stable (sidecar hv) (fun n => {a | (P n).Good a}) := by
  constructor
  · intro i j a ha
    change (P i).Good (a.pull (powerMap Bool (hv.ins i j)))
    have e := hv.epi (Nat.le_add_right i j)
    rw [← Subobject.push_pull_of_epi
      (powerMap Bool (V.map (homOfLE (Nat.le_add_right i j)).op)) (a.pull _)]
    refine push _ _ _ _ ?_
    rw [← Subobject.pull_comp, ← powerMap_comp, hv.map_ins]
    refine (P (i+j)).pull' _ ((P _).powerMap_entries ?_) ha
    simpa only [natCast_zsmul] using (P (i+j)).admits_id.zsmul (p^j : ℕ)
  · intro i j a ha
    exact push (i+j) j (Nat.le_add_left j i) a ha

end

/-! ## The reference tower -/

variable (R : Realization) (p : Nat.Primes)

/-- Tower of levels of the reference lattice. -/
def stock : ℕᵒᵖ ⥤ R.sat.RAb where
  obj n := R.Wmod (p.val ^ n.unop)
  map f := R.trans (pow_dvd_pow _ (leOfHom f.unop))
  map_id _ := R.trans_rfl _
  map_comp _ _ := (R.trans_trans ..).symm

lemma flat : Adic.FlatTower p.val (stock R p) := by
  have aux {k m n : ℕ} (hk : k ≠ 0) (e : n = k*m) (d : m ∣ n) (d' : k ∣ n) :
      ∃ i : R.Wmod m ⟶ R.Wmod n, R.trans d ≫ i = k • 𝟙 _ ∧
        ∃ w, (ShortComplex.mk i (R.trans d') w).ShortExact := by
    subst n
    exact ⟨R.times k m, R.trans_times .., R.times_zero .., R.times_ses hk m⟩
  intro i j
  exact aux (NeZero.ne (p.val^j)) (by rw [pow_add, mul_comm])
    (pow_dvd_pow p.val (Nat.le_add_right i j)) (pow_dvd_pow _ (Nat.le_add_left j i))

end Track

open Track
open scoped ENNReal ERankMetric

variable {R : Realization} {p : Nat.Primes}

def Coil.cartridge (κ : Coil R p) : stock R p ⟶ stock R p where
  app n := (κ.entry n.unop).asHom
  naturality _ _ f := by
    have h := leOfHom f.unop
    rw [← κ.red h]
    exact R.trans_red' _ _

namespace Track

abbrev exposure (R : Realization) (p : Nat.Primes) :
    Screen (fun n => Power (R.Wmod (p.val ^ n)) Bool) :=
  sidecar (flat R p)

lemma picture_pure (κ : Coil R p) : PureBlocks (exposure R p) (fun n => picture (κ.entry n)) :=
  graphs_pure (flat R p) κ.cartridge

lemma weight_pos (p : Nat.Primes) : 0 < weight p.val :=
  ENNReal.ofReal_pos.mpr (Real.log_pos (by exact_mod_cast p.prop.one_lt))

lemma weight_pow (p : Nat.Primes) (j : ℕ) : weight (p.val^j) = j * weight p.val := by
  rw [weight, Nat.cast_pow, Real.log_pow, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, weight]

end Track

variable {κ : Coil R p}

/-- Recover graphs at every depth as gap-limits. -/
theorem Tracks.depth {P : ∀ j, Bin R (p.val^j) → Prop}
    (h : Tracks P κ) (st : Stable (exposure R p) (fun j => {a | P j a})) (j) :
    picture (κ.entry j) ∈ closure {a | P j a} :=
  closure_blocks (picture_pure κ) st (by
    obtain ⟨k,a,ha,t,c⟩ := h
    intro δ hδ N
    have hd : 0 < δ / weight p.val := ENNReal.div_pos hδ.ne' (weight_ne_top _)
    obtain ⟨i, hi, he⟩ := ((t.eventually (eventually_ge_atTop (N+1))).and
      (c.eventually (gt_mem_nhds hd))).exists
    let n := k i
    have hn : N < n := hi
    refine ⟨n, hn.le, a i, ha i, ?_⟩
    change loss _ _ < _ at he
    unfold loss at he
    have pos : weight (p.val ^ k i) ≠ 0 := by
      rw [Track.weight_pow]
      exact mul_ne_zero (by exact_mod_cast (Nat.zero_lt_of_lt hn).ne') (Track.weight_pos p).ne'
    rw [ENNReal.div_lt_iff (.inl pos) (.inl (weight_ne_top _)), Track.weight_pow,
      mul_comm _ (weight p.val), ← mul_assoc,
      ENNReal.div_mul_cancel (Track.weight_pos p).ne' (weight_ne_top _)] at he
    exact he) j

lemma Tracks.recover (P : ∀ n, PPSystem (R.Wmod (p.val ^ n)))
    (push : ∀ i j (le : j ≤ i), ∀ a : Bin R (p.val ^ i), (P i).Good a →
      (P j).Good (a.push (powerMap Bool (R.trans (pow_dvd_pow _ le)))))
    (h : Tracks (fun n => (P n).Good) κ) (j) : κ.entry j ∈ (P j).maps := by
  have d := h.depth (systems_stable (flat R p) P push) j
  rw [((P j).isClosed_good (elen_finite _ _) _).closure_eq] at d
  exact d

/-- Standardness of all the tower graphs. -/
lemma Tracks.paint (h : Tracks (fun _ => (Paint R _).Good) κ) (j) :
    κ.entry j ∈ (Paint R _).maps :=
  Tracks.recover (fun _ => Paint R _)
    (fun _ _ le _ => PPSystem.Descends.push (R.paint.descends_trans (pow_dvd_pow _ le)))
    h j

/-- Commutation by recovery. -/
lemma Tracks.comm (μ : Coil R p)
    (h : Tracks (fun j => Preserves (μ.entry j).asHom) κ) (j) :
    Commute (κ.entry j) (μ.entry j) := by
  rw [← PPSystem.preserved_maps]
  refine Tracks.recover (fun n => PPSystem.preserved (μ.entry n).asHom) ?_ h j
  intro i k le a ha
  refine Preserves.push ha _ ?_
  rw [← powerMap_comp, ← powerMap_comp, ← μ.red le, trans_red']

/-! ## Uniqueness -/

lemma Coil.eq_of_close (κ μ : Coil R p) {k : ℕ → ℕ} (t : Tendsto k atTop atTop)
    {a : ∀ i, Bin R (p.val ^ k i)}
    (h : CloseTo _ (fun i => picture (κ.entry (k i))) a)
    (g : CloseTo _ (fun i => picture (μ.entry (k i))) a) :
    κ = μ := by
  have c : Tracks (fun n b => b = picture (μ.entry n)) κ := by
    refine ⟨k, _, fun _ => rfl, t, ?_⟩
    unfold CloseTo at *
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((h.add g).trans_eq (by rw [add_zero])) (fun _ => bot_le) ?_
    intro i
    dsimp only [loss]
    rw [← ENNReal.add_div]
    exact ENNReal.div_le_div_right (edist_triangle_right _ _ _) _
  apply Coil.ext
  funext j
  have r : picture (κ.entry j) ∈ closure ({picture (μ.entry j)} : Set _) :=
    c.depth (picture_pure μ) j
  rw [closure_singleton, Set.mem_singleton_iff] at r
  exact graphRel_injective r

/-- Fixedness from uniqueness. -/
lemma Tracks.fixed (g : R.Γ)
    (h : Tracks (fun _ a => moveSub g a = a) κ) (j) :
    moveAt g (κ.entry j) = κ.entry j := by
  obtain ⟨k,a,ha,t,c⟩ := h
  rw [← κ.entry_move]
  have e : κ = κ.move g := by
    refine Coil.eq_of_close _ _ t c ?_
    simpa only [Coil.entry_move, move_picture, ha] using c.move g
  rw [← e]

/-! ## Division -/

namespace Track

variable {m : ℕ}

/-- Thin a graph by a scalar. -/
def thin (k : ℕ) (f : At R m) : Bin R m :=
  (imageSubobject (k • 𝟙 _)).push (graphMap f.asHom)

lemma thin_good (P : PPSystem (R.Wmod m)) (k : ℕ) (f : At R m) (hf : k • f ∈ P.maps) :
    P.Good (thin k f) := by
  have h : P.Admits (k • f.asHom) := hf
  have i : P.Admits (k • 𝟙 _) := by simpa using P.admits_id.zsmul k
  rw [thin, ← Subobject.image_comp]
  let π := biproduct.π (fun _ : Bool => R.Wmod m) false
  have e : Epi π := by dsimp [π]; infer_instance
  suffices P.Good (imageSubobject (π ≫ (k • 𝟙 _) ≫ graphMap f.asHom)) by
    rw [Subobject.image_comp, Subobject.image_eq_top_iff.mpr e, Subobject.push_top] at this
    exact this
  refine PPSystem.good_image _ ?_
  rintro (_|_) (_|_) <;> simp [biproduct.components, π, h, i]

lemma edist_thin (k : ℕ) [NeZero k] (d : k ∣ m) (f : At R m) :
    edist (picture f) (thin k f) = weight k := by
  have e : imageSubobject (k • 𝟙 _) = kernelSubobject (R.trans d) :=
    (ShortComplex.exact_iff_image_eq_kernel _).mp (R.trans_exact d)
  rw [picture,graphRel, ← Subobject.push_top, thin, edist_push_of_mono, e,
    ← Subobject.pull_bot, ← Subobject.pull_top (R.trans d), edist_pull_of_epi,
    edist_bot_eq_esize, esize_top, elen_eq]

end Track

/-- If a fixed power multiple of the tower is supported at every level,
then its thinned graphs give approximants. -/
lemma Tracks.of_smul (P : ∀ j, PPSystem (R.Wmod (p.val ^ j))) (κ : Coil R p) (a : ℕ)
    (h : ∀ j, p.val ^ a • κ.entry j ∈ (P j).maps) :
    Tracks (fun j => (P j).Good) κ := by
  refine ⟨id, fun j => thin (p.val ^ a) (κ.entry j), fun j => thin_good _ _ _ (h j),
    tendsto_id, ?_⟩
  have t : Tendsto (fun j => weight (p.val ^ j)) atTop (𝓝 ∞) := by
    unfold weight
    refine ENNReal.tendsto_ofReal_nhds_top.mpr (Real.tendsto_log_atTop.comp ?_)
    simp only [Nat.cast_pow]
    exact tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast p.prop.one_lt)
  have t' : Tendsto (fun j => weight (p.val ^ a) / weight (p.val ^ j)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.div
      (tendsto_const_nhds (x := weight (p.val ^ a)))
      (Or.inr ENNReal.top_ne_zero) t (Or.inr (weight_ne_top _))
  apply t'.congr'
  filter_upwards [eventually_ge_atTop a] with j hj
  dsimp [loss]
  rw [edist_thin _ (pow_dvd_pow _ hj)]

end BSD.P2.Realization.Digits

end OAI.NumberTheory.BirchSwinnertonDyer
