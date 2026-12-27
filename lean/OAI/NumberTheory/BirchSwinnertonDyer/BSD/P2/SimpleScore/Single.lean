module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LawDefs

/-!
# Law of one simple score
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore

open SharedCat
open scoped Classical

variable {L K : Type*} [Lattice L] [BoundedOrder L] [Lattice K] [BoundedOrder K]
variable (f g : SimpleScore L) (b : L → ℝ)

section Jumps
open Filter Topology

variable {s : Finset ℝ}

theorem Grid.mem_of_jump {f : SimpleScore L} (hs : f.Grid s) {a}
    (ha : f.level a ≠ f.strict a) : a ∈ s := by
  by_contra hn
  obtain ⟨c,hc,hc',hc''⟩ := ((f.right a).and ((eventually_right_of_grid s a).and
    self_mem_nhdsWithin)).exists
  apply ha
  rw [← hc]
  exact hs (show a < c from hc'').le fun x hx h =>
    hc' x hx (lt_of_le_of_ne h fun he => hn (he ▸ hx))

/-- Actual jumps. -/
def jumps := f.grid.filter fun a => f.level a ≠ f.strict a

lemma mem_jumps {a} : a ∈ f.jumps ↔ f.level a ≠ f.strict a :=
  Finset.mem_filter.trans (and_iff_right_of_imp f.grid_grid.mem_of_jump)

lemma jump_ne_bot {a} (ha : a ∈ f.jumps) : f.level a ≠ ⊥ := by
  intro he
  exact (f.mem_jumps.mp ha) (he.trans (bot_unique ((f.strict_le_level a).trans he.le)).symm)

lemma capture_jump {a} (ha : f.level a ≠ ⊥) :
    ∃ x ∈ f.jumps, a ≤ x ∧ f.level a = f.level x := by
  let s := f.grid.filter fun x => a ≤ x ∧ f.level a = f.level x
  have hs : s.Nonempty := by
    obtain ⟨x,hx⟩ := (f.grid_grid.capture a).resolve_left ha
    exact ⟨x,Finset.mem_filter.mpr hx⟩
  let x := s.max' hs
  obtain ⟨_,hax,he⟩ := Finset.mem_filter.mp (s.max'_mem hs)
  refine ⟨x,f.mem_jumps.mpr ?_,hax,he⟩
  intro hn
  obtain ⟨c,hc,hxc : x < c⟩ := ((f.right x).and self_mem_nhdsWithin).exists
  have hec : f.level a = f.level c := he.trans (hn.trans hc.symm)
  obtain ⟨y,hy,hcy,hey⟩ := (f.grid_grid.capture c).resolve_left fun h => ha (hec.trans h)
  exact (hxc.trans_le hcy).not_ge (s.le_max' _ (Finset.mem_filter.mpr
    ⟨hy,hax.trans (hxc.le.trans hcy),hec.trans hey⟩))

lemma jumps_grid : f.Grid f.jumps := by
  intro a d had he
  refine le_antisymm ?_ (f.antitone had)
  by_cases ha : f.level a = ⊥
  · rw [ha]
    exact bot_le
  · obtain ⟨x,hx,hax,h⟩ := f.capture_jump ha
    exact h.le.trans (f.antitone (he x hx hax))

lemma grid_iff : f.Grid s ↔ f.jumps ⊆ s :=
  ⟨fun hs _ hx => hs.mem_of_jump (f.mem_jumps.mp hx), fun h => f.jumps_grid.mono h⟩

lemma jumps_map (φ : L → K) (h) : (f.map φ h).jumps ⊆ f.jumps :=
  (f.map φ h).grid_iff.mp (f.jumps_grid.map φ h)

lemma jumps_pushL (i : BoundedLatticeHom L K) : (f.pushL i).jumps ⊆ f.jumps :=
  f.jumps_map _ _

lemma jumps_gr (B : Band L) : (B.gr f).jumps ⊆ f.jumps :=
  f.jumps_map _ B.isMap_proj

variable {f}

lemma jump_le {a d} (h : f ≤ const d) (ha : a ∈ f.jumps) : a ≤ d :=
  le_of_not_gt fun hd => f.jump_ne_bot ha (f.level_bot_of_le_const h hd)

lemma le_jump {a d} (h : const d ≤ f) (ha : a ∈ f.jumps) : d ≤ a := by
  by_contra! h'
  apply f.mem_jumps.mp ha
  have he := top_unique (((const_le_iff _).mp h).ge.trans (f.level_le_strict h'))
  exact (f.level_top_of_const_le h h'.le).trans he.symm

lemma jump_nonneg (h : 0 ≤ f) {a} (ha : a ∈ f.jumps) : 0 ≤ a :=
  le_jump h ha

end Jumps

lemma law_tail (a : ℝ) :
    f.law b (fun x => if a ≤ x then 1 else 0) = b (f.level a) - b ⊥ := by
  rw [law_def,FiniteLaw.sum_apply]
  simpa [Finset.sum_filter] using f.sum_jump_ge b f.grid_grid a

lemma law_eq_sum {s : Finset ℝ} (hs : f.Grid s) :
    f.law b = ∑ x ∈ s, f.jump b x • FiniteLaw.atom x := by
  apply FiniteLaw.ext_tail
  intro a
  rw [law_tail,FiniteLaw.sum_apply]
  simpa [Finset.sum_filter] using (f.sum_jump_ge b hs a).symm

lemma law_eval {s : Finset ℝ} (hs : f.Grid s) (φ : ℝ → ℝ) :
    f.law b φ = ∑ x ∈ s, f.jump b x * φ x := by
  simp [law_eq_sum _ _ hs]

lemma law_total : f.law b (fun _ => 1) = b ⊤ - b ⊥ := by
  simp [f.law_eval b f.grid_grid, f.sum_jump b f.grid_grid]

lemma law_constant (c) : f.law b (fun _ => c) = (b ⊤ - b ⊥) * c := by
  rw [FiniteLaw.eval_const,law_total]

lemma law_on : (f.law b).On f.jumps := by
  intro φ ψ h
  rw [law_eval _ _ f.jumps_grid,law_eval _ _ f.jumps_grid]
  exact Finset.sum_congr rfl fun x hx => by rw [h x hx]

lemma law_strict (a : ℝ) :
    f.law b (fun x => if a < x then 1 else 0) = b (f.strict a) - b ⊥ := by
  obtain ⟨d,hd,h,had : a < d⟩ := ((f.right a).and ((eventually_right_of_grid f.jumps a).and
    self_mem_nhdsWithin)).exists
  rw [← hd, ← law_tail]
  exact f.law_on b fun x hx => if_congr ⟨h x hx,had.trans_le⟩ rfl rfl

lemma law_id : f.law b (fun x => x) = f.lovasz b := by
  rw [f.law_eval b f.grid_grid, ← f.sum_weighted_jump b f.grid_grid]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

lemma law_mono {b : L → ℝ} (hb : Monotone b)
    {φ ψ : ℝ → ℝ} (h : ∀ x ∈ f.jumps, φ x ≤ ψ x) : f.law b φ ≤ f.law b ψ := by
  rw [law_eval _ _ f.jumps_grid,law_eval _ _ f.jumps_grid]
  exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx)
    (sub_nonneg.mpr (hb (f.strict_le_level x)))

lemma law_nonneg {b : L → ℝ} (hb : Monotone b)
    {φ : ℝ → ℝ} (h : ∀ x ∈ f.jumps, 0 ≤ φ x) : 0 ≤ f.law b φ :=
  (FiniteLaw.eval_zero _).ge.trans (f.law_mono hb h)

lemma law_compare {f : SimpleScore L} {g : SimpleScore K} {b : L → ℝ} {c : K → ℝ}
    (ht : b ⊤ - b ⊥ = c ⊤ - c ⊥)
    (h : ∀ a, b (f.level a) - b ⊥ ≤ c (g.level a) - c ⊥)
    {φ : ℝ → ℝ} (hφ : Monotone φ) :
    f.law b φ ≤ g.law c φ :=
  FiniteLaw.tail_compare (by rw [law_total,law_total,ht]) (by simp only [law_tail]; exact h) hφ

lemma law_le_of_le {f g : SimpleScore L} {b : L → ℝ} (hb : Monotone b)
    (h : f ≤ g) {φ : ℝ → ℝ} (hφ : Monotone φ) : f.law b φ ≤ g.law b φ :=
  law_compare rfl (fun a => sub_le_sub (hb (h a)) le_rfl) hφ

lemma law_map (φ : L → K) (h) (c : K → ℝ) :
    (f.map φ h).law c = f.law fun x => c (φ x) := by
  apply FiniteLaw.ext_tail
  simp [law_tail,h.bot]

lemma law_pushL (i : BoundedLatticeHom L K) (c : K → ℝ) :
    (f.pushL i).law c = f.law fun x => c (i x) := f.law_map _ _ _

lemma law_const (x) :
    (const x).law b = (b ⊤ - b ⊥) • FiniteLaw.atom x := by
  simp [law_eq_sum _ _ (grid_const x), jump]

lemma law_ind (u : L) :
    (ind u).law b = (b ⊤ - b u) • FiniteLaw.atom 0 + (b u - b ⊥) • FiniteLaw.atom 1 := by
  rw [law_eq_sum _ _ (grid_ind u)]
  norm_num [jump]

lemma law_shift (c) :
    (f.shift c).law b = (f.law b).map fun x => x+c := by
  apply FiniteLaw.ext_tail
  intro a
  simp only [FiniteLaw.map_apply, ← sub_le_iff_le_add, law_tail, level_shift]

lemma law_scale {c} (hc : 0 ≤ c) :
    (f.scale c).law b = (f.law b).map fun x => c*x := by
  rcases hc.eq_or_lt with rfl|hc
  · ext
    simp [zero_eq,law_const,law_constant]
  apply FiniteLaw.ext_tail
  intro a
  simp only [FiniteLaw.map_apply, ← div_le_iff₀' hc, law_tail, level_scale _ hc]

lemma law_op :
    f.op.law (fun u => - b (OrderDual.ofDual u)) = (f.law b).map fun x => -x := by
  ext
  rw [law_eval _ _ f.grid_grid.op, Finset.sum_image neg_injective.injOn,
    FiniteLaw.map_apply, law_eval _ _ f.grid_grid]
  simp [jump,sub_eq_add_neg,add_comm]

section Linearity

lemma law_const_fn (r : ℝ) : f.law (fun _ => r) = 0 := by
  apply FiniteLaw.ext_tail
  simp [law_tail]

lemma law_add_fn (c : L → ℝ) : f.law (fun x => b x + c x) = f.law b + f.law c := by
  apply FiniteLaw.ext_tail
  intro
  simp only [FiniteLaw.add_apply, law_tail]
  ring

lemma law_sub_fn (c : L → ℝ) : f.law (fun x => b x - c x) = f.law b - f.law c := by
  apply FiniteLaw.ext_tail
  intro
  simp only [FiniteLaw.sub_apply, law_tail]
  ring

lemma law_mul_fn (r : ℝ) : f.law (fun x => r * b x) = r • f.law b := by
  apply FiniteLaw.ext_tail
  simp [law_tail,mul_sub]

lemma law_neg_fn : f.law (fun x => -b x) = - f.law b := by
  simpa using f.law_mul_fn b (-1)

lemma law_sum_fn {ι : Type*} (s : Finset ι) (c : ι → L → ℝ) :
    f.law (fun x => ∑ i ∈ s, c i x) = ∑ i ∈ s, f.law (c i) := by
  apply FiniteLaw.ext_tail
  simp [law_tail,Finset.sum_sub_distrib]

end Linearity

section Bands

variable (B : Band L)

lemma localLaw_tail (u : L) (a : ℝ) :
    f.localLaw b u (fun x => if a ≤ x then 1 else 0) = b (f.level a ⊓ u) - b ⊥ := by
  simp [localLaw,law_tail]

lemma localLaw_total (u : L) :
    f.localLaw b u (fun _ => 1) = b u - b ⊥ := by simp [localLaw,law_total]

@[simp] lemma localLaw_bot : f.localLaw b ⊥ = 0 := by simp [localLaw,law_const_fn]
@[simp] lemma localLaw_top : f.localLaw b ⊤ = f.law b := by simp [localLaw]

lemma localLaw_id (u : L) :
    f.localLaw b u (fun x => x) = f.deg b u := law_id ..

lemma localLaw_shift (u : L) (c) :
    (f.shift c).localLaw b u = (f.localLaw b u).map fun x => x+c := law_shift ..

lemma localLaw_scale (u : L) {c} (hc : 0 ≤ c) :
    (f.scale c).localLaw b u = (f.localLaw b u).map fun x => c*x := law_scale _ _ hc

omit [BoundedOrder L] in
@[simp] lemma Band.grFn_bot : B.grFn b ⊥ = 0 := sub_self _
omit [BoundedOrder L] in
@[simp] lemma Band.grFn_top : B.grFn b ⊤ = B.diff b := rfl

variable {b}

omit [BoundedOrder L] in
lemma IsMod.grFn (hb : IsMod b) : IsMod (B.grFn b) := by
  intro x y
  change b ((x:L) ⊓ y) - _ + (b ((x:L) ⊔ y) - _) =
    b x - b B.lo + (b y - b B.lo)
  linarith only [hb x y]

lemma IsVol.grFn (hb : IsVol b) : IsVol (B.grFn b) :=
  ⟨B.grFn_bot _,fun _ _ h => sub_le_sub (hb.mono h) le_rfl,hb.modular.grFn B⟩

omit [BoundedOrder L] in
lemma Band.grFn_proj (hb : IsMod b) (u : L) :
    B.grFn b (B.proj u) = b (u ⊓ B.hi) - b (u ⊓ B.lo) := by
  have he := hb (u ⊓ B.hi) B.lo
  rw [inf_assoc,inf_eq_right.mpr B.le] at he
  unfold Band.grFn
  rw [Band.coe_proj]
  linarith only [he]

lemma Band.law_gr (hb : IsMod b) :
    (B.gr f).law (B.grFn b) = f.localLaw b B.hi - f.localLaw b B.lo := by
  apply FiniteLaw.ext_tail
  intro
  rw [law_tail,B.level_gr,B.grFn_proj hb,B.grFn_bot,FiniteLaw.sub_apply,localLaw_tail,localLaw_tail]
  ring

lemma Band.law_gr_eval (hb : IsMod b) (φ : ℝ → ℝ) :
    (B.gr f).law (B.grFn b) φ = f.localLaw b B.hi φ - f.localLaw b B.lo φ := by
  rw [Band.law_gr _ _ hb, FiniteLaw.sub_apply]

end Bands

section Local

lemma Band.localLaw_gr [IsModularLattice L] (B : Band L) {b : L → ℝ} (hb : IsMod b) (x : B.lat) :
    (B.gr f).localLaw (B.grFn b) x = f.localLaw b x - f.localLaw b B.lo := by
  apply FiniteLaw.ext_tail
  intro a
  rw [localLaw_tail, B.level_gr, B.grFn_bot, sub_zero, FiniteLaw.sub_apply,localLaw_tail,localLaw_tail]
  have he : ((B.proj (f.level a) ⊓ x : B.lat) : L) =
      (f.level a ⊓ (x:L)) ⊔ B.lo := by
    change ((f.level a ⊓ B.hi ⊔ B.lo) ⊓ (x:L)) = _
    rw [sup_comm _ B.lo,sup_inf_assoc_of_le _ x.lo_le,inf_assoc,inf_eq_right.mpr x.le_hi,sup_comm]
  have hm := hb (f.level a ⊓ x) B.lo
  rw [inf_assoc,inf_eq_right.mpr x.lo_le] at hm
  rw [Band.grFn,he]
  linarith only [hm]

variable {b}

lemma localLaw_mono (hb : IsVol b) {φ : ℝ → ℝ} (h : ∀ x ∈ f.jumps, 0 ≤ φ x) :
    Monotone (fun u => f.localLaw b u φ) := by
  intro u v huv
  let B : Band L := ⟨u,v,huv⟩
  apply sub_nonneg.mp
  exact le_of_le_of_eq ((B.gr f).law_nonneg (hb.grFn B).mono
    (fun x hx => h x (f.jumps_gr B hx))) (B.law_gr_eval f hb.modular φ)

lemma localLaw_nonneg (hb : IsVol b) {φ : ℝ → ℝ}
    (h : ∀ x ∈ f.jumps, 0 ≤ φ x) (u : L) : 0 ≤ f.localLaw b u φ := by
  simpa using f.localLaw_mono hb h (bot_le (a := u))

lemma localLaw_super (hb : IsVol b) {φ : ℝ → ℝ} (h : Monotone φ) :
    IsSuper (fun u => f.localLaw b u φ) := by
  intro u v
  rw [← FiniteLaw.add_apply,← FiniteLaw.add_apply]
  apply FiniteLaw.tail_compare _ _ h
  · simp only [FiniteLaw.add_apply,localLaw_total,hb.bot,sub_zero]
    exact (hb.modular u v).symm
  · intro a
    simp only [FiniteLaw.add_apply,localLaw_tail,hb.bot,sub_zero]
    rw [← hb.modular]
    refine add_le_add (hb.mono ?_) (hb.mono ?_)
    · exact le_inf (inf_le_left.trans inf_le_left) (inf_le_inf inf_le_right inf_le_right)
    · exact sup_le (inf_le_inf le_rfl le_sup_left) (inf_le_inf le_rfl le_sup_right)

lemma localLaw_sub (hb : IsVol b) {φ : ℝ → ℝ} (h : Antitone φ) :
    IsSub (fun u => f.localLaw b u φ) := by
  intro u v
  have hh := f.localLaw_super hb (φ := fun x => -φ x)
    (fun _ _ he => neg_le_neg (h he)) u v
  simp only [FiniteLaw.eval_neg] at hh
  linarith only [hh]

lemma localLaw_incr_le {f g : SimpleScore L} (hb : IsVol b) (hle : f ≤ g)
    {φ : ℝ → ℝ} (h : Monotone φ) {u v : L} (huv : u ≤ v) :
    f.localLaw b v φ - f.localLaw b u φ ≤ g.localLaw b v φ - g.localLaw b u φ := by
  let B : Band L := ⟨u,v,huv⟩
  simpa only [B.law_gr_eval _ hb.modular] using
    law_le_of_le (hb.grFn B).mono (B.gr_mono hle) h

lemma deg_super (hb : IsVol b) : IsSuper (f.deg b) := by
  simpa only [localLaw_id] using f.localLaw_super hb (φ := fun x => x) monotone_id

@[simp] lemma deg_bot (b : L → ℝ) : f.deg b ⊥ = 0 := by rw [← localLaw_id]; simp
@[simp] lemma deg_top (b : L → ℝ) : f.deg b ⊤ = f.lovasz b := by simp [SimpleScore.deg]

lemma deg_incr_le {f g : SimpleScore L} (hb : IsVol b) (hle : f ≤ g)
    {u v : L} (huv : u ≤ v) :
    f.deg b v - f.deg b u ≤ g.deg b v - g.deg b u := by
  simp only [← localLaw_id]
  exact localLaw_incr_le hb hle monotone_id huv

lemma Band.lovasz_gr (B : Band L) (hb : IsMod b) :
    (B.gr f).lovasz (B.grFn b) = B.diff (f.deg b) := by
  rw [← law_id,B.law_gr_eval f hb,localLaw_id,localLaw_id]
  rfl

end Local

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
