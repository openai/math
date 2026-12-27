module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Accessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Plane.Plane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TensorExtension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.ClassTF.Geometry

/-! Modular geometry. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim


noncomputable section

namespace GeomImpl

open _root_.Filter Filter Topology

variable {P Q : Type} {d : P → P → ℝ}

theorem extend {F : TF P ℚ} (h : F.Modular) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (_ : CAT.CAT0 X)
      (G : TF X ℚ) (f : P → X), G.Modular ∧ G.dist = dist ∧ G.pull f = F :=
  by
    obtain ⟨X,_,_,_,G,f,hG,e,rfl⟩ := ClassTF.Midpoint.extend (ClassTF.modular_midpoint ℚ) h
    exact ⟨X,‹_›,‹_›,‹_›,G,f,hG,by funext p q; exact e p q,rfl⟩

theorem realize (h : Allowed d) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (_ : CAT.CAT0 X),
      Allowed (dist : X → X → ℝ) ∧
      ∃ f : P → X, ∀ p q, dist (f p) (f q) = d p q := by
  obtain ⟨F,hF,rfl⟩ := (allowed_iff _).mp h
  obtain ⟨X,_,_,_,G,f,hG,e,rfl⟩ := extend hF
  exact ⟨X,‹_›,‹_›,‹_›,(allowed_iff _).mpr ⟨G,hG,e⟩,f,by simp [TF.pull_dist,e]⟩

theorem pull (h : Allowed d) (f : Q → P) :
    Allowed (fun a b => d (f a) (f b)) := by
  obtain ⟨F,hF,rfl⟩ := (allowed_iff _).mp h
  exact (allowed_iff _).mpr ⟨_,hF.pull f, by funext p q; rw [TF.pull_dist]⟩

theorem scale (h : Allowed d) {r : ℝ} (hr : 0 ≤ r) :
    Allowed (fun a b => r * d a b) := by
  rcases hr.eq_or_lt with rfl|hr
  · obtain ⟨X,_,_,_,hX,f,e⟩ := realize h
    cases isEmpty_or_nonempty P
    · convert h
    · obtain ⟨p⟩ := ‹Nonempty P›
      simpa using pull hX (fun _ : P => f p)
  obtain ⟨F,hF,rfl⟩ := (allowed_iff _).mp h
  exact (allowed_iff _).mpr ⟨_,hF.scale r hr, by funext p q; rw [TF.scale_dist]⟩

theorem closed (P : Type) :
    IsClosed {d : P → P → ℝ | Allowed d} := by
  rw [isClosed_iff_frequently]
  intro d hd
  let D (F : {F : TF P ℚ // F.Modular}) := F.val.dist
  have : (comap D (𝓝 d)).NeBot := comap_neBot (fun s hs => by
    obtain ⟨d',ha,hb⟩ := (hd.and_eventually (eventually_mem_set.mpr hs)).exists
    obtain ⟨F,hF,rfl⟩ := (allowed_iff _).mp ha
    exact ⟨⟨F,hF⟩,hb⟩)
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le (comap D (𝓝 d))
  have h : Tendsto D ↑u (𝓝 d) := map_le_iff_le_comap.mpr hu
  have hp (p q) : Tendsto (fun F => D F p q) ↑u (𝓝 (d p q)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h p) q
  obtain ⟨F,hF⟩ := TF.ultralimit u Subtype.val
    (fun x => ⟨LogVal.trivial ℚ x, .of_forall fun G => by
      rw [show G.val.logVal = _ from G.property.triv]⟩)
    (fun p q => ⟨_, (hp p q).eventually (ge_mem_nhds (lt_add_one _))⟩)
  refine (allowed_iff _).mpr ⟨F,
    TF.isClosed_setOf_modular.mem_of_tendsto hF (.of_forall Subtype.property), ?_⟩
  funext p q
  exact tendsto_nhds_unique (((TF.continuous_dist p q).tendsto F).comp hF) (hp p q)

theorem extend_plane [Nonempty P] {F : TF P ℚ} (h : F.Modular)
    {k : ℕ} (j : P → Plane k) {r : ℝ} (hr : 0 ≤ r)
    (hj : ∀ p q, F.dist p q ≤ r * euclid (j p) (j q)) :
    ∃ G : TF (Plane k) ℚ, G.Modular ∧ G.pull j = F ∧ ∀ x y, G.dist x y ≤ r * euclid x y := by
  obtain ⟨X,_,_,_,G,f,hG,e,rfl⟩ := extend h
  simp only [TF.pull_dist,e] at hj
  have : Nonempty X := Nonempty.map f inferInstance
  obtain ⟨g,hg,he⟩ := Plane.extend j f hr hj
  exact ⟨_,hG.pull g, by rw [TF.pull_pull,show (fun x => g (j x)) = f from funext he], by simpa [TF.pull_dist,e]⟩

/-- A cube already gives all of Euclidean space, by scaling the
filled-in inner box and closedness of the modular class. -/
theorem of_cube {k : ℕ}
    {d : (Fin (k+1) → Bool) → (Fin (k+1) → Bool) → ℝ}
    (hd : Allowed d) {r : ℝ} (hr : 0 < r)
    (he : ∀ x y, d x y ^ 2 = ∑ i, if x i = y i then 0 else r) :
    Allowed (@euclid (k+1)) := by
  obtain ⟨X,_,_,_,hX,c,e⟩ := realize hd
  have aux (R : ℝ) : ∃ d : Plane (k+1) → Plane (k+1) → ℝ,
      0 < R → Allowed d ∧ ∀ x y, Plane.Inside R x → Plane.Inside R y → d x y = euclid x y := by
    by_cases hR : 0 < R
    · obtain ⟨s,hs,f,hf⟩ := Plane.inside_cube (by omega) c hr (by simp [e,he]) hR
      exact ⟨_,fun _ => ⟨scale (pull hX f) hs.le,hf⟩⟩
    · exact ⟨euclid,fun hh => (hR hh).elim⟩
  choose D hD using aux
  have hD' : Tendsto D atTop (𝓝 euclid) := tendsto_pi_nhds.mpr fun x =>
    tendsto_pi_nhds.mpr fun y => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop 0, Plane.eventually_inside x, Plane.eventually_inside y]
        with R hR hx hy
      exact ((hD _ hR).2 x y hx hy).symm)
  exact (closed _).mem_of_tendsto hD' ((eventually_gt_atTop 0).mono fun _ hR => (hD _ hR).1)

theorem no_cube {k : ℕ} (h : Step k)
    {d : (Fin (k+1) → Bool) → (Fin (k+1) → Bool) → ℝ}
    (hd : Allowed d) {r : ℝ} (hr : 0 < r)
    (he : ∀ x y, d x y ^ 2 = ∑ i, if x i = y i then 0 else r) :
    False :=
  h.no (of_cube hd hr he)

theorem base {F : TF Bool ℚ} (h : F.Modular) (he : F.dist true false = 1) :
    Allowed (@euclid 1) := by
  have hd := pull ((allowed_iff _).mpr ⟨F,h,rfl⟩) (fun b : Fin 1 → Bool => b 0)
  apply of_cube hd (show (0:ℝ) < 1 from zero_lt_one)
  intro x y
  simp only [Nat.reduceAdd, Fin.sum_univ_one]
  cases x 0 <;> cases y 0 <;> simp [he,(F.dist_comm false true).trans he]

/-- Reduction of the modular flat theorem to ruling out Step (the first missing
dimension), given a two-point seed. -/
theorem all_flats (seed : ∃ F : TF Bool ℚ, F.Modular ∧ F.dist true false = 1)
    (h : ∀ k, ¬ Step k) (n : ℕ) : HasFlat (EuclideanSpace ℝ (Fin n)) ℚ := by
  obtain ⟨F,hF,eF⟩ := seed
  have b := base hF eF
  have g : Allowed (@euclid n) := by
    induction n with
    | zero =>
      convert pull b (fun _ : Plane 0 => 0) using 1
      funext x y
      rw [Subsingleton.elim x y]
      simp
    | succ n ih =>
      by_cases hn : n = 0
      · exact hn ▸ b
      by_contra h'
      exact h n ⟨by omega, ih, h'⟩
  change ∃ G : TF (Plane.E n) ℚ, G.Modular ∧ G.dist = dist
  apply (allowed_iff _).mp
  simpa using pull g Plane.emb.symm

end GeomImpl

/-! ## Interpreting cheapness in tensor functionals

Proof of the soundness of the rules in `Cheap`, including message-passing.
Uses the tensor functional axioms and basic geometry, not modularity. -/


namespace Cheap

open BSD.H

section General

variable {P A B : Type}

open Classical in
private theorem closed_sep (f : Format P A) (s : B → A) :
    f.Sep (fun a => if ∀ p, ∃ b, f.agrees p a (s b) then (1:ℚ) else 0) := by
  let good a := ∀ p, ∃ b, f.agrees p a (s b)
  intro t i j
  have h {x y} (hx : good x) (hy : good y) : good (f.mix t x y) := by
    intro p
    by_cases hp : p ∈ t
    · exact (hx p).imp fun _ => f.trans (f.mix_in hp)
    · exact (hy p).imp fun _ => f.trans (f.mix_out hp)
  have e : good (f.mix t i j) ∧ good (f.mix t j i) ↔ good i ∧ good j :=
    ⟨fun ⟨x,y⟩ => by simpa using And.intro (h x y) (h y x),
     fun ⟨x,y⟩ => ⟨h x y,h y x⟩⟩
  have w (x y) :
      (if good x then (1:ℚ) else 0) * (if good y then 1 else 0) =
      if good x ∧ good y then 1 else 0 := by
    by_cases hx : good x <;> simp [hx]
  rw [w,w]
  simp only [e]

variable [Finite A] [Finite B] {f : Format P A} {g : Format P B}

/-- Restrict via the pointwise closure of successful pairs. -/
private theorem restrict (x : B → ℚ) (u : A → B)
    (det : ∀ a b, x b ≠ 0 → (∀ p, ∃ a', g.agrees p b (u a') ∧ f.agrees p a a') → b = u a) :
    Ten.of f (fun a => x (u a)) ≤ Ten.of g x := by
  classical
  let ker b a : ℚ :=
    if ∀ p, ∃ a', g.agrees p b (u a') ∧ f.agrees p a a' then 1 else 0
  refine ⟨⟨ker, closed_sep (g.prod f) (fun a => (u a,a))⟩, ?_⟩
  funext a
  change ∑ᶠ b, x b * ker b a = x (u a)
  unfold ker
  rw [finsum_eq_single _ (u a)]
  · rw [_root_.ite_eq_left, mul_one]
    exact fun p => ⟨a,g.refl ..,f.refl ..⟩
  · intro b h
    split
    · rename_i hb
      rw [show x b = 0 from by_contra fun h' => h (det a b h' hb), zero_mul]
    · exact mul_zero _

private theorem send_le (x : B → ℚ) (u : A → B)
    {ι : Type} [Finite ι] (s t : ι → P) {W : ι → Type} [∀ i, Finite (W i)]
    (msg : ∀ i, A → W i)
    (source : ∀ i, f.Local (s i) (msg i))
    (det : ∀ p a b, f.agrees p a b → (∀ i, t i = p → msg i a = msg i b) →
      g.agrees p (u a) (u b)) :
    Ten.of f (fun a => x (u a)) ≤ Ten.of g x * Ten.wires ℚ s t W := by
  let w := Ten.wires ℚ s t W
  let v (a) : B × w.I := (u a, fun i => (msg i a,msg i a))
  let y (b : B × w.I) := x b.1 * w.val b.2
  have he : (fun a => x (u a)) = fun a => y (v a) := by
    funext a
    exact (show y (v a) = x (u a) from by
      simp [v,y,w, Ten.wires_diagonal s t W (fun i => msg i a)]).symm
  rw [he]
  apply restrict (g:=g.prod w.fmt)
  intro a b hn h
  have bm (i) : b.2 i = (msg i a,msg i a) := by
    have d := Ten.wires_diagonal_of_ne s t W b.2 (mul_ne_zero_iff.mp hn).2 i
    obtain ⟨a',hp,ha⟩ := h (s i)
    have e : (b.2 i).1 = msg i a' := (hp.2 i).1 rfl
    rw [← source i ha] at e
    exact Prod.ext e (d.symm.trans e)
  apply Prod.ext _ (funext bm)
  apply g.sep
  intro p
  obtain ⟨a',hp,ha⟩ := h p
  apply g.trans hp.1
  apply g.symm
  apply det p a a' ha
  intro i hi
  have e : (b.2 i).2 = msg i a' := (hp.2 i).2 hi
  simpa [bm] using e

private theorem sep_le {x : A → ℚ} (h : f.Sep x) : Ten.of f x ≤ 1 := by
  refine ⟨⟨fun _ a => x a, h.snd⟩, ?_⟩
  funext a
  change ∑ᶠ _ : Unit, 1 * x a = x a
  simp [finsum_eq_sum_of_fintype]

variable {F : TF P ℚ}

private theorem mul_bound (x y : A → ℚ) :
    F.on f (fun a => x a * y a) ≤ F.on f x + F.on f y := by
  unfold TF.on
  rw [← F.mul]
  exact F.read_le (b:=Box.of f) (c:=Box.of (f.prod f)) (fun a => x a.1 * y a.2)
    (fun a => (a,a)) (fun _ _ _ h => ⟨h,h⟩)

private theorem hide_le [Fintype B] (x : A × B → ℚ) :
    Ten.of f (fun a => ∑ b, x (a,b)) ≤ Ten.of (f.prod g) x := by
  classical
  refine ⟨⟨fun p a => if p.1 = a then 1 else 0,
    Format.Sep.delta (G:=f) _ _ (fun _ _ _ h => h.1.1) (fun _ _ _ h => h.2)⟩, ?_⟩
  funext a
  change ∑ᶠ p, x p * (if p.1 = a then 1 else 0) = ∑ b, x (a,b)
  let := Fintype.ofFinite A
  rw [finsum_eq_sum_of_fintype,Fintype.sum_prod_type_right]
  simp

private theorem log_card_le {ι : Type} [Fintype ι] {n : ℕ} (h : Fintype.card ι ≤ 2 ^ n) :
    Real.log (Nat.card ι) ≤ n * Real.log 2 := by
  rw [Nat.card_eq_fintype_card]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0|hp
  · rw [h0,Nat.cast_zero,Real.log_zero]; exact mul_nonneg (by positivity) log_two_pos.le
  rw [← Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact_mod_cast h

private theorem wire_le (F : TF P ℚ) (p q : P)
    {ι : Type} [Fintype ι] {n : ℕ} (h : Fintype.card ι ≤ 2 ^ n) :
    F (Ten.wire ℚ p q ι) ≤ ↑(F.dist p q * (n * Real.log 2)) := by
  cases isEmpty_or_nonempty ι
  · rw [(F.eq_bot_iff _).mpr (by rw [Ten.wire_nz_iff]; exact not_nonempty_iff.mpr ‹_›)]
    exact bot_le
  rw [F.wire,WithBot.coe_le_coe]
  exact mul_le_mul_of_nonneg_left (log_card_le h) (F.dist_nonneg ..)

end General

section

variable {k : ℕ} {F : TF (Plane k) ℚ} {r : ℝ}

private theorem wires_bound (hd : ∀ p q, F.dist p q ≤ r * euclid p q)
    {ι : Type} [Fintype ι] (s t : ι → Plane k)
    {W : ι → Type} [∀ i, Fintype (W i)] (w : ι → ℕ)
    (hw : ∀ i, Fintype.card (W i) ≤ 2 ^ w i) :
    F (Ten.wires ℚ s t W) ≤ ↑((∑ i, w i * euclid (s i) (t i)) * (r * Real.log 2)) := by
  rw [Ten.wires,F.pi,finsum_eq_sum_of_fintype,Finset.sum_mul,WithBot.coe_sum]
  apply Finset.sum_le_sum
  intro i _
  apply (wire_le _ _ _ (hw i)).trans
  rw [WithBot.coe_le_coe]
  calc
    _ ≤ r * euclid (s i) (t i) * (w i * Real.log 2) :=
      mul_le_mul_of_nonneg_right (hd ..) (mul_nonneg (by positivity) log_two_pos.le)
    _ = _ := by ring

variable {A : Type} [Finite A] {f : Format (Plane k) A} {c : ℝ}

private theorem sum_bound (hd : ∀ p q, F.dist p q ≤ r * euclid p q)
    {ι J : Type} [Fintype ι] [Fintype J] (s : J → Plane k) (p : Plane k)
    (hs : f.On (Set.range s)) {n : ℕ} (hn : Fintype.card ι ≤ 2 ^ n)
    {x : ι → A → ℚ} (h : ∀ i, F.on f (x i) ≤ ↑(c * (r * Real.log 2))) :
    F.on f (fun a => ∑ i, x i a) ≤
      ↑((c + n * ∑ j, euclid (s j) p) * (r * Real.log 2)) := by
  classical
  let t := Finset.univ.image s
  have ht : (Box.of f).On t := by
    change f.On ↑t
    simpa [t]
  rw [show (fun a => ∑ i, x i a) = ∑ᶠ i, x i from by funext; simp [finsum_eq_sum_of_fintype]]
  apply (F.finsum_le ht x h).trans
  rw [add_mul,WithBot.coe_add]
  apply add_le_add le_rfl
  rw [WithBot.coe_le_coe]
  have hw : F.width t ≤ r * ∑ j, euclid (s j) p := by
    apply (F.width_le_sum t p).trans
    apply (Finset.sum_image_le_of_nonneg (fun q _ => F.dist_nonneg p q)).trans
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (F.dist_comm _ _).trans_le (hd ..)
  exact (mul_le_mul hw (log_card_le hn) (log_card_nonneg _) ((F.width_nonneg t).trans hw)).trans
    (le_of_eq (by ring))

/-- Every cheapness certificate is sound on a trivially valued spectrum point
with distances dominated by the scaled ambient ones. Cost units are binary. -/
theorem sound {x : A → ℚ} (h : Cheap f c x)
    (hF : F.Triv) (hr : 0 ≤ r) (hd : ∀ p q, F.dist p q ≤ r * euclid p q) :
    F.on f x ≤ ↑(c * (r * Real.log 2)) := by
  induction h generalizing F r with
  | mono _ h ih =>
    apply (ih hF hr hd).trans
    exact WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_right h (mul_nonneg hr log_two_pos.le))
  | @zero A _ f c => exact (F.tensor_zero (Box.of f)).trans_le bot_le
  | sep h =>
    apply (hF.monotone (sep_le h)).trans
    simp
  | @send A B _ _ f g c x _ u _ _ s t _ _ w msg card source det ih =>
    apply (hF.monotone (send_le x u s t msg source det)).trans
    rw [F.mul, add_mul, WithBot.coe_add]
    exact add_le_add (ih hF hr hd) (wires_bound hd s t w card)
  | mul _ _ ih jh =>
    apply (mul_bound ..).trans
    rw [add_mul, WithBot.coe_add]
    exact add_le_add (ih hF hr hd) (jh hF hr hd)
  | hide _ ih => exact (hF.monotone (hide_le _)).trans (ih hF hr hd)
  | sum s p hs hn _ ih => exact sum_bound hd s p hs hn (fun i => ih i hF hr hd)
  | @map A _ f c x _ u t ht hu ih =>
    rw [show t*c*(r*Real.log 2) = c*(r*t*Real.log 2) from by ring]
    apply ih (F := F.pull u) hF (mul_nonneg hr ht)
    intro p q
    rw [F.pull_dist,mul_assoc]
    exact (hd _ _).trans (mul_le_mul_of_nonneg_left (hu ..) hr)

end
end Cheap
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
