module

public import OAI.NumberTheory.HeckeWeil.Prism.Deal
public import OAI.NumberTheory.HeckeWeil.Prism.Wire

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism.Wire

open T Filter OAI.NumberTheory.Transcendence.Tensor Real

/-- Two temperatures. -/
abbrev Setting := Bool → Plane

/-- Parameters for comparison, including common strike and cloud. -/
structure Studio (R : Type) where
  /-- Cloud scale. -/
  r : ℝ
  hr : 0 < r
  /-- Strike. -/
  s : ℝ
  /-- Common cloud. -/
  C : Finset Site
  zero : 0 ∈ C

namespace Studio

variable {R : Type}
variable (v : Studio R)

/-- Cloud position. -/
def posn (x : Setting) (i : Bool) : Site := cloud v.r (x i)

/-- Both sites of setting in cloud. -/
def Covers (x : Setting) := ∀ i, v.posn x i ∈ v.C

lemma cloud0 : cloud v.r 0 = 0 := by simp [cloud]

lemma home : v.Covers 0 := by
  intro i; simpa [posn, v.cloud0] using v.zero

/-- Cloud with hub. -/
def grid (J : ℝ) := insert (hub J) v.C

lemma hub_grid (J : ℝ) : hub J ∈ v.grid J := Finset.mem_insert_self ..

lemma grid_mono (J : ℝ) : v.C ⊆ v.grid J := Finset.subset_insert ..

lemma zero_grid (J : ℝ) : 0 ∈ v.grid J := v.grid_mono J v.zero

/-- Cloud width. -/
def W : ℝ := width v.C

/-- Grid width. -/
def w (J : ℝ) : ℝ := width (v.grid J)

/-- Branch score. -/
def strike (i : Bool) : ℝ := if i then -v.s else 0

variable [Fintype R]

variable (K : Type) [Field K]

/-- Branch generator. -/
@[reducible] def strand (x : Setting) (i : Bool) :=
  (Gen.wire K R (x i)).shift (v.strike i)

/-- Switch generator. -/
@[reducible] def dial (x : Setting) : Gen K R := Gen.concat ∅ (v.strand K x)

lemma full (x) : (v.dial K x).Full :=
  Gen.full_concat (v.strand K x) (i := false) (Gen.full_wire K R (x false)) _

variable {K}

lemma dial_eq (x) : v.dial K x =
    Gen.concat ∅ (fun i : Bool =>
      if i then (Gen.wire K R (x true)).shift (-v.s) else Gen.wire K R (x false)) := by
  unfold dial
  refine congrArg (Gen.concat ∅) (funext ?_)
  rintro (_ | _)
  · simp [strand, strike, Gen.shift, Gen.wire]
  · rfl

variable (K)

/-- Encode branch and wire indices. -/
def flashIx (x) (p : Bool × R) : R × (v.dial K x).X :=
  ⟨p.2, p.1, p.2⟩

lemma flash_inj (x) : Function.Injective (v.flashIx K x) :=
  Function.LeftInverse.injective (g := fun p => (p.2.1, p.1)) (fun _ => rfl)

/-- Flash (dial stub trimmed to support). -/
@[reducible] def flash (x : Setting) (J : ℝ) : Feat K :=
  (stub v.r (v.dial K x) J).comap (v.flashIx K x) (v.flash_inj K x)

lemma flash_val (x J) (p : Bool × R) : (v.flash K x J).val p = 1 := by
  classical
  exact Matrix.one_apply_eq p.2

lemma flash_score (x J) (p : Bool × R) : (v.flash K x J).s p = v.strike p.1 := by
  change 0 + (0 + v.strike p.1) = _
  simp

lemma flash_branch {x J} : (v.flash K x J).v.Has 0 (Prod.fst : Bool × R → Bool) := by
  intro p q h
  have hz : cloud v.r 0 = 0 := by simp [cloud]
  exact ((h.2 0 hz) (.inl rfl)).choose.symm

lemma flash_same {x J a} {i : Bool} {z y : R} :
    (v.flash K x J).v.rel a (i, z) (i, y) ↔
    ((a = hub J → z = y) ∧ (a = v.posn x i → z = y)) := by
  refine and_congr Iff.rfl ⟨fun h e => ?_, fun h b eb => ?_⟩
  · exact (Gen.rel_sumView ..).mp (h (x i) e.symm) rfl
  · exact (Gen.rel_sumView ..).mpr fun ex => h (eb.symm.trans (congrArg _ ex))

lemma flash_away {x J a} (ne : a ≠ 0) (away : ∀ i, a ≠ v.posn x i) (p q : Bool × R) :
    (v.flash K x J).v.rel a p q ↔ (a = hub J → p.2 = q.2) := by
  refine and_iff_left ?_
  rintro b eb (z | t | t)
  · subst b; exact (ne (eb.symm.trans v.cloud0)).elim
  · simp at t
  · obtain ⟨i, z, y, h⟩ := Set.mem_iUnion.mp t
    exact (h (fun e => (away i (eb.symm.trans (congrArg _ e))).elim)).elim

lemma flash_local {x} (hx : v.Covers x) (J) :
    (v.flash K x J).Local (v.grid J) := by
  refine (Feature.local_iff ..).mpr fun a ha p q =>
    (v.flash_away K (a := a) (x := x) (fun h => ha (h.symm ▸ v.zero_grid J))
      (fun i h => ha (h.symm ▸ v.grid_mono J (hx i))) p q).mpr
      (fun h => (ha (h.symm ▸ v.hub_grid J)).elim)

variable {K} {T : Tariff K} [Quiet T]
variable (P : Price Site T)

lemma flash_home (J a) (i j : Bool) (z y : R) :
    (v.flash K 0 J).v.rel a (i, z) (j, y) ↔
    ((a = 0 → i = j) ∧ (a ∈ ({0, hub J} : Finset Site) → z = y)) := by
  have p (b) : v.posn 0 b = 0 := v.cloud0
  rcases eq_or_ne a 0 with rfl | ne
  · by_cases h : i = j
    · subst j; rw [v.flash_same, p]; simp; tauto
    · exact iff_of_false (fun e => h (v.flash_branch K e)) (fun e => h (e.1 rfl))
  · rw [v.flash_away K ne (fun b => by rw [p]; exact ne)]; simp [ne]

variable [Nonempty R] [Price.ScoreRules] [SaleAPI]

lemma sale_flash (x J) :
    sale P (v.flash K x J) = (P.hubReal v.r (v.dial K x) J : ℝ) := by
  classical
  rw [← sale_stub P _ (v.full K x)]
  refine sale_match id (v.flashIx K x)
    ⟨fun _ _ _ => Iff.rfl, fun p _ => ⟨p, rfl⟩, ?_, fun _ => rfl, fun _ _ => rfl⟩
  rintro ⟨z, i, (y : R)⟩ h
  change (1 : Matrix R R K) z y ≠ 0 at h
  obtain rfl : z = y := by
    by_contra e; exact h (Matrix.one_apply_ne e)
  exact ⟨(i, z), rfl⟩

lemma baseline [WidthRules] [Law.VolRules] : P.vol v.r (v.dial K 0) = (-v.s)⁺ := by
  let F := Feature.atom (0 : Site) v.strike (fun _ => (1 : K))
  have f : sale P F = ((-v.s)⁺ : ℝ) := by
    unfold F; rw [sale_atom]
    apply le_antisymm
    · apply iSup_le
      rintro ⟨_ | _, _⟩ <;> apply EReal.coe_le_coe <;> simp [strike, posPart_def]
    · rcases le_total (-v.s) 0 with h | h
      · refine le_iSup_of_le ⟨false, one_ne_zero⟩ ?_
        simp [strike, posPart_eq_zero.mpr h]
      · refine le_iSup_of_le ⟨true, one_ne_zero⟩ ?_
        simp [strike, posPart_eq_self.mpr h]
  refine tendsto_nhds_unique_of_eventuallyEq
    (hub_limit P v.r (v.full K 0)) tendsto_const_nhds ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with J hJ
  let u : Finset Site := {0, hub J}
  have w : width u = J := by
    rw [width_pair, dist_zero_left]
    simp [hub, hJ.le]
  let G := ghz K (show u.Nonempty from Finset.insert_nonempty ..) (fun _ : R => 0)
  have g : sale P G = ((J * log (Nat.card R) : ℝ) : EReal) := by
    rw [ghz_hasSum P _ (w.symm ▸ hJ) (hasSum_fintype _), w]
    simp [Nat.card_eq_fintype_card]
  rw [sub_eq_iff_eq_add, ← EReal.coe_eq_coe_iff, ← sale_flash,
    EReal.coe_add, ← f, ← g, ← sale_mul]
  refine sale_congr P id Function.surjective_id (fun _ _ _ => v.flash_home ..) ?_ ?_
  · exact fun i => (v.flash_score ..).trans (add_zero _).symm
  · exact fun i => (v.flash_val ..).trans (one_mul _).symm

end Studio

end OAI.NumberTheory.HeckeWeil.Prism.Wire
