module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Disk.RestrictedLevels
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Restriction.Pin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Ramp.Ramp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Gauge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DecayComp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Jumps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Germs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Potential
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Price

/-!
# Fixed-level realizations

Admissible schedules captured uniformly by jump estimates.
Construction, comparison of determinants, comparison in all readings.
Uses general gauge changes (`Gauge`) for determinants and pivots,
and the restricted-lane argument (`Pin`) for projected realizations.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open BSDSpec.Ports _root_.CategoryTheory CategoryTheory

open Depth P3 Vol Fold BSD.Bound OpenPort Filter Topology

namespace SD

section

variable {P : Probe} [P.Saturated] {X Y : EntCat (Ban ℂ P)}
  {f : X ⟶ Y} {p : Radius X} {q : Radius Y}
  {g : stage X ⟶ stage Y}

/- Total summation. As in Depth.Impl.Emit, but with an extra
grading coordinate n for coefficients. -/

lemma root_split (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(n+(a+b)) ≤ n+(√a + √b) := by
  have hadd (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      √(x+y) ≤ √x + √y := by
    apply Real.sqrt_le_iff.mpr
    rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
    exact ⟨by positivity, add_le_add_left (le_add_of_nonneg_right (by positivity)) y⟩
  refine (hadd _ _ (by positivity) (by positivity)).trans (add_le_add ?_ (hadd a b ha hb))
  cases n with
  | zero => simp
  | succ n => exact Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ (by simp) (by omega)⟩

lemma triple (h : EDecays f.mat p q)
    {a : ℕ → ℂ} {A : ℝ} (ha : ∀ n, ‖a n‖ ≤ Real.exp (A*n)) :
    Summable (fun (n,x,y) => a n •
      (X.seq.base.rProj p x ≫ f.mat y x n ≫ Y.seq.base.rIn q y)) := by
  obtain ⟨c,_,h⟩ := h
  let J := ℕ × X.ι × Y.ι
  let G : Grading (fun _ : Unit => 0) (fun _ => J) :=
    (Grading.nat _).prod (h.source.depthGrading.prod h.target.depthGrading)
  let n (t : Σ _ : Unit, J) := t.2.1
  let x (t : Σ _ : Unit, J) := t.2.2.1
  let y (t : Σ _ : Unit, J) := t.2.2.2
  have d t : (G.deg t.1 t.2 : ℝ) = n t + (|(X.d (x t):ℝ)| + |(Y.d (y t):ℝ)|) := by
    simp [G,n,x,y]
  have hx : Moderate G.param (fun t => X.d (x t)) :=
    G.moderate_deg.of_le' fun t => by
      rw [d t]
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_left (by positivity))
  have hy : Moderate G.param (fun t => Y.d (y t)) :=
    G.moderate_deg.of_le' fun t => by
      rw [d t]
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_left (by positivity))
  have hf := (h.terms (v := G.param) Sigma.fst x y G.poly_base hx hy).eweight.coeff (A+c) n
  let S := weightSys.{0} (Ban ℂ P)
  change S.Good G.param (fun _ => ()) _ _ at hf
  have exp (b : ℝ) : ‖Real.exp b‖ ≤ Real.exp b := (Real.norm_of_nonneg (Real.exp_pos _).le).le
  have hp := (WSys.Towers.proj (S := S) (fun _ => X.seq.base) x G.param).smul _ (fun t => exp (p (x t)))
  have hq := (WSys.Towers.inj (S := S) (fun _ => Y.seq.base) y G.param).smul _ (fun t => exp (-q (y t)))
  have hw := (hp.comp (hf.comp hq)).smul _ (fun t => ha (n t))
  refine (WSys.Good.series_sqrt (S := S) (F := fun _ (n,x,y) => a n •
    (X.seq.base.rProj p x ≫ f.mat y x n ≫ Y.seq.base.rIn q y))
    (r := fun _ => ()) (w := fun _ => 0) h.rate G (hw.of_le (fun t => ?_))).1 ()
  rw [d t]
  linarith only [mul_le_mul_of_nonneg_left
    (root_split (n t) |(X.d (x t):ℝ)| |(Y.d (y t):ℝ)| (by positivity) (by positivity))
    (h.rate.pos ()).le]

lemma triple_shift (h : EDecays f.mat p q) (hg : Play f p q g)
    {v z r n}
    (hv : HasSum (fun m => Formal.bin z r m n • g.series m) v) :
    HasSum (fun (m,x,y) => Formal.bin (z : ℂ) r m n •
      (X.seq.base.rProj p x ≫ f.mat y x m ≫ Y.seq.base.rIn q y)) v := by
  have hb m : ‖Formal.bin z r m n‖ ≤ Real.exp ((‖z‖+‖r‖)*m) := by
    rw [mul_comm, Real.exp_nat_mul]
    exact (Formal.norm_bin_le ..).trans
      (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (‖z‖+‖r‖)]) m)
  have t := (triple h hb).hasSum
  rw [hv.unique (t.prod_fiberwise ?_)]
  · exact t
  intro m
  rw [← (hg.emits.coeff m).emit_eq]
  exact (h.coeff m).emit_sum.const_smul _

end


open DockBridge Disk

public lemma schedules (m : ℕ) :
    ∀ᶠ N : ℝ in atTop, LinearSchedule m (fun i => 1 / (N + |(i : ℝ)|)^m) := by
  exact P8.Ramp.schedules m

variable {C : Context} {Q : Paired.Pair (E C) ℤ}

/-! ## Labels for the linear schedule -/

public abbrev delta (Q : Paired.Pair (E C) ℤ) := Q.blocks - Paired.Blocks.basic _

public structure Ready (Q : Paired.Pair (E C) ℤ) (s : ℤ → ℝ) : Prop where
  labels t i : ∃ l, EBound l ((delta Q).get t i).mat ∧
    Good (s i) l ∧ s i / 2 ≤ s (t.dst i)

public lemma small {a l} (r : Fold.Ready speed a l) :
    ∀ᶠ m in atTop, ∀ s, LinearSchedule m s → ∀ i, 2 * s i * max (l i).K 1 ≤ 1 := by
  obtain ⟨u,hu⟩ := (Poly.const speed 2).mul (r.budget.max (.const _ 1))
  obtain ⟨n,hn⟩ := u.power
  filter_upwards [eventually_ge_atTop n] with m hm s hs i
  have hk : 2 * max (l i).K 1 ≤ (2 + |(i : ℝ)|)^m :=
    (le_abs_self _).trans (((hu i).trans (hn _ (abs_nonneg _))).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg (speed i)]) hm))
  rw [mul_comm 2, mul_assoc]
  refine (mul_le_mul_of_nonneg_left hk (hs.1 i).1.le).trans ?_
  exact (le_div_iff₀ (by positivity)).mp (hs.1 i).2

lemma labels {X Y : ℤ → E C} {f : ∀ i, X i ⟶ Y i} {a b}
    (h : JumpBridge.Ticking C a b f) :
    ∀ᶠ m in atTop, ∀ s, LinearSchedule m s → ∀ i,
      ∃ l, EBound l (f i).mat ∧ a ≤ l.a ∧ 2 * s i * max l.K 1 ≤ 1 := by
  obtain ⟨l,r,h⟩ := h.fold_runs (fun _ => le_rfl)
  exact (small r).mono (fun _ hm s hs i => ⟨_, h.toBound i, r.delay i, hm s hs i⟩)

public lemma ratio {m s} (hs : LinearSchedule m s) (t : Paired.Tag) (i) :
    s i / 2 ≤ s (t.dst i) := by
  cases t
  · exact (hs.2 i).1
  · exact (hs.2 i).2
  · exact (hs.2 i).1
  · exact half_le_self (hs.1 i).1.le

public lemma all_tags (h : JumpBridge.ReadyPair C Q) :
    ∀ᶠ m in atTop, ∀ s, LinearSchedule m s → Ready Q s := by
  obtain ⟨_,k⟩ := h.ticks
  filter_upwards [eventually_all.mpr (fun t => labels (k t))] with m hm s hs
  refine ⟨fun t i => ?_⟩
  obtain ⟨_,hk,ha,hb⟩ := hm t s hs i
  exact ⟨_, hk, ⟨ha,(hs.1 i).1,hb⟩, ratio hs t i⟩

/-! ## Fixed-level realizations -/

public abbrev can (C : Context) := WaterProof.canvas C.R.q.up
public abbrev SQ (v : Speed) (_ : ℤ) := Dock.stretch v
public abbrev Lin (s : ℤ → ℝ) (i : ℤ) (d : ℝ) := s i * d
public abbrev rad (p : ℝ → ℝ) (X : E C) : Radius X := fun x => p (X.d x)

public structure Lift (Q : Paired.Pair (E C) ℤ) (q : ℤ → ℝ → ℝ) where
  blocks : Paired.Blocks (fun i => stage (Q.R i))
  acts t i : Play (Q.blocks.get t i) (rad (q i) _) (rad (q (t.dst i)) _) (blocks.get t i)
  decay t i : EDecays ((delta Q).get t i).mat (rad (q i) _) (rad (q (t.dst i)) _)

@[expose] public def sqLift (h : Fold.Strict Ban.rank Q) (v : Speed) : Lift Q (SQ v) where
  blocks := (realize Q v).blocks
  acts t i := (h.acts v t i).emits
  decay t i := by
    obtain ⟨_,ha,k⟩ := h.runs
    exact ((k t).decay h.nonneg (fun _ => h.nonneg _) ha v).decays i

variable {s : ℤ → ℝ}

public lemma linLift (h : Fold.Strict Ban.rank Q) (k : Ready Q s) :
    Nonempty (Lift Q (Lin s)) := by
  have decay t i : EDecays ((delta Q).get t i).mat (rad (Lin s i) _) (rad (Lin s (t.dst i)) _) := by
    obtain ⟨l,hl,hg,hd⟩ := k.labels t i
    exact hg.linear hd (h.nonneg _) (h.nonneg _) hl
  choose g hg using fun t i => Play.exists_of (decay t i)
  refine ⟨Paired.Blocks.of g + Paired.Blocks.basic _, fun t i => ?_, decay⟩
  have hb : Play ((Paired.Blocks.basic Q.R).get t i)
      (rad (Lin s i) _) (rad (Lin s (t.dst i)) _)
      ((Paired.Blocks.basic (fun i => stage (Q.R i))).get t i) := by
    cases t
    · exact Play.zero
    · exact Play.zero
    · exact Play.zero
    · exact Play.id
  have h := (hg t i).add hb
  rw [delta, Paired.Blocks.sub_get, sub_add_cancel] at h
  rw [Paired.Blocks.add_get, Paired.Blocks.of_apply]
  exact h

namespace Lift

variable {q : ℤ → ℝ → ℝ}

public lemma isDiff (h : Lift Q q) : Paired.IsDiff h.blocks where
  aa i :=
    (((h.acts .a i).comp (h.acts .a (i+1))).add
      ((h.acts .b i).comp (h.acts .p (i+1+1)))).eq .zero (Q.isDiff.aa i)
  ab i :=
    (((h.acts .a i).comp (h.acts .b (i+1))).add
      ((h.acts .b i).comp (h.acts .c (i+1+1)))).eq .zero (Q.isDiff.ab i)
  pa i :=
    (((h.acts .p i).comp (h.acts .a i)).add
      ((h.acts .c i).comp (h.acts .p (i+1)))).eq .zero (Q.isDiff.pa i)
  pb i :=
    (((h.acts .p i).comp (h.acts .b i)).add
      ((h.acts .c i).comp (h.acts .c (i+1)))).eq .zero (Q.isDiff.pb i)

public abbrev pair (L : Lift Q q) : Paired.Pair (can C).C ℤ :=
  ⟨_,L.blocks,L.isDiff⟩

public abbrev port (L : Lift Q q) : BPair (can C).C := promoteB L.pair

public lemma gauged {X Y : E C} {f : X ⟶ Y} {p p'} {g : stage X ⟶ stage Y}
    (hg : Play f (rad p X) (rad p' Y) g) :
    Gauged (C := can C) (D := dock C) (X := X) (Y := Y)
      (U := stage X) (V := stage Y) p p' rfl rfl f g := by
  intro n y
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact hg.emits.coeff n y

lemma total {X Y : E C} {f : X ⟶ Y} {p p'} {g : stage X ⟶ stage Y}
    (hg : Play f (rad p X) (rad p' Y) g)
    (h : EDecays f.mat (rad p X) (rad p' Y)) :
    TotalGauged (C := can C) (D := dock C) (X := X) (Y := Y)
      (U := stage X) (V := stage Y) p p' rfl rfl f g := by
  refine ⟨Y.seq.base.rIn (rad p' Y), Y.seq.base.rIn_proj (rad p' Y),
    fun _ _ => Y.seq.base.rIn_proj_ne (rad p' Y), fun z r n => ?_⟩
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact triple_shift h hg ((can C).shift_sum g z r n)

/-- Evaluation of the pivot. -/
lemma eval (L : Lift Q q) (i : ℤ) (z : ℂ) :
    (Entire.eval z).map (L.blocks.p i) =
      𝟙 _ + (((delta Q).p i).mat.eval z).emit (rad (q i) _) (rad (q i) _) := by
  rw [← sub_eq_iff_eq_add']
  have hg := ((L.acts .p i).sub Play.id).emits
  change _ - 𝟙 ((Entire.eval z).obj (stage (Q.R i))) = _
  rw [← (Entire.eval z).map_id, ← (Entire.eval z).map_sub]
  exact (hg.eval (L.blocks.p i - 𝟙 _).isEntire z).unique ((L.decay .p i).eval z).emits

lemma row (L : Lift Q q) (i : ℤ) (z : ℂ) :
    (rows L.port).pivot i z = (Entire.eval z).map (L.blocks.p i) := rfl

public lemma fixed (L : Lift Q q) (h : Fold.Strict Ban.rank Q) :
    FixedPair (promote (dock C) Q) (can C) q L.port := by
  have hx i : Gauge.Light (Q.R i).seq.base :=
    (h.thin.small.reindex (fun _ => i)).mono (.const ..)
  refine {
    lanes _ := rfl
    a i := gauged (L.acts .a i)
    b i := gauged (L.acts .b i)
    c i := gauged (L.acts .c i)
    p i := gauged (L.acts .p i)
    total_a i := total (L.acts .a i) (by simpa [delta] using! L.decay .a i)
    total_b i := total (L.acts .b i) (by simpa [delta] using! L.decay .b i)
    total_c i := total (L.acts .c i) (by simpa [delta] using! L.decay .c i)
    total_p i := total ((L.acts .p i).sub Play.id) (L.decay .p i)
    price i z := ?_
    log_det i z := ?_
  }
  · rw [row, eval]
    exact (priceable_iff C.R.q.up).mpr (Gauge.pivot (hx i) ((L.decay .p i).eval z))
  · delta Rows.u
    rw [row, eval, Pair.det, operator_eq C Q h]
    let M := sqLift h paceOne
    rw [show lanePivot C Q i = M.blocks.p i from rfl, eval]
    exact Gauge.eq (hx i) ((L.decay .p i).eval z) ((M.decay .p i).eval z)

/-! ## Homotopy comparison -/

lemma matches_of_runup {A B : Paired.Pair (can C).C ℤ} (a : A ⟶ B)
    (h : ∀ i, Nonempty (Paired.Runup (A.blocks.p i) (B.blocks.p i) (a.f i))) :
    MatchLevels (can C) (promoteB A) (promoteB B) := by
  intro V _ _ H _
  refine ⟨⟨readingB _ _⟩, ⟨readingB _ _⟩, fun r r' => ?_⟩
  obtain ⟨e⟩ := readingB_iso r (readingB _ _)
  obtain ⟨e'⟩ := readingB_iso (readingB _ _) r'
  refine ⟨(HomotopyEquiv.ofIso e).trans (.trans ?_ (.ofIso e'))⟩
  exact Paired.Runup.pathEquiv (Paired.Pair.mapHom H a) (fun i => (h i).some.map H) _ _

lemma compare (h : Fold.Strict Ban.rank Q) (k : Ready Q s)
    {v : Speed} (L : Lift Q (SQ v)) (M : Lift Q (Lin s)) :
    MatchLevels (can C) L.port M.port := by
  have hs i : 0 < s i := by
    obtain ⟨_,_,hg,_⟩ := k.labels .p i
    exact hg.pos
  choose g hg using fun i => moves (h.nonneg i) v (hs i)
  let a : L.pair ⟶ M.pair :=
    ⟨g,.of_get fun t i =>
      ((hg i).comp (M.acts t i)).eq ((L.acts t i).comp (hg _)) (by simp)⟩
  apply matches_of_runup a
  intro i
  obtain ⟨_,hf,hgood,_⟩ := k.labels .p i
  exact runup (h.nonneg i) hgood hf (L.acts .p i) (M.acts .p i) (hg i)

end Lift

lemma join {A B T : BPair (can C).C}
    (h : MatchLevels (can C) A T) (k : MatchLevels (can C) B T) :
    MatchLevels (can C) A B := by
  intro V _ _ H _
  obtain ⟨a,⟨t⟩,ha⟩ := h V H
  obtain ⟨b,_,hb⟩ := k V H
  refine ⟨a,b,fun r r' => ?_⟩
  obtain ⟨e⟩ := ha r t
  obtain ⟨e'⟩ := hb r' t
  exact ⟨e.trans e'.symm⟩

theorem levels (C : Context) (Q : Pair (dock C)) (hQ : Q.Jumps) :
    FixedLevels Q (can C) (promoteB (realize (recover Q) paceOne)) := by
  have h := jumps_strict C Q hQ
  obtain ⟨m,hm⟩ := (all_tags ((JumpBridge.jumps_iff C Q).mp hQ)).exists
  let L := sqLift h paceOne
  refine ⟨L.fixed h, fun t ht => ?_, m, fun s hs => ?_⟩
  · let L' := sqLift h ⟨t,ht⟩
    obtain ⟨_,hs⟩ := (schedules m).exists
    have k := hm _ hs
    obtain ⟨M⟩ := linLift h k
    exact ⟨_, L'.fixed h, join (L.compare h k M) (L'.compare h k M)⟩
  · have k := hm s hs
    obtain ⟨M⟩ := linLift h k
    exact ⟨_, M.fixed h, L.compare h k M⟩

/-! ## Restricted realizations -/

section

lemma mask_recover {R : Paired.Pair (E C) ℤ} {f : ∀ i, Q.R i ⟶ Q.R i}
    (hQ : JumpBridge.ReadyPair C Q)
    (hf : Masks (promote (dock C) Q) f (promote _ R)) :
    ∃ (b : Q ⟶ Q) (idem : b ≫ b = b),
      f = b.f ∧ R = Q.mask b idem ∧ JumpBridge.Ticking C 0 0 b.f := by
  obtain ⟨acts,sq,he,hh⟩ := hf
  let b : Q ⟶ Q := ⟨f,acts.a,acts.b,acts.c,acts.p⟩
  have hi : b ≫ b = b := by ext i : 1; exact sq i
  obtain ⟨_,k⟩ := hQ.ticks
  refine ⟨b,hi,rfl,?_,(JumpBridge.ticking_iff C le_rfl _).mpr
    ⟨(k .p).source, (k .p).source, acts.delay⟩⟩
  rcases R with ⟨Y,blocks,_⟩
  change Y = Q.R at he
  subst Y
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hh
  have h : blocks = Q.blocks.mask b.f := by
    rw [← sub_left_inj (a := Paired.Blocks.basic _)]
    apply Paired.Blocks.get_ext
    intro t i
    rw [Paired.Blocks.mask_sub_get]
    cases t <;> simp [-Preadditive.comp_sub]
    · exact (hh i).1
    · exact (hh i).2.1
    · exact (hh i).2.2.1
    · exact (hh i).2.2.2
  subst blocks
  rfl

variable {b : Q ⟶ Q}

lemma lin_bound {s : ℝ} {l : Label} (ha : 0 ≤ l.a) (hs : 0 < s)
    (hk : 2 * s * max l.K 1 ≤ 1) {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 + l.phi x y ≤ 0 - s/2 * (√|(x:ℝ)| + √|(y:ℝ)|) - s*x + (2*s)*y := by
  have h : (3/2*s)*(x-y) ≤ -l.phi x y := by
    rw [Label.phi, Label.s_of_nonneg l (by positivity), neg_neg, le_div_iff₀ l.pos, mul_right_comm]
    have hy' : 0 ≤ (y : ℝ) := by positivity
    have hd := sub_le_sub_left
      (mul_le_of_le_one_left hy' (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))) (x : ℝ)
    have := l.pos
    refine (mul_le_mul_of_nonneg_left (hd.trans (le_max_left _ 0)) (by positivity)).trans ?_
    refine mul_le_of_le_one_left (le_max_right ..) (le_trans ?_ hk)
    gcongr
    · norm_num
    · exact le_max_left ..
  linarith only [h,mul_le_mul_of_nonneg_left (root_le hx) hs.le,
    mul_le_mul_of_nonneg_left (root_le hy) hs.le]

def Testable (b : Q ⟶ Q) (q q' : ℤ → ℝ → ℝ) : Prop :=
  (∀ i, rad (q i) (Q.R i) ≤ rad (q' i) (Q.R i)) ∧
  ∀ i, EDecays (𝟙 _ - b.f i).mat (rad (q i) _) (rad (q' i) _)

lemma comp_ticks (hb : JumpBridge.Ticking C 0 0 b.f) :
    JumpBridge.Ticking C 0 0 (fun i => 𝟙 _ - b.f i) := by
  have k : JumpBridge.Ticking C 0 0 (fun i => (𝟙 _ : Q.R i ⟶ Q.R i)) := .id hb.source
  exact k.sub hb

lemma lin_test (h : JumpBridge.ReadyPair C Q) (hb : JumpBridge.Ticking C 0 0 b.f) :
    ∀ᶠ m in atTop, ∀ s, LinearSchedule m s →
      Testable b (Lin s) (Lin (fun i => 2*s i)) := by
  filter_upwards [labels (comp_ticks hb)] with m hm s hs
  constructor
  · intro i x
    exact mul_le_mul_of_nonneg_right (by linarith only [(hs.1 i).1])
      (show 0 ≤ ((Q.R i).d x : ℝ) by exact_mod_cast h.nonneg i x)
  intro i
  obtain ⟨_,hf,ha,hk⟩ := hm s hs i
  exact ⟨s i / 2, (), hf.source, hf.target, .const _ (half_pos (hs.1 i).1),
    hf.entries.of_le (fun e => lin_bound ha (hs.1 i).1 hk (h.nonneg _ _) (h.nonneg _ _))⟩

lemma sq_test (h : JumpBridge.ReadyPair C Q) (hb : JumpBridge.Ticking C 0 0 b.f)
    (v w : Speed) (hlt : v < w) :
    Testable b (SQ v) (SQ w) := by
  constructor
  · intro i x
    change (Q.R i).seq.level v x ≤ (Q.R i).seq.level w x
    rw [(h.nonneg i).level, (h.nonneg i).level]
    exact mul_le_mul_of_nonneg_right hlt.le (by positivity)
  intro i
  have slack : SpeedSlack (𝟙 _ - b.f i) v w :=
    ((comp_ticks hb).pinned i).delayed.slack (h.nonneg i) (h.nonneg i)
      (by simpa using show (v : ℝ) < w from hlt)
  exact slack.decays

lemma restrict_of_lifts
    {idem : b ≫ b = b} {q q'}
    (h : Fold.Strict Ban.rank Q) (k : Fold.Strict Ban.rank (Q.mask b idem))
    (hb : JumpBridge.Ticking C 0 0 b.f)
    (A : Lift Q q) (M : Lift (Q.mask b idem) q) (A' : Lift Q q')
    (ht : Testable b q q') :
    Restricts (can C) (promote (dock C) Q) b.f (promote _ (Q.mask b idem)) q q' := by
  choose g hg using fun i => Play.exists_of (ht.2 i)
  let p : P8.Restriction.Pin (P := C.R.P.up) := {
    Q := Q
    b := b
    idem := idem
    still i := (hb.pinned i).back
    s i := rad (q i) _
    t i := rad (q' i) _
    le := ht.1
    paper := g
    paper_spec := hg
    ambient := A.blocks
    covered := M.blocks
    higher := A'.blocks
    ambient_diff := A.isDiff
    covered_diff := M.isDiff
    ambient_spec := A.acts
    covered_spec := M.acts
    higher_spec := A'.acts
  }
  have m := M.fixed k
  refine ⟨A.port, M.port, promoteB p.small, A.fixed h, p.incl, fun i =>
    ⟨?_, p.inter.a i, p.inter.b i, p.inter.c i, p.inter.p i⟩,
    m, Lift.matches_of_runup p.inclusion p.runup,
    fun i z => ?_⟩
  · exact ⟨fun n => rfl, _, Lift.gauged (p.paper_spec i), Lift.total (p.paper_spec i) (ht.2 i),
      ⟨rfl,(Category.id_comp _).symm⟩, fun _ _ _ => Iff.rfl⟩
  · obtain ⟨hp,he⟩ := p.determinant i z ((priceable_iff C.R.q.up).mp (m.price i z))
    exact ⟨(priceable_iff C.R.q.up).mpr hp, he.trans (m.log_det i z)⟩

lemma double {m} (h : LinearSchedule (m+1) s) :
    LinearSchedule m (fun i => 2 * s i) := by
  constructor
  · intro i
    refine ⟨mul_pos (by norm_num) (h.1 i).1, (le_div_iff₀ (by positivity)).mpr ?_⟩
    have hk := (le_div_iff₀ (by positivity)).mp (h.1 i).2
    rw [pow_succ'] at hk
    dsimp only
    rw [mul_comm 2, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)) (h.1 i).1.le).trans hk
  rintro i
  obtain ⟨ha,hb⟩ := h.2 i
  constructor <;> linarith

end

theorem restrictions (C : Context) :
    RestrictedLevels (can C) (dock C) := by
  suffices h : ∀ (Q R : Paired.Pair (E C) ℤ) f,
      let A := promote (dock C) Q
      let B := promote (dock C) R
      Masks A f B → A.Jumps → B.Jumps →
      (∀ t, 0 < t → Restricts (can C) A f B (fun _ => Dock.stretch t)
        (fun _ => Dock.stretch (2*t))) ∧
      ∃ m, ∀ s, LinearSchedule m s →
        Restricts (can C) A f B (Lin s) (Lin (fun i => 2*s i))
      from fun X f Y => h (recover X) (recover Y) f
  intro Q R f
  dsimp only
  intro hf hQ hR
  have h := (JumpBridge.jumps_iff C _).mp hQ
  obtain ⟨b,idem,rfl,rfl,hb⟩ := mask_recover h hf
  have k := (JumpBridge.jumps_iff C _).mp hR
  have h' := jumps_strict C _ hQ
  have k' := jumps_strict C _ hR
  constructor
  · intro t ht
    let v : Speed := ⟨t,ht⟩
    let w : Speed := ⟨2*t,by positivity⟩
    exact restrict_of_lifts h' k' hb (sqLift h' v) (sqLift k' v) (sqLift h' w)
      (sq_test h hb v w (show t < 2*t by linarith))
  obtain ⟨n,hn⟩ := eventually_atTop.mp
    (((all_tags h).and (all_tags k)).and (lin_test h hb))
  refine ⟨n+1,fun s hs => ?_⟩
  obtain ⟨⟨r,r'⟩,test⟩ := hn _ (Nat.le_succ n)
  obtain ⟨A⟩ := linLift h' (r s hs)
  obtain ⟨M⟩ := linLift k' (r' s hs)
  obtain ⟨A'⟩ := linLift h' ((hn n le_rfl).1.1 _ (double hs))
  exact restrict_of_lifts h' k' hb A M A' (test s hs)

end SD

/-- The unit square-root pair is a fixed-level realization, with all
fixed-level comparisons as in `Disk.FixedLevels`. -/
public theorem fixedLevels (C : Context) (Q : Pair (dock C)) (h : Q.Jumps) :
    Disk.FixedLevels Q (WaterProof.canvas C.R.q.up)
      (promoteB (Fold.realize (recover Q) paceOne)) := by
  exact SD.levels C Q h

public theorem restrictedLevels (C : Context) :
    Disk.RestrictedLevels (WaterProof.canvas C.R.q.up) (dock C) := by
  exact SD.restrictions C

public theorem recenter (C : Context) : Disk.Recenter (WaterProof.canvas C.R.q.up) := by
  exact ⟨fun z r _ _ f => (Entire.center z r).map f,
    fun _ _ _ _ _ => rfl,
    fun z r _ _ _ _ => (Entire.center z r).map_add,
    fun z r X => (Entire.center z r).map_id X,
    fun z r _ _ _ f g => (Entire.center z r).map_comp f g,
    fun f => Entire.center_zero_one f,
    fun z r u v _ _ f => Entire.center_center z r u v f⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
