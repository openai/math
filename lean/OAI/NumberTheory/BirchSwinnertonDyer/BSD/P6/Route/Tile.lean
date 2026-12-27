module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Harbor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Loom

/-!
# Grid bounds for transition blocks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}

open RList Portico RMat

section

variable {I : Type} [Fintype I] {L : I → RList} {Z : RList}

omit [CostLinear ℝ C] in
lemma decays_range {A B : Type*} {u g : A → ℝ} {a : ℝ} {f : A → End (Formal.of W)}
    (r : B → A) (h : ∀ i, i ∉ Set.range r → f i = 0)
    (hd : Decays (fun j => u (r j)) a (fun j => g (r j)) (fun j => f (r j))) :
    Decays u a g f := by
  refine Decays.cases (· ∈ Set.range r) ?_ (.of_zero fun i => h i.1 i.2)
  exact .of_surjective (r := Set.rangeFactorization r) Set.rangeFactorization_surjective hd

lemma decay_inj (i : I) {f : RM W Z (L i)} {a : ℝ} {g : sigma L → Z → ℝ}
    (h : Decay a (fun x y => g ⟨i,x⟩ y) f.mat) :
    Decay a g (inj W L i * f).mat := by
  refine decays_range (fun p : (L i) × Z => (⟨i,p.1⟩,p.2)) ?_ ?_
  · rintro ⟨⟨j,x⟩,y⟩ he
    have hji : j ≠ i := by rintro rfl; exact he ⟨(x,y),rfl⟩
    change (inj W L i * f) ⟨j,x⟩ y = 0
    rw [← proj_apply, proj_ne hji, RM.zero_apply]
  · exact Decays.congr h fun p => by
      rw [← proj_apply, proj_same]

lemma decay_proj (i : I) {f : RM W (L i) Z} {a : ℝ} {g : Z → sigma L → ℝ}
    (h : Decay a (fun x y => g x ⟨i,y⟩) f.mat) :
    Decay a g (f * proj W L i).mat := by
  refine decays_range (fun p : Z × (L i) => (p.1,⟨i,p.2⟩)) ?_ ?_
  · rintro ⟨x,⟨j,y⟩⟩ he
    have hij : i ≠ j := by rintro rfl; exact he ⟨(x,y),rfl⟩
    change (f * proj W L i) x ⟨j,y⟩ = 0
    rw [← mul_inj_apply, RM.mul_assoc,proj_inj_ne _ _ hij, RM.mul_zero, RM.zero_apply]
  · exact Decays.congr h fun p => by
      rw [← mul_inj_apply, RM.mul_assoc,proj_inj, RM.mul_one]

omit [CostLinear ℝ C] in
lemma decay_sum {Y : RList} {g : Y → Z → ℝ} {a : ℝ} {f : I → RM W Z Y}
    (h : ∀ i, Decay a g (f i).mat) :
    Decay a g (∑ i, f i).mat :=
  (Decays.sum (s := Finset.univ) (fun i _ => h i)).congr fun _ => (RM.sum_apply ..).symm

end

section

variable {X Y Z U : RList}

def legGain (X Y Z U : RList) (x : (Y*U : RList)) (y : (X*Z : RList)) : ℝ :=
  gain _ _ x y + max (gap X Y 2 x.1 y.1) (gap U Z 2 y.2 x.2)

lemma legGain_le (x : (Y*U : RList)) (y : (X*Z : RList)) :
    legGain X Y Z U x y ≤
      (gap X Y 100 x.1 y.1 + gain _ _ x.1 y.1) +
        (gap U Z 100 y.2 x.2 + gain _ _ y.2 x.2) := by
  rw [add_add_add_comm, gain_symm y.2, add_comm (gap _ _ _ _ _ + _)]
  refine add_le_add (gain_pair ..) (max_le ?_ ?_)
  · exact le_add_of_le_of_nonneg (gap_mono (by decide) ..) (gap_nonneg ..)
  · exact le_add_of_nonneg_of_le (gap_nonneg ..) (gap_mono (by decide) ..)

end

namespace Harbor
variable {D : Local W} {k : ℤ} (H : Harbor D k)

/-- Block at positive degree n and negative degree l. -/
abbrev tile (i : Tri) (n l : ℤ) := (H.B i).l n * (H.L i l).list

/-- Local transition block. -/
def cross (i : Tri) (j : Tri) (n l) :
    RM W (H.tile i n l) (H.tile j n l) :=
  (H.over i j n).actual.pair (H.under i j l).actual.t

lemma supp_cross (i j n l) : (H.cross i j n l).Supported (D.rel aux ()) :=
  (((H.works_over i j).support n).mono (highZone_aux i j)).actual.pair
    ((H.keeps_under i j l).mono (lowZone_aux ..)).actual.t

def grid (i n l) : Grid (H.tile i n l) :=
  Grid.prod (H.B_thin i n) (H.L_thin i l)

lemma rapid_η (i n) : ((H.t i).η n).actual.Rapid :=
  Cargo.rapid _ (mid_high _)

/-- Pair-shaped coevaluation column. -/
def cup (i n) : RM W 1 (H.tile i n n) :=
  ((H.t i).η n).actual.cup (H.rapid_η i n)

lemma supp_cup (i n) : (H.cup i n).Supported (D.rel aux ()) :=
  (((H.t i).local_η n).mono ((splitBL_C i).left.trans (aux_triple _))).actual.cup _

lemma decay_cup (i n) :
    ∃ a > 0, Decay a (H.grid i n n).colGain (H.cup i n).mat := by
  obtain ⟨a,ha,h⟩ := ((H.t i).warm_η n).decay (mid_high _)
  refine ⟨a,ha,h.cup.of_le fun x y => ?_⟩
  rw [Grid.colGain, add_comm]
  refine add_le_add ?_ ?_
  · simp [Grid.colPenalty,grid,Grid.prod,gap]
  · simp [gain,tile]

section Edge

variable (i : Tri) (j : Tri) (n l : ℤ)

/-- On top of the pair act by the positive differential. -/
def top : RM W (H.tile i n l) (H.tile i (n+1) l) :=
  ((H.B i).d n).actual.L _

/-- On bottom act by the signed negative differential. -/
def bot : RM W (H.tile i n (l+1)) (H.tile i n l) :=
  ((H.t i).lam l).actual.t.R _

lemma supp_top : (H.top i n l).Supported (D.rel aux ()) :=
  (((H.B i).local_d n).mono (aux_fresh _)).actual.L _

lemma supp_bot : (H.bot i n l).Supported (D.rel aux ()) :=
  (((H.t i).local_lam l).mono ((trL _).trans (aux_triple _))).actual.t.R _

omit [CostLinear ℝ C] in
/-- Discharge the proof arguments of two equal cups. -/
private lemma cup_eq {X Y : RList} {f g : RM W X Y} {hf hg} (e : f = g) :
    f.cup hf = g.cup hg := by
  cases e; rfl

lemma top_cup :
    H.top i n n * H.cup i n = H.bot i (n+1) n * H.cup i (n+1) := by
  rw [top,cup,bot,cup,RM.L_mul_cup,RM.R_mul_cup]
  apply cup_eq
  rw [RM.t_t]
  exact congrArg Cargo.actual ((H.t i).chain_η n)

lemma top_cross (h : i ≠ j) (hn : n ≤ k) :
    H.top j n l * H.cross i j n l =
      H.cross i j (n+1) l * H.top i n l := by
  have hc := (H.keeps_under i j l).comm ((H.B i).local_d n) (lowZone_B h).symm
  rw [top, cross, cross, top,RM.L_mul_pair, hc.t_left.pair_mul_L,
    ← Cargo.mul_actual, ← Cargo.mul_actual, (H.works_over i j).chain n hn]

lemma bot_cross (h : i ≠ j) (hn : l ≤ k) :
    H.bot j n l * H.cross i j n (l+1) =
      H.cross i j n l * H.bot i n l := by
  have hc := ((H.t j).local_lam l).comm ((H.works_over i j).support n)
    ((highZone_LC h).symm.mono_left (splitLC _).left)
  rw [bot, cross, cross, bot,hc.t_left.R_mul_pair,RM.pair_mul_R,
    ← RM.rev_t, ← RM.rev_t, ← Cargo.rev_actual, ← Cargo.rev_actual,
    H.chain_under i j h l hn]

lemma top_hued : (H.top i n l).Hued :=
  ((H.B i).shining_d n).hued.L _

lemma bot_hued : (H.bot i n l).Hued :=
  (((H.t i).warm_lam l).flat (ramp_strictMono _ (by omega))).hued.t.R _

end Edge

section

variable (i : Tri) (b : Lane) (n l : ℤ)

/-- Three transitions out of i. -/
def step : RM W (H.tile i n l) (H.tile (dest i b) n l) :=
  match b with
  | .first => H.cross i _ n l
  | .last => H.cross i _ n l
  | .both => H.cross (earlier i) (later i) n l * H.cross i (earlier i) n l

lemma supp_step : (H.step i b n l).Supported (D.rel aux ()) := by
  cases b
  · exact H.supp_cross _ _ _ _
  · exact H.supp_cross _ _ _ _
  · exact (H.supp_cross _ _ _ _).mul (H.supp_cross _ _ _ _) (D.rel_closed ..)

lemma step_pair :
    H.step i b n l = (H.upper i b n).actual.pair (H.base i b l).actual.t := by
  cases b
  · rfl
  · rfl
  · have hc := (H.keeps_under (earlier i) (later i) l).comm
      ((H.works_over i (earlier i)).support n)
      (mixedZone (ne_earlier i) (ne_later i) (earlier_lt_later i).ne)
    rw [step, cross, cross, hc.t_left.pair_mul_pair,
      ← RM.rev_t, ← Cargo.mul_actual, ← Cargo.rev_actual]
    rfl

lemma decay_step : Decay (10+10) (legGain _ _ _ _) (H.step i b n l).mat := by
  rw [step_pair]
  exact ((H.upper_strong i b n).decay.pair (g := (H.base i b l).actual.t)
    (H.base_strong i b l).decay.t).of_le legGain_le

lemma top_step (h : n ≤ k) :
    H.top (dest i b) n l * H.step i b n l = H.step i b (n+1) l * H.top i n l := by
  cases b
  · exact H.top_cross _ _ _ _ (ne_earlier i) h
  · exact H.top_cross _ _ _ _ (ne_later i) h
  · rw [step, step, ← RM.mul_assoc,
      H.top_cross _ _ _ _ (earlier_lt_later i).ne h,
      RM.mul_assoc, H.top_cross _ _ _ _ (ne_earlier i) h, RM.mul_assoc]

lemma bot_step (h : l ≤ k) :
    H.bot (dest i b) n l * H.step i b n (l+1) = H.step i b n l * H.bot i n l := by
  cases b
  · exact H.bot_cross _ _ _ _ (ne_earlier i) h
  · exact H.bot_cross _ _ _ _ (ne_later i) h
  · rw [step, step, ← RM.mul_assoc,
      H.bot_cross _ _ _ _ (earlier_lt_later i).ne h,
      RM.mul_assoc, H.bot_cross _ _ _ _ (ne_earlier i) h, RM.mul_assoc]

end

end Harbor

abbrev Grade (G : Type) := Tri × G

structure TileLayout (G : Type) where
  pos : G → ℤ
  neg : G → ℤ

namespace Harbor

variable {D : Local W} {k : ℤ} (H : Harbor D k)
variable {G : Type} [Fintype G] (J : TileLayout G)

abbrev pane (x : Grade G) := H.tile x.1 (J.pos x.2) (J.neg x.2)

abbrev deck := sigma (H.pane J)

abbrev port (x : Grade G) : RM W (H.deck J) (H.pane J x) :=
  proj W _ x

lemma port_bits (x : Grade G) : (H.port J x).Bits := proj_bits _ _ x

abbrev block (b) (i : Tri) (x : G) : RM W (H.pane J (i,x)) (H.pane J (dest i b,x)) :=
  H.step i b (J.pos x) (J.neg x)

def strand (b : Lane) (i : Tri) : RM W (H.deck J) (H.deck J) :=
  ∑ x, inj W _ (dest i b,x) * (H.block J b i x * H.port J (i,x))

def span (b : Lane) : RM W (H.deck J) (H.deck J) :=
  ∑ i, H.strand J b i

def sail : RM W (H.deck J) (H.deck J) :=
  H.span J .first + H.span J .last - H.span J .both

lemma port_strand (b i x) :
    H.port J (dest i b,x) * H.strand J b i = H.block J b i x * H.port J (i,x) :=
  proj_inj_sum (e := Prod.mk _) (fun _ _ e => congrArg Prod.snd e) _ x

lemma port_strand_ne {b i j} (h : j ≠ dest i b) (x) :
    H.port J (j,x) * H.strand J b i = 0 := by
  rw [strand, RM.mul_sum]
  exact Finset.sum_eq_zero fun _ _ => proj_ne (fun e => h (congrArg Prod.fst e)) _

lemma supp_span (b) : (H.span J b).Supported (D.rel aux ()) :=
  .sum fun _ _ => .sum fun _ _ => (supp_inj _ _).mul
    ((H.supp_step _ _ _ _).mul (supp_proj _ _) (D.rel_closed ..)) (D.rel_closed ..)

def levelGrid : Grid (H.deck J) :=
  tileGrid fun x => H.grid x.1 (J.pos x.2) (J.neg x.2)

lemma level_step (x y : Grade G) (a : H.pane J x) (b : H.pane J y) :
    (H.levelGrid J).stepGain ⟨x,a⟩ ⟨y,b⟩ = legGain _ _ _ _ a b := by
  rw [Grid.stepGain,legGain]
  apply congrArg (gain (H.deck J) (H.deck J) ⟨x,a⟩ ⟨y,b⟩ + ·)
  simp [Grid.penalty,levelGrid,tileGrid,grid,Grid.prod,gap]

lemma decay_span (b) :
    Decay (10+10) (H.levelGrid J).stepGain (H.span J b).mat := by
  refine decay_sum fun i => decay_sum fun x => decay_inj _ (decay_proj _ ?_)
  simp only [level_step]
  exact H.decay_step ..

lemma sail_grid : (H.levelGrid J).Step (H.sail J) :=
  ⟨_, by norm_num, ((H.decay_span J _).add (H.decay_span J _)).sub (H.decay_span J _)⟩

lemma faint_sail : (H.sail J).Faint (D.rel aux ()) :=
  ⟨(H.sail_grid J).flat, ((H.supp_span J _).add (H.supp_span J _)).sub (H.supp_span J _)⟩

end Harbor

lemma Veil.hide_decay (v : Veil W) {X Y : RList} {a : ℝ} {g : Y → X → ℝ}
    {f : RM W X Y} (hf : Decay a g f.mat) :
    Decay a g (v.hide f).mat := by
  have hm := (Decays.const v.tame).mul hf
  simp only [zero_add] at hm
  exact hm.congr fun _ => (RM.diag_mul_apply ..).symm

abbrev Vertex (k : ℤ) := Set.Icc (-1 : ℤ) (k - 8)
abbrev Edge (k : ℤ) := Set.Icc (-1 : ℤ) (k - 9)

variable {k : ℤ}

abbrev lower (e : Edge k) : Vertex k := ⟨e, e.prop.1, by have := e.prop.2; omega⟩
abbrev higher (e : Edge k) : Vertex k := ⟨e.val+1,
  by have := e.prop.1; omega, by have := e.prop.2; omega⟩

@[instance_reducible] def deckPlan (k : ℤ) : TileLayout (Vertex k) where
  pos i := i
  neg i := i

@[instance_reducible] def edgePlan (k : ℤ) : TileLayout (Edge k) where
  pos i := i.val + 1
  neg i := i

namespace Harbor
variable {D : Local W} (H : Harbor D k)

abbrev deckS := H.deck (deckPlan k)
abbrev deckE := H.deck (edgePlan k)

abbrev π (i : Tri) (a : Vertex k) :
    RM W H.deckS (H.tile i a a) :=
  H.port (deckPlan k) (i,a)

abbrev ρ (i : Tri) (e : Edge k) :
    RM W H.deckE (H.tile i (e.val+1) e) :=
  H.port (edgePlan k) (i,e)

def column : RM W 1 H.deckS :=
  ∑ a : Vertex k, inj W (H.pane (deckPlan k)) (0,a) * H.cup 0 a

lemma supp_column : H.column.Supported (D.rel aux ()) :=
  .sum fun _ _ => (supp_inj _ _).mul (H.supp_cup _ _) (D.rel_closed ..)

lemma π_column (a : Vertex k) : H.π 0 a * H.column = H.cup 0 a :=
  proj_inj_sum (e := fun a => (0,a)) (fun _ _ h => congrArg Prod.snd h) _ _

lemma π_column_ne {i : Tri} (hi : i ≠ 0) (a : Vertex k) :
    H.π i a * H.column = 0 := by
  rw [column,RM.mul_sum]
  exact Finset.sum_eq_zero fun _ _ => proj_ne (fun e => hi (congrArg Prod.fst e)) _

def rim (i : Tri) (e : Edge k) : RM W H.deckS (H.pane (edgePlan k) (i,e)) :=
  H.top i e e * H.π i (lower e) -
    H.bot i (e.val+1) e * H.π i (higher e)

def incidence : RM W H.deckS H.deckE :=
  ∑ x : Grade (Edge k), inj W (H.pane (edgePlan k)) x * H.rim x.1 x.2

lemma supp_incidence : H.incidence.Supported (D.rel aux ()) := by
  refine .sum fun _ _ => (supp_inj _ _).mul ?_ (D.rel_closed ..)
  unfold rim
  refine .sub (.mul (H.supp_top _ _ _) ?_ (D.rel_closed ..)) (.mul (H.supp_bot _ _ _) ?_ (D.rel_closed ..))
  all_goals exact supp_proj (L := H.pane (deckPlan k)) _ _

lemma ρ_incidence (i : Tri) (e : Edge k) :
    H.ρ i e * H.incidence =
      H.top i e e * H.π i (lower e) -
        H.bot i (e.val+1) e * H.π i (higher e) :=
  proj_inj_sum (L := H.pane (edgePlan k)) Function.injective_id (fun x => H.rim x.1 x.2) (i,e)

lemma ρ_ext {Z : RList} {f g : RM W Z H.deckE}
    (h : ∀ i e, H.ρ i e * f = H.ρ i e * g) : f = g :=
  proj_ext fun _ => h _ _

lemma incidence_column : H.incidence * H.column = 0 := by
  apply H.ρ_ext
  intro i e
  rw [← RM.mul_assoc,H.ρ_incidence,RM.sub_mul,RM.mul_assoc,RM.mul_assoc,RM.mul_zero]
  by_cases hi : i = 0
  · rw [hi,H.π_column,H.π_column,H.top_cup,sub_self]
  · rw [H.π_column_ne hi,H.π_column_ne hi,RM.mul_zero,RM.mul_zero,sub_self]

lemma π_strand (i b a) :
    H.π (dest i b) a * H.strand (deckPlan k) b i =
      H.step i b a a * H.π i a :=
  H.port_strand (deckPlan k) b i a

lemma ρ_strand (i b e) :
    H.ρ (dest i b) e * H.strand (edgePlan k) b i =
      H.step i b (e.val+1) e * H.ρ i e :=
  H.port_strand (edgePlan k) b i e

lemma π_strand_ne {i b j} (h : j ≠ dest i b) (a) :
    H.π j a * H.strand (deckPlan k) b i = 0 :=
  H.port_strand_ne _ h _

lemma incidence_strand (b i) :
    H.incidence * H.strand (deckPlan k) b i = H.strand (edgePlan k) b i * H.incidence := by
  apply H.ρ_ext
  intro j e
  have hek : e.val ≤ k := by have := e.prop.2; omega
  rw [← RM.mul_assoc,H.ρ_incidence, ← RM.mul_assoc (H.ρ ..), RM.sub_mul, RM.mul_assoc,
    RM.mul_assoc (H.bot ..)]
  by_cases h : j = dest i b
  · rw [h,H.ρ_strand,RM.mul_assoc,H.ρ_incidence,RM.mul_sub,H.π_strand,H.π_strand,
      ← RM.mul_assoc,H.top_step _ _ _ _ hek,RM.mul_assoc,
      ← RM.mul_assoc (H.bot ..),H.bot_step _ _ _ _ hek,RM.mul_assoc]
  · rw [H.π_strand_ne h,H.π_strand_ne h,
      show H.ρ j e * _ = 0 from H.port_strand_ne _ h _,
      RM.mul_zero,RM.mul_zero,sub_self,RM.zero_mul]


lemma column_decay : ∃ a > 0, Decay a (H.levelGrid (deckPlan k)).colGain H.column.mat := by
  choose t p h using fun x : Vertex k => H.decay_cup 0 x
  obtain ⟨a,ap,ha⟩ : ∃ a > 0, ∀ x, a ≤ t x := by
    cases isEmpty_or_nonempty (Vertex k)
    · exact ⟨1,zero_lt_one,isEmptyElim⟩
    · obtain ⟨x, hx⟩ := Finite.exists_min t
      exact ⟨_, p x, hx⟩
  exact ⟨a, ap, decay_sum fun x => decay_inj _ ((h x).relax (ha x))⟩

lemma incidence_hued : H.incidence.Hued := by
  refine .sum fun _ => (inj_bits _ _ _).hued.mul ?_
  exact .sub ((H.top_hued ..).mul (H.port_bits _ _).hued)
    ((H.bot_hued ..).mul (H.port_bits _ _).hued)

end Harbor

variable (D : Local W)

@[instance_reducible] def auxVeil : Veil W :=
  ⟨D.p aux (), D.tame .., D.idem ..⟩

omit [CostLinear ℝ C] in
lemma ready (s) (hs : aux ⊆ s) : (auxVeil D).Ready (D.rel s ()) where
  mem := D.rel_mono hs _ (D.rel_idem _ _)
  central h := Chamber.commute_rel h _
  closed := D.rel_closed ..


namespace Harbor

variable {D} (H : Harbor D k)

@[instance_reducible] def loom : Loom W where
  S := H.deckS
  E := H.deckE
  T := H.sail (deckPlan k)
  T' := H.sail (edgePlan k)
  h := H.column
  δ := H.incidence
  v := auxVeil D
  A := D.rel aux ()
  ready := ready D _ (by rfl)
  grid := H.levelGrid (deckPlan k)
  fringe := H.levelGrid (edgePlan k)
  faint_T := H.faint_sail _
  faint_T' := H.faint_sail _
  faint_h :=
    let ⟨_,p,h⟩ := H.column_decay
    ⟨⟨_,p,h.of_le (Grid.gain_le_colGain _)⟩,H.supp_column⟩
  supp_δ := H.supp_incidence
  hued_δ := H.incidence_hued
  comm := by
    simp only [sail, span, RM.mul_sub, RM.sub_mul, RM.mul_add, RM.add_mul, RM.mul_sum,
      RM.sum_mul, H.incidence_strand]
  cyc := H.incidence_column

abbrev detector := H.loom.detector

lemma supp_detector : H.detector.Supported (D.S aux) :=
  H.loom.supported_detector.mono (D.rel_le ..)

lemma detector_step : H.loom.grid.Step H.detector.T :=
  let ⟨_,p,h⟩ := H.sail_grid (deckPlan k)
  ⟨_,p,(auxVeil D).hide_decay h⟩

lemma detector_column : ∃ a > 0, Decay a H.loom.grid.colGain H.detector.h.mat :=
  let ⟨_,p,h⟩ := H.column_decay
  ⟨_,p,(auxVeil D).hide_decay h⟩

end Harbor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
