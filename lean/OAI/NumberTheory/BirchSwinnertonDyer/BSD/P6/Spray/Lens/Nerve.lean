module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Fan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Net.NetTrace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BettiTheory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.IsFiniteCover.Transfer

/-!
The nerve of a surjective finite topological cover resolves cubical
cochains. First for ordinary normalized cochains: exact rows by
inserting a chosen lift for each cube of the base. Then the result
passes along the quasi-isomorphism of columns to cochains modulo
locally zero. Identify net with the ground row; compatibility
with operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Lens
open Plate Sing CategoryTheory

variable {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace X'] [TopologicalSpace Y']
  {p : Y → X} {p' : Y' → X'}
variable {M : Type} [AddCommGroup M]

/-- Čech nerve, as a Fan. -/
@[instance_reducible]
def nerve (p : Y → X) : Fan (TopCat.of X) where
  atN n := TopCat.of (Tuple p n)
  base _ := TopCat.ofHom ⟨_,Arrayed.continuous_x⟩
  map f := TopCat.ofHom ⟨_,Arrayed.continuous_sub f⟩
  unit := rfl
  comp _ _ := rfl
  over _ := rfl

@[instance_reducible]
def nerveMap (s : Boxed p p') :
    (nerve p).Lift (nerve p') (TopCat.ofHom ⟨_,s.cf⟩) where
  arrow _ := TopCat.ofHom ⟨_,s.continuous_map⟩
  natural _ := rfl
  over _ := rfl

abbrev rows (p : Y → X) (M : Type) [AddCommGroup M] :=
  (nerve p).slices (RawTh M)

abbrev sheets (p : Y → X) (M : Type) [AddCommGroup M] :=
  (nerve p).slices (Sing M)

theorem sheets_map {m n : ℕ} (f : Fin (m+1) → Fin (n+1)) :
    (sheets p M).map f = pull (Arrayed.continuous_sub f) M := rfl

theorem sheets_base :
    ((nerve p).start (Sing M)).base = pull Arrayed.continuous_x M := rfl

theorem sheets_pull (s : Boxed p p') (n) :
    ((nerveMap s).pull (Sing M)).app n = pull s.continuous_map M := rfl

namespace Resolve
variable {n k : ℕ}

abbrev Cb (X : Type) [TopologicalSpace X] := (space X).Cube

/-- Cube lifts over a given cube. -/
abbrev Sheet (p : Y → X) (c : Cb X k) :=
  {b : Cb Y k // ∀ x, p (b x) = c x}

/-- Cubes on tuples are exactly tuples of cubes. -/
def pack (c : Cb X k) (v : Fin (n+1) → Sheet p c) : Cb (Tuple p n) k where
  fn x := ⟨c x, fun i => (v i).1 x, fun i => (v i).2 x⟩
  good := Arrayed.continuous_iff.mpr ⟨c.good, fun i => (v i).1.good⟩

def center (c : Cb (Tuple p n) k) : Cb X k :=
  c.map (space_map Arrayed.continuous_x)

def strand (c : Cb (Tuple p n) k) (i : Fin (n+1)) : Sheet p (center c) :=
  ⟨c.map (space_map (Arrayed.continuous_v i)), fun x => (c x).w i⟩

theorem pack_center (c : Cb (Tuple p n) k) : pack (center c) (strand c) = c := rfl

/-- A tuple of lifts still ignores an ignored coordinate. -/
theorem degen_pack (hp : IsFiniteCover p) (c : Cb X k) (h : Degen c)
    (v : Fin (n+1) → Sheet p c) : Degen (pack c v) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i, fun x y e => Arrayed.ext (hi x y e) (funext fun j => ?_)⟩
  let f (w : Box k) (l) := if l = i then y i else w l
  have cf : Continuous f := continuous_pi (by
    intro l
    by_cases g : l = i
    · simpa [f,g] using (continuous_const (y := y i))
    · simpa [f,g] using (continuous_apply l))
  have fx : f x = y := by funext l; by_cases g : l = i <;> simp [f,g,e]
  have fy : f y = y := by funext l; by_cases g : l = i <;> simp [f,g]
  have t : Continuous (v j).1.fn := (v j).1.good
  have l : (v j).1.fn = (v j).1.fn ∘ f := hp.isCoveringMap.eq_of_comp_eq t (t.comp cf)
    (funext fun z => by
      simp only [Function.comp_apply, (v j).2]
      exact hi _ _ (by intro l g; simp [f,g]))
    y (congrArg _ fy.symm)
  exact (congrFun l x).trans (congrArg _ fx)

theorem has_sheet (hp : IsFiniteCover p) (sur : Function.Surjective p) (c : Cb X k) :
    Nonempty (Sheet p c) := by
  obtain ⟨y,ey⟩ := sur (c 0)
  obtain ⟨f,hf,ofc,_⟩ := hp.exists_cube_lift c.good 0 y ey
  exact ⟨⟨⟨f,hf⟩,ofc⟩⟩

def eval (c : Cb X k) : Raw X M →+ M where
  toFun a := a c.gen
  map_zero' := rfl
  map_add' _ _ := rfl

theorem eval_ext {a b : Raw X M} (h : ∀ k (c : Cb X k), eval c a = eval c b) :
    a = b :=
  Shape.raw_ext h

theorem eval_pull {f : X → Y} (hf : Continuous f) (a : Raw Y M) (c : Cb X k) :
    eval c (Shape.rPull (space_map hf) M a) = eval (c.map (space_map hf)) a :=
  congrArg a (Shape.mapCh_gen _ c)

/-- Pulling back only cube by cube (no cochain property needed here). -/
theorem cube_pull (f : ∀ k, Cb X k → Cb Y k)
    (deg : ∀ k (c : Cb X k), Degen c → Degen (f k c)) (a : Raw Y M) :
    ∃ b : Raw X M, ∀ k c, eval c b = eval (f k c) a := by
  let g : Ch X →+ M := Shape.chainLift fun k c => eval (f k c) a
  have hg (k) (c : Cb X k) : g c.gen = a (f k c).gen := by
    apply Shape.chainLift_gen
    intro d
    change a (f k c).gen = 0
    rw [(f k c).gen_zero (deg k c d),map_zero]
  -- Same finite-degree check as Transfer.raw_mul.
  have fin : (Ch X).DegFinite g := by
    obtain ⟨s, hs⟩ := DG.dualOver.degFinite a
    refine ⟨s, fun i e x hx => ?_⟩
    induction x,hx using Shape.chain_ind_deg
    case gen k c l =>
      rw [hg]
      exact hs _ e _ ((f k c).deg_gen.cast l)
    all_goals simp [*]
  exact ⟨DG.dual.mk g fin,hg⟩

/-- Evaluation of ordinary cubical cochains on such tuples. -/
def probe (c : Cb X k) (v : Fin (n+1) → Sheet p c) : (rows p M).X n →+ M :=
  eval (pack c v)

theorem probe_ext {a b : (rows p M).X n}
    (h : ∀ k (c : Cb X k) v, probe c v a = probe c v b) : a = b :=
  eval_ext fun k w => h k (center w) (strand w)

theorem probe_base (c : Cb X k) (v : Fin 1 → Sheet p c) (a) :
    probe c v (((nerve p).start (RawTh M)).base a) = eval c a :=
  eval_pull Arrayed.continuous_x a (pack c v)

theorem probe_map (c : Cb X k) (v : Fin (n+1) → Sheet p c)
    {m : ℕ} (g : Fin (m+1) → Fin (n+1)) (a) :
    probe c v ((rows p M).map g a) = probe c (v ∘ g) a :=
  eval_pull (Arrayed.continuous_sub g) a (pack c v)

open Common.Simplex

theorem probe_δ (c : Cb X k) (v : Fin (n+2) → Sheet p c) (a) :
    probe c v ((rows p M).δ n a) = δ (fun w => probe c w a) v := by
  simp [Slices.δ_apply,map_sum,δ,probe_map]

theorem probe_closed {a : (rows p M).X n} (h : (rows p M).δ n a = 0)
    (c : Cb X k) (t : Sheet p c) (v : Fin (n+1) → Sheet p c) :
    probe c v a = δ (fun u => probe c (Fin.cons t u) a) v := by
  have z := probe_δ c (Fin.cons t v) a
  rw [h,map_zero,δ_cons] at z
  exact sub_eq_zero.mp z.symm

/-- Horizontal exactness with augmentation. -/
theorem sharp (hp : IsFiniteCover p) (sur : Function.Surjective p) :
    ((nerve p).start (RawTh M)).Sharp := by
  let t {k} (c : Cb X k) := (has_sheet hp sur c).some
  constructor
  · intro a b h
    refine eval_ext fun k c => ?_
    rw [← probe_base c (fun _ => t c), ← probe_base c (fun _ => t c), h]
  · intro a ha
    let h (k) (c : Cb X k) : Cb (Tuple p 0) k := pack c (Fin.cons (t c) Fin.elim0)
    obtain ⟨b,hb⟩ := cube_pull h (fun _ c d => degen_pack hp c d _) a
    refine ⟨b, probe_ext fun k c v => ?_⟩
    rw [probe_base,hb,probe_closed ha c (t c) v,δ_base]
    rfl
  · intro n a ha
    let h (k) (w : Cb (Tuple p n) k) : Cb (Tuple p (n+1)) k :=
      pack (center w) (Fin.cons (t (center w)) (strand w))
    obtain ⟨b,hb⟩ := cube_pull h
      (fun _ w d => degen_pack hp (center w) (d.comp Arrayed.x) _) a
    refine ⟨b, probe_ext fun k c v => ?_⟩
    have e (u) : probe c u b = probe c (Fin.cons (t c) u) a :=
      hb k (pack c u)
    rw [probe_δ,funext e]
    exact (probe_closed ha c (t c) v).symm

end Resolve

theorem positive_rows : (rows p M).Positive :=
  fun _ => Raw_GE ..

theorem positive_sheets : (sheets p M).Positive :=
  fun _ => Co_GE ..

/-- Augmentation is a quasi-isomorphism. -/
theorem resolves (hp : IsFiniteCover p) (sur : Function.Surjective p) :
    ((nerve p).aug (Sing M)).QI := by
  have left : ((tQ M).app (TopCat.of X)).QI := q_qi ..
  have right : ((nerve p).switch (tQ M)).total.QI :=
    Slices.Hom.total_qi _ positive_rows positive_sheets (fun _ => q_qi ..)
  have comm : ((nerve p).switch (tQ M)).total.comp ((nerve p).aug _) =
      ((nerve p).aug (Sing M)).comp ((tQ M).app _) :=
    DG.Hom.ext ((nerve p).switch_aug (tQ M))
  rw [← left.comp_right_iff, ←comm, right.comp_left_iff]
  exact (Resolve.sharp hp sur).qi

/-! The net sits precisely as Ground. -/

variable {A : Type} [CommRing A]

theorem atPt_δ (n) (x) (v : Tuple p (n+1)) :
    atPt v ((sheets p A).δ n x) =
    Net.delta (fun t : Tuple p n => atPt t x) v := by
  simp only [Slices.δ_apply, sheets_map, map_sum, map_zsmul, Net.delta]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  erw [atPt_pull]

theorem δ_co₀ (n) (f : Tuple p n → A) :
    (sheets p A).δ n (co₀ f) = co₀ (Net.delta f) :=
  atPt_ext (((sheets p A).δ n).deg₀ (deg_co₀ f)) (deg_co₀ _) (by
    intro v
    refine (atPt_δ n (co₀ f) v).trans (Eq.trans ?_ (atPt_co₀ v (Net.delta f)).symm)
    exact congrArg (fun g => Net.delta g v) (funext fun u => atPt_co₀ u f))

open Slices

theorem exists_embed :
    ∃ e : (Net p A).Hom (sheets p A).total,
      ∀ x n, (sheets p A).get n (e x) = co₀ (Net.val x n) := by
  have h (x : Net p A) :
      ∃ y, ∀ n, (sheets p A).get n y = co₀ (Net.val x n) := by
    obtain ⟨k,hk⟩ := Net.bound x
    exact (sheets p A).exists_get _ k fun n hn =>
      (congrArg co₀ (funext (hk n hn.le))).trans (map_zero _)
  choose j hj using h
  let f : Net p A →+ (sheets p A).total := {
    toFun := j
    map_zero' := Slices.ext _ (fun n => (hj 0 n).trans ((map_zero co₀).trans (map_zero _).symm))
    map_add' x y := Slices.ext _ fun n => by
      erw [map_add,hj,hj,hj,←map_add]
      rfl
  }
  have d {k x} (dx : (Net p A).Deg k x) : (sheets p A).total.Deg k (j x) := by
    refine (sheets p A).deg_iff.mpr fun n => ?_
    rw [hj]
    by_cases e : k = n
    · exact (deg_co₀ _).cast (by omega)
    · rw [show Net.val x n = 0 from funext ((Net.deg_iff _).mp dx n e),map_zero]
      exact DG.deg_zero ..
  have co (x) : (sheets p A).total.d (j x) = j ((Net p A).d x) := by
    have v n : ((sheets p A).X n).Cycle ((sheets p A).get n (j x)) := by
      rw [hj]; exact (cycle_co₀ _).mpr (fun _ _ h' => Net.steady x n h')
    apply Slices.ext
    rintro (_|n)
    · rw [get_d_zero,(v 0).eq,hj,Net.val_d_zero,map_zero]
    · erw [get_d_succ,(v _).eq,tw_zero,zero_add,hj,hj,δ_co₀,Net.val_d_delta]
  exact ⟨.mkZero f (fun _ _ => d) co, hj⟩

def embed (p : Y → X) (A : Type) [CommRing A] : (Net p A).Hom (sheets p A).total :=
  exists_embed.choose

theorem get_embed (n) (x) : (sheets p A).get n (embed p A x) = co₀ (Net.val x n) :=
  exists_embed.choose_spec ..

theorem atPt_embed (n x) (v : Tuple p n) :
    atPt v ((sheets p A).get n (embed p A x)) = Net.val x n v := by
  rw [get_embed, atPt_co₀]

theorem ground_embed (x) : (sheets p A).Ground (embed p A x) where
  deg n := by rw [get_embed]; exact deg_co₀ _
  cycle n := by rw [get_embed]; exact (cycle_co₀ _).mpr (fun _ _ h => Net.steady x n h)

theorem bottom : Bottom (embed p A) where
  positive := positive_sheets
  ground := ground_embed
  injective _ _ h := Net.ext (by intros; rw [←atPt_embed,←atPt_embed,h])
  onto x hx := by
    let f (n) (t : Tuple p n) : A := atPt t ((sheets p A).get n x)
    have e n : co₀ (f n) = (sheets p A).get n x :=
      (co₀_atPt _).trans (hx.deg n).eq
    have hf n : Steady (f n) := by
      have c : ((sheets p A).X n).Cycle (co₀ (f n)) := (e n).symm ▸ hx.cycle n
      exact (cycle_co₀ _).mp c
    obtain ⟨k,hk⟩ := (sheets p A).finite x
    refine ⟨Net.of f hf ⟨k+1, fun n hn t => by unfold f; rw [hk n hn,map_zero]⟩,
      Slices.ext _ fun n => ?_⟩
    rw [get_embed]
    exact e n

theorem linear_embed : (embed p A).Linear A := by
  intro r x
  rw [RingHom.id_apply]
  refine Slices.ext _ fun n => ?_
  rw [get_embed,get_smul,get_embed]
  apply atPt_ext (deg_co₀ _) ((deg_co₀ _).smul r)
  intro v
  rw [atPt_co₀,atPt_smul,atPt_co₀,Net.val_smul]

theorem coeff_embed {A' : Type} [CommRing A'] (φ : A →+* A') (x) :
    ((nerve p).switch (tCoeff φ.toAddMonoidHom)).total (embed p A x) =
    embed p A' (Net.coeff p φ x) := by
  refine Slices.ext _ fun n => ?_
  erw [get_embed,Hom.get_total,get_embed,Fan.switch_app,tCoeff_app,coeff_co₀]
  exact congrArg co₀ (funext fun _ => (Net.val_coeff ..).symm)

theorem pull_embed (s : Boxed p p') (x) :
    ((nerveMap s).pull (Sing A)).total (embed p' A x) =
    embed p A (Net.pull s A x) := by
  refine Slices.ext _ fun n => ?_
  erw [get_embed,Hom.get_total,get_embed,sheets_pull,pull_co₀]
  exact congrArg co₀ (funext fun _ => (Net.val_pull ..).symm)

theorem embed_deg {n : ℕ} {x : Net p A} (d : (Net p A).Deg n x) :
    embed p A x = (sheets p A).atCol n (co₀ (Net.val x n)) := by
  refine Slices.ext _ fun i => ?_
  by_cases h : i = n
  · subst i; rw [get_atCol,get_embed]; rfl
  · rw [get_atCol_ne _ h]
    exact (ground_embed x).off ((embed p A).deg₀ d) (by omega)

/-- The Alexander–Whitney overlap on totals restricts to that on the net. -/
theorem pair_embed (x y) :
    ((nerve p).pair (tCup A)).total (embed p A x) (embed p A y) =
    embed p A (Net.cup p A x y) := by
  induction x using Net.induction with
  | add => simp [*]
  | deg i x dx =>
    induction y using Net.induction with
    | add => simp [*]
    | deg j y dy =>
      have d : ((sheets p A).X i).Deg 0 (co₀ (Net.val x i)) := deg_co₀ _
      rw [embed_deg dx, embed_deg dy,
          embed_deg (n := i+j) (((Net.cup p A).deg dx dy).cast (by omega)),
          Pair.total_atCol _ rfl,d.par,mul_zero,tw_zero_apply]
      unfold Pair.stitch
      erw [DG.Pair.comp_apply,sheets_map,sheets_map,pull_co₀,pull_co₀,Fan.pair_app,tCup_app,cup_co₀]
      exact congrArg _ (congrArg co₀ (funext fun _ => (Net.val_cup rfl dx _ _).symm))

variable {f : X → X'} {g : Y → Y'}
  (sq : TopPB g p p' f) (hf : IsFiniteCover f)

/-- On the row of points the transfer of cochains is just summation. -/
theorem transfer_co₀ (a : X → A) :
    hf.transfer A (co₀ a) = co₀ (Net.spill hf A a) := by
  apply atPt_ext ((hf.transfer A).deg₀ (deg_co₀ a)) (deg_co₀ _)
  intro y
  rw [atPt_co₀,Net.spill_apply]
  let := (hf.finite y).fintype
  have l : Continuous (fun _ : X' => y) := continuous_const
  have s (x : f ⁻¹' {y}) : Continuous (fun _ : X' => x.val) := continuous_const
  have e := hf.pull_transfer_split l s (fun _ =>
      ⟨fun x _ => x.2, fun _ _ _ _ => Subtype.ext, fun x hx => ⟨⟨x,hx⟩, trivial, rfl⟩⟩)
    (co₀ a)
  simpa [map_sum,finsum_eq_sum_of_fintype] using congrArg (atPt y) e

/-- Nerve transfer. All simplex operators give cartesian squares. -/
def relay (M : Type) [AddCommGroup M] : (sheets p M).Hom (sheets p' M) where
  app _ := (Net.tuple_cover sq hf _).transfer M
  natural i x :=
    ((Net.tuple_cover sq hf _).pull_transfer (sq.arrayed_sub i).flip x).symm

theorem relay_app (n) :
    (relay sq hf M).app n = (Net.tuple_cover sq hf _).transfer M := rfl

theorem relay_aug (x) :
    (relay sq hf M).total ((nerve p).aug (Sing M) x) =
    (nerve p').aug (Sing M) (hf.transfer M x) := by
  rw [Fan.aug_apply,Fan.aug_apply,Hom.total_atCol]
  exact congrArg _ (hf.pull_transfer (sq.arrayed _).flip _).symm

theorem relay_embed (x) :
    (relay sq hf A).total (embed p A x) =
    embed p' A (Net.trace sq hf A x) := by
  refine Slices.ext _ fun n => ?_
  erw [get_embed, Hom.get_total, get_embed, relay_app, transfer_co₀]
  exact congrArg co₀ (funext fun _ => (Net.val_trace_spill ..).symm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Lens
