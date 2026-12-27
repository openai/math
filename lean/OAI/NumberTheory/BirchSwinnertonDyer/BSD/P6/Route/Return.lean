module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Tile

/-!
# Return row and certification
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}

variable {D : Local W} {k : ℤ}

lemma Keeps.full {s : Scope} {X Y : Port} {f : Cargo W X Y} (h : Keeps D s f) :
    Keeps D Finset.univ f :=
  h.mono (Finset.subset_univ _)

namespace Harbor

variable (H : Harbor D k) {Y Z U : Port} {n l : ℤ}

lemma rapid_e (i l) : ((H.t i).e l).actual.Rapid :=
  Cargo.rapid _ (low_mid _)

section
variable (i : Tri)
  (f : Cargo W ((H.B i).port n) Y) (g : Cargo W Z ((H.A i).port l))

/-- Row on a pair block: outgoing f and incoming g. -/
def box : RM W (H.tile i n l * Z.list) Y.list :=
  f.actual.row ((H.t i).e l * g).actual ((H.rapid_e i l).mul_right _)

lemma box_apply (x y) :
    H.box i f g x y =
      f.actual x y.1.1 * ((H.t i).e l * g).actual y.1.2 y.2 := rfl

lemma mul_box (h : Cargo W Y U) :
    h.actual * H.box i f g = H.box i (h*f) g :=
  RM.mul_row ..

lemma row_eq {A B C' E : RList} {a : RM W A B} {b c : RM W C' E}
    {hb hc} (h : b = c) : a.row b hb = a.row c hc := by
  cases h; rfl

lemma box_mul (h : Cargo W U Z) :
    H.box i f g * h.actual.R _ = H.box i f (g*h) := by
  rw [box,box,RM.row_mul_R]
  apply row_eq
  rw [←Cargo.mul_actual,Cargo.mul_assoc]

lemma box_add_left (h : Cargo W ((H.B i).port n) Y) :
    H.box i (f+h) g = H.box i f g + H.box i h g := by
  apply RM.ext
  intro x y
  rw [box_apply,Cargo.add_actual,RM.add_apply,add_mul]
  rfl

lemma box_add_right (h : Cargo W Z ((H.A i).port l)) :
    H.box i f (g+h) = H.box i f g + H.box i f h := by
  apply RM.ext
  intro x y
  rw [box_apply,Cargo.mul_add,Cargo.add_actual,RM.add_apply,mul_add]
  rfl

end

section
variable (i : Tri)
  (g : Cargo W Z ((H.A i).port l))

lemma box_top (f : Cargo W ((H.B i).port (n+1)) Y) (hg : Keeps D (bay i) g) :
    H.box i f g * (H.top i n l).L Z.list =
      H.box i (f*(H.B i).d n) g := by
  have hd := (H.B i).local_d n
  refine RM.row_mul_LL _ _ _ _ ?_
  exact RM.Comm.mul_left (((H.t i).local_e l).comm hd (splitB_LC i).disjoint.symm)
    (hg.comm hd ((bay_BL i).symm.mono_right (splitBL i).left))

lemma box_bot (f : Cargo W ((H.B i).port n) Y) (hg : Keeps D (bay i) g) :
    H.box i f g * (H.bot i n l).L Z.list =
      H.box i f ((H.A i).d l * g) := by
  rw [box,box,bot,RM.row_mul_RL]
  apply row_eq
  rw [RM.t_t,← Cargo.rev_actual,←Cargo.mul_assoc,(H.t i).chain_e,
    ((H.t i).local_lam l).rev_mul hg ((bay_BL i).mono_left (splitBL i).right)]

lemma faint_box (f : Cargo W ((H.B i).port n) Y) (hr : f.Strong)
    (hf : Keeps D Finset.univ f) (hg : Keeps D Finset.univ g) :
    (H.box i f g).Faint (D.rel Finset.univ ()) := by
  constructor
  · rw [← Cargo.mul_one f, ← H.mul_box]
    exact hr.flat.mul_right _
  · exact hf.actual.row ((((H.t i).local_e l).full).mul hg).actual _

end

variable (i : Tri)

/-! Rows to X. Use unsigned `top` and `bot` as in Tile, i.e., on b,l use
`top - (-1)^(b-l) bot` as pair differential. -/

abbrev Row := ∀ b l, RM W (H.tile i b l * H.X.l l) (H.X.l b)

abbrev Out := ∀ n l, RM W (H.tile i (n+1) l * H.X.l l) (H.X.l n)
abbrev In := ∀ b l, RM W (H.tile i b l * H.X.l (l+1)) (H.X.l b)

abbrev d (b) := (H.X.d b).actual

/-- Boundary through b and X-degree ≤ k-1. The witness J has components
`u` (on X-degree l) and `(-1)^(b-l) v` (on X-degree l+1) from the tile b,l.
The three equations are the components of ∂J on tiles of input X-degree
l (= input reflected-negative-degree), l-1, l+1. -/
def Null (f : H.Row i) : Prop :=
  ∃ (u : H.Out i) (v : H.In i),
    (∀ n l, (u n l).Faint (D.rel Finset.univ ())) ∧
    (∀ b l, (v b l).Faint (D.rel Finset.univ ())) ∧
    (∀ n l, n+1 ≤ k-1 → l+1 ≤ k-1 →
      f (n+1) (l+1) =
        H.d n * u n (l+1) + u (n+1) (l+1) * (H.top i (n+1) (l+1)).L _ +
        v (n+1) l * (H.bot i (n+1) l).L _ + v (n+1) (l+1) * (H.d (l+1)).R _) ∧
    (∀ n l, l ≤ k-1 →
      u n l * (H.bot i (n+1) l).L _ = u n (l+1) * (H.d l).R _) ∧
    ∀ b l, b ≤ k-1 →
      H.d b * v b l = v (b+1) l * (H.top i b l).L _

lemma Null.sub {H : Harbor D k} {i : Tri} {f g : H.Row i}
    (hf : H.Null i f) (hg : H.Null i g) : H.Null i (f-g) := by
  obtain ⟨s,t,hs,ht,x,a,b⟩ := hf
  obtain ⟨u,v,hu,hv,y,c,d⟩ := hg
  refine ⟨fun n l => s n l - u n l, fun n l => t n l - v n l,
    fun _ _ => (hs ..).sub (hu ..), fun _ _ => (ht ..).sub (hv ..), ?_, ?_, ?_⟩
  · intro n l hn hl
    rw [Pi.sub_apply, Pi.sub_apply, x n l hn hl, y n l hn hl]
    simp only [RM.sub_mul, RM.mul_sub]
    abel
  · intro n l hl; rw [RM.sub_mul, RM.sub_mul, a n l hl, c n l hl]
  · intro n l hn; rw [RM.mul_sub, RM.sub_mul, b n l hn, d n l hn]

def normalizeRow (f : H.Row i) : H.Row i :=
  fun b l => (H.N b).actual * f b l

lemma null_normalizeRow {f : H.Row i} (hf : H.Null i f) :
    H.Null i (H.normalizeRow i f) := by
  obtain ⟨u,v,hu,hv,y,a,h⟩ := hf
  have hs n := (H.works_N.support n).actual
  have e (b) (hb : b ≤ k) {Z} (g : RM W Z (H.X.l b)) :
      H.d b * ((H.N b).actual * g) = (H.N (b+1)).actual * (H.d b * g) := by
    rw [d, ← RM.mul_assoc, ← Cargo.mul_actual, H.works_N.chain b hb,
      Cargo.mul_actual, RM.mul_assoc]
  refine ⟨fun n l => (H.N n).actual * u n l, fun b l => (H.N b).actual * v b l,
    fun _ _ => (hu ..).post (hs _) (D.rel_closed ..),
    fun _ _ => (hv ..).post (hs _) (D.rel_closed ..), ?_, ?_, ?_⟩
  · intro n l hn hl
    rw [normalizeRow, y n l hn hl, e n (by omega)]
    simp only [RM.mul_assoc, RM.mul_add]
  · intro n l hl; rw [RM.mul_assoc, a n l hl, RM.mul_assoc]
  · intro b l hb; rw [e b (by omega), h b l hb, RM.mul_assoc]

section
variable (o : Beam (H.B i) H.X) (g : Beam H.X (H.A i))

def two : H.Row i := fun b l => H.box i (o b) (g l)

lemma two_sub_left (o') : H.two i (o-o') g = H.two i o g - H.two i o' g := by
  rw [eq_sub_iff_add_eq]
  funext b l
  rw [Pi.add_apply, Pi.add_apply, two, two, ← H.box_add_left, Beam.sub_apply, sub_add_cancel]
  rfl

lemma two_add_right (g') : H.two i o (g+g') = H.two i o g + H.two i o g' :=
  funext fun _ => funext fun _ => H.box_add_right ..

lemma two_sub_right (g') : H.two i o (g-g') = H.two i o g - H.two i o g' := by
  rw [eq_sub_iff_add_eq, ← H.two_add_right, sub_add_cancel]

lemma outgoing_null (ho : Bounds True k Finset.univ o) (hg : Works k (bay i) g) :
    H.Null i (H.two i o g) := by
  obtain ⟨u,s,r,y⟩ := ho.via_cargo
  refine ⟨fun n l => H.box i (u n) (g l), fun _ _ => 0,
    fun n l => H.faint_box i _ _ (r n) (s n) (hg.support l).full,
    fun _ _ => .zero, ?_, ?_, by simp⟩
  · intro n l hn _
    rw [two, y n (by omega), H.box_add_left, d, H.mul_box,
      H.box_top i _ _ (hg.support _), RM.zero_mul, RM.zero_mul, add_zero, add_zero]
  · intro n l hl
    rw [H.box_bot i _ _ (hg.support _), hg.chain l (by omega), d, H.box_mul]

lemma incoming_null (ho : Works k Finset.univ o) (hr : ∀ n, (o n).Strong)
    (hg : Bounds True (k-1) (bay i) g) :
    H.Null i (H.two i o g) := by
  obtain ⟨v,s,_,y⟩ := hg.via_cargo
  refine ⟨fun _ _ => 0, fun b l => H.box i (o b) (v l),
    fun _ _ => .zero, fun b l => H.faint_box i _ _ (hr b) (ho.support b) (s l).full,
    ?_, by simp, ?_⟩
  · intro n l _ hl
    rw [two, y l hl, H.box_add_right, RM.mul_zero, RM.zero_mul, zero_add, zero_add,
      H.box_bot i _ _ (s l), d, H.box_mul]
  · intro b l hb
    rw [d, H.mul_box, H.box_top i _ _ (s l), ho.chain b (by omega)]

end

/-- Projected outgoing arrow. -/
def land : Beam (H.B i) H.X :=
  H.X.mask Finset.univ * H.outgoing i

lemma works_land : Works k Finset.univ (H.land i) :=
  (Works.mask (Finset.subset_univ _)).mul (H.works_top ..)

lemma land_strong (n) : (H.land i n).Strong :=
  (H.strong ..).mul_left _

lemma two_absorb (g : Beam H.X (H.A i)) :
    H.two i (H.land i) ((H.A i).mask (bay i) * g) =
      H.two i (H.land i) g := by
  funext n l
  have h : H.land i n * screen D (bay i) ((H.B i).port n) = H.land i n := by
    rw [land, (H.works_top _ _).frame, Beam.mul_apply, Cargo.mul_assoc, Spire.mask,
      screen_absorb (Finset.subset_univ _)]
  apply RM.ext
  intro x y
  rw [two, two, box_apply, box_apply, Beam.mul_apply, ← Cargo.mul_assoc, Spire.mask,
    ← ((H.t i).local_e l).screen_comm, Cargo.mul_assoc, Cargo.mul_actual,
    screen_actual, RM.diag_mul_apply, ← mul_assoc]
  apply congrArg (· * _)
  rw [← RM.mul_diag_apply _ _ (D.tame _ _), ← screen_actual, ← Cargo.mul_actual, h]

def viaOut (c : Lane) : Beam (H.B i) H.X :=
  H.land (dest i c) * H.upper i c

lemma null_discrepancy :
    H.Null i (H.two i (H.land i) (H.discrepancy i)) := by
  rw [← H.two_absorb]
  exact H.incoming_null _ _ _ (H.works_land i) (H.land_strong i)
    (Agree.zero_iff.mp H.discrepancy_zero)

lemma null_out (c : Lane) :
    H.Null i (H.two i (H.viaOut i c - H.land i) (H.viaIn i c)) := by
  refine H.outgoing_null _ _ _ ?_ (H.works_viaIn c)
  rw [viaOut, land, land, Beam.mul_assoc, ← Beam.mul_sub]
  exact (H.outgoing_upper i c).bounds

/-! Return. -/

def F : H.Row i := H.two i (H.land i) (H.incoming i)

def via (c : Lane) (f : H.Row (dest i c)) : H.Row i :=
  fun b l => f b l * (H.step i c b l).L _

lemma two_cross {j : Tri} (h : i ≠ j) {s : Scope}
    (this : Disjoint (triple i) s) (other : s ⊆ bay j)
    (o : Beam (H.B j) H.X) {g : Beam H.X (H.A j)} (hg : Works k s g) (b l) :
    H.two j o g b l * (H.cross i j b l).L _ =
      H.two i (o * H.over i j) (H.advance i j g) b l := by
  obtain ⟨p,q⟩ := H.pass i j h g l b this other (hg.support l)
  rw [two, box, cross, two, box, RM.row_mul_pair _ _ _ _ _ p]
  apply row_eq
  rw [RM.t_t]
  exact congrArg Cargo.actual q

lemma F_cross {j : Tri} (h : i ≠ j) (b l) :
    H.F j b l * (H.cross i j b l).L _ =
      H.two i (H.land j * H.over i j) (H.advance i j (H.incoming j)) b l := by
  refine H.two_cross i h ?_ (pair_sub (bay_X j) (bay_C j)) _ (H.works _ _) _ _
  rw [pair_union]
  exact Finset.disjoint_union_right.mpr ⟨trX i, (strays h).mono_right (trC j)⟩

lemma via_F (c : Lane) :
    H.via i c (H.F _) = H.two i (H.viaOut i c) (H.viaIn i c) := by
  have hij := ne_earlier i
  have hil := ne_later i
  have hjl := (earlier_lt_later i).ne
  funext b l
  cases c
  · exact H.F_cross i hij ..
  · exact H.F_cross i hil ..
  · rw [via, step, ← assoc_L, H.F_cross _ hjl, viaOut, upper, ← Beam.mul_assoc]
    -- Incoming after the later return needs Cⱼ,X and the later triple.
    refine H.two_cross (s := VC (earlier i) ∪ (VX ∪ triple (later i))) i hij ?_ ?_ _
      (H.works_advance Finset.subset_union_left ?_ ?_) _ _
    · exact Finset.disjoint_union_right.mpr ⟨(strays hij).mono_right (trC _),
        Finset.disjoint_union_right.mpr ⟨trX i, strays hil⟩⟩
    · exact Finset.union_subset (bay_C _) (Finset.union_subset (bay_X _) (bay_wing hjl))
    · exact Finset.subset_union_right.trans Finset.subset_union_right
    · exact (H.works_T Finset.subset_union_left
        ((trC _).trans Finset.subset_union_right)).grow Finset.subset_union_right

def defect (f : ∀ j, H.Row j) : H.Row i :=
  f i - (H.via i .first (f _) + H.via i .last (f _) - H.via i .both (f _))

lemma null_F : H.Null i (H.defect i H.F) := by
  have h := ((H.null_discrepancy i).sub (H.null_out i .first)).sub
    ((H.null_out i .last).sub (H.null_out i .both))
  refine Eq.mp (congrArg (H.Null i) ?_) h
  rw [defect, via_F, via_F, via_F, discrepancy, two_sub_right,
    two_sub_right, two_add_right, two_sub_left, two_sub_left, two_sub_left, F]
  abel

def G : H.Row i := H.normalizeRow i (H.F i)

lemma null_G : H.Null i (H.defect i H.G) := by
  have h : H.defect i H.G = H.normalizeRow i (H.defect i H.F) := by
    funext b l
    simp only [defect, Pi.sub_apply, Pi.add_apply, via, G, normalizeRow, RM.mul_sub,
      RM.mul_add, RM.mul_assoc]
  rw [h]
  exact H.null_normalizeRow i (H.null_F i)

lemma faint_G (b l) : (H.G i b l).Faint (D.rel Finset.univ ()) :=
  (H.faint_box i _ _ (H.land_strong i b)
    ((H.works_land i).support b) ((H.works_top ..).support l)).post
    (H.works_N.support b).actual (D.rel_closed ..)

lemma F_cup (n) :
    H.F i n n * (H.cup i n).LUnit _ =
      ((H.X.mask Finset.univ * H.trip i) n).actual := by
  rw [F, two, cup, box, RM.row_mul_cup, trip, ← Beam.mul_assoc,
    Beam.mul_apply, H.tail_rev]
  rfl

lemma G_cup (n) :
    H.G i n n * (H.cup i n).LUnit _ =
      ((H.X.mask Finset.univ * (H.N * H.trip i)) n).actual := by
  rw [G, normalizeRow, RM.mul_assoc, H.F_cup, ← Beam.mul_assoc _ H.N,
    H.works_N.frame, Beam.mul_assoc]
  rfl

/-! Truncate J on vertices and edges. -/

def node (n) : RM W H.deckS (H.tile i n n) :=
  if h : n ∈ Vertex k then H.π i ⟨n,h⟩ else 0

def ridge (n) : RM W H.deckE (H.tile i (n+1) n) :=
  if h : n ∈ Edge k then H.ρ i ⟨n,h⟩ else 0

lemma node_bits (n) : (H.node i n).Bits := by
  unfold node
  split
  · exact H.port_bits _ _
  · exact fun _ _ => Or.inl rfl

lemma ridge_bits (n) : (H.ridge i n).Bits := by
  unfold ridge
  split
  · exact H.port_bits _ _
  · exact fun _ _ => Or.inl rfl

lemma ridge_incidence {n} (h : n ∈ Edge k) :
    H.ridge i n * H.incidence =
      H.top i n n * H.node i n -
        H.bot i (n+1) n * H.node i (n+1) := by
  let e : Edge k := ⟨n,h⟩
  have b : n ∈ Vertex k := (lower e).prop
  have c : n+1 ∈ Vertex k := (higher e).prop
  rw [ridge, node, node, _root_.dite_eq_left h, _root_.dite_eq_left b, _root_.dite_eq_left c]
  exact H.ρ_incidence i e

abbrev Low (n) := RM W (H.deckS * H.X.l (n+1)) (H.X.l n)
abbrev High (b) := RM W (H.deckE * H.X.l b) (H.X.l b)

lemma truncate {f : H.Row i} (hf : H.Null i f) :
    ∃ (x : ∀ n, H.Low n) (y : ∀ n, H.High (n+1)),
      (∀ n, (x n).Faint (D.rel Finset.univ ())) ∧
      (∀ n, (y n).Faint (D.rel Finset.univ ())) ∧
      ∀ n, -1 ≤ n → n+1 ≤ k-9 →
        f (n+1) (n+1) * (H.node i (n+1)).L _ =
          H.d n * x n + x (n+1) * (H.d (n+1)).R _ + y n * H.incidence.L _ := by
  obtain ⟨u,v,hu,hv,core,stray_u,stray_v⟩ := hf
  have c := D.rel_closed Finset.univ ()
  refine ⟨fun n => u n (n+1) * (H.node i (n+1)).L _ + v n n * (H.node i n).L _,
    fun n => u (n+1) (n+1) * (H.ridge i (n+1)).L _ - v (n+1) n * (H.ridge i n).L _,
    ?_, ?_, ?_⟩
  · exact fun _ => .add ((hu ..).pre (((H.node_bits _ _).supported _).L _) c)
      ((hv ..).pre (((H.node_bits _ _).supported _).L _) c)
  · exact fun _ => .sub ((hu ..).pre (((H.ridge_bits _ _).supported _).L _) c)
      ((hv ..).pre (((H.ridge_bits _ _).supported _).L _) c)
  intro n hlo hhi
  have e : n ∈ Edge k := ⟨hlo, by omega⟩
  have e' : n+1 ∈ Edge k := ⟨by omega, hhi⟩
  have h : n+1 ≤ k-1 := by omega
  rw [RM.add_mul, through_L ((H.node_bits _ _).comm _), through_L ((H.node_bits _ _).comm _),
    RM.sub_mul, assoc_L _ (H.ridge ..), assoc_L _ (H.ridge ..),
    H.ridge_incidence i e, H.ridge_incidence i e', core n n h h]
  simp only [RM.mul_add, RM.add_mul, RM.sub_L, RM.mul_sub, RM.mul_L, ← RM.mul_assoc]
  rw [stray_u _ _ h, stray_v n n (by omega)]
  abel

def row (n) : RM W (H.deckS * H.X.l n) (H.X.l n) :=
  ∑ j, H.G j n n * (H.node j n).L _

lemma faint_row (n) : (H.row n).Faint (D.rel Finset.univ ()) :=
  .sum fun _ => (H.faint_G ..).pre (((H.node_bits _ _).supported _).L _) (D.rel_closed ..)

lemma row_span {n} (h : n ∈ Vertex k) (c : Lane) :
    H.row n * (H.span (deckPlan k) c).L _ =
      ∑ j, H.via j c (H.G _) n n * (H.node j n).L _ := by
  rw [row, span, RM.sum_L, RM.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RM.sum_mul, Finset.sum_eq_single (dest j c)]
  · rw [node, _root_.dite_eq_left h, node, _root_.dite_eq_left h, assoc_L, H.π_strand, ← assoc_L]
    rfl
  · intro i _ hi
    rw [node, _root_.dite_eq_left h, assoc_L, H.π_strand_ne hi, RM.zero_L, RM.mul_zero]
  · simp

lemma row_defect {n} (h : n ∈ Vertex k) :
    H.row n * (1-H.sail (deckPlan k)).L _ =
      ∑ j, H.defect j H.G n n * (H.node j n).L _ := by
  rw [sail, RM.sub_L, RM.sub_L, RM.add_L, RM.one_L, RM.mul_sub, RM.mul_one,
    RM.mul_sub, RM.mul_add, H.row_span h, H.row_span h, H.row_span h, row]
  simp only [defect, Pi.sub_apply, Pi.add_apply, RM.sub_mul, RM.add_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

lemma row_column {n} (h : n ∈ Vertex k) :
    H.row n * H.column.LUnit _ =
      ((H.X.mask Finset.univ * (H.N * H.trip 0)) n).actual := by
  rw [row, RM.sum_mul, Finset.sum_eq_single 0]
  · rw [assoc_LUnit, node, _root_.dite_eq_left h, H.π_column]
    exact H.G_cup 0 n
  · intro i _ hi
    rw [assoc_LUnit, node, _root_.dite_eq_left h, H.π_column_ne hi, RM.zero_LUnit, RM.mul_zero]
  · simp

lemma hide_P (n) : (auxVeil D).hide (H.P n).actual =
    ((H.X.mask Finset.univ * H.P) n).actual := by
  have m : H.X.mask Finset.univ n = screen D aux _ := by
    rw [← split_aux.union, Spire.mask, ← screen_mul, screen_target, Cargo.one_mul]
  rw [Beam.mul_apply, m, Cargo.mul_actual, screen_actual]
  rfl

lemma empty {n} (hn : ¬ -1 ≤ n) {Z} (f g : RM W Z (H.X.l (n+1))) : f = g := by
  obtain ⟨_,b⟩ := H.X.bounded
  have := b (n+1) (by omega)
  exact RM.ext fun x => isEmptyElim x

/-- Certification via the return row and normalization homotopy. -/
lemma closes {l} (hl : l ≤ k-9) :
    H.loom.Closes (D.rel Finset.univ ()) l H.d (fun n => (H.P n).actual) := by
  obtain ⟨g,s,r,v⟩ := H.normalize.bounds.via_cargo
  choose x y hx hy hv using fun j => H.truncate j (H.null_G j)
  obtain ⟨J,hJ⟩ : ∃ J : ∀ n, H.High n, ∀ n, J (n+1) = ∑ j, y j n :=
    ⟨_, Equiv.piCongrLeft_apply_apply H.High (Equiv.addRight 1) _⟩
  have grade {n : ℤ} (h : -1 ≤ n) (e : n+1 ≤ l) : n+1 ∈ Vertex k := ⟨by omega, by omega⟩
  refine ⟨H.row, fun n => ∑ j, x j n, J, fun n => (g n).actual,
    H.faint_row, fun _ => .sum fun _ => hx .., ?_, fun n => ⟨(r n).flat,(s n).actual⟩, ?_, ?_⟩
  · intro n
    obtain ⟨a,rfl⟩ : ∃ a, n = a+1 := ⟨n-1,by omega⟩
    rw [hJ]
    exact .sum fun _ => hy ..
  · intro n e
    by_cases h : -1 ≤ n
    · dsimp only [loom]
      rw [H.row_defect (grade h e), hJ, RM.mul_sum, RM.sum_mul, RM.sum_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => hv _ _ h (e.trans hl)
    · exact H.empty h _ _
  · intro n e
    by_cases h : -1 ≤ n
    · dsimp only [loom]
      rw [H.row_column (grade h e), H.hide_P]
      rw [Beam.mul_sub] at v
      exact congrArg Cargo.actual (v n (by omega))
    · exact H.empty h _ _

end Harbor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
