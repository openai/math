module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.PinProof.Circuit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Surface
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI

/-!
# Grant in full: realizing any edge data before reduction

Before pinning, a ribbon is freely the data of a first jet.
`grant` assembles this jet by superposition on pre-built fields,
one for each of the twelve slots. This pointwise method makes it
easy both to track angular frequency support and to lift families,
which we will need in the adjoint solve. Conversely we recover
any normal jet from its ribbon.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.PinProof

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom]

local notation "Mat" => Matrix (Fin 4) (Fin 4) KC

variable {G : Rest} {w r p : ℝ} {l : Label} {h k : MF} {v : Ribbon}

/-! ## Background -/

structure FrameOK (G : Rest) : Prop where
  valid : G.Valid
  gaussian : G.Gaussian
  vac : ∃ p : ℝ, ∀ X, X 2 ∈ disc p 0 → G.Vacuum X
  price (X : K4) : Price 0 (X 2) → Price 0 (G.g X)

/-- Width and label admissible on a background. -/
structure Facing (G : Rest) (l : Label) (w : ℝ) : Prop extends FrameOK G where
  nonneg : 0 ≤ w
  uni : UniformZ w G.g
  lab : Price (-w) l

namespace FrameOK

theorem face (h : FrameOK G) : Face G :=
  ⟨h.valid.reg, h.valid.sym, h.valid.neg, h.valid.det, h.gaussian⟩

theorem mom [Surface] (h : FrameOK G) : Momentum G := Surface.momentum h.face

theorem brick [Surface] (h : FrameOK G) : Brick G := Surface.brick h.face

theorem rules [Edge] (h : FrameOK G) : TrackRules G := Edge.generic h.valid h.gaussian

end FrameOK

theorem Facing.mono (h : Facing G l w) (e : w ≤ r) : Facing G l r :=
  ⟨h.toFrameOK, h.nonneg.trans e, h.uni.mono' e, h.lab.mono (neg_le_neg e)⟩

theorem Facing.neg (h : Facing G l w) : Facing G (-l) w :=
  ⟨h.toFrameOK, h.nonneg, h.uni, h.lab.neg⟩

theorem Facing.marked (h : Facing G l w) : Marked G w 0 :=
  ⟨fun X hx => (h.price X ((show High w (X 2) by simpa [disc] using hx).price.mono h.nonneg)).mono
      (neg_nonpos.mpr h.nonneg),
    fun X _ => h.uni.hol X⟩

theorem Facing.ell (h : Facing G l w) : Price (-w) l.ell := h.lab.snd

/-! ## The class of affine representatives -/

structure Stick (l : Label) (w : ℝ) (h : MF) : Prop where
  uniform : UniformZ w h
  flo : Flo l h
  normal : NormalF h
  ruler : Ruler h

theorem slope {X : K4} {N : Mat} (hx : X 2 = 0)
    (hn : ∀ x, h (Function.update X 2 x) = h X + x • N) :
    Cal.D 2 h X = N := by
  rw [Cal.D_zoom]
  apply HasDifZ.difZ
  exact fun p => ⟨0, fun t _ ht => by
    have e : X + t • Pi.single 2 (1:K) = Function.update X 2 t := by
      funext i
      by_cases hi : i = 2
      · subst i; simp [hx]
      · simp [hi]
    rw [e, hn, add_sub_cancel_left, inv_smul_smul₀ ht, sub_self]
    exact Price.zero⟩

theorem of_affine (hn : ∀ X, X 2 = 0 → ∃ N : Mat,
    ∀ x, h (Function.update X 2 x) = h X + x • N) : Ruler h := by
  intro X hx
  obtain ⟨N,e⟩ := hn X hx
  rw [slope hx e]
  exact e

namespace Stick

theorem reg (H : Stick l w h) : Reg h := Reg.of_uniform H.uniform

theorem mono (H : Stick l w h) (e : w ≤ r) : Stick l r h :=
  { H with uniform := H.uniform.mono' e }

theorem zero : Stick l w 0 :=
  ⟨.const _, .zero, .zero, of_affine fun _ _ => ⟨0, fun _ => by simp⟩⟩

theorem add (H : Stick l w h) (K' : Stick l w k) : Stick l w (h+k) := by
  refine ⟨H.uniform.add' K'.uniform, H.flo.add K'.flo, H.normal.add K'.normal, of_affine fun X hx =>
    ⟨Cal.D 2 h X + Cal.D 2 k X, fun x => ?_⟩⟩
  rw [Pi.add_apply, H.ruler _ hx, K'.ruler _ hx, Pi.add_apply, add_add_add_comm,
      ← smul_add]

theorem smul (H : Stick l w h) (c : KC) : Stick l w (c • h) :=
  ⟨(UniformZ.const c).smul H.uniform, H.flo.const_smul c, H.normal.const_smul c,
    of_affine fun X hx => ⟨c • Cal.D 2 h X, fun x => by
      rw [Pi.smul_apply, H.ruler _ hx, Pi.smul_apply, smul_add, smul_comm c x]⟩⟩

theorem bar (H : Stick l w h) : Stick (-l) w (bar h) :=
  ⟨.matrix fun i j => (H.uniform.entry i j).conjKC, H.flo.bar, H.normal.bar,
    of_affine fun X hx => ⟨J.bar (Cal.D 2 h) X, fun x => by
      apply Matrix.ext; intro i j
      simp [KC.smul_def, bar_apply, H.ruler _ hx]⟩⟩

end Stick

theorem uniform_revF (H : UniformZ w h) : UniformZ w (revF h) := by
  have e (X) (hx : High w X) : High w (revLin X) := by
    exact high_pi_iff.mpr fun i => by
      change High w (rev X i)
      rw [rev_apply]
      simpa only [zero_add] using (price_revWeight i).mul_high (hx.apply i)
  exact .matrix fun i j => (UniformZ.const (revWeight i * revWeight j)).ksmul
    ((H.entry i j).pre_linear revLin e)

theorem Stick.revF (H : Stick l w h) : Stick (-l) w (revF h) := by
  refine ⟨uniform_revF H.uniform, H.flo.revF, H.normal.revF,
    of_affine fun X hx => ⟨J.revF (Cal.D 2 h) X, fun x => ?_⟩⟩
  apply Matrix.ext; intro i j
  have e : rev (Function.update X 2 x) = Function.update (rev X) 2 x := by
    funext i
    by_cases hi : i = 2
    · subst i; simp [rev_apply, revWeight]
    · simp [hi, rev_apply]
  have hx' : rev X 2 = 0 := by rw [rev_apply, hx, mul_zero]
  rw [revF_apply, e, H.ruler _ hx', Matrix.add_apply, smul_add, Matrix.smul_apply,
    smul_comm _ x]; rfl

/-! ## Jet price recovery -/

private theorem tan_price {M : Mat} (hm : Tan M)
    (hp : ∀ a : Pair, Price p (M a.i a.j)) : Price p M :=
  price_matrix_iff.mpr fun i j => by
    have table : ∀ i j : Fin 4, i = 2 ∨ j = 2 ∨ ∃ a : Pair,
        (i = a.i ∧ j = a.j) ∨ (j = a.i ∧ i = a.j) := by decide
    rcases table i j with rfl | rfl | ⟨a, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · rw [hm.2]; exact .zero
    · rw [hm.1.apply, hm.2]; exact .zero
    · exact hp a
    · rw [hm.1.apply]; exact hp a

private theorem tan_D [ArcTheory] (n : NormalF h) (reg : Reg h) (X) : Tan (Cal.D 2 h X) := by
  rw [Cal.D_zoom]
  have d := (reg.holAt X).hasDifZ (Pi.single 2 1)
  have t i j := ((HasDifZ.apply d i).apply j).difZ
  refine ⟨Matrix.ext fun i j => ?_, fun i => ?_⟩
  · rw [Matrix.transpose_apply, ← t, ← t, show (fun X => h X j i) = _ from
        funext fun X => (n.sym X).apply i j]
  · rw [← t, show (fun X => h X 2 i) = fun _ => 0 from funext fun X => n.row _ _]
    exact (HasDifZ.const _).difZ

private theorem weight (a : Pair) : ExactPrice 0 a.weight := by
  unfold Pair.weight
  split
  · exact .one
  · zprice []

theorem FrameOK.gc (H : FrameOK G) (X : K4) (hx : Price 0 (X 2)) : Price 0 (G.gc X) :=
  price_matrix_iff.mpr fun i j => ((H.price _ hx).entry i j).ofK

theorem FrameOK.price_unbrick [ProfileTheory] (H : FrameOK G) {X : K4}
    (hx : Price 0 (X 2)) {M : Mat} (hm : Price p M) :
    Price p (unbrick G X M) := by
  have pg : Price 0 (flat (G.gc X)) := price_matrix_iff.mpr fun i j => by
    rw [flat, keepOff_apply]
    split <;> [exact Price.zero; exact (H.gc X hx).entry i j]
  have pair : Price p (EE.pair (flat (G.gc X)) M) :=
    zero_add p ▸ Price.sum fun i _ => Price.sum fun j _ => (pg.entry i j).mul (hm.entry i j)
  have pp : Price p (EE.pair (flat (G.gc X)) M / 2) := by zprice [pair]
  exact (((H.valid.fieldCost.mu X).inv.price).smul
    (((pg.matMul hm).matMul pg).sub
      ((pp.smul pg).mono (by simp)))).mono (by simp)

theorem slice_twist {A : Type} [SMul KC A] {f : K4 → A} (hf : Flo l f) (x u i : K) (hi : IntK i) :
    f (section4 x (u + 2*K.pi*i)) = KC.wave (l.ell*i) • f (section4 x u) := by
  have e : section4 x (u + 2*K.pi*i) = section4 x u + shift4 0 0 i := by
    funext j; fin_cases j <;> simp [section4, shift4]
  rw [e, hf _ _ _ _ hi, ph, mul_zero, mul_zero, add_zero, zero_add]; rfl

theorem slice_uniform {A B : Type} [Arcs A] [Reps A B] {f : K4 → A}
    (hf : UniformZ w f) (x) : UniformZ w (fun u => f (section4 x u)) :=
  hf.comp (.pi fun j => by
    fin_cases j <;> first | exact .id | exact .const _) fun u v hv =>
      high_pi_iff.mpr fun j => by
        fin_cases j <;> simp [section4]; exact hv

theorem slice_round {f : K4 → KC} (hf : Flo l f) (reg : Reg f) (x) :
    Round l.ell (fun u => f (section4 x u)) := by
  obtain ⟨_,h⟩ := reg
  exact ⟨Reg.of_uniform (slice_uniform h x), slice_twist hf x⟩

theorem Facing.jet_price [RoundKit] [Surface] [ArcTheory] [ProfileTheory]
    (F : Facing G l w) (reg : Reg h) (hf : Flo l h) (n : NormalF h)
    (pad : Pad w (track l G 0 h)) (hp : Price p (track l G 0 h)) :
    JetPrice (p - 101*w) h := by
  intro X hx
  have mom := F.mom
  have walk (a b) : Price (p - w) (slot G h X a b) := by
    let f Y := slot G h Y a b
    have hf' : Flo l f := by
      cases b
      · exact hf.entry _ _
      · exact ((mom.flo F.valid.still reg hf).entry _ _).const_smul a.weight
    have reg' : Reg f := by
      cases b
      · exact reg.entry _ _
      · exact ((mom.reg reg).entry _ _).const_smul a.weight
    apply hf'.price_of_section
    rw [hx]
    intro u _
    have e := (RoundKit.coeff (slice_round hf' reg' 0)).play
    exact (e ▸ (RoundKit.play l.ell (pad.bars a b)).price F.nonneg
      (price_pi_iff.mpr fun k => hp.apply (k,a,b)) :
      Price (p-w) (fun z => f (section4 0 z))).apply u
  have ph : Price (p-w) (h X) := tan_price ⟨n.sym X,n.row X⟩ fun a => walk a false
  have loose : p - 101*w ≤ p-w := by linarith only [F.nonneg]
  refine ⟨ph.mono loose, ?_⟩
  have pm : Price (p-w) (dmom G h X) := by
    have ok := mom.normal reg n.sym
    apply tan_price ⟨ok.sym X,ok.row X⟩
    intro a
    simpa [slot, mul_div_cancel_left₀ _ (weight a).ne_zero] using
      (walk a true).div (weight a).low
  rw [← F.brick.unbrick_brick X (tan_D n reg X),
    eq_sub_of_add_eq' (F.brick.dmom_eq reg n X).symm]
  apply F.price_unbrick (by rw [hx]; exact Price.zero) (Price.sub (pm.mono loose) ?_)
  rw [show p-101*w = p-w-100*w by ring]
  exact mom.price_local (.const _) F.nonneg F.marked hx (fun _ _ => .const _) fun _ _ => ph

/-! ## Supply of elementary jets -/

def unit (a : Pair) : Mat := Matrix.of fun i j =>
  if (i = a.i ∧ j = a.j) ∨ (j = a.i ∧ i = a.j) then 1 else 0

private theorem tan_unit (a) : Tan (unit a) := by
  refine ⟨Matrix.ext fun i j => ?_, fun j => ?_⟩
  · simp [unit, or_comm]
  · have t : ∀ a : Pair, 2 ≠ a.i ∧ 2 ≠ a.j := by decide
    simp [unit, (t a).1, (t a).2]

private theorem read_unit (a b : Pair) : unit a b.i b.j = if b = a then 1 else 0 := by
  have : ∀ a b : Pair, ((b.i = a.i ∧ b.j = a.j) ∨ (b.j = a.i ∧ b.i = a.j)) ↔ b = a := by decide
  simp [unit, this]

def tilt (G : Rest) (A B : Mat) (X : K4) : Mat :=
  unbrick G X (B - dmom G (fun _ => A) X)

def blank (G : Rest) (A B : Mat) (X : K4) : Mat :=
  A + X 2 • tilt G A B (Function.update X 2 0)

theorem update_uniform {A B : Type} [Arcs A] [Reps A B] {f : K4 → A}
    (hf : UniformZ w f) (x : K) : UniformZ w (fun X => f (Function.update X 2 x)) := by
  refine hf.comp (.pi fun i => ?_) fun X Y e => high_pi_iff.mpr fun i => ?_
  · by_cases hi : i = 2
    · subst i; simp; exact .const _
    · simp [hi]; exact .apply .id _
  · by_cases hi : i = 2
    · subst i; simp
    · simp [hi]; exact (high_pi_iff.mp e) i

theorem update_shift (X : K4) (x y u i : K) :
    Function.update (X + shift4 y u i) 2 x = Function.update X 2 x + shift4 y u i := by
  funext j
  by_cases hj : j = 2
  · subst j; simp [shift4]
  · simp [hj]

namespace Blank

variable [ProfileTheory] [Surface] {A B : Mat}

private theorem uniform (F : Facing G l w) (A B) : UniformZ w (blank G A B) := by
  have g := (F.valid.coat F.uni).field
  have flat' : UniformZ w (fun X => flat (G.gc X)) := .matrix fun i j => by
    simp only [flat, keepOff_apply]
    split
    · exact .const _
    · simpa using g.gc.uniform.entry i j
  have t := (UniformZ.const B).sub' (F.mom.uniform F.uni (.const A))
  have c : UniformZ w (fun X => (G.mu X)⁻¹) := by simpa using g.mu_inv.uniform
  have unif : UniformZ w (tilt G A B) := by
    unfold tilt unbrick
    simp only [div_eq_mul_inv]
    refine c.smul (((flat'.matMul t).matMul flat').sub' (.smul (.mul' ?_ (.const _)) flat'))
    exact .sum' fun i _ => .sum' fun j _ => (flat'.entry i j).mul' (t.entry i j)
  exact (UniformZ.const A).add' ((UniformZ.id.apply _).ksmul (update_uniform unif 0))

private theorem still (F : FrameOK G) (A B) : Still (blank G A B) := by
  intro X y u i hi
  have t := (F.mom.flo F.valid.still (.const A) (Still.const A).flo).still
  have e : (X + shift4 y u i) 2 = X 2 := add_zero _
  unfold blank tilt unbrick
  rw [e, update_shift, F.valid.field.still_gc _ _ _ _ hi, F.valid.field.still_mu _ _ _ _ hi, t _ _ _ _ hi]

private theorem act (F : Facing G l w) (ha : Tan A) (hb : Tan B)
    {f : K4 → KC} (u : UniformZ w f) (hf : Flo l f)
    (const : ∀ X x, f (Function.update X 2 x) = f X) :
    let h : MF := fun X => f X • blank G A B X
    Stick l w h ∧ ∀ X, X 2 = 0 → h X = f X • A ∧ dmom G h X = f X • B := by
  intro h
  have t (X) : Tan (B - dmom G (fun _ => A) X) := by
    have n := F.mom.normal (.const A) (fun _ => ha.1)
    exact ⟨hb.1.sub (n.sym X), fun j => by rw [Matrix.sub_apply, n.row, hb.2, sub_self]⟩
  have n : NormalF (blank G A B) := by
    have tn X : Tan (tilt G A B X) := F.brick.tan_unbrick X (t X)
    exact ⟨fun X => ha.1.add ((tn _).1.smul _), fun X j => by
      rw [blank, Matrix.add_apply, Matrix.smul_apply, ha.2, (tn _).2, smul_zero, add_zero]⟩
  have val (X) (hx : X 2 = 0) : h X = f X • A := by simp [h, blank, hx]
  have line (X) (hx : X 2 = 0) (x) :
      h (Function.update X 2 x) = h X + x • (f X • tilt G A B X) := by
    rw [val X hx]
    dsimp [h, blank]
    rw [const, Function.update_self, Function.update_idem, ← hx,
      Function.update_eq_self, smul_add, smul_comm (f X) x]
  have stick : Stick l w h :=
    ⟨u.smul (uniform F A B), add_zero l ▸ hf.smul (still F.toFrameOK A B).flo,
      n.smul f, of_affine fun X hx => ⟨_, line X hx⟩⟩
  refine ⟨stick, fun X hx => ⟨val X hx, ?_⟩⟩
  rw [F.brick.dmom_eq stick.reg stick.normal, slope hx (line X hx), val X hx,
    show (fun _ : K4 => f X • A) = f X • (fun _ => A) from rfl,
    F.mom.smul _ (.const _), Pi.smul_apply,
    tilt, ← F.brick.smul, F.brick.brick_unbrick, ← smul_add, add_sub_cancel]
  exact ⟨(t X).1.smul _, fun j => by rw [Matrix.smul_apply, (t X).2, smul_zero]⟩

end Blank

/-! ## Extending angular data -/

def paint (l : Label) (f : K → KC) (X : K4) : KC :=
  KC.phase (l.b * X 0 + l.q * X 1) * f (X 3)

theorem paint_sec (l f x u) : paint l f (section4 x u) = f u := by simp [paint, section4]

theorem paint_update (l f X x) : paint l f (Function.update X 2 x) = paint l f X := rfl

variable {f : K → KC}

theorem flo_paint (hf : Round l.ell f) : Flo l (paint l f) := by
  intro X y u i hi
  unfold paint
  change KC.phase (l.b * (X 0 + y) + l.q * (X 1 + u)) * f (X 3 + 2*K.pi*i) = _
  rw [hf.twist _ _ hi, KC.wave, ← mul_assoc, ← KC.phase_add, ph, smul_eq_mul,
    ← mul_assoc (KC.phase _), ← KC.phase_add]
  congr 2
  ring

theorem price_paint (l : Label) (hf : Price p f) : Price p (paint l f) :=
  price_pi_iff.mpr fun _ => zero_add p ▸ (Price.phase _).mul (hf.apply _)

theorem uniform_paint [ElemTheory] (hl : Price (-w) l) (hf : UniformZ w f) : UniformZ w (paint l f) := by
  unfold paint
  simp only [KC.phase_add]
  exact ((uniform_phase hl.fst.fst).comp (.apply .id 0) (fun _ _ h => (high_pi_iff.mp h) 0) |>.mul'
    ((uniform_phase hl.fst.snd).comp (.apply .id 1) (fun _ _ h => (high_pi_iff.mp h) 1))).mul'
    (hf.comp (.apply .id 3) (fun _ _ h => (high_pi_iff.mp h) 3))

variable {D R : Type} [Reps D R] {U : Set D}

theorem rows_paint {l : D → Label} {f : D → K → KC} (hl : LiftsOn l U) (hf : Rows f U) :
    Rows (fun d => paint (l d) (f d)) U := by
  have ll : LiftsOn (fun p : D × K4 => l p.1) (U ×ˢ Set.univ) :=
    hl.comp (.fst .id) fun _ hp => hp.1
  exact (((ll.fst.fst.mul (.apply (.snd .id) 0)).add
    (ll.fst.snd.mul (.apply (.snd .id) 1))).phase).mul
    (hf.evalOn (.fst .id) (.apply (.snd .id) 3) fun _ hp => hp.1)

/-! ## Assembly on a ribbon -/

abbrev Piece := Pair × Bool

def front (p : Piece) : Mat := if p.2 then 0 else unit p.1

def back (p : Piece) : Mat := if p.2 then p.1.weight⁻¹ • unit p.1 else 0

def tune (l : Label) (v : Ribbon) (p : Piece) :=
  play l.ell (fun k => v (k,p))

def provision (G : Rest) (l : Label) (v : Ribbon) (p : Piece) : MF :=
  fun X => paint l (tune l v p) X • blank G (front p) (back p) X

/-- A normal affine field with full trace exactly `v`, prior to
imposing constraints. -/
def grant (G : Rest) (l : Label) (v : Ribbon) : MF :=
  ∑ p, provision G l v p

namespace Facing

variable [RoundKit]

theorem tune_vocal (F : Facing G l w) (hv : Pad w v) (p) : Vocal l.ell w (tune l v p) :=
  .play (hv.bars p.1 p.2) F.nonneg F.ell

variable [ProfileTheory] [Surface]

private theorem has [ElemTheory] (F : Facing G l w) (hv : Pad w v) (p : Piece) :
    Stick l w (provision G l v p) ∧
      track l G 0 (provision G l v p) = (fun a => if a.2 = p then v a else 0) := by
  have t := F.tune_vocal hv p
  have z : Tan (0:Mat) := ⟨Matrix.isSymm_zero, fun _ => rfl⟩
  have h₁ : Tan (front p) := by unfold front; split; exact z; exact tan_unit _
  have h₂ : Tan (back p) := by
    unfold back
    split
    · exact ⟨(tan_unit _).1.smul _, fun _ => by rw [Matrix.smul_apply,(tan_unit _).2, smul_zero]⟩
    · exact z
  obtain ⟨s,b⟩ := Blank.act F h₁ h₂ (uniform_paint F.lab t.uniform)
    (flo_paint t.round) (paint_update _ _)
  refine ⟨s, ?_⟩
  have slot_eq (a c) :
      (fun u => slot G (provision G l v p) (section4 0 u) a c) =
        if (a,c) = p then tune l v p else 0 := by
    funext u
    unfold slot provision
    specialize b (section4 0 u) rfl
    dsimp only at b
    rw [b.1,b.2, paint_sec]
    rcases p with ⟨p,b'⟩
    cases c <;> cases b' <;> simp [front,back,read_unit] <;> split <;> try rfl
    subst p
    rw [mul_left_comm, mul_inv_cancel₀ (weight a).ne_zero, mul_one]
  funext a
  rw [track, slot_eq]
  change coeff _ (if a.2 = p then _ else _) _ = _
  split
  · rename_i e; subst p
    exact congrFun (RoundKit.play l.ell (hv.bars a.pair a.pol)).coeff a.key
  · rw [coeff_zero]; rfl

theorem granted [Edge] [ElemTheory] (F : Facing G l w) (hv : Pad w v) :
    Stick l w (grant G l v) ∧ track l G 0 (grant G l v) = v := by
  have step (S : Finset Piece) :
      Stick l w (∑ p ∈ S, provision G l v p) ∧
      track l G 0 (∑ p ∈ S, provision G l v p) =
        ∑ p ∈ S, (fun a => if a.2 = p then v a else 0) := by
    induction S using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      refine ⟨.zero, ?_⟩
      simpa using F.rules.smul 0 l 0 Reg.zero
    | insert p S hp ih =>
      obtain ⟨t,e⟩ := F.has hv p
      rw [Finset.sum_insert hp, Finset.sum_insert hp,
        F.rules.add _ _ t.reg ih.1.reg, e, ih.2]
      exact ⟨t.add ih.1, rfl⟩
  refine ⟨(step _).1, (step _).2.trans ?_⟩
  funext a; simp

theorem tall_grant (F : Facing G l w) (hv : Pad w v)
    (R : Facing G l r) (high : Above r v) (x i j) :
    Tall l.ell r (fun u => grant G l v (section4 x u) i j) := by
  have tall p : Tall l.ell r (tune l v p) := by
    rw [(RoundKit.coeff (F.tune_vocal hv p).round).tall_iff R.nonneg R.ell, tune,
      (RoundKit.play _ (hv.bars p.1 p.2)).coeff]
    exact fun k hk => high (k,p) hk
  let T := RoundKit.tall l.ell r
  have claim p : Tall l.ell r (fun u => provision G l v p (section4 x u) i j) := by
    let f := fun u => blank G (front p) (back p) (section4 x u) i j
    have hf : Periodic f := by
      intro u k hk
      simpa [Label.ell,f] using slice_twist
        ((Blank.still F.toFrameOK (front p) (back p)).flo.entry i j) x u k hk
    convert T.mul (tall p) hf ((slice_uniform (Blank.uniform R _ _) x).entry i j) using 1
    funext
    rw [provision, paint_sec, Matrix.smul_apply, smul_eq_mul, mul_comm]
    rfl
  unfold grant
  generalize (Finset.univ : Finset Piece) = S
  induction S using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact T.zero
  | insert p S hp ih =>
    rw [Finset.sum_insert hp]
    exact T.add (claim p) ih

theorem rows_grant (F : Facing G l w) {j : D → Label} {v : D → Ribbon}
    (hj : LiftsOn j U) (hv : Rows v U) (pad : ∀ d ∈ U, Pad w (v d)) :
    Rows (fun d => grant G (j d) (v d)) U := by
  unfold Rows Function.uncurry grant
  simp only [Finset.sum_apply]
  apply LiftsOn.sum
  intro p _
  have t : Rows (fun d => tune (j d) (v d) p) U :=
    RoundKit.family.play hj.snd (hv.rcomp (a := fun _ k => (k,p))
      (LiftsOn.id.snd.pair (.const p))) fun d h => (pad d h).bars _ _
  exact (rows_paint hj t).uncurry.smul (LiftsOn.id.snd.post (Blank.uniform F _ _).lifts)

end Facing

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.PinProof
