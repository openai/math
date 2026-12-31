module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Strand

/-!
# Moves between patches

Moves compose (multiply lengths), tensor and add (add lengths). Also,
structural moves, notably the tensor coherence and sum injections/projections.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

open scoped Ac
open Measurements

variable {C : Ac.{0}} [Tensor C] {K : Canvas C}

namespace Patch

variable {A B D A' B' : Space C}
variable {x : Patch K A} {y : Patch K B} {z : Patch K D}
variable {x' : Patch K A'} {y' : Patch K B'}
variable {f : Mat A B} {g : Mat B D} {f' : Mat A' B'}
variable {m n : ℕ}

namespace Move

omit [Tensor C] in
theorem strand {l r} (hl : Strand x.lower y.lower l) (hr : Strand x.upper y.upper r)
    (low : x.fan ≫ₛ f = l ≫ₛ y.fan) (up : f ≫ₛ y.collect = x.collect ≫ₛ r) :
    x.Move f y 1 :=
  ⟨⟨_, hl.weave, low⟩, ⟨_, hr.weave, up⟩⟩

omit [Tensor C] in
theorem add {f' : Mat A B} (hf : x.Move f y m) (hf' : x.Move f' y n) :
    x.Move (f+f') y (m+n) := by
  constructor
  · obtain ⟨l,hl,h⟩ := hf.lower
    obtain ⟨l',hl',h'⟩ := hf'.lower
    exact ⟨_, hl.add hl', by rw [Mat.seq_add, h, h', Mat.add_seq]⟩
  · obtain ⟨r,hr,h⟩ := hf.upper
    obtain ⟨r',hr',h'⟩ := hf'.upper
    exact ⟨_, hr.add hr', by rw [Mat.add_seq, h, h', Mat.seq_add]⟩

variable (hv : K.Valid)
include hv

theorem id (hx : x.Good) : x.Move (.id _) x 1 :=
  strand (Strand.id hv hx.lower) (Strand.id hv hx.upper) (by simp) (by simp)

theorem zero (hx : x.Good) (hy : y.Good) (n) : x.Move 0 y n :=
  ⟨⟨_, Weave.zero hv hx.lower hy.lower _, by simp⟩,
   ⟨_, Weave.zero hv hx.upper hy.upper _, by simp⟩⟩

theorem seq (hf : x.Move f y m) (hg : y.Move g z n)
    (hx : x.Good) (hy : y.Good) (hz : z.Good) :
    x.Move (f ≫ₛ g) z (m*n) := by
  constructor
  · obtain ⟨l,hl,h⟩ := hf.lower
    obtain ⟨l',hl',h'⟩ := hg.lower
    refine ⟨_, hl.seq hv hl' hx.lower hy.lower hz.lower, ?_⟩
    rw [← Mat.seq_assoc, h, Mat.seq_assoc, h', Mat.seq_assoc]
  · obtain ⟨r,hr,h⟩ := hf.upper
    obtain ⟨r',hr',h'⟩ := hg.upper
    refine ⟨_, hr.seq hv hr' hx.upper hy.upper hz.upper, ?_⟩
    rw [Mat.seq_assoc, h', ← Mat.seq_assoc, h, Mat.seq_assoc]

theorem mono (hf : x.Move f y m) (hx : x.Good) (hy : y.Good) (h : m ≤ n) :
    x.Move f y n :=
  let ⟨⟨_,hl,low⟩,⟨_,hr,up⟩⟩ := hf
  ⟨⟨_, hl.mono hv hx.lower hy.lower h, low⟩, ⟨_, hr.mono hv hx.upper hy.upper h, up⟩⟩

theorem shift (hf : x.Move f y m) {a b : ℝ} (h : a ≤ b) :
    (x.shift a).Move f (y.shift b) m :=
  let ⟨⟨_,hl,low⟩,⟨_,hr,up⟩⟩ := hf
  ⟨⟨_, hl.shift hv h, low⟩, ⟨_, hr.shift hv h, up⟩⟩

theorem tensor (hf : x.Move f y m) (hf' : x'.Move f' y' n)
    (hx : x.Good) (hy : y.Good) (hx' : x'.Good) (hy' : y'.Good) :
    (x.tensor x').Move (f ⊗ₛ f') (y.tensor y') (m*n) := by
  constructor
  · obtain ⟨l,hl,h⟩ := hf.lower
    obtain ⟨l',hl',h'⟩ := hf'.lower
    refine ⟨_, hl.tensor hv hl' hx.lower hy.lower hx'.lower hy'.lower, ?_⟩
    simp only [Patch.tensor]
    rw [Mat.tensor_seq, Mat.tensor_seq, h, h']
  · obtain ⟨r,hr,h⟩ := hf.upper
    obtain ⟨r',hr',h'⟩ := hf'.upper
    refine ⟨_, hr.tensor hv hr' hx.upper hy.upper hx'.upper hy'.upper, ?_⟩
    simp only [Patch.tensor]
    rw [Mat.tensor_seq, Mat.tensor_seq, h, h']

end Move

section

variable {l : Mat A D} {r : Mat B D} {a : Mat D A} {b : Mat D B}

/-- Sum diagram (composites are what matters; don't require totality). -/
structure SumDiag (l : Mat A D) (r : Mat B D) (a : Mat D A) (b : Mat D B) : Prop where
  ll : l ≫ₛ a = .id _
  lr : l ≫ₛ b = 0
  rl : r ≫ₛ a = 0
  rr : r ≫ₛ b = .id _

namespace Move

variable (hv : K.Valid) (hx : x.Good) (hy : y.Good) (d : SumDiag l r a b)
include hv hx hy d

theorem inl : x.Move l (x.sum y l r a b) 1 := by
  refine strand (Strand.inl hv hx.lower hy.lower) (Strand.inl hv hx.upper hy.upper) ?_ ?_
  · simp [sum, Mat.seq_add]
  · simp only [sum, Mat.seq_add]
    rw [← Mat.seq_assoc, d.ll, Mat.id_seq, ← Mat.seq_assoc l, d.lr, Mat.zero_seq, add_zero]

theorem inr : y.Move r (x.sum y l r a b) 1 := by
  refine strand (Strand.inr hv hx.lower hy.lower) (Strand.inr hv hx.upper hy.upper) ?_ ?_
  · simp [sum, Mat.seq_add]
  · simp only [sum, Mat.seq_add]
    rw [← Mat.seq_assoc, d.rl, Mat.zero_seq, zero_add, ← Mat.seq_assoc, d.rr, Mat.id_seq]

theorem fst : (x.sum y l r a b).Move a x 1 := by
  refine strand (Strand.fst hv hx.lower hy.lower) (Strand.fst hv hx.upper hy.upper) ?_ ?_ <;>
    simp [sum, Mat.add_seq, d.ll, d.rl]

theorem snd : (x.sum y l r a b).Move b y 1 := by
  refine strand (Strand.snd hv hx.lower hy.lower) (Strand.snd hv hx.upper hy.upper) ?_ ?_ <;>
    simp [sum, Mat.add_seq, d.lr, d.rr]

end Move
end

/-- Invertible move (one strand each way). -/
structure Along (x : Patch K A) (f : Mat A B) (y : Patch K B) : Prop where
  src : x.Good
  tgt : y.Good
  hom : x.Move f y 1
  back : ∃ b, f ≫ₛ b = .id _ ∧ b ≫ₛ f = .id _ ∧ y.Move b x 1

namespace Along

omit [Tensor C] in
theorem inv (hf : x.Along f y) {g} (e : f ≫ₛ g = .id A) : y.Along g x := by
  obtain ⟨b, _, be, hb⟩ := hf.back
  obtain rfl : b = g := by
    simpa [e, be] using (Mat.seq_assoc b f g).symm
  exact ⟨hf.tgt,hf.src,hb,_,be,e,hf.hom⟩

variable (hv : K.Valid)
include hv

theorem id (hx : x.Good) : x.Along (.id _) x :=
  ⟨hx,hx,.id hv hx,_,Mat.id_seq _,Mat.id_seq _,.id hv hx⟩

theorem act (hx : x.Good) {g} (e : f ≫ₛ g = .id A) (e' : g ≫ₛ f = .id B) :
    x.Along f (x.act f g) := by
  refine ⟨hx,hx.act ..,?_,_,e,e',?_⟩ <;>
    refine Move.strand (Strand.id hv hx.lower) (Strand.id hv hx.upper) ?_ ?_ <;>
    simp [Patch.act, e]
  rw [← Mat.seq_assoc, e, Mat.id_seq]

theorem seq (hf : x.Along f y) (hg : y.Along g z) : x.Along (f ≫ₛ g) z := by
  obtain ⟨a,fa,af,ha⟩ := hf.back
  obtain ⟨b,gb,bg,hb⟩ := hg.back
  refine ⟨hf.src,hg.tgt,hf.hom.seq hv hg.hom hf.src hf.tgt hg.tgt,
    _, ?_, ?_, hb.seq hv ha hg.tgt hg.src hf.src⟩
  · rw [Mat.seq_assoc, ← Mat.seq_assoc g, gb, Mat.id_seq, fa]
  · rw [Mat.seq_assoc, ← Mat.seq_assoc a, af, Mat.id_seq, bg]

theorem of_seq (hf : x.Along f y) (h : x.Along (f ≫ₛ g) z) : y.Along g z := by
  obtain ⟨_,fa,af,-⟩ := hf.back
  simpa only [← Mat.seq_assoc, af, Mat.id_seq] using (hf.inv fa).seq hv h

theorem tensor (hf : x.Along f y) (hf' : x'.Along f' y') :
    (x.tensor x').Along (f ⊗ₛ f') (y.tensor y') := by
  obtain ⟨a,fa,af,ha⟩ := hf.back
  obtain ⟨b,gb,bg,hb⟩ := hf'.back
  refine ⟨hf.src.tensor hf'.src hv, hf.tgt.tensor hf'.tgt hv,
    hf.hom.tensor hv hf'.hom hf.src hf.tgt hf'.src hf'.tgt,
    _,?_,?_,ha.tensor hv hb hf.tgt hf.src hf'.tgt hf'.src⟩
  · rw [Mat.tensor_seq, fa, gb, Mat.id_tensor]
  · rw [Mat.tensor_seq, af, bg, Mat.id_tensor]

omit hv [Tensor C] in
private theorem square {e : A.Iso A'} {d : B.Iso B'}
    (h : f ≫ₛ d.hom = e.hom ≫ₛ f') : f' ≫ₛ d.inv = e.inv ≫ₛ f := by
  calc
    _ = e.inv ≫ₛ (e.hom ≫ₛ f') ≫ₛ d.inv := by simp
    _ = _ := by rw [← h]; simp

omit hv [Tensor C] in
theorem iso (hx : x.Good) (hy : y.Good) (e : A.Iso B)
    {l : x.lower.space.Iso y.lower.space} {r : x.upper.space.Iso y.upper.space}
    (hl : Strand x.lower y.lower l.hom ∧ Strand y.lower x.lower l.inv)
    (hr : Strand x.upper y.upper r.hom ∧ Strand y.upper x.upper r.inv)
    (low : x.fan ≫ₛ e.hom = l.hom ≫ₛ y.fan)
    (up : x.collect ≫ₛ r.hom = e.hom ≫ₛ y.collect) :
    x.Along e.hom y :=
  ⟨hx,hy,.strand hl.1 hr.1 low up.symm, _,e.hom_inv,e.inv_hom,
    .strand hl.2 hr.2 (square low) (square up).symm⟩

theorem assoc (hx : x.Good) (hy : y.Good) (hz : z.Good) :
    ((x.tensor y).tensor z).Along (Space.Iso.assoc ..).hom (x.tensor (y.tensor z)) :=
  iso ((hx.tensor hy hv).tensor hz hv) (hx.tensor (hy.tensor hz hv) hv) _
    (Strand.assoc hv hx.lower hy.lower hz.lower) (Strand.assoc hv hx.upper hy.upper hz.upper)
    (Space.Iso.assoc_nat ..) (Space.Iso.assoc_nat ..)

theorem braid (hx : x.Good) (hy : y.Good) :
    (x.tensor y).Along (Space.Iso.braid ..).hom (y.tensor x) :=
  iso (hx.tensor hy hv) (hy.tensor hx hv) _
    (Strand.braid hv hx.lower hy.lower) (Strand.braid hv hx.upper hy.upper)
    (Space.Iso.braid_nat ..) (Space.Iso.braid_nat ..)

theorem lunit (hx : x.Good) :
    ((origin K 1).tensor x).Along (Space.Iso.lunit _).hom x :=
  iso ((origin_good hv.unit).tensor hx hv) hx _
    (Strand.lunit hv hx.lower) (Strand.lunit hv hx.upper)
    (Space.Iso.lunit_nat _) (Space.Iso.lunit_nat _)

theorem runit (hx : x.Good) :
    (x.tensor (origin K 1)).Along (Space.Iso.runit _).hom x :=
  iso (hx.tensor (origin_good hv.unit) hv) hx _
    (Strand.runit hv hx.lower) (Strand.runit hv hx.upper)
    (Space.Iso.runit_nat _) (Space.Iso.runit_nat _)
end Along
end Patch

omit [Tensor C] in
theorem Panel.of_eq (S : Space C) {sc sc'} {st st' : State K.data S.abc}
    (h : ∀ i, sc i = sc' i) (k : st = st') :
    Panel.of K S sc st = Panel.of K S sc' st' := by
  rw [funext h, k]

omit [Tensor C] in
theorem Patch.shift_zero {A : Space C} (x : Patch K A) : x.shift 0 = x := by
  obtain ⟨⟨⟩,⟨⟩,_⟩ := x
  simp [shift, Panel.shift]

omit [Tensor C] in
theorem Patch.shift_shift {A : Space C} (x : Patch K A) (s t) :
    (x.shift s).shift t = x.shift (s+t) := by
  simp [shift, Panel.shift, add_assoc]

theorem Panel.shift_mul_shift (X Y : Panel K) (s t) :
    X.shift s * Y.shift t = (X*Y).shift (s+t) := by
  exact Panel.of_eq _ (fun i => add_add_add_comm (X.score i.1) s (Y.score i.2) t) rfl

theorem Patch.shift_tensor_shift {A B : Space C} (x : Patch K A) (y : Patch K B) (s t) :
    (x.shift s).tensor (y.shift t) = (x.tensor y).shift (s+t) := by
  simp [shift, Patch.tensor, Panel.shift_mul_shift]

namespace Patch
variable {A B : Space C}

omit [Tensor C] in
theorem origin_paired :
    origin K A = paired K A ⊥ 0 := by simp [origin, paired]

theorem paired_tensor (s : State K.data A.abc) (t : State K.data B.abc)
    (a : A.abc → ℝ) (b : B.abc → ℝ) :
    (paired K A s a).tensor (paired K B t b) =
      paired K (A*B) (s.pull Prod.fst ⊔ t.pull Prod.snd) (fun i => a i.1 + b i.2) := by
  have mul (a b) :
      Panel.of K A a s * Panel.of K B b t =
        Panel.of K (A*B) (fun i => a i.1 + b i.2) (s.pull Prod.fst ⊔ t.pull Prod.snd) :=
    Panel.of_eq _ (fun _ => rfl) (by rw [Panel.state_of, Panel.state_of]; rfl)
  simp [tensor, paired, mul]
  exact ⟨Panel.of_eq _ (fun _ => (neg_add ..).symm) rfl, Mat.id_tensor⟩

theorem origin_tensor : (origin K A).tensor (origin K B) = origin K (A*B) := by
  simp [origin_paired, paired_tensor]
  rfl

variable (hv : K.Valid)
include hv

theorem Move.paired_jump
    {s : State K.data A.abc} {t : State K.data B.abc} {a b}
    (hx : (paired K A s a).Good) (hy : (paired K B t b).Good)
    {e : A.abc → B.abc} (inj : Function.Injective e) (st : s = t.pull e)
    (score : ∀ i, a i = b (e i))
    {f : Mor A.port B.port} (hf : K.allows f 0) :
    (paired K A s a).Move (.jump e f) (paired K B t b) 1 := by
  refine strand
    (Strand.jump_of_score hv hx.lower hy.lower inj ?_ score hf)
    (Strand.jump_of_score hv hx.upper hy.upper inj ?_ (fun i => congrArg Neg.neg (score i)) hf)
    ?_ ?_ <;> simp [paired, st]
  exact (Mat.id_seq _).trans (Mat.seq_id _).symm

theorem Along.paired
    {s : State K.data A.abc} {t : State K.data B.abc} {a b}
    (hx : (Patch.paired K A s a).Good) (hy : (Patch.paired K B t b).Good)
    {e : A.Iso B} (st : s = t.pull e.re) (score : ∀ i, a i = b (e.re i))
    (he : K.Free e.port) :
    (Patch.paired K A s a).Along e.hom (Patch.paired K B t b) := by
  refine ⟨hx,hy,Move.paired_jump hv hx hy e.re.injective st score he.1,
    _, e.hom_inv,e.inv_hom, ?_⟩
  refine Move.paired_jump hv hy hx (e := e.re.symm) e.re.symm.injective ?_ ?_ he.2
  · rw [st, ← State.pull_comp, Equiv.self_comp_symm, State.pull_id]
  · intro i; rw [score, e.re.apply_symm_apply]

theorem Along.origin (ha : K.ok A.port) (hb : K.ok B.port) {e : A.Iso B} (he : K.Free e.port) :
    (Patch.origin K A).Along e.hom (Patch.origin K B) := by
  rw [origin_paired, origin_paired]
  exact Along.paired hv (paired_good ha Mosaic.bot _) (paired_good hb Mosaic.bot _)
    (State.pull_bot _).symm (fun _ => rfl) he

end Patch
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork
