module

public import OAI.NumberTheory.HeckeWeil.G.Copies

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G

/-- A register with a formal rank. -/
structure Atom (F : Frame) where
  reg : F
  wt : ℝ
  pos : 0 < wt

variable {F : Frame}

namespace Atom

def unit (F : Frame) : Atom F := ⟨F.unit, 1, by norm_num⟩
abbrev mul (a b : Atom F) : Atom F := ⟨a.reg ▣ b.reg, a.wt*b.wt, mul_pos a.pos b.pos⟩

@[simp] theorem reg_mul (a b : Atom F) : (a.mul b).reg = a.reg ▣ b.reg := rfl
@[simp] theorem wt_mul (a b : Atom F) : (a.mul b).wt = a.wt*b.wt := rfl

/-- Weight-respecting gates. -/
structure Move (a b : Atom F) where
  g : a.reg ⟶ᵍ b.reg
  wt : a.wt = b.wt

namespace Move
variable {a b c d : Atom F}
@[ext] theorem ext (u v : Move a b) (h : u.g = v.g) : u = v := by cases u; cases v; congr

def refl (a : Atom F) : Move a a := ⟨F.id _,rfl⟩
def trans (u : Move a b) (v : Move b c) : Move a c := ⟨u.g ≫ᵍ v.g, u.wt.trans v.wt⟩
def symm (u : Move a b) : Move b a := ⟨u.g⁻¹ᵍ, u.wt.symm⟩
def par (u : Move a b) (v : Move c d) : Move (a.mul c) (b.mul d) :=
  ⟨u.g ⊠ᵍ v.g, by simp [u.wt, v.wt]⟩

@[simp] theorem g_refl (a : Atom F) : (refl a).g = F.id _ := rfl
@[simp] theorem g_trans (u : Move a b) (v : Move b c) : (u.trans v).g = u.g ≫ᵍ v.g := rfl
@[simp] theorem g_symm (u : Move a b) : u.symm.g = u.g⁻¹ᵍ := rfl
@[simp] theorem g_par (u : Move a b) (v : Move c d) : (u.par v).g = u.g ⊠ᵍ v.g := rfl

@[simp] theorem refl_trans (u : Move a b) : (refl a).trans u = u := by ext; simp
@[simp] theorem trans_refl (u : Move a b) : u.trans (refl b) = u := by ext; simp
theorem trans_assoc (u : Move a b) (v : Move b c) (w : Move c d) :
    (u.trans v).trans w = u.trans (v.trans w) := by ext; simp [Frame.seq_seq]
@[simp] theorem symm_trans (u : Move a b) : u.symm.trans u = refl _ := by ext; simp
@[simp] theorem trans_symm (u : Move a b) : u.trans u.symm = refl _ := by ext; simp
@[simp] theorem symm_symm (u : Move a b) : u.symm.symm = u := by ext; simp
@[simp] theorem par_refl (a b : Atom F) : (refl a).par (refl b) = refl _ := by
  ext; exact Frame.par_id ..
theorem par_trans {e f : Atom F}
    (u : Move a b) (v : Move b c) (w : Move d e) (z : Move e f) :
    (u.trans v).par (w.trans z) = (u.par w).trans (v.par z) := by
  ext; exact Frame.par_seq ..

end Move
end Atom

structure Shape (F : Frame) where
  I : Slots
  atIdx : I → Atom F

namespace Shape

open Atom Move

instance : CoeFun (Shape F) fun x => x.I → Atom F := ⟨atIdx⟩

abbrev array (I : Slots) (a : Atom F) : Shape F := ⟨I, fun _ => a⟩
abbrev one (a : Atom F) : Shape F := array (.of Unit) a
abbrev unit (F : Frame) : Shape F := one (Atom.unit F)

abbrev box (x y : Shape F) : Shape F := ⟨x.I.prod y.I, fun i => (x i.1).mul (y i.2)⟩

abbrev sum (x y : Shape F) : Shape F :=
  ⟨.of (x.I ⊕ y.I), Sum.elim x y⟩

variable {x y z w : Shape F}

/-- Generators: an elementary matrix with a gate coefficient. -/
structure Gen (x y : Shape F) where
  src : x.I
  dst : y.I
  move : Move (x src) (y dst)

abbrev Hom (x y : Shape F) := Gen x y →₀ ℚ

def elementary (i : x.I) (j : y.I) (u : Move (x i) (y j)) : Hom x y :=
  .single ⟨i,j,u⟩ 1

theorem hom_induction {P : Hom x y → Prop} (f : Hom x y)
    (zero : P 0) (add : ∀ f g, P f → P g → P (f+g)) (smul : ∀ (r : ℚ) f, P f → P (r • f))
    (base : ∀ i j u, P (elementary i j u)) : P f := by
  refine Finsupp.induction_linear f zero add ?_
  rintro ⟨i,j,u⟩ r
  simpa [elementary, Finsupp.smul_single] using smul r _ (base i j u)

open Classical in
/-- Composition (in diagrammatic order). -/
def seq : Hom x y →ₗ[ℚ] Hom y z →ₗ[ℚ] Hom x z := Finsupp.linearCombination _ fun g =>
  Finsupp.linearCombination _ fun h =>
    if p : g.dst = h.src then elementary g.src h.dst
      (Move.trans (show Move _ (y h.src) from p ▸ g.move) h.move)
    else 0

def identity (x : Shape F) : Hom x x :=
  ∑ i, elementary i i (Move.refl _)

@[simp] theorem seq_elementary (i : x.I) (j : y.I) (k : z.I)
    (u : Move (x i) (y j)) (v : Move (y j) (z k)) :
    seq (elementary i j u) (elementary j k v) = elementary i k (u.trans v) := by
  simp [seq, elementary]

@[simp] theorem seq_elementary_ne (i : x.I) {j j' : y.I} (k : z.I) (ne : j ≠ j')
    (u : Move (x i) (y j)) (v : Move (y j') (z k)) :
    seq (elementary i j u) (elementary j' k v) = 0 := by
  simp [seq, elementary, ne]

theorem seq_assoc (f : Hom x y) (g : Hom y z) (h : Hom z w) :
    seq (seq f g) h = seq f (seq g h) := by
  induction f using hom_induction <;> try simp [*]
  rename_i i j₁ u
  induction g using hom_induction <;> try simp [*]
  rename_i j₂ k₁ v
  induction h using hom_induction <;> try simp [*]
  rename_i k₂ l s
  by_cases h₁ : j₁ = j₂ <;> by_cases h₂ : k₁ = k₂ <;>
    subst_vars <;> simp [*, Move.trans_assoc]

/-- Sum over columns, one move per column. -/
def send (f : x.I → y.I) (u : ∀ i, Move (x i) (y (f i))) : Hom x y :=
  ∑ i, elementary _ _ (u i)

/-- Sum over rows, one move per row. -/
def recv (f : y.I → x.I) (u : ∀ i, Move (x (f i)) (y i)) : Hom x y :=
  ∑ i, elementary _ _ (u i)

@[simp] theorem elementary_send (i : x.I) (j : y.I) (u : Move (x i) (y j))
    (f : y.I → z.I) (v : ∀ j, Move (y j) (z (f j))) :
    seq (elementary i j u) (send f v) = elementary i (f j) (u.trans (v j)) := by
  rw [send, map_sum, Finset.sum_eq_single j]
  · simp
  · exact fun b _ h => seq_elementary_ne _ _ (Ne.symm h) ..
  · simp
@[simp] theorem recv_elementary (f : y.I → x.I) (u : ∀ j, Move (x (f j)) (y j))
    (j : y.I) (k : z.I) (v : Move (y j) (z k)) :
    seq (recv f u) (elementary j k v) = elementary (f j) k ((u j).trans v) := by
  rw [recv, map_sum, LinearMap.sum_apply, Finset.sum_eq_single j]
  · simp
  · exact fun b _ h => seq_elementary_ne _ _ h ..
  · simp

@[simp] theorem seq_id (f : Hom x y) : seq f (identity y) = f := by
  change seq f (send id (fun i => Move.refl (y i))) = _
  induction f using hom_induction <;> simp [*]

@[simp] theorem id_seq (f : Hom x y) : seq (identity x) f = f := by
  change seq (recv id (fun i => Move.refl (x i))) f = _
  induction f using hom_induction <;> simp [*]

/-- Check an arrow identity on elementary columns of the source. -/
theorem hom_ext {f g : Hom x y}
    (h : ∀ i, seq (elementary i i (Move.refl (x i))) f =
      seq (elementary i i (Move.refl (x i))) g) : f = g := by
  rw [←id_seq f, ←id_seq g]
  simp [identity, LinearMap.sum_apply, h]

theorem hom_ext' {f g : Hom x y}
    (h : ∀ (t : Shape F) i j (u : Move (t i) (x j)),
      seq (elementary i j u) f = seq (elementary i j u) g) : f = g :=
  hom_ext fun _ => h ..

theorem send_seq (f : x.I → y.I) (u : ∀ i, Move (x i) (y (f i)))
    (g : y.I → z.I) (v : ∀ j, Move (y j) (z (g j))) :
    seq (send f u) (send g v) = send (fun i => g (f i)) fun i => (u i).trans (v _) := by
  unfold send at *
  rw [map_sum seq, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => elementary_send ..

/-- Tensor. -/
def cross : Hom x y →ₗ[ℚ] Hom z w →ₗ[ℚ] Hom (x.box z) (y.box w) :=
  Finsupp.linearCombination _ fun g => Finsupp.linearCombination _ fun h =>
    elementary (g.src, h.src) (g.dst, h.dst) (g.move.par h.move)

@[simp] theorem cross_elementary (i : x.I) (j : y.I) (u : Move (x i) (y j))
    (k : z.I) (l : w.I) (v : Move (z k) (w l)) :
    cross (elementary i j u) (elementary k l v) =
      elementary (i,k) (j,l) (u.par v) := by simp [cross, elementary]

theorem cross_seq {x' y' z' : Shape F}
    (f : Hom x y) (g : Hom y z) (f' : Hom x' y') (g' : Hom y' z') :
    cross (seq f g) (seq f' g') = seq (cross f f') (cross g g') := by
  induction f using hom_induction <;> try simp [*]
  rename_i i j₁ u
  induction g using hom_induction <;> try simp [*]
  rename_i j₂ k v
  induction f' using hom_induction <;> try simp [*]
  rename_i i' j₁' u'
  induction g' using hom_induction <;> try simp [*]
  rename_i j₂' k' v'
  by_cases h : j₁ = j₂ <;> by_cases h' : j₁' = j₂' <;>
    subst_vars <;> simp [*, Move.par_trans]

@[simp] theorem cross_send
    (f : x.I → y.I) (u : ∀ i, Move (x i) (y (f i)))
    (g : z.I → w.I) (v : ∀ i, Move (z i) (w (g i))) :
    cross (send f u) (send g v) =
      send (x := x.box z) (y := y.box w) (fun i => (f i.1, g i.2)) (fun i => (u i.1).par (v i.2)) := by
  unfold send
  rw [map_sum cross, LinearMap.sum_apply]
  erw [Fintype.sum_prod_type]
  simp

@[simp] theorem cross_identity (x y : Shape F) :
    cross (identity x) (identity y) = identity (x.box y) := by
  change cross (send id (fun i => Move.refl (x i))) (send id (fun i => Move.refl (y i))) = _
  rw [cross_send]
  simp only [id_eq, Move.par_refl]
  rfl

/-! ## Inclusions

Selections of coordinates of a shape together with weight-preserving frame
gates. These realize reindexing, partition diagrams, and structural isomorphisms.
-/

structure Inc (x y : Shape F) where
  idx : x.I ↪ y.I
  mv (i : x.I) : Move (x i) (y (idx i))

namespace Inc

variable (e : Inc x y)

theorem congr {e e' : Inc x y} (h : ∀ i, e.idx i = e'.idx i)
    (g : ∀ i, (h i) ▸ e.mv i = e'.mv i) :
    e = e' := by
  obtain ⟨f,m⟩ := e
  obtain ⟨f',m'⟩ := e'
  have p : f = f' := Function.Embedding.ext h
  subst f'
  have q : m = m' := funext g
  cases q
  rfl

def id (x : Shape F) : Inc x x := ⟨.refl _, fun _ => Move.refl _⟩
def trans (f : Inc y z) : Inc x z :=
  ⟨e.idx.trans f.idx, fun i => (e.mv i).trans (f.mv _)⟩
def box (f : Inc z w) : Inc (x.box z) (y.box w) :=
  ⟨e.idx.prodMap f.idx, fun i => (e.mv i.1).par (f.mv i.2)⟩

@[simp] theorem id_idx (x : Shape F) (i) : (id x).idx i = i := rfl
@[simp] theorem trans_idx (f : Inc y z) (i) : (e.trans f).idx i = f.idx (e.idx i) := rfl
@[simp] theorem box_idx (f : Inc z w) (i) : (e.box f).idx i = (e.idx i.1, f.idx i.2) := rfl

def hom : Hom x y := send e.idx e.mv
def pr : Hom y x := recv e.idx (fun i => (e.mv i).symm)

@[simp] theorem hom_id (x : Shape F) : (id x).hom = identity _ := rfl
@[simp] theorem hom_trans (f : Inc y z) : (e.trans f).hom = seq e.hom f.hom := by
  rw [hom,hom,hom,send_seq]
  rfl
@[simp] theorem hom_box (f : Inc z w) : (e.box f).hom = cross e.hom f.hom := by
  rw [hom,hom,hom,cross_send]
  rfl

@[simp] theorem elementary_hom (i : z.I) (j : x.I) (u : Move (z i) (x j)) :
    seq (elementary i j u) e.hom = elementary i (e.idx j) (u.trans (e.mv j)) := by
  simp [hom]

@[simp] theorem elementary_pr (i : z.I) (j : x.I) (u : Move (z i) (y (e.idx j))) :
    seq (elementary i _ u) e.pr = elementary i j (u.trans (e.mv j).symm) := by
  rw [pr, recv, map_sum, Finset.sum_eq_single j]
  · simp
  · intro b _ h
    exact seq_elementary_ne _ _ (fun g => h (e.idx.injective g.symm)) ..
  · simp

theorem elementary_pr_miss (i : z.I) (j : y.I) (u : Move (z i) (y j))
    (h : ∀ t, j ≠ e.idx t) : seq (elementary i _ u) e.pr = 0 := by
  rw [pr, recv, map_sum]
  exact Finset.sum_eq_zero fun b _ => seq_elementary_ne _ _ (h b) ..

@[simp] theorem hom_pr : seq e.hom e.pr = identity x := by
  apply hom_ext
  intro i
  rw [← seq_assoc]
  simp

theorem pr_hom (h : Function.Surjective e.idx) : seq e.pr e.hom = identity y := by
  apply hom_ext
  intro i
  obtain ⟨j,rfl⟩ := h i
  rw [← seq_assoc]
  simp

theorem disjoint (f : Inc z y) (h : ∀ i j, e.idx i ≠ f.idx j) :
    seq e.hom f.pr = 0 := by
  apply hom_ext
  intro i
  rw [← seq_assoc,elementary_hom, f.elementary_pr_miss (h := h i)]
  simp

/-- Partition of unity over a partition into included subshapes. -/
theorem sum_pr_hom {ι : Type} [Fintype ι] {a : ι → Shape F} {y : Shape F}
    (e : ∀ i, Inc (a i) y) (hd : ∀ i j, i ≠ j → ∀ k l, (e i).idx k ≠ (e j).idx l)
    (hs : ∀ k, ∃ i j, (e i).idx j = k) :
    ∑ i, seq (e i).pr (e i).hom = identity y := by
  apply hom_ext
  intro k
  obtain ⟨i,j,rfl⟩ := hs k
  rw [map_sum, Finset.sum_eq_single i]
  · rw [← seq_assoc]
    simp
  · intro b _ h
    rw [← seq_assoc, elementary_pr_miss (h := hd _ _ (Ne.symm h) j)]
    simp
  · simp

def inl (x y : Shape F) : Inc x (x.sum y) :=
  ⟨.inl, fun i => Move.refl (x i)⟩
def inr (x y : Shape F) : Inc y (x.sum y) :=
  ⟨.inr, fun i => Move.refl (y i)⟩

theorem total (x y : Shape F) :
    seq (inl x y).pr (inl x y).hom + seq (inr x y).pr (inr x y).hom = identity _ := by
  apply hom_ext
  intro i
  rw [map_add, ← seq_assoc, ← seq_assoc]
  cases i with
  | inl j =>
      rw [show (Sum.inl j : (x.sum y).I) = (inl x y).idx j from rfl,
          (inr x y).elementary_pr_miss _ ((inl x y).idx j) (h := fun k h => by cases h)]
      rw [(inl x y).elementary_pr,(inl x y).elementary_hom]
      simp
  | inr j =>
      rw [show (Sum.inr j : (x.sum y).I) = (inr x y).idx j from rfl,
          (inl x y).elementary_pr_miss _ ((inr x y).idx j) (h := fun k h => by cases h)]
      rw [(inr x y).elementary_pr,(inr x y).elementary_hom]
      simp

end Inc
/-! ## Structural arrows -/

namespace Inc

def braid (x y : Shape F) : Inc (x.box y) (y.box x) where
  idx := (Equiv.prodComm x.I y.I).toEmbedding
  mv i := ⟨F.swap (x i.1).reg (y i.2).reg, mul_comm (x i.1).wt (y i.2).wt⟩

def assoc (x y z : Shape F) : Inc ((x.box y).box z) (x.box (y.box z)) where
  idx := (Equiv.prodAssoc x.I y.I z.I).toEmbedding
  mv i := ⟨F.assoc (x i.1.1).reg (y i.1.2).reg (z i.2).reg,
    mul_assoc (x i.1.1).wt (y i.1.2).wt (z i.2).wt⟩

def rightUnit (x : Shape F) : Inc (x.box (Shape.unit F)) x where
  idx := (Equiv.prodPUnit x.I).toEmbedding
  mv i := ⟨F.unitor (x i.1).reg, mul_one (x i.1).wt⟩

def leftUnit (x : Shape F) : Inc ((Shape.unit F).box x) x :=
  (braid _ _).trans (rightUnit x)

theorem braid_surj (x y : Shape F) : Function.Surjective (braid x y).idx :=
  fun i => ⟨(i.2,i.1), rfl⟩
theorem assoc_surj (x y z : Shape F) : Function.Surjective (assoc x y z).idx :=
  fun i => ⟨((i.1,i.2.1),i.2.2), rfl⟩
theorem rightUnit_surj (x : Shape F) : Function.Surjective (rightUnit x).idx :=
  fun i => ⟨(i,()), rfl⟩
theorem leftUnit_surj (x : Shape F) : Function.Surjective (leftUnit x).idx :=
  fun i => ⟨((),i), rfl⟩

theorem via_gate {e e' : Inc x y} (h : ∀ i, e.idx i = e'.idx i)
    (g : ∀ i, ((h i) ▸ (e.mv i).g : (x i).reg ⟶ᵍ (y (e'.idx i)).reg) = (e'.mv i).g) :
    e = e' := by
  obtain ⟨f,m⟩ := e
  obtain ⟨f',m'⟩ := e'
  have p : f = f' := Function.Embedding.ext h
  subst f'
  have q : m = m' := funext fun i => Move.ext _ _ (g i)
  cases q
  rfl

theorem braid_braid (x y : Shape F) :
    (braid x y).trans (braid y x) = id _ := by
  refine via_gate (fun _ => rfl) ?_
  intro i
  dsimp +instances [id, trans, Move.trans, Move.refl, braid, Shape.box, Atom.mul]
  apply F.faithful
  simp [Frame.forall_pack]

theorem pentagon (x y z w : Shape F) :
    (assoc (x.box y) z w).trans (assoc x y (z.box w)) =
    ((assoc x y z).box (id w)).trans ((assoc x (y.box z) w).trans ((id x).box (assoc y z w))) := by
  refine via_gate (fun _ => rfl) ?_
  intro i
  dsimp +instances only [id, trans, Move.trans, Move.refl, braid, assoc, rightUnit, leftUnit,
    Shape.box, Atom.mul, Shape.unit, one, array, Atom.unit, box, Move.par, Equiv.prodAssoc,
    Prod.map, Function.Embedding.refl, Equiv.prodPUnit, Equiv.prodComm, Prod.swap, Equiv.toEmbedding,
    Function.Embedding.trans, Function.Embedding.prodMap, Function.comp_apply, _root_.id_eq,
    DFunLike.coe, Function.instFunLikeEmbedding, EquivLike.toFunLike, Equiv.instEquivLike]
  apply F.faithful
  simp [Frame.forall_pack]

theorem triangle (x y : Shape F) :
    (assoc x (Shape.unit F) y).trans ((id x).box (leftUnit y)) =
      (rightUnit x).box (id y) := by
  refine via_gate (fun _ => rfl) ?_
  intro i
  dsimp +instances only [id, trans, Move.trans, Move.refl, braid, assoc, rightUnit, leftUnit,
    Shape.box, Atom.mul, Shape.unit, one, array, Atom.unit, box, Move.par, Equiv.prodAssoc,
    Prod.map, Function.Embedding.refl, Equiv.prodPUnit, Equiv.prodComm, Prod.swap, Equiv.toEmbedding,
    Function.Embedding.trans, Function.Embedding.prodMap, Function.comp_apply, _root_.id_eq,
    DFunLike.coe, Function.instFunLikeEmbedding, EquivLike.toFunLike, Equiv.instEquivLike]
  apply F.faithful
  simp [Frame.forall_pack]

theorem hexagon (x y z : Shape F) :
    (assoc x y z).trans ((braid x (y.box z)).trans (assoc y z x)) =
    ((braid x y).box (id z)).trans ((assoc y x z).trans ((id y).box (braid x z))) := by
  refine via_gate (fun _ => rfl) ?_
  intro i
  dsimp +instances only [id, trans, Move.trans, Move.refl, braid, assoc, rightUnit, leftUnit,
    Shape.box, Atom.mul, Shape.unit, one, array, Atom.unit, box, Move.par, Equiv.prodAssoc,
    Prod.map, Function.Embedding.refl, Equiv.prodPUnit, Equiv.prodComm, Prod.swap, Equiv.toEmbedding,
    Function.Embedding.trans, Function.Embedding.prodMap, Function.comp_apply, _root_.id_eq,
    DFunLike.coe, Function.instFunLikeEmbedding, EquivLike.toFunLike, Equiv.instEquivLike]
  apply F.faithful
  simp [Frame.forall_pack]


/-- Moving one elementary arrow across an invertible incidence. -/
theorem slide {e : Inc x y} {e' : Inc z w} (i : x.I) (j : z.I)
    (u : Move (x i) (z j)) (v : Move (y (e.idx i)) (w (e'.idx j)))
    (h : u.g ≫ᵍ (e'.mv j).g = (e.mv i).g ≫ᵍ v.g) :
    seq (elementary i j u) e'.hom = seq e.hom (elementary _ _ v) := by
  apply hom_ext; intro k
  rw [elementary_hom, ← seq_assoc _ e.hom, elementary_hom]
  by_cases hk : k = i
  · subst k
    have p : u.trans (e'.mv j) = (e.mv i).trans v := Move.ext _ _ h
    simp [p]
  · have ne : e.idx k ≠ e.idx i := fun h => hk (e.idx.injective h)
    simp [hk]

/- Naturality reduces to gate diagrams by bilinearity. -/

theorem braid_nat (f : Hom x y) (g : Hom z w) :
    seq (cross f g) (braid y w).hom = seq (braid x z).hom (cross g f) := by
  induction f using hom_induction <;> try (solve | simp [*])
  rename_i i j u
  induction g using hom_induction <;> try (solve | simp [*])
  rename_i k l v
  rw [cross_elementary, cross_elementary]
  refine slide (e := braid x z) (e' := braid y w) (i,k) (j,l) _ (v.par u) ?_
  change (u.g ⊠ᵍ v.g) ≫ᵍ F.swap _ _ = F.swap _ _ ≫ᵍ v.g ⊠ᵍ u.g
  apply F.faithful; simp [Frame.forall_pack]

theorem assoc_nat {v t : Shape F} (f : Hom x y) (g : Hom z w) (h : Hom v t) :
    seq (cross (cross f g) h) (assoc y w t).hom = seq (assoc x z v).hom (cross f (cross g h)) := by
  induction f using hom_induction <;> try (solve | simp [*])
  rename_i i j u
  induction g using hom_induction <;> try (solve | simp [*])
  rename_i k l u'
  induction h using hom_induction <;> try (solve | simp [*, -cross_elementary])
  rename_i m n u''
  rw [cross_elementary, cross_elementary, cross_elementary, cross_elementary]
  refine slide (e := assoc x z v) (e' := assoc y w t) ((i,k),m) ((j,l),n) _ (u.par (u'.par u'')) ?_
  change ((u.g ⊠ᵍ u'.g) ⊠ᵍ u''.g) ≫ᵍ F.assoc _ _ _ =
    F.assoc _ _ _ ≫ᵍ u.g ⊠ᵍ u'.g ⊠ᵍ u''.g
  apply F.faithful; simp [Frame.forall_pack]

theorem right_natural (f : Hom x y) :
    seq (cross f (identity (Shape.unit F))) (rightUnit y).hom = seq (rightUnit x).hom f := by
  induction f using hom_induction <;> try simp [*]
  rename_i i j u
  have h : identity (Shape.unit F) =
      elementary (x := Shape.unit F) (y := Shape.unit F) () () (Move.refl _) := by
    unfold identity
    rw [Finset.sum_eq_single (show (Shape.unit F).I from ())]
    · intro _ _ h
      exact False.elim (h rfl)
    · simp
  rw [h, cross_elementary]
  refine slide (e := rightUnit x) (e' := rightUnit y) (i,()) (j,()) _ u ?_
  change (u.g ⊠ᵍ F.id _) ≫ᵍ F.unitor _ = F.unitor _ ≫ᵍ u.g
  apply F.faithful; simp [Frame.forall_pack]

theorem left_natural (f : Hom x y) :
    seq (cross (identity (Shape.unit F)) f) (leftUnit y).hom = seq (leftUnit x).hom f := by
  rw [leftUnit, leftUnit, hom_trans, hom_trans, ← seq_assoc, braid_nat, seq_assoc,
    right_natural, seq_assoc]

end Inc
end Shape
end OAI.NumberTheory.BSD.C02.Mosaic
