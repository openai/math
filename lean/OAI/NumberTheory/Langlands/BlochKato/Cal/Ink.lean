module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Spun
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Fringe
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Reach

/-!
# Paying for a whole lower shear

The correction part of a long leg move will have an auxiliary
stack as source. We build that stack successively by taking sums;
flanking auxiliary sources preserves payment.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open _root_.Filter EN Grant port

section
variable {X m n : Type} [CommRing X] [Fintype m]

/-- Word ribbon linear map. -/
def flow (A : Matrix n m X) : Ribbon X m →+ Ribbon X n where
  toFun := A.mulVec
  map_zero' := Matrix.mulVec_zero _
  map_add' := Matrix.mulVec_add _

variable [Fintype n]

lemma across (m n : Type) : Apart (.inl : m ↪ m ⊕ n) .inr := fun _ _ => by simp

lemma stitch_across [Finite X] (A : Matrix n m X) :
    stitch (across m n) (flow A) = (Strip.shear A).toEquiv := by
  apply Equiv.ext
  intro x
  rw [stitch_apply]
  apply funext
  rintro (i|i)
  · rw [Pi.add_apply,ins_off, add_zero]; rfl
    intro j; simp
  · rw [Pi.add_apply]
    exact congrArg _ (ins_at (.inr : n ↪ m ⊕ n) (flow A (see .inl x)) i)

variable {z : Type} [Fintype z]

omit [Fintype n] in
lemma flow_flank (A : Matrix n m X) (B : Matrix n z X) (x : Ribbon X m) (y : Ribbon X z) :
    flow (flank A B) (catRub (x,y)) = flow A x + flow B y := by
  funext i
  exact Fintype.sum_sum_type _

variable [Finite X] {G : Geo finiteKit} (d : Fog G)

/-- Word cost for a matrix pair as independent feed. -/
abbrev Fog.ink (x : Node G (Pairline X m)) (y : Node G (Pairline X n))
    (A B : Matrix n m X) := d.feed x y (duo (flow A) (flow B))

variable (x : Node G (Pairline X m)) (y : Node G (Pairline X n))
    (A B : Matrix n m X)

lemma Fog.ink_stitch :
    d.shakes (sendBy catPair (tandem x y))
      ((stitch (across m n) (flow A)).prodCongr (stitch (across m n) (flow B))) =
        d.ink x y A B := by
  rw [stitch_across, stitch_across]
  apply Fog.trip_sq
  intro a
  rfl

lemma Fog.ink_neg : d.ink x y (-A) (-B) = d.ink x y A B := by
  unfold ink
  rw [←feed_neg d x y (duo (flow A) (flow B))]
  refine congrArg _ (funext fun a => Prod.ext ?_ ?_) <;> exact Matrix.neg_mulVec ..

lemma Fog.ink_zero : d.ink x y 0 0 = 0 := by
  have e : lowerWire (duo (flow (0 : Matrix n m X)) (flow (0 : Matrix n m X))) =
      Equiv.refl (Pairline X m × Pairline X n) := by
    apply Equiv.ext
    intro a
    refine Prod.ext rfl (add_eq_left.mpr (Prod.ext ?_ ?_)) <;> exact Matrix.zero_mulVec _
  unfold ink feed shakes trip
  rw [e,send_refl,self]

lemma Fog.ink_flank (v : Node G (Pairline X z)) (C D : Matrix n z X) :
    d.ink (sendBy catPair (tandem x v)) y (flank A C) (flank B D) ≤
      d.ink x y A B + d.ink v y C D := by
  let f := fun a : Pairline X m × Pairline X z => duo (flow A) (flow B) a.1
  let g := fun a : Pairline X m × Pairline X z => duo (flow C) (flow D) a.2
  have e : d.ink (sendBy catPair (tandem x v)) y (flank A C) (flank B D) =
      d.feed (tandem x v) y (fun a => f a + g a) := by
    unfold ink
    nth_rw 1 [←send_refl y]
    apply Fog.feed_transport
    intro a b
    exact congrArg (b + ·) (Prod.ext (flow_flank A C _ _) (flow_flank B D _ _))
  exact (e.trans_le (d.feed_add _ _ f g)).trans_eq
    (congrArg₂ (· + ·) (d.feed_fst ..) (d.feed_snd ..))

end

namespace Cloth
variable {R J : Type} {n : R → ℕ} [∀ r, NeZero (n r)]
    {W : ℕ → Type} [∀ k, Finite (W k)] [∀ k, CommRing (W k)] {g : Ground}
    {c : Cloth g (Tag.shape (J := J) n) W}
    {m u z : Type} [Fintype m] [Fintype u] [Fintype z]
    {Ω : Type} {p : Run Ω}
    {d w : Fogs g p} {b : Grant p}

/-- Chorus of the fringe. -/
abbrev pot (c : Cloth g (Tag.shape (J := J) n) W)
    (S : Stack (Marker.shape (J := J) n) m) :=
  c.stack S.fringe

local notation "Row" => Stack (Marker.shape (J := J) n)

lemma pot_sum (S : Row m) (T : Row u) (k : ℕ) :
    c.pot (S.sum T) k = sendBy catPair (tandem (c.pot S k) (c.pot T k)) := by
  change chorus _ (S.sum T).toTag = _
  rw [Stack.toTag_sum,chorus_sum]; rfl

lemma pot_single (a : Marker R J) (k : ℕ) : c.pot (.single _ a) k = c.note (.showM a) k := by
  have e : (Stack.single (Marker.shape n) a).toTag = .single (Tag.shape n) (.showM a) := by
    apply Stack.eq_of_subset
    rintro _ ⟨_,rfl,rfl⟩; rfl
  change chorus _ (Stack.single (Marker.shape n) a).toTag = _
  rw [e,chorus_single]

/-- Payment for an entire stack feed. -/
def Inks (c : Cloth g (Tag.shape (J := J) n) W) (d : Fogs g p) (b : Grant p)
    (S : Row m) (T : Row u) (A B : ∀ i, Matrix u m (W (p.k i))) :=
  b.Pays fun i => (d i).ink (c.pot S _) (c.pot T _) (A i) (B i)

variable {S : Stack (Marker.shape (J := J) n) m} {T : Stack (Marker.shape (J := J) n) u}
    {A B : ∀ i, Matrix u m (W (p.k i))}

lemma Inks.less {q : Grant p} (h : c.Inks d b S T A B) (h' : b ≤ q) :
    c.Inks d q S T A B := h' h

lemma Inks.clear (h : c.Inks (clear g p) b S T A B) : c.Inks d b S T A B :=
  Pays.pay h (.of_forall fun _ => Fog.le ..)

lemma Inks.zero : c.Inks d b S T (fun _ => 0) (fun _ => 0) := by
  unfold Inks
  simp only [Fog.ink_zero]
  exact .zero

lemma Inks.neg (h : c.Inks d b S T A B) : c.Inks d b S T (fun i => -A i) (fun i => -B i) := by
  unfold Inks
  simp only [Fog.ink_neg]
  exact h

lemma Inks.flank {U : Row z} {C D : ∀ i, Matrix u z (W (p.k i))}
    (h : c.Inks d b S T A B) (h' : c.Inks d b U T C D) :
    c.Inks d b (S.sum U) T (fun i => flank (A i) (C i)) (fun i => flank (B i) (D i)) := by
  apply (Pays.add h h').pay
  apply Eventually.of_forall
  intro i
  rw [pot_sum]
  exact Fog.ink_flank ..

lemma Law.spun_fringe [DecidableEq m] [DecidableEq u] (H : c.Law)
    (s : Scene d w) (hb : tiny p ≤ b) (h : c.Inks d b S T A B) :
    Spun c (S.sum T).fringe w b (fun i => (Strip.shear (A i)).toEquiv)
      (fun i => (Strip.shear (B i)).toEquiv) := by
  simp only [← stitch_across]
  apply H.core s hb (L := (S.sum T).fringe) (across m u)
    (fun i => flow (A i)) (fun i => flow (B i))
  apply Pays.pay h
  apply Eventually.of_forall
  intro i
  change (d i).shakes (c.pot (S.sum T) _) _ ≤ _
  rw [pot_sum,Fog.ink_stitch]
end Cloth

end OAI.NumberTheory.Langlands.BlochKato.Cal
