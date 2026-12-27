module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Flow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Tag

/-!
# Separating zero and one windings

Here we split a map into its non-increasing and strictly increasing
parts with respect to the phase bins. Charge one unit to all blocks
of the latter. For paths known to have short positive delay this is
the same as charging for the entire path.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft

open CategoryTheory Limits

open P5.Delta

variable {ι : Type} {k : Schedule ι}
  {C : Type*} [Category* C] [Preadditive C] {X Y Z : C}

variable (m : Mark k X) (n : Mark k Y)

def lull (f : X ⟶ Y) : X ⟶ Y :=
  ∑ x, ∑ y, if y ≤ x then block m n f x y else 0

lemma block_lull (f : X ⟶ Y) (x y) :
    block m n (lull m n f) x y = if y ≤ x then block m n f x y else 0 := by
  have h (x y : k.Bin) : block m n (if y ≤ x then f else 0) x y =
      if y ≤ x then block m n f x y else 0 := by split <;> simp [block_zero]
  simpa only [lull, h] using
    assemble_block m n (fun x y => if y ≤ x then f else 0) x y

lemma block_sub (f g : X ⟶ Y) (x y) :
    block m n (f-g) x y = block m n f x y - block m n g x y := by simp [block]

lemma lull_sub (f g : X ⟶ Y) :
    lull m n (f-g) = lull m n f - lull m n g :=
  block_ext m n fun x y => by
    simp only [block_sub, block_lull]
    split <;> simp

lemma map_lull {D : Type*} [Category* D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (f : X ⟶ Y) :
    F.map (lull m n f) = lull (m.map F) (n.map F) (F.map f) :=
  block_ext (m.map F) (n.map F) fun x y => by
    rw [block_map, block_lull, block_lull, block_map]
    split
    · rfl
    · rw [F.map_zero]

variable (u : Wheel C)

/-- Charging a unit for every wrap. -/
def curl (f : X ⟶ Y) : X ⟶ Y :=
  lull m n f + (f - lull m n f) ≫ (u.atX Y).rot 1

lemma block_rot (f : X ⟶ Y) (x y j) :
    block m n (f ≫ (u.atX Y).rot j) x y = block m n f x y ≫ (u.atX Y).rot j := by
  simp only [block, Category.assoc, u.natural]

lemma block_curl (f : X ⟶ Y) (x y) :
    block m n (curl m n u f) x y =
      block m n f x y ≫ (u.atX Y).rot (if y ≤ x then 0 else 1) := by
  rw [curl, block_add, block_rot, block_sub, block_lull]
  split <;> simp

lemma curl_sub (f g : X ⟶ Y) :
    curl m n u (f-g) = curl m n u f - curl m n u g :=
  block_ext m n fun x y => by simp only [block_sub, block_curl, Preadditive.sub_comp]

section
variable {m n} {f : X ⟶ Y}

lemma Twine.lulls (h : Twine m n f) : lull m n f = f :=
  block_ext m n fun x y => by
    rw [block_lull]
    split
    · rfl
    · rename_i e
      rw [h.off (ne_of_lt (not_le.mp e))]

lemma Twine.curls (h : Twine m n f) : curl m n u f = f := by
  simp [curl, h.lulls]

variable {X' Y' : C} {m' : Mark k X'} {n' : Mark k Y'}
  {f' : X' ⟶ Y'} {p : X ⟶ X'} {q : Y ⟶ Y'}

lemma block_square (a : Twine m m' p) (b : Twine n n' q)
    (e : p ≫ f' = f ≫ q) (x y) :
    p ≫ block m' n' f' x y = block m n f x y ≫ q := by
  rw [block, block, ← a.comm_assoc, ← Category.assoc p, e]
  simp only [Category.assoc, b.comm]

lemma curl_square (a : Twine m m' p) (b : Twine n n' q)
    (e : p ≫ f' = f ≫ q) :
    p ≫ curl m' n' u f' = curl m n u f ≫ q := by
  rw [← sum_block m' n' (curl m' n' u f'), ← sum_block m n (curl m n u f)]
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, block_curl]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← Category.assoc, block_square a b e, Category.assoc, Category.assoc, u.natural]

variable {u} {a b : ℝ} {g : X ⟶ Y}

lemma Flow.curls (h : Flow m n u a b f g) (ha : 0 < a) (hb : b < k.l) :
    curl m n u f = g := by
  refine block_ext m n fun x y => ?_
  rw [block_curl]
  rcases h x y with ⟨p,q⟩|⟨i,d,e⟩
  · rw [p,q,zero_comp]
  rw [e]
  rcases delay_short (ha.trans_le d.1) (d.2.trans_lt hb) with ⟨rfl,t⟩|⟨rfl,t⟩
  · rw [_root_.ite_eq_left t.le]
  · rw [_root_.ite_eq_right (not_le.mpr t)]

lemma Cross.off (h : Cross m n a b f) (ha : 0 < a) (hb : b < k.l) (x) :
    block m n f x x = 0 := by
  by_contra e
  obtain ⟨i,d⟩ := h x x e
  rcases delay_short (ha.trans_le d.1) (d.2.trans_lt hb) with h|h <;> exact lt_irrefl _ h.2

end

abbrev width (k : Schedule ι) := ⌊1000 * k.l⌋₊ + 1

lemma lull_nil (f : X ⟶ X) (h : ∀ x, block m m f x x = 0) :
    (show End X from lull m m f) ^ width k = 0 := by
  have step (i : ℕ) (x y : k.Bin) (hx : x.val < i) :
      block m m ((show End X from lull m m f)^i) x y = 0 := by
    induction i generalizing x with
    | zero => omega
    | succ i ih =>
      rw [pow_succ]
      change block m m (lull m m f ≫ _) x y = _
      rw [block_comp m m]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [block_lull]
      split
      · rename_i hzx
        obtain rfl | g := hzx.eq_or_lt
        · rw [h, zero_comp]
        rw [ih z ((show z.val < x.val from g).trans_le (Nat.lt_succ_iff.mp hx)), comp_zero]
      · rw [zero_comp]
  exact block_ext m m fun x y => (step _ x y x.isLt).trans (block_zero ..).symm

/-! ## On paired lanes -/

open P3.Paired

variable {R : ℤ → C}

namespace Shuttle

variable (p q : ∀ i, R i ⟶ R i)

def sand (d : Blocks R) : Blocks R :=
  .of fun t i => p i ≫ d.get t i ≫ q (t.dst i)

def double (s : Sums R) (i : ℤ) :=
  (s i).map (s i) (p (i-1)) (p i)

lemma sand_block (d : Blocks R) {i j j' k : ℤ} (h : i+1=j) (e : j=j') (g : j+1=k)
    (s : BinSum (R i) (R j)) (t : BinSum (R j') (R k)) :
    (sand p q d).block' h e g s t =
      s.map s (p i) (p j) ≫ d.block' h e g s t ≫ t.map t (q j') (q k) := by
  subst j' k j
  rw [Blocks.block'_rfl, Blocks.block'_rfl, Blocks.block, Blocks.block,
    BinSum.mat_map, BinSum.map_mat]
  rfl

lemma sand_d (d : Blocks R) (s : Sums R) (i) :
    (sand p q d).d s i =
      double p s i ≫ d.d s i ≫ double q s (i+1) :=
  sand_block ..

def access (t : Tag) (i) : Blocks R →+ (R i ⟶ R (t.dst i)) where
  toFun d := d.get t i
  map_zero' := Blocks.zero_get ..
  map_add' _ _ := Blocks.add_get ..

def out (s : Sums R) (i) : Blocks R →+ ((s i).pt ⟶ (s (i+1)).pt) where
  toFun d := d.d s i
  map_zero' := Blocks.zero_d ..
  map_add' _ _ := Blocks.add_d ..

end Shuttle
open Shuttle

variable (r : ∀ i, Mark k (R i))

abbrev strand (x : k.Bin) (i) := (r i).cut x

abbrev pattern (s : Sums R) (i x) := double (strand r x) s i

/-- Zero-winding part on each block. -/
def lullPair (d : Blocks R) : Blocks R :=
  ∑ x, ∑ y, if y ≤ x then sand (strand r x) (strand r y) d else 0

lemma lullPair_get (d : Blocks R) (t : Tag) (i) :
    (lullPair r d).get t i = lull (r i) (r (t.dst i)) (d.get t i) := by
  change access t i (lullPair r d) = _
  simp only [lullPair, lull, map_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split
  · exact Blocks.of_apply ..
  · exact map_zero _

lemma lullPair_d (d : Blocks R) (s : Sums R) (i) :
    (lullPair r d).d s i = ∑ x, ∑ y, if y ≤ x then
      pattern r s i x ≫ d.d s i ≫ pattern r s (i+1) y else 0 := by
  change out s i (lullPair r d) = _
  simp only [lullPair, map_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split
  · exact sand_d ..
  · exact map_zero _

def roll (d : Blocks R) :=
  sand (fun _ => 𝟙 _) (fun _ => (u.atX _).rot 1) d

omit [Preadditive C] in
lemma roll_get (d : Blocks R) (t : Tag) (i) :
    (roll u d).get t i = d.get t i ≫ (u.atX _).rot 1 := by
  rw [roll, sand, Blocks.of_apply, Category.id_comp]

lemma roll_d (d : Blocks R) (s : Sums R) (i) :
    (roll u d).d s i = d.d s i ≫ (u.atX _).rot 1 := by
  have h (j) : double (fun _ => (u.atX _).rot 1) s j = (u.atX _).rot 1 := by
    unfold double
    apply (s j).hom_ext
    · rw [BinSum.map_fst, u.natural]
    · rw [BinSum.map_snd, u.natural]
  rw [roll, sand_d, h, double, BinSum.map_id, Category.id_comp]

variable {D : Type*} [Category* D] [Preadditive D]
  (d : Blocks R) (T : C ⥤ D) [T.Additive] (v : Wheel D)

/-- Curl through a realization. -/
def spin : Blocks (fun i => T.obj (R i)) :=
  (lullPair r d).map T + roll v ((d - lullPair r d).map T)

lemma spin_get (t : Tag) (i) :
    (spin r d T v).get t i =
      curl ((r i).map T) ((r (t.dst i)).map T) v ((d.map T).get t i) := by
  simp only [spin, Blocks.add_get, roll_get, Blocks.map_get, Blocks.sub_get,
    T.map_sub, lullPair_get, map_lull, curl]

lemma spin_d (s : Sums R) (i) :
    (spin r d T v).d (fun j => (s j).image T) i =
      T.map ((lullPair r d).d s i) + T.map ((d - lullPair r d).d s i) ≫ (v.atX _).rot 1 := by
  rw [spin, Blocks.add_d, roll_d, Blocks.map_d, Blocks.map_d]
  rfl

lemma lullPair_nil (i) (h : ∀ x, block (r i) (r i) (d.p i - 𝟙 _) x x = 0) :
    ((lullPair r d).p i - 𝟙 _ : End (R i)) ^ width k = 0 := by
  have z := lull_nil (r i) _ h
  have e : (lullPair r d).p i = lull (r i) (r i) (d.p i) := lullPair_get r d .p i
  rw [lull_sub, (Twine.id _).lulls, ← e] at z
  exact z

/-- Trivial unit, for reading static support information from flow. -/
def idle (C : Type*) [Category* C] : Wheel C where
  atX X := { rot := fun _ => 𝟙 X, rot_zero := rfl, rot_add := by intros; simp }
  natural := by intros; simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft
