module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-! Faces, degeneracies, products. -/

open scoped unitInterval

variable {X Y Z : Type} {m n : ℕ}

namespace Box

def ins (i : Fin (n+1)) (t : I) (x : Box n) : Box (n+1) :=
  Fin.insertNth i t x

def del (i : Fin (n+1)) (x : Box (n+1)) : Box n := x ∘ i.succAbove

variable (i : Fin (n+1)) (t : I) (x : Box n)

@[simp] theorem ins_same : x.ins i t i = t := Fin.insertNth_apply_same ..
@[simp] theorem ins_succAbove (j) : x.ins i t (i.succAbove j) = x j :=
  Fin.insertNth_apply_succAbove ..

@[simp] theorem del_ins : (x.ins i t).del i = x := funext (ins_succAbove i t x)

theorem ins_zero : x.ins 0 t = x.cons t := Fin.insertNth_zero' ..

theorem ins_cons (s : I) : (x.cons s).ins i.succ t = (x.ins i t).cons s :=
  Fin.insertNth_succ_cons ..

theorem ins_succ (y : Box (n+1)) : y.ins i.succ t = (y.tail.ins i t).cons (y 0) := by
  rw [← ins_cons, cons_tail]

end Box

theorem Blends.ins (i : Fin (n+1)) (t : I) : Blends (Box.ins i t) := by
  intro j
  induction j using Fin.succAboveCases i
  · simpa using Blend.const (n := n) t
  · rename_i j
    simpa using Blend.proj j

theorem Blends.del (i : Fin (n+1)) : Blends (Box.del i) := fun _ => .proj _

theorem skips_del (i : Fin (n+1)) : Skips (Box.del i) i :=
  fun _ _ h => funext fun _ => h _ (Fin.succAbove_ne _ _)

theorem Skips.ins_del {i : Fin (n+1)} {c : Box (n+1) → X} (hc : Skips c i)
    (x) (t) : c ((Box.del i x).ins i t) = c x := by
  apply hc
  intro j
  induction j using Fin.succAboveCases i <;> simp [Box.del]

namespace Box

/- First and second blocks. Note reversed addition order (to recurse on first block). -/

def firstIndex (m : ℕ) (i : Fin n) : Fin (m+n) :=
  ⟨i, by omega⟩

def secondIndex (n : ℕ) (i : Fin m) : Fin (m+n) :=
  ⟨n + i, by omega⟩

def first (x : Box (m+n)) : Box n := x ∘ firstIndex m

def second (x : Box (m+n)) : Box m := x ∘ secondIndex n

theorem firstIndex_inj (m : ℕ) : Function.Injective (@firstIndex n m) := by
  intro i j e; simp [firstIndex] at e; exact Fin.ext e

theorem secondIndex_inj (n : ℕ) : Function.Injective (@secondIndex m n) := by
  intro i j e; simp [secondIndex] at e; exact Fin.ext e

theorem first_ne_second (i : Fin n) (j : Fin m) : firstIndex m i ≠ secondIndex n j := by
  simp [firstIndex, secondIndex]; omega

theorem first_tail (x : Box (m+(n+1))) :
    x.tail.first = x.first.tail := rfl

theorem second_tail (x : Box (m+(n+1))) :
    x.tail.second = x.second := by
  funext i
  change x (secondIndex n i).succ = x (secondIndex (n+1) i)
  congr 1
  apply Fin.ext
  simp [secondIndex, Nat.add_right_comm]

theorem second_zero (x : Box (m+0)) : x.second = x := by
  funext i
  simp [second, secondIndex]

end Box

theorem Blends.first : Blends (@Box.first m n) := fun _ => .proj _
theorem Blends.second : Blends (@Box.second m n) := fun _ => .proj _

/-- Product cube: concatenate coordinates; dimension m+n in that order
for definitional convenience, but the coordinate order is n then m. -/
def cubProd (c : Box n → X) (b : Box m → Y) (x : Box (m+n)) : X × Y :=
  (c x.first, b x.second)

theorem continuous_cubProd [TopologicalSpace X] [TopologicalSpace Y]
    {c : Box n → X} {b : Box m → Y} (hc : Continuous c) (hb : Continuous b) :
    Continuous (cubProd c b) :=
  (hc.comp Blends.first.continuous).prodMk (hb.comp Blends.second.continuous)

theorem Degen.cubProd_left {c : Box n → X} (hc : Degen c) (b : Box m → Y) :
    Degen (cubProd c b) := by
  obtain ⟨i,h⟩ := hc
  refine ⟨Box.firstIndex m i, fun x y e => Prod.ext ?_ ?_⟩
  · exact h x.first y.first fun j hj => e _ ((Box.firstIndex_inj _).ne hj)
  · exact congrArg b (funext fun _ => e _ (Box.first_ne_second _ _).symm)

theorem Degen.cubProd_right {b : Box m → Y} (hb : Degen b) (c : Box n → X) :
    Degen (cubProd c b) := by
  obtain ⟨i,h⟩ := hb
  refine ⟨Box.secondIndex n i, fun x y e => Prod.ext ?_ ?_⟩
  · exact congrArg c (funext fun _ => e _ (Box.first_ne_second _ _))
  · exact h x.second y.second fun j hj => e _ ((Box.secondIndex_inj _).ne hj)

namespace Shape

variable {S : Shape X} {T : Shape Y} {U : Shape Z} {f : X → Y} {g : Y → Z}

namespace Cube

def face (c : S.Cube (n+1)) (i : Fin (n+1)) (t : I) : S.Cube n :=
  c.pre (.ins i t)

@[simp] theorem fn_face (c : S.Cube (n+1)) (i) (t) :
    (c.face i t).fn = c ∘ Box.ins i t := rfl

theorem face_zero_prism (c : S.path.Cube n) (t : I) :
    c.prism.face 0 t = c.map (.eval t) := by ext; simp [Box.ins_zero]

theorem face_succ_prism (c : S.path.Cube (n+1)) (i : Fin (n+1)) (t : I) :
    c.prism.face i.succ t = (c.face i t).prism := by ext; simp [Box.ins_succ]

theorem del_face {c : S.Cube (n+1)} {i} (hc : Skips c i) (t) :
    (c.face i t).pre (.del i) = c :=
  ext fun x => hc.ins_del x t

end Cube

def prod (S : Shape X) (T : Shape Y) : Shape (X × Y) where
  good c := S.good (Prod.fst ∘ c) ∧ T.good (Prod.snd ∘ c)
  pre hc _ _ hp := ⟨S.pre hc.1 hp, T.pre hc.2 hp⟩

theorem Map.fst : (S.prod T).Map S Prod.fst := fun _ _ hc => hc.1

theorem Map.snd : (S.prod T).Map T Prod.snd := fun _ _ hc => hc.2

theorem Map.prodMk {k : X → Z} (hf : S.Map T f) (hk : S.Map U k) :
    S.Map (T.prod U) (fun x => (f x, k x)) :=
  fun _ _ hc => ⟨hf hc, hk hc⟩

theorem Map.prodMap {W : Type} {V : Shape W} {k : Z → W}
    (hf : S.Map T f) (hk : U.Map V k) :
    (S.prod U).Map (T.prod V) (Prod.map f k) :=
  (hf.comp .fst).prodMk (hk.comp .snd)

theorem Map.pathLeft :
    (S.path.prod T).Map (S.prod T).path (fun x t => (x.1 t, x.2)) :=
  fun _ _ hc => ⟨hc.1, T.pre hc.2 .tail⟩

theorem Map.pathRight :
    (S.prod T.path).Map (S.prod T).path (fun x t => (x.1, x.2 t)) :=
  fun _ _ hc => ⟨S.pre hc.1 .tail, hc.2⟩

theorem Map.prodToSpace [TopologicalSpace X] [TopologicalSpace Y] :
    ((space X).prod (space Y)).Map (space (X × Y)) id :=
  fun _ _ hc => Continuous.prodMk hc.1 hc.2

theorem Map.spaceToProd [TopologicalSpace X] [TopologicalSpace Y] :
    (space (X × Y)).Map ((space X).prod (space Y)) id :=
  (space_map continuous_fst).prodMk (space_map continuous_snd)

namespace Cube

/-- With a 0-cube we can map any shape constantly. -/
theorem constMap (c : S.Cube n) (x : Box n) :
    T.Map S (fun _ => c x) :=
  fun _ _ _ => S.pre c.good (.const x)

theorem pairRight (c : S.Cube 0) :
    T.Map (S.prod T) (fun y => (c 0, y)) :=
  (c.constMap 0).prodMk .id

theorem pairLeft (b : T.Cube 0) :
    S.Map (S.prod T) (fun x => (x, b 0)) :=
  Map.id.prodMk (b.constMap 0)

def cross (c : S.Cube n) (b : T.Cube m) : (S.prod T).Cube (m+n) :=
  ⟨cubProd c b, S.pre c.good .first, T.pre b.good .second⟩

@[simp] theorem fn_cross (c : S.Cube n) (b : T.Cube m) :
    (c.cross b).fn = cubProd c b := rfl

theorem prism_cross (c : S.path.Cube n) (b : T.Cube m) :
    c.prism.cross b = ((c.cross b).map .pathLeft).prism := by
  apply ext
  intro x
  simp [cubProd, Box.first_tail, Box.second_tail]
  rfl

theorem zero_cross (c : S.Cube 0) (b : T.Cube m) :
    c.cross b = b.map c.pairRight := by
  apply ext
  intro x
  simp [cubProd, Box.second_zero, Subsingleton.elim x.first 0]

end Cube

end Shape

/-! Geometry of regular subdivision into N+1 parts per coordinate. -/

namespace Grid

variable {N : ℕ}

def mark (i : Fin ((N+1)+1)) : I :=
  ⟨(i.val : ℝ)/(N+1), by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      exact_mod_cast Nat.lt_succ_iff.mp i.isLt⟩

theorem mark_zero : mark (N := N) 0 = 0 := by ext; simp [mark]
theorem mark_last : mark (Fin.last (N+1)) = 1 := by
  ext; simp [mark, show (N:ℝ)+1 ≠ 0 by positivity]

def edge (i : Fin (N+1)) : I → I :=
  Set.Icc.convexComb (mark i.castSucc) (mark i.succ)

theorem edge_zero (i : Fin (N+1)) : edge i 0 = mark i.castSucc :=
  Set.Icc.convexComb_zero ..

theorem edge_one (i : Fin (N+1)) : edge i 1 = mark i.succ :=
  Set.Icc.convexComb_one ..

theorem coe_edge (i : Fin (N+1)) (t : I) :
    (edge i t : ℝ) = (i.val + (t : ℝ))/(N+1) := by
  simp [edge, mark]
  ring

theorem blend_edge_proj (i : Fin (N+1)) (j : Fin n) :
    Blend (fun x => edge i (x j)) :=
  .comb (.const _) (.const _) (.proj j)

def tile (i : Fin n → Fin (N+1)) (x : Box n) : Box n :=
  fun j => edge (i j) (x j)

theorem blends_tile (i : Fin n → Fin (N+1)) : Blends (tile i) :=
  fun _ => blend_edge_proj _ _

theorem degen_tile {c : Box n → X} (hc : Degen c) (i : Fin n → Fin (N+1)) :
    Degen (c ∘ tile i) :=
  let ⟨j,h⟩ := hc
  ⟨j, fun _ _ e => h _ _ fun k hk => congrArg (edge (i k)) (e k hk)⟩

theorem dist_tile (i : Fin n → Fin (N+1)) (x : Box n) :
    dist (tile i x) (tile i 0) ≤ 1/((N:ℝ)+1) := by
  refine (dist_pi_le_iff (by positivity)).mpr fun j => ?_
  simp only [tile, Pi.zero_apply, Subtype.dist_eq, Real.dist_eq, coe_edge]
  rw [← sub_div, abs_div]
  simpa [abs_of_nonneg (unitInterval.nonneg (x j)),
    abs_of_pos (show 0 < (N:ℝ)+1 by positivity)] using
    div_le_div_of_nonneg_right (unitInterval.le_one (x j)) (show 0 ≤ (N:ℝ)+1 by positivity)

open Filter in
theorem eventually_small {ι : Type} {U : ι → Set (Box n)} (ho : ∀ i, IsOpen (U i))
    (hc : Set.univ ⊆ ⋃ i, U i) :
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin n → Fin (N+1), ∃ j, Set.range (tile i) ⊆ U j := by
  obtain ⟨δ,hδ,h⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho hc
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  filter_upwards [eventually_ge_atTop N] with M hM i
  obtain ⟨j,hj⟩ := h (tile i 0) trivial
  refine ⟨j, ?_⟩
  rintro _ ⟨x,rfl⟩
  refine hj (Metric.mem_ball.mpr ((dist_tile i x).trans_lt (lt_of_le_of_lt ?_ hN)))
  gcongr

variable {S : Shape X}

theorem edge_path (i : Fin (N+1)) :
    S.path.Map S.path (fun f => f ∘ edge i) := by
  intro n c hc
  change S.good (fun x : Box (n+1) => c x.tail (edge i (x 0)))
  simpa [Function.comp_def] using S.pre hc
    ((Blends.tail (n := n)).cons (blend_edge_proj i 0))

theorem prism_tile (c : S.path.Cube n) (i : Fin (N+1)) (j : Fin n → Fin (N+1)) :
    c.prism.pre (blends_tile (Fin.cons i j)) =
      ((c.pre (blends_tile j)).map (edge_path i)).prism := by
  ext x
  have e : (tile (Fin.cons i j) x).tail = tile j x.tail := by
    funext k
    simp [Box.tail, Fin.tail, tile]
  simp [e]
  simp [tile]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Grid
