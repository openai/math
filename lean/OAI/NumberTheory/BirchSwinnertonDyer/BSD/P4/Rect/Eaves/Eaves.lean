module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.ProtoQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.HdrLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.JetPack

/-!

# Reading the prototype at finite fibers: convolution

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Eaves
open _root_.CategoryTheory CategoryTheory Log Stem
open scoped Pool

variable {C : Context} {S : Stem C} {P : Pool C} {s : Set ℝ} {p : Nat.Primes}

abbrev arena (C : Context) (p : Nat.Primes) (s : Set ℝ) :=
  (C.R.paletteFPlus p).live (C.model.spread s)

lemma push {A B : Raw C.R.AQ} {f : A ⟶ B} (hf : f.over (C.inBlockQ s)) (p) :
    (f.toFinite p).over (arena C p s) :=
  fun _ _ => C.R.le_paletteFPlus_live p _ ((C.R.af_mem_paletteF p _).mpr (hf ..))

lemma pushZ {A B : Raw C.R.A} {f : A ⟶ B} (hf : f.over (C.inBlock s)) (p) :
    (f.finite p).over (arena C p s) :=
  push (f := f.rational) (fun _ _ => (C.mem_inBlockQ _).mpr (hf ..)) p

lemma blades (z : FreshZone P s) (a : S.Alive s) (p) (Y : Primary) :
    Multiknot.Law (arena C p s) (arena C p P.active) (arena C p (s ∪ P.active))
      (fun i => (P.chip Y (i : Index Y)).finite p) (S.bladeF P Y p) where
  toSpan := (z.blades a Y).toSpan.push _
  cross := by
    unfold arena
    rw [C.model.spread_union]
    exact (C.R.paletteFPlus p).live.crossUnion z.apart
  left i := (a.q_over (pos i)).toFinitePlus p
  right := (D_over P Y).toFinitePlus p
  cut i := pushZ (chip_over P Y i) p

abbrev Voice (P : Pool C) (Y : Primary) (p : Nat.Primes) :=
  (P.D Y).finite p ⟶ (Raw.unit C.R.A).finite p

variable {Y V : Primary} {k n : ℕ}

structure Muted (k : ℕ) (u : Voice P Y p) : Prop where
  over : u.over (arena C p P.active)
  low : ∀ {A} {g : A ⟶ (P.D Y).finite p},
    (P.jetD Y p).Lands (Y.flag p (k-1)) g → g ≫ u = 0

lemma muted_row (P : Pool C) {u} (h : Y.Silent p (k-1) u) :
    Muted k ((P.jetD Y p).row u) :=
  ⟨(P.jetD_over Y p).row _,fun l => l _ h⟩

variable {u : Voice P Y p}

lemma Muted.pre (h : Muted k u) {f : P.D V ⟶ P.D Y}
    (hf : f.over (C.inBlock P.active)) (g : P.Follows f) :
    Muted k (f.finite p ≫ u) where
  over := (pushZ hf p).comp h.over
  low l := by rw [← Category.assoc]; exact h.low (l.thenLands (g p _))

lemma Muted.chip (h : Muted k u) {j} (lt : j < k) :
    (P.chip Y j).finite p ≫ u = 0 :=
  h.low ((P.chip_lands Y j p).mono (Y.flag_mono p (by omega)))

lemma Muted.total (h : Muted k u) (hk : 0 < k) :
    ∑ i : Index Y, (P.chip Y i).finite p ≫ u = u := by
  rw [← zero_add (∑ _ : Index Y,_), ← h.chip hk, ← Preadditive.sum_comp, ← Preadditive.add_comp]
  change ((Pool.dip C p).map _ + ∑ i : Index Y, (Pool.dip C p).map (P.chip Y i)) ≫ u = u
  rw [← Functor.map_sum, ← Functor.map_add,chip_sum_index,CategoryTheory.Functor.map_id,
    Category.id_comp]

variable (z : FreshZone P s) (a : S.Alive s)
include z a

lemma pour_listen {A M : Raw C.R.AQ}
    (H : Knot (S.q n) A M) (f : A ⟶ (P.D Y).rational)
    (hk : 0 < k) (m : Muted k u)
    (high : ∀ i : Index Y, n < i →
      (H.push (C.R.af p)).map (Knot.waist _ _) ((S.down n k).toFinite p)
        (f.toFinite p ≫ (P.chip Y i).finite p ≫ u) = 0) :
    (S.pour P Y H f).toFinite p ≫ S.listen P Y p k u =
    (H.push _).map (Knot.waist _ _) ((S.down n k).toFinite p) (f.toFinite p ≫ u) := by
  have b := blades z a p Y
  conv_rhs => rhs; rhs; rw [← m.total hk]
  rw [Preadditive.comp_sum, Knot.map_sum₂, pour,Proj.Hom.toFinite,Functor.map_sum,listen]
  apply sum_comp_sum
  · intro i j ne
    rw [Knot.push_map]
    exact b.miss _ _ ne ..
  intro i
  rw [Knot.push_map]
  rw [b.chain _ _ _ (push (a.down_over n (pos i)) p) _ _ m.over]
  rcases lt_or_ge n (i:ℕ) with ni | ni
  · rw [high i ni,down_lt ni]
    unfold Proj.Hom.toFinite; rw [Functor.map_zero,Limits.zero_comp,Knot.map_zero₁]
  rcases lt_or_ge (i:ℕ) k with ik | ik
  · simp [m.chip ik]
  rw [down_eq ni,down_eq ik,down_eq (ik.trans ni)]
  unfold Proj.Hom.toFinite
  rw [← Functor.map_comp,a.comp hk]

lemma tread_listen {f : P.D V ⟶ P.D Y} (hf : f.over (C.inBlock P.active))
    (g : P.Follows f) (hk : 0 < k) (m : Muted k u) :
    (S.tread P f).toFinite p ≫ S.listen P Y p k u =
    S.listen P V p k (f.finite p ≫ u) := by
  rw [tread,Proj.Hom.toFinite,Functor.map_sum,Preadditive.sum_comp]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine pour_listen z a (S.blade P V i) f.rational hk m (fun j l => ?_)
  have t : (P.chip V i).finite p ≫ f.finite p ≫ (P.chip Y j).finite p = 0 := by
    change (Pool.dip C p).map _ ≫ (Pool.dip C p).map _ ≫ (Pool.dip C p).map _ = 0
    rw [← Functor.map_comp, ← Functor.map_comp,P.chip_triangular V g l,Functor.map_zero]
  rw [(blades z a p V).leave _ i _
      ((pushZ hf p).comp (((blades z a p Y).cut j).comp m.over)),
    (reassoc_of% t), Limits.zero_comp, Knot.map_zero₂]

omit z a in
lemma post {R : Type*} [Ring R] {X Y M A B U : Raw R}
    (su : Knot.Simple U) (K : Knot X Y M) (f : X ⟶ A) (u : Y ⟶ U) (g : A ⟶ B) :
    K.map (Knot.waist _ _) f u ≫ g = K.map (Knot.waist _ _) (f ≫ g) u := by
  have c : Cross ⊤ (Subring.center R) ⊤ :=
    ⟨le_rfl,le_top,fun x _ _ h => Subring.mem_center_iff.mp h x⟩
  unfold Knot.map
  rw [Category.assoc,Category.assoc,su.hom_naturality,Knot.grid_comp_assoc _ _ c
    (show f.over ⊤ from fun _ _ => trivial) (su.over _).id, Category.comp_id]

lemma link_listen {T : Stem C} (b : T.Alive s)
    (f : S.Links T) (hf : ∀ j, 0 < j → j ≤ Y.height → (f j).over (C.inBlockQ s))
    (ef : ∀ j (l : k ≤ j), j ≤ Y.height → f j ≫ T.res l = S.res l ≫ f k)
    (hu : u.over (arena C p P.active)) :
    (S.link T P Y f).toFinite p ≫ T.listen P Y p k u =
    S.listen P Y p k u ≫ (f k).toFinite p := by
  have d (i : Index Y) : f i ≫ T.down i k = S.down i k ≫ f k := by
    rcases lt_or_ge (i:ℕ) k with l|l
    · rw [down_lt l,down_lt l,Limits.comp_zero,Limits.zero_comp]
    · rw [down_eq l,down_eq l,ef i l (high i)]
  have t := blades z b p Y
  rw [link,Proj.Hom.toFinite,Functor.map_sum,listen,listen]
  conv_rhs => rw [Preadditive.sum_comp]
  apply sum_comp_sum
  · intro i j ne
    rw [Knot.push_map]
    exact t.miss _ _ ne ..
  intro i
  rw [Knot.push_map,CategoryTheory.Functor.map_id,
    t.chain _ _ i (push (hf i (pos i) (high i)) p) _ _ hu,Category.id_comp,
    post (Pool.simple_unit_finite C p),
    ← (blades z a p Y).leave _ i _ hu]
  unfold Proj.Hom.toFinite
  rw [← Functor.map_comp,d,Functor.map_comp]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Eaves
