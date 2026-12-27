module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.LiteralMap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
namespace BSD.Bound.Moderate

variable {I J : Type*} {u f : I → ℝ} {k l : I → ℤ}

theorem floor (h : Moderate u f) : Moderate u (fun i => ⌊f i⌋) :=
  (h.abs.add (.const _ 1)).of_le' fun i => by
    have := Int.floor_le (f i)
    have := Int.lt_floor_add_one (f i)
    exact abs_le.mpr ⟨by linarith [neg_le_abs (f i)], by linarith [le_abs_self (f i)]⟩

theorem ceil (h : Moderate u f) : Moderate u (fun i => ⌈f i⌉) :=
  h.neg.floor.neg.congr fun _ => by simp [Int.floor_neg]

theorem int_neg (h : Moderate u fun i => k i) : Moderate u fun i => (-k i : ℤ) :=
  h.neg.congr fun _ => by simp

theorem int_add (h : Moderate u fun i => k i) (g : Moderate u fun i => l i) :
    Moderate u fun i => (k i + l i : ℤ) :=
  (h.add g).congr fun _ => by simp

theorem int_sub (h : Moderate u fun i => k i) (g : Moderate u fun i => l i) :
    Moderate u fun i => (k i - l i : ℤ) :=
  (h.sub g).congr fun _ => by simp

theorem int_max (h : Moderate u fun i => k i) (g : Moderate u fun i => l i) :
    Moderate u fun i => (Max.max (k i) (l i) : ℤ) :=
  (h.max g).congr fun _ => by simp

theorem int_min (h : Moderate u fun i => k i) (g : Moderate u fun i => l i) :
    Moderate u fun i => (Min.min (k i) (l i) : ℤ) :=
  (h.min g).congr fun _ => by simp


theorem int_bound {e : J → I} {k : J → ℤ}
    (h : Moderate (fun j => u (e j)) fun j => k j) :
    ∃ n : I → ℤ, (Moderate u fun i => n i) ∧ ∀ j, |k j| ≤ n (e j) := by
  obtain ⟨P,a⟩ := h.bound
  refine ⟨_, ((Poly.refl u).abs.growth P).exp.ceil, fun j => ?_⟩
  exact_mod_cast (a j).trans (Int.le_ceil _)

end BSD.Bound.Moderate

namespace BSD.Depth

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C] {T : TameSys C} [T.Law]
  {I J K : Type} {u u' : I → ℝ} {w : J → ℝ}
  {X Y Z : I → DSeq C} {A B : I → C}
  {f f' : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}


namespace DSeq

variable {k : I → ℤ} {r : J → I}

/-- Moderate control of literal tail conditions, tested after arbitrary reindexing. -/
def Proper (u : I → ℝ) {X Y : I → DSeq C} (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∀ ⦃J : Type⦄ ⦃w : J → ℝ⦄ (r : J → I), Poly w (fun j => u (r j)) →
    ∀ ⦃k : J → ℤ⦄, (Moderate w fun j => k j) →
    ∃ l : J → ℤ, (Moderate w fun j => l j) ∧
      ∀ j, (f (r j)).Allows (k j) (-l j) ∧ (f (r j)).Allows (l j) (k j)

namespace Proper

theorem test (h : Proper u f) (r : J → I) (hw : Poly w fun j => u (r j)) :
    Proper w (fun j => f (r j)) :=
  fun _ _ s e => h (fun _ => r (s _)) (e.trans (hw.comp s))

theorem reindex (h : Proper u f) (r : J → I) :
    Proper (fun j => u (r j)) (fun j => f (r j)) :=
  h.test r (.refl _)

theorem mono (h : Proper u f) (hu : Poly u' u) : Proper u' f :=
  h.test id hu

theorem fwd (h : Proper u f) (hk : Moderate u fun i => k i) :
    ∃ l : I → ℤ, (Moderate u fun i => l i) ∧ ∀ i, (f i).Allows (k i) (l i) := by
  obtain ⟨l,a,b⟩ := h id (.refl _) hk
  exact ⟨fun i => -l i, a.int_neg, fun i => (b i).1⟩

theorem bwd (h : Proper u f) (hk : Moderate u fun i => k i) :
    ∃ l : I → ℤ, (Moderate u fun i => l i) ∧ ∀ i, (f i).Allows (l i) (k i) := by
  obtain ⟨l,a,b⟩ := h id (.refl _) hk
  exact ⟨l, a, fun i => (b i).2⟩

theorem combine
    (a : ∃ l : I → ℤ, (Moderate u fun i => l i) ∧ ∀ i, (f i).Allows (k i) (l i))
    (b : ∃ l : I → ℤ, (Moderate u fun i => l i) ∧ ∀ i, (f i).Allows (l i) (k i)) :
    ∃ l : I → ℤ, (Moderate u fun i => l i) ∧
      ∀ i, (f i).Allows (k i) (-l i) ∧ (f i).Allows (l i) (k i) := by
  obtain ⟨l,a,h⟩ := a
  obtain ⟨m,b,g⟩ := b
  exact ⟨fun i => max (-l i) (m i), a.int_neg.int_max b, fun i =>
    ⟨(h i).mono le_rfl (neg_le.mpr (le_max_left ..)), (g i).mono (le_max_right ..) le_rfl⟩⟩

theorem uniform (h : Proper u f) (e : K → J) (r : K → I)
    (hw : Poly (fun i => w (e i)) fun i => u (r i))
    {k : J → ℤ} (hk : Moderate w fun i => k i) :
    ∃ l : J → ℤ, (Moderate w fun j => l j) ∧ ∀ i,
      (f (r i)).Allows (k (e i)) (-l (e i)) ∧ (f (r i)).Allows (l (e i)) (k (e i)) := by
  obtain ⟨m,a,b⟩ := h r hw (hk.comp e)
  obtain ⟨l,n,c⟩ := a.int_bound
  refine ⟨l,n, fun i => ?_⟩
  have d := (le_abs_self _).trans (c i)
  exact ⟨(b i).1.mono le_rfl (neg_le_neg d), (b i).2.mono d le_rfl⟩

theorem of_fiber {N : I → Type} {A B : ∀ i, N i → DSeq C}
    {g : ∀ i j, A i j ⟶ B i j}
    (h : Proper (fun p : Sigma N => u p.1) (fun p => g p.1 p.2))
    (e : ∀ i k l, (∀ j, (g i j).Allows k l) → (f i).Allows k l) :
    Proper u f := by
  intro J w r hw k hk
  obtain ⟨l,a,b⟩ := h.uniform Sigma.fst (fun p : Σ j, N (r j) => ⟨_,p.2⟩)
    (hw.comp Sigma.fst) hk
  exact ⟨l,a, fun j => ⟨e _ _ _ (fun x => (b ⟨j,x⟩).1), e _ _ _ (fun x => (b ⟨j,x⟩).2)⟩⟩

theorem glue (p : I → Prop)
    (a : Proper (fun i : {i // p i} => u i) (fun i => f i))
    (b : Proper (fun i : {i // ¬p i} => u i) (fun i => f i)) :
    Proper u f := by
  intro J w r hw k hk
  obtain ⟨l,hl,a⟩ := a.uniform Subtype.val (fun j : {j // p (r j)} => ⟨_,j.property⟩)
    (hw.comp Subtype.val) hk
  obtain ⟨m,hm,b⟩ := b.uniform Subtype.val (fun j : {j // ¬p (r j)} => ⟨_,j.property⟩)
    (hw.comp Subtype.val) hk
  refine ⟨fun j => max (l j) (m j), hl.int_max hm, fun j => ?_⟩
  by_cases g : p (r j)
  · obtain ⟨h,h'⟩ := a ⟨j,g⟩
    exact ⟨h.mono le_rfl (neg_le_neg (le_max_left ..)), h'.mono (le_max_left ..) le_rfl⟩
  · obtain ⟨h,h'⟩ := b ⟨j,g⟩
    exact ⟨h.mono le_rfl (neg_le_neg (le_max_right ..)), h'.mono (le_max_right ..) le_rfl⟩

theorem of_allows {D : Type*} [Category* D] [Preadditive D]
    {A B : I → DSeq D} {g : ∀ i, A i ⟶ B i}
    (h : Proper u f) (e : ∀ i k l, (f i).Allows k l → (g i).Allows k l) :
    Proper u g := by
  intro J w r hw k hk
  obtain ⟨l,a,b⟩ := h r hw hk
  exact ⟨l,a, fun j => ⟨e _ _ _ (b j).1, e _ _ _ (b j).2⟩⟩

theorem of_drop {d} (hd : Moderate u d) (h : ∀ i, (f i).Drop (d i)) : Proper u f := by
  intro J w r hw k hk
  have m := (hd.comp r).mono hw
  apply combine
  · exact ⟨_, (hk.sub m).floor, fun j => (h (r j)).allows (Int.floor_le _)⟩
  · exact ⟨_, (hk.add m).ceil, fun j => (h (r j)).allows
      (le_sub_iff_add_le.mpr (Int.le_ceil _))⟩

variable [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]

theorem comp (a : Proper u f) (b : Proper u g) : Proper u fun i => f i ≫ g i := by
  intro J w r hw k hk
  apply combine
  · obtain ⟨_,m,h⟩ := (a.test r hw).fwd hk
    obtain ⟨l,n,t⟩ := (b.test r hw).fwd m
    exact ⟨l,n,fun j => (h j).comp (t j)⟩
  · obtain ⟨_,m,t⟩ := (b.test r hw).bwd hk
    obtain ⟨l,n,h⟩ := (a.test r hw).bwd m
    exact ⟨l,n,fun j => (h j).comp (t j)⟩

theorem add (a : Proper u f) (b : Proper u f') : Proper u fun i => f i + f' i := by
  intro J w r hw k hk
  obtain ⟨l,hl,a⟩ := a r hw hk
  obtain ⟨m,hm,b⟩ := b r hw hk
  refine ⟨fun j => max (l j) (m j), hl.int_max hm, fun j => ?_⟩
  have h := le_max_left (l j) (m j)
  have g := le_max_right (l j) (m j)
  exact ⟨((a j).1.mono le_rfl (neg_le_neg h)).add ((b j).1.mono le_rfl (neg_le_neg g)),
    ((a j).2.mono h le_rfl).add ((b j).2.mono g le_rfl)⟩

end Proper

end DSeq

theorem RTame.test (h : RTame T u X) (r : J → I) (hw : Poly w fun j => u (r j)) :
    RTame T w (fun j => X (r j)) :=
  (h.reindex r).mono hw

theorem RTame.congr {C : Type u₀} [Category.{v} C] [Preadditive C] {T : TameSys C} [T.Law]
    {I : Type} {u : I → ℝ} {X Y : I → DSeq C}
    (h : RTame T u X) (e : ∀ i, X i = Y i) : RTame T u Y :=
  funext e ▸ h

namespace DSeq

/-- Tame family of depth morphisms: logarithmic tameness of entries,
with moderate literal tail control. -/
structure Tame (T : TameSys C) (u : I → ℝ) {X Y : I → DSeq C}
    (f : ∀ i, X i ⟶ Y i) : Prop where
  source : RTame T u X
  target : RTame T u Y
  entries : T.GoodMap (Entry.param u) (fun e : MEntry X Y => f e.i e.y e.x)
  proper : Proper u f

namespace Tame

theorem reindex (h : Tame T u f) (r : J → I) :
    Tame T (fun j => u (r j)) (fun j => f (r j)) :=
  ⟨h.source.reindex r, h.target.reindex r, h.entries.reindex (Entry.map r), h.proper.reindex r⟩

theorem mono (h : Tame T u f) (hu : Poly u' u) : Tame T u' f :=
  ⟨h.source.mono hu, h.target.mono hu, h.entries.mono (Entry.poly_param hu), h.proper.mono hu⟩

theorem test (h : Tame T u f) (r : J → I) (hw : Poly w fun j => u (r j)) :
    Tame T w (fun j => f (r j)) :=
  (h.reindex r).mono hw

theorem congr {C : Type u₀} [Category.{v} C] [Preadditive C] {T : TameSys C} [T.Law]
    {I : Type} {u : I → ℝ} {X Y : I → DSeq C} {f f' : ∀ i, X i ⟶ Y i}
    (h : Tame T u f) (e : ∀ i, f i = f' i) : Tame T u f' :=
  funext e ▸ h

theorem glue (p : I → Prop)
    (a : Tame T (fun i : {i // p i} => u i) (fun i => f i))
    (b : Tame T (fun i : {i // ¬p i} => u i) (fun i => f i)) :
    Tame T u f where
  source := .glue p a.source b.source
  target := .glue p a.target b.target
  entries := .glue (fun e => p e.i)
    (a.entries.reindex (fun e : {e : MEntry X Y // p e.i} =>
      ⟨⟨_,e.property⟩, e.val.x, e.val.y⟩))
    (b.entries.reindex (fun e : {e : MEntry X Y // ¬p e.i} =>
      ⟨⟨_,e.property⟩, e.val.x, e.val.y⟩))
  proper := .glue p a.proper b.proper

theorem get (h : Tame T u f) (y : ∀ i, (Y i).ι) (x : ∀ i, (X i).ι)
    (hy : Moderate u fun i => (Y i).d (y i)) (hx : Moderate u fun i => (X i).d (x i)) :
    T.GoodMap u (fun i => f i (y i) (x i)) :=
  (h.entries.reindex (fun i => ⟨i,x i,y i⟩)).mono (((Poly.refl u).abs.add hx.ell).add hy.ell)

theorem of_test {C : Type u₀} [Category.{v} C] [Preadditive C] {T : TameSys C} [T.Law]
    {I : Type} {u : I → ℝ} {X Y : I → DSeq C} {f : ∀ i, X i ⟶ Y i}
    (hx : RTame T u X) (hy : RTame T u Y) (hp : Proper u f)
    (h : ∀ (J : Type) (w : J → ℝ) (r : J → I), Poly w (fun j => u (r j)) →
      ∀ (y : ∀ j, (Y (r j)).ι) (x : ∀ j, (X (r j)).ι),
      (Moderate w fun j => (Y (r j)).d (y j)) →
      (Moderate w fun j => (X (r j)).d (x j)) →
      T.GoodMap w (fun j => f (r j) (y j) (x j))) : Tame T u f :=
  ⟨hx,hy,h (MEntry X Y) (Entry.param u) Entry.i (Entry.poly u) Entry.y Entry.x (Entry.moderate_y u)
    (Entry.moderate_x u), hp⟩

theorem partial_id (hx : RTame T u X) (hy : RTame T u Y) (hp : Proper u f)
    (h : ∀ i y x, f i y x ≠ 0 → ∃ e, f i y x = eqToHom e) : Tame T u f := by
  refine ⟨hx, hy, ?_, hp⟩
  apply TameSys.Law.glue fun e => f e.i e.y e.x = 0
  · exact TameSys.Law.zero.congr fun i => i.property.symm
  · choose e he using fun i : {e : MEntry X Y // f e.i e.y e.x ≠ 0} => h _ _ _ i.property
    exact (((hx.entry_src .L Y).reindex Subtype.val).eqToHom e).congr fun i => (he i).symm

theorem level (hx : RTame T u X) (hy : RTame T u Y)
    (h : ∀ i, (f i).LevelId) : Tame T u f :=
  partial_id hx hy (.of_drop (.const u 0) fun i => (h i).drop)
    fun i y x e => ((h i y x).resolve_left e).2

variable [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]

theorem id (h : RTame T u X) : Tame T u (fun i => 𝟙 (X i)) :=
  level h h fun _ => Mat.levelId_id _

theorem zero (hx : RTame T u X) (hy : RTame T u Y) :
    Tame T u (fun i => (0 : X i ⟶ Y i)) :=
  level hx hy fun _ _ _ => .inl rfl

theorem add (a : Tame T u f) (b : Tame T u f') :
    Tame T u (fun i => f i + f' i) :=
  ⟨a.source, a.target, a.entries.add b.entries, a.proper.add b.proper⟩

theorem neg (a : Tame T u f) : Tame T u (fun i => -f i) :=
  ⟨a.source, a.target, a.entries.neg, a.proper.of_allows (fun _ _ _ => Hom.Allows.neg)⟩

theorem sub (a : Tame T u f) (b : Tame T u f') :
    Tame T u (fun i => f i - f' i) := by
  simp_rw [sub_eq_add_neg]
  exact a.add b.neg

theorem sum (hx : RTame T u X) (hy : RTame T u Y)
    {N : I → Type} [∀ i, Fintype (N i)]
    {f : ∀ i, N i → (X i ⟶ Y i)}
    (hc : Moderate u fun i => Fintype.card (N i))
    (h : Tame T (fun p : Sigma N => u p.1) (fun p => f p.1 p.2)) :
    Tame T u (fun i => ∑ j, f i j) where
  source := hx
  target := hy
  entries := by
    simp only [mat_sum, Mat.sum_apply]
    exact .sum ((hc.comp Entry.i).mono (Entry.poly u))
      (h.entries.reindex (fun p : Σ e : MEntry X Y, N e.i =>
        ⟨⟨p.1.i,p.2⟩,p.1.x,p.1.y⟩))
  proper := Proper.of_fiber (g:=f) h.proper fun _ _ _ a => .sum _ (fun j _ => a j)

private theorem comp_aux (a : Tame T u f) (b : Tame T u g)
    (z : ∀ i, (Z i).ι) (x : ∀ i, (X i).ι)
    (hz : Moderate u fun i => (Z i).d (z i)) (hx : Moderate u fun i => (X i).d (x i)) :
    T.GoodMap u (fun i => (f i ≫ g i) (z i) (x i)) := by
  obtain ⟨k,hk,ek⟩ := a.proper.fwd hx
  obtain ⟨l,hl,el⟩ := b.proper.bwd (hz.int_add (.const _ (1:ℤ)))
  let r i := (k i).natAbs + (l i).natAbs
  have hr : Moderate u (fun i => (r i : ℝ)) :=
    (hk.abs.add hl.abs).congr fun i => by simp [r]
  let S i := (Y i).Ball (r i)
  let : ∀ i, Fintype (S i) := fun i => Fintype.ofFinite _
  have hc : Moderate u (fun i => Fintype.card (S i)) := by
    simpa only [Nat.card_eq_fintype_card] using a.target.format.moderate r hr
  have hy : Moderate (fun p : Sigma S => u p.1) (fun p => (Y p.1).d p.2.1) :=
    (hr.comp Sigma.fst).of_le' fun p => by
      simpa using (Nat.cast_le (α:=ℝ)).mpr p.2.2
  have h : T.GoodMap u (fun i => ∑ y : S i, f i y.1 (x i) ≫ g i (z i) y.1) :=
    .sum hc (.comp
      ((a.reindex Sigma.fst).get _ _ hy (hx.comp Sigma.fst))
      ((b.reindex Sigma.fst).get _ _ (hz.comp Sigma.fst) hy))
  apply h.congr
  intro i
  rw [comp_apply]
  refine (show _ = ∑' y : S i, f i y.1 (x i) ≫ g i (z i) y.1 from
    (tsum_fintype _).symm).trans ?_
  refine tsum_subtype_eq_of_support_subset (s:={y | ((Y i).d y).natAbs ≤ r i})
    (f:=fun y => f i y (x i) ≫ g i (z i) y) ?_
  intro y he
  change _ ≫ _ ≠ 0 at he
  have a' : k i ≤ (Y i).d y :=
    ek i (x:=x i) (fun e => he (by simp [e])) le_rfl
  have b' : (Y i).d y < l i :=
    lt_of_not_ge fun d => (lt_add_one _).not_ge
      (el i (y:=z i) (fun e => he (by simp [e])) d)
  show ((Y i).d y).natAbs ≤ _ + _
  omega

theorem comp (a : Tame T u f) (b : Tame T u g) : Tame T u (fun i => f i ≫ g i) :=
  of_test a.source b.target (a.proper.comp b.proper)
    fun _ _ r hw => comp_aux (a.test r hw) (b.test r hw)

end Tame
end DSeq
end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
