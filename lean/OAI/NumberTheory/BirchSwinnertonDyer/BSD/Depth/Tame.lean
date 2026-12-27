module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Proper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TameSys.Preserves

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
namespace BSD.Depth

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C] {T : TameSys C} [T.Law]
  {I J K : Type} {u u' : I → ℝ} {w : J → ℝ}
  {X Y Z : I → DSeq C} {A B : I → C}
  {f f' : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}



variable {N : I → Type} [∀ i, Finite (N i)] {U V : ∀ i, N i → DSeq C}

open DSeq

namespace RTame

theorem restr (hx : RTame T u X) (p : ∀ i, (X i).ι → Prop) :
    RTame T u (fun i => (X i).restr (p i)) where
  format := hx.format.restr p
  obj := hx.obj.reindex (fun x : Σ i, Subtype (p i) => ⟨x.1,x.2.1⟩)

theorem sigma (hc : Moderate u fun i => Nat.card (N i))
    (hx : RTame T (fun p : Sigma N => u p.1) (fun p => U p.1 p.2)) :
    RTame T u (fun i => DSeq.sigma (U i)) where
  format := Format.sigma hx.format hc
  obj := hx.obj.reindex (fun x : Σ i, (DSeq.sigma (U i)).ι => ⟨⟨x.1,x.2.1⟩, x.2.2⟩)

theorem of_core (h : RTame T u (fun i => .core (A i))) :
    T.GoodObj u A :=
  h.get (fun _ => ()) (.const _ (0:ℤ))

omit [Preadditive C] [T.Law] in
theorem map [Preadditive C] {T : TameSys C} [T.Law]
    {I : Type} {u : I → ℝ} {X : I → DSeq C}
    {D : Type*} [Category* D] {P : C ⥤ D} {S : TameSys D}
    (h : RTame T u X) (p : T.Preserves S P) :
    RTame S u (fun i => (X i).map P.obj) where
  format := h.format
  obj := p.obj h.obj

end RTame

namespace DSeq.Tame
section
variable [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]

theorem incl (hx : RTame T u X) (p : ∀ i, (X i).ι → Prop) :
    Tame T u (fun i => (X i).incl (p i)) :=
  level (hx.restr _) hx fun i => (X i).incl_level _

theorem proj (hx : RTame T u X) (p : ∀ i, (X i).ι → Prop) :
    Tame T u (fun i => (X i).proj (p i)) :=
  level hx (hx.restr _) fun i => (X i).proj_level _

theorem mask (hx : RTame T u X) (p : ∀ i, (X i).ι → Prop) :
    Tame T u (fun i => (X i).mask (p i)) :=
  level hx hx fun i => (X i).mask_level _

theorem σι (hu : RTame T u fun i => sigma (U i))
    (hx : RTame T (fun p : Sigma N => u p.1) (fun p => U p.1 p.2)) :
    Tame T (fun p : Sigma N => u p.1) (fun p => σι (U p.1) p.2) :=
  level hx (hu.reindex _) fun _ => σι_level _ _

theorem σπ (hu : RTame T u fun i => sigma (U i))
    (hx : RTame T (fun p : Sigma N => u p.1) (fun p => U p.1 p.2)) :
    Tame T (fun p : Sigma N => u p.1) (fun p => σπ (U p.1) p.2) :=
  level (hu.reindex _) hx fun _ => σπ_level _ _

theorem of_σι (hc : Moderate u fun i => Nat.card (N i)) (hy : RTame T u Y)
    {f : ∀ i, sigma (U i) ⟶ Y i}
    (h : Tame T (fun p : Sigma N => u p.1)
      (fun p => DSeq.σι (U p.1) p.2 ≫ f p.1)) :
    Tame T u f where
  source := .sigma hc h.source
  target := hy
  entries := (h.entries.reindex (fun e : MEntry (fun i => sigma (U i)) Y =>
      ⟨⟨e.i,e.x.1⟩, e.x.2, e.y⟩)).congr fun _ => σι_comp_apply ..
  proper := Proper.of_fiber (g:=fun i j => DSeq.σι (U i) j ≫ f i) h.proper
    fun _ _ _ a => .of_σι a

theorem of_σπ (hc : Moderate u fun i => Nat.card (N i)) (hx : RTame T u X)
    {f : ∀ i, X i ⟶ sigma (U i)}
    (h : Tame T (fun p : Sigma N => u p.1)
      (fun p => f p.1 ≫ DSeq.σπ (U p.1) p.2)) :
    Tame T u f where
  source := hx
  target := .sigma hc h.target
  entries := (h.entries.reindex (fun e : MEntry X (fun i => sigma (U i)) =>
      ⟨⟨e.i,e.y.1⟩, e.x, e.y.2⟩)).congr fun _ => comp_σπ_apply ..
  proper := Proper.of_fiber (g:=fun i j => f i ≫ DSeq.σπ (U i) j) h.proper
    fun _ _ _ a => .of_σπ a

theorem σdesc (hc : Moderate u fun i => Nat.card (N i)) (hy : RTame T u Y)
    {f : ∀ i j, U i j ⟶ Y i}
    (h : Tame T (fun p : Sigma N => u p.1) (fun p => f p.1 p.2)) :
    Tame T u (fun i => σdesc (f i)) :=
  of_σι hc hy (by simpa)

theorem σlift (hc : Moderate u fun i => Nat.card (N i)) (hx : RTame T u X)
    {f : ∀ i j, X i ⟶ U i j}
    (h : Tame T (fun p : Sigma N => u p.1) (fun p => f p.1 p.2)) :
    Tame T u (fun i => σlift (f i)) :=
  of_σπ hc hx (by simpa)

theorem sigmaMap (hc : Moderate u fun i => Nat.card (N i))
    {f : ∀ i j, U i j ⟶ V i j}
    (h : Tame T (fun p : Sigma N => u p.1) (fun p => f p.1 p.2)) :
    Tame T u (fun i => sigmaMap (f i)) :=
  let t := RTame.sigma (U:=V) hc h.target
  σdesc hc t (h.comp (σι t h.target))

theorem coreMap (ha : T.GoodObj u A) (hb : T.GoodObj u B)
    {f : ∀ i, A i ⟶ B i} (h : T.GoodMap u f) :
    Tame T u (fun i => coreMap (f i)) where
  source := .core ha
  target := .core hb
  entries := (h.reindex Entry.i).mono (Entry.poly u)
  proper := .of_drop (.const u 0) fun _ => coreMap_drop _

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
theorem of_coreMap [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {f : ∀ i, A i ⟶ B i}
    (h : Tame T u (fun i => DSeq.coreMap (f i))) : T.GoodMap u f :=
  h.get (fun _ => ()) (fun _ => ()) (.const _ (0:ℤ)) (.const _ (0:ℤ))

theorem ιCore (h : RTame T u X) (x : ∀ i, (X i).ι)
    (hx : Moderate u fun i => (X i).d (x i)) :
    Tame T u (fun i => (X i).ιCore (x i)) :=
  partial_id (.core (h.get x hx)) h (.of_drop hx.neg fun i => (X i).ιCore_drop _)
    fun i y _ e => ((Mat.levelId_id (X i) y (x i)).resolve_left e).2

theorem πCore (h : RTame T u X) (y : ∀ i, (X i).ι)
    (hy : Moderate u fun i => (X i).d (y i)) :
    Tame T u (fun i => (X i).πCore (y i)) :=
  partial_id h (.core (h.get y hy)) (.of_drop hy fun i => (X i).πCore_drop _)
    fun i _ x e => ((Mat.levelId_id (X i) (y i) x).resolve_left e).2

theorem of_cols (hx : RTame T u X) (hy : RTame T u Y) (hp : Proper u f)
    (h : ∀ (J : Type) (w : J → ℝ) (r : J → I), Poly w (fun j => u (r j)) →
      ∀ (x : ∀ j, (X (r j)).ι), (Moderate w fun j => (X (r j)).d (x j)) →
      Tame T w (fun j => (X (r j)).ιCore (x j) ≫ f (r j))) :
    Tame T u f :=
  of_test hx hy hp fun _ _ r hr y x my mx =>
    ((h _ _ r hr x mx).get y (fun _ => ()) my (.const _ (0:ℤ))).congr fun _ => ιCore_comp_apply ..

theorem of_rows (hx : RTame T u X) (hy : RTame T u Y) (hp : Proper u f)
    (h : ∀ (J : Type) (w : J → ℝ) (r : J → I), Poly w (fun j => u (r j)) →
      ∀ (y : ∀ j, (Y (r j)).ι), (Moderate w fun j => (Y (r j)).d (y j)) →
      Tame T w (fun j => f (r j) ≫ (Y (r j)).πCore (y j))) :
    Tame T u f :=
  of_test hx hy hp fun _ _ r hr y x my mx =>
    ((h _ _ r hr y my).get (fun _ => ()) x (.const _ (0:ℤ)) mx).congr fun _ => comp_πCore_apply ..

theorem diag {S : I → Shape} {a b : ∀ i, (S i).ι → C} {d : ∀ i j, a i j ⟶ b i j}
    (ha : RTame T u (fun i => ⟨_,a i⟩))
    (hb : RTame T u (fun i => ⟨_,b i⟩))
    (h : T.GoodMap (fun p : Σ i, (S i).ι => |u p.1| + ell ((S p.1).d p.2))
      (fun p => d p.1 p.2)) :
    Tame T u (fun i => diag (d i)) := by
  refine of_cols ha hb (.of_drop (.const _ 0) fun _ => diag_drop _) ?_
  intro J w r hr x mx
  simp only [ιCore_diag]
  exact (coreMap ((ha.test r hr).get x mx) ((hb.test r hr).get x mx)
    ((h.reindex (fun j => ⟨r j, x j⟩)).mono (hr.abs.add mx.ell))).comp
      (ιCore (hb.test r hr) x mx)

theorem map {D : Type*} [Category* D] [Preadditive D]
    [∀ a b : D, TopologicalSpace (a ⟶ b)] [IsTopCat D] {P : C ⥤ D} [P.Additive]
    {S : TameSys D}
    (h : Tame T u f) (p : T.Preserves S P) :
    Tame S u (fun i => (f i).map P) where
  source := h.source.map p
  target := h.target.map p
  entries := p.map (h.source.entry_src .L Y) (h.target.entry_tgt .L X) h.entries
  proper := h.proper.of_allows fun _ _ _ a => a.map P

end

/-! ### Upgrade literal support to rank estimates -/

variable [RankCat C] {l : I → Label}

omit [T.Law] [RankCat C] in
/-- The literal lag condition, up to `K` times a polynomial. -/
theorem rwt [T.Law] {I : Type} {u : I → ℝ} {X Y : I → DSeq C}
    {f : ∀ i, X i ⟶ Y i} [RankCat C] {l : I → Label}
    (h : Tame T u f) {p} (hp : Poly u p)
    (e : ∀ i y x, f i y x ≠ 0 →
      ↑((X i).d x) - (l i).s ((Y i).d y) ≤ (l i).K * p i) :
    RWt T .L u l (fun i => (f i).mat) where
  source := h.source
  target := h.target
  entries := h.entries
  charge := by
    refine Charged.of_literal (((hp.abs.comp Entry.i).mono (Entry.poly u))) ?_
    intro i n
    rw [Label.phi, neg_neg, div_le_iff₀ (l _).pos, mul_comm]
    exact max_le ((e _ _ _ n).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (l _).pos.le))
      (mul_nonneg (l _).pos.le (abs_nonneg _))

theorem rwt_drop (h : Tame T u f) {p} (hp : Poly u p) (d : ∀ i, (f i).Drop (p i)) :
    RWt T .L u (fun _ => Label.basic) (fun i => (f i).mat) :=
  h.rwt hp fun i _ _ e => by simpa using d i e

theorem rwt_drop_K (h : Tame T u f) {p} (hp : Poly u p) {K : I → ℝ} (hk : ∀ i, 0 < K i)
    (d : ∀ i, (f i).Drop (K i * p i)) :
    RWt T .L u (fun i => Label.single 0 (K i) (hk i)) (fun i => (f i).mat) :=
  h.rwt hp fun i _ _ e => by simpa using d i e

theorem isRMap (h : Tame T u f) (i : I) {d} (hd : (f i).Drop d) :
    IsRMap T .L (f i).mat := by
  have hi := h.test (w:=fun _ : Unit => 0) (fun _ => i) (.const _ _)
  exact (hi.rwt_drop (.const _ d) (fun _ => hd)).isRMap

end DSeq.Tame

variable [RankCat C] {r : Regime} {x y : DSeq C} {F : Mat x y}

namespace IsRMap

omit [T.Law] [RankCat C] in
theorem source [T.Law] [RankCat C] {r : Regime} {x y : DSeq C} {F : Mat x y}
    (h : IsRMap T r F) : RSeq T x := h.choose_spec.source

omit [T.Law] [RankCat C] in
theorem target [T.Law] [RankCat C] {r : Regime} {x y : DSeq C} {F : Mat x y}
    (h : IsRMap T r F) : RSeq T y := h.choose_spec.target

abbrev toHom (h : IsRMap T r F) :
    (RCat.of x h.source : RCat T r) ⟶ RCat.of y h.target := ⟨F,h⟩

end IsRMap

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
