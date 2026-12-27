module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Regular

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
open Filter Topology

universe v u₀

namespace BSD.Depth

/-! Elementary operations on arithmetic depth estimates. -/

variable {I J : Type} {u v : I → ℝ} {l m : I → Label} {r r' : Regime}

namespace RRegular

theorem const (u : I → ℝ) (l : Label) : RRegular u (fun _ => l) where
  toRegular := .const ..
  exp_neg_a := .const ..
  exp_b := .const ..
  poly_K := .const ..

theorem reindex (h : RRegular u l) (e : J → I) :
    RRegular (fun i => u (e i)) (fun i => l (e i)) where
  toRegular := h.toRegular.reindex e
  exp_neg_a := h.exp_neg_a.comp e
  exp_b := h.exp_b.comp e
  poly_K := h.poly_K.comp e

theorem mono (h : RRegular u l) (hv : Poly v u) : RRegular v l where
  toRegular := h.toRegular.mono hv
  exp_neg_a := h.exp_neg_a.mono hv
  exp_b := h.exp_b.mono hv
  poly_K := h.poly_K.mono hv

theorem sup (h : RRegular u l) (k : RRegular u m) :
    RRegular u (fun i => l i ⊔ m i) where
  toRegular := h.toRegular.sup k.toRegular
  exp_neg_a := (h.exp_neg_a.max k.exp_neg_a).congr fun _ => by
    rw [Label.sup_a, neg_inf, Real.exp_monotone.map_max]
  exp_b := (h.exp_b.max k.exp_b).congr fun _ => by
    rw [Label.sup_b, Real.exp_monotone.map_max]
  poly_K := h.poly_K.max k.poly_K

theorem mul (h : RRegular u l) (k : RRegular u m) :
    RRegular u (fun i => l i * m i) where
  toRegular := h.toRegular.mul k.toRegular
  exp_neg_a := (h.exp_neg_a.mul k.exp_neg_a).congr fun _ => by
    rw [Label.mul_a, neg_add, Real.exp_add]
  exp_b := (h.exp_b.mul k.exp_b).congr fun _ => by rw [Label.mul_b, Real.exp_add]
  poly_K := h.poly_K.max (h.exp_neg_a.mul k.poly_K)

end RRegular

namespace Regime

theorem param_mono (h : r ≤ r') (b x y : ℝ) : r.param b x y ≤ r'.param b x y := by
  have hx := le_max_right (-x) 0
  have hy := le_max_right y 0
  cases r <;> cases r'
  all_goals first | exact le_rfl | exact False.elim ((by decide : ¬ _) h) | simp only [param]; linarith

theorem le_param (r : Regime) (b x y : ℝ) : b ≤ r.param b x y :=
  param_mono (L_le _) b x y

theorem param_sub (r : Regime) (a b x y : ℝ) :
    r.param a x y = a - b + r.param b x y := by
  cases r <;> simp only [param] <;> ring

end Regime

namespace Entry

variable {S T : I → Shape}

theorem rparam_nonneg (u : I → ℝ) (r : Regime) (e : Entry S T) :
    0 ≤ e.rparam u r :=
  (param_nonneg ..).trans (Regime.le_param ..)

theorem poly_rparam_param (u : I → ℝ) (r : Regime) :
    Poly (rparam u r : Entry S T → ℝ) (param u) :=
  (Poly.refl _).of_le' fun _ => by
    rw [abs_of_nonneg (param_nonneg ..)]
    exact Regime.le_param ..

theorem poly_relax_rparam (u : I → ℝ) (h : r ≤ r') :
    Poly (rparam u r' : Entry S T → ℝ) (rparam u r) :=
  (Poly.refl _).of_le' fun _ => by
    rw [abs_of_nonneg (rparam_nonneg ..)]
    exact Regime.param_mono h ..

theorem poly_rparam (h : Poly v u) (r : Regime) :
    Poly (rparam v r : Entry S T → ℝ) (rparam u r) := by
  have a := poly_rparam_param (S:=S) (T:=T) v r
  exact ((((poly_param h).mono a).sub a).add (.refl _)).congr fun _ =>
    (r.param_sub ..).symm

end Entry

variable {C : Type u₀} [Category.{v} C] [Preadditive C] {T : TameSys C}

namespace RTame

variable [T.Law] {X : I → DSeq C}

theorem reindex (h : RTame T u X) (e : J → I) :
    RTame T (fun i => u (e i)) (fun i => X (e i)) where
  format := h.format.comp e
  obj := h.obj.reindex fun p : Σ i, (X (e i)).ι => ⟨e p.1, p.2⟩

theorem mono (h : RTame T u X) (hv : Poly v u) : RTame T v X where
  format := h.format.mono hv
  obj := h.obj.mono (by
    apply Poly.add
    · apply ((hv.comp Sigma.fst).abs).mono
      exact (Poly.refl _).of_le' (fun _ => le_add_of_nonneg_right (ell_nonneg _))
    · exact (Poly.refl _).of_le' (fun _ => by
        rw [abs_of_nonneg (ell_nonneg _)]
        exact le_add_of_nonneg_left (abs_nonneg _)))

theorem rseq (h : RTame T u X) (i : I) : RSeq T (X i) :=
  (h.reindex (fun _ : Unit => i)).mono (.const _ _)

theorem const {X : DSeq C} (h : RSeq T X) (u : I → ℝ) :
    RTame T u (fun _ => X) :=
  (h.reindex (fun _ : I => ())).mono (.const _ _)

theorem get (h : RTame T u X) (x : ∀ i, (X i).ι)
    (hx : Moderate u fun i => (X i).d (x i)) :
    T.GoodObj u (fun i => (X i).obj (x i)) :=
  (h.obj.reindex (fun i => ⟨i, x i⟩)).mono ((Poly.refl _).abs.add hx.ell)

theorem glue (p : I → Prop)
    (hp : RTame T (fun i : {i // p i} => u i) (fun i => X i))
    (hn : RTame T (fun i : {i // ¬p i} => u i) (fun i => X i)) :
    RTame T u X where
  format := by
    obtain ⟨P, hP⟩ := hp.format
    obtain ⟨Q, hQ⟩ := hn.format
    refine ⟨P+Q, ?_⟩
    rintro ⟨i,n⟩
    by_cases h : p i
    · exact (hP (⟨i,h⟩,n)).trans (le_add_of_nonneg_right (Q.nonneg _))
    · exact (hQ (⟨i,h⟩,n)).trans (le_add_of_nonneg_left (P.nonneg _))
  obj := by
    apply TameSys.GoodObj.glue (fun i => p i.1)
    · exact hp.obj.reindex fun i : {q : Σ i, (X i).ι // p q.1} => ⟨⟨_,i.property⟩, i.val.2⟩
    · exact hn.obj.reindex fun i : {q : Σ i, (X i).ι // ¬ p q.1} => ⟨⟨_,i.property⟩, i.val.2⟩

end RTame

variable [RankCat C]
open RankCat

namespace Charged

variable {X Y : I → C} {w w' : I → ℝ} {f g : ∀ i, X i ⟶ Y i}

theorem reindex (h : Charged u w f) (e : J → I) :
    Charged (fun i => u (e i)) (fun i => w (e i)) (fun i => f (e i)) :=
  ⟨h.choose, fun i => h.choose_spec (e i)⟩

theorem mono (h : Charged u w f) (hv : Poly v u) : Charged v w f := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := hv
  refine ⟨p.comp (q + .id), fun i t ht hr => (hp i t ht hr).trans (p.mono ?_)⟩
  have ht' := le_add_of_nonneg_left (a := t) (abs_nonneg (v i))
  exact add_le_add ((hq i).trans (q.mono (by linarith))) (ht'.trans (le_max_right ..))

theorem of_le (h : Charged u w f) (hw : ∀ i, w i ≤ w' i) : Charged u w' f :=
  ⟨h.choose, fun i t ht hr => (neg_le_neg (hw i)).trans (h.choose_spec i t ht hr)⟩

theorem of_rank_le (h : Charged u w f) {X' Y' : I → C} {g : ∀ i, X' i ⟶ Y' i}
    (hg : ∀ i, rk (g i) ≤ rk (f i)) : Charged u w g :=
  ⟨h.choose, fun i t ht hr => h.choose_spec i t ht (hr.trans_le (hg i))⟩

theorem of_literal {p} (hp : Poly u p) (h : ∀ i, f i ≠ 0 → -w i ≤ p i) :
    Charged u w f := by
  obtain ⟨P,hP⟩ := hp
  refine ⟨P, fun i t ht hr => (h i ?_).trans ?_⟩
  · intro eq; rw [eq,rk_zero] at hr
    exact hr.not_ge (Real.exp_pos _).le
  · exact (le_abs_self _).trans ((hP i).trans (P.mono (by linarith)))

theorem zero : Charged u w (fun i => (0 : X i ⟶ Y i)) :=
  of_literal (.const _ 0) fun _ h => (h rfl).elim

theorem neg (h : Charged u w f) : Charged u w (fun i => -f i) :=
  h.of_rank_le fun _ => (rk_neg _).le

theorem glue (p : I → Prop)
    (hp : Charged (fun i : {i // p i} => u i) (fun i => w i) (fun i => f i))
    (hn : Charged (fun i : {i // ¬p i} => u i) (fun i => w i) (fun i => f i)) :
    Charged u w f := by
  obtain ⟨P,H⟩ := hp
  obtain ⟨Q,K⟩ := hn
  refine ⟨P+Q, fun i t ht hr => ?_⟩
  by_cases h : p i
  · exact (H ⟨i,h⟩ t ht hr).trans (le_add_of_nonneg_right (Q.nonneg _))
  · exact (K ⟨i,h⟩ t ht hr).trans (le_add_of_nonneg_left (P.nonneg _))

theorem sum {J : I → Type} [∀ i, Fintype (J i)] {f : ∀ i, J i → (X i ⟶ Y i)}
    (hc : Moderate u fun i => Fintype.card (J i))
    (h : Charged (fun p : Σ i, J i => u p.1) (fun p => w p.1) (fun p => f p.1 p.2)) :
    Charged u w (fun i => ∑ j, f i j) := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨Q,hQ⟩ := hc
  refine ⟨P.comp (.id + Q), fun i t ht hr => ?_⟩
  let n : ℝ := Fintype.card (J i)
  let s := t + ell n
  have : ∃ j, Real.exp (-s) < rk (f i j) := by
    by_contra! bad
    apply hr.not_ge
    calc
      _ ≤ ∑ j, rk (f i j) := norm_sum_le Finset.univ (f i)
      _ ≤ ∑ _ : J i, Real.exp (-s) := Finset.sum_le_sum fun j _ => bad j
      _ = n * Real.exp (-s) := by simp [n]
      _ ≤ Real.exp (ell n) * Real.exp (-s) := by
        rw [exp_ell]
        gcongr
        linarith [le_abs_self n]
      _ = _ := by rw [← Real.exp_add]; dsimp [s]; congr 1; ring
  obtain ⟨j,hj⟩ := this
  refine (hP ⟨i,j⟩ s (ht.trans (le_add_of_nonneg_right (ell_nonneg _))) hj).trans
    (P.mono ?_)
  dsimp only [s]; rw [← add_assoc]
  exact add_le_add (le_max_right ..)
    ((le_abs_self _).trans ((hQ i).trans (Q.mono (by linarith))))

theorem add (h : Charged u w f) (k : Charged u w g) :
    Charged u w (fun i => f i + g i) := by
  let F (i : I) (j : Bool) := if j then f i else g i
  have : Charged u w (fun i => ∑ j, F i j) := by
    refine sum (.const ..) (glue (fun p => p.2) ?_ ?_)
    · exact (h.reindex (fun i : {p : Σ _ : I, Bool // p.2} => i.val.1)).of_rank_le
        fun i => by dsimp [F]; rw [_root_.ite_eq_left i.property]
    · exact (k.reindex (fun i : {p : Σ _ : I, Bool // ¬p.2} => i.val.1)).of_rank_le
        fun i => by dsimp [F]; rw [_root_.ite_eq_right i.property]
  simpa [F] using this

end Charged

variable {X Y : I → DSeq C} {F G : ∀ i, Mat (X i) (Y i)}

namespace RWt

theorem congr (h : RWt T r u l F) (e : ∀ i, F i = G i) : RWt T r u l G :=
  funext e ▸ h

theorem weaken (h : RWt T r u l F) (e : ∀ i, l i ≤ m i) :
    RWt T r u m F :=
  { h with charge := h.charge.of_le fun _ => Label.phi_mono (e _) .. }

variable [T.Law]

theorem relax (h : RWt T r u l F) (e : r ≤ r') : RWt T r' u l F :=
  { h with entries := h.entries.mono (Entry.poly_relax_rparam _ e) }

theorem reindex (h : RWt T r u l F) (e : J → I) :
    RWt T r (fun i => u (e i)) (fun i => l (e i)) (fun i => F (e i)) where
  source := h.source.reindex e
  target := h.target.reindex e
  entries := h.entries.reindex (Entry.map e)
  charge := h.charge.reindex (Entry.map e)

theorem mono (h : RWt T r u l F) (hv : Poly v u) : RWt T r v l F where
  source := h.source.mono hv
  target := h.target.mono hv
  entries := h.entries.mono (Entry.poly_rparam hv _)
  charge := h.charge.mono (Entry.poly_param hv)

theorem bound (h : RWt T r u l F) (i : I) : RBound T r (l i) (F i) :=
  (h.reindex (fun _ : Unit => i)).mono (.const _ _)

theorem const {X Y : DSeq C} {l} {F : Mat X Y}
    (h : RBound T r l F) (u : I → ℝ) :
    RWt T r u (fun _ => l) (fun _ => F) :=
  (h.reindex (fun _ : I => ())).mono (.const _ _)

theorem zero (h : RTame T u X) (k : RTame T u Y) :
    RWt T r u l (fun i => (0 : Mat (X i) (Y i))) :=
  ⟨h, k, .zero, .zero⟩

theorem neg (h : RWt T r u l F) : RWt T r u l (fun i => -F i) :=
  ⟨h.source, h.target, h.entries.neg, h.charge.neg⟩

theorem add (h : RWt T r u l F) (k : RWt T r u l G) :
    RWt T r u l (fun i => F i + G i) :=
  ⟨h.source, h.target, h.entries.add k.entries, h.charge.add k.charge⟩

theorem add_sup (h : RWt T r u l F) (k : RWt T r u m G) :
    RWt T r u (fun i => l i ⊔ m i) (fun i => F i + G i) :=
  (h.weaken (fun _ => le_sup_left)).add (k.weaken fun _ => le_sup_right)

theorem sub (h : RWt T r u l F) (k : RWt T r u l G) :
    RWt T r u l (fun i => F i - G i) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mask (h : RWt T r u l F)
    (k : ∀ i y x, G i y x = F i y x ∨ G i y x = 0) :
    RWt T r u l G where
  source := h.source
  target := h.target
  entries := by
    apply TameSys.Law.glue (fun e => G e.i e.y e.x = F e.i e.y e.x)
    · exact (h.entries.reindex Subtype.val).congr fun i => i.property.symm
    · exact TameSys.Law.zero.congr fun i => ((k ..).resolve_left i.property).symm
  charge := h.charge.of_rank_le fun e => by
    rcases k e.i e.y e.x with hk|hk
    · rw [hk]
    · rw [hk,rk_zero]
      exact rk_nonneg _

theorem glue (p : I → Prop)
    (hp : RWt T r (fun i : {i // p i} => u i) (fun i => l i) (fun i => F i))
    (hn : RWt T r (fun i : {i // ¬p i} => u i) (fun i => l i) (fun i => F i)) :
    RWt T r u l F where
  source := .glue p hp.source hn.source
  target := .glue p hp.target hn.target
  entries := .glue (fun e => p e.i)
    (hp.entries.reindex (fun e : {e : MEntry X Y // p e.i} =>
      ⟨⟨_, e.property⟩, e.val.x, e.val.y⟩))
    (hn.entries.reindex (fun e : {e : MEntry X Y // ¬p e.i} =>
      ⟨⟨_, e.property⟩, e.val.x, e.val.y⟩))
  charge := .glue (fun e => p e.i)
    (hp.charge.reindex (fun e : {e : MEntry X Y // p e.i} =>
      ⟨⟨_, e.property⟩, e.val.x, e.val.y⟩))
    (hn.charge.reindex (fun e : {e : MEntry X Y // ¬p e.i} =>
      ⟨⟨_, e.property⟩, e.val.x, e.val.y⟩))

theorem sum (hX : RTame T u X) (hY : RTame T u Y)
    {J : I → Type} [∀ i, Fintype (J i)] {F : ∀ i, J i → Mat (X i) (Y i)}
    (hc : Moderate u fun i => Fintype.card (J i))
    (h : RWt T r (fun p : Σ i, J i => u p.1) (fun p => l p.1) (fun p => F p.1 p.2)) :
    RWt T r u l (fun i => ∑ j, F i j) where
  source := hX
  target := hY
  entries := by
    simp only [Mat.sum_apply]
    exact .sum (((hc.comp Entry.i).mono (Entry.poly u)).mono (Entry.poly_rparam_param u r))
      (h.entries.reindex (fun p : Σ e : MEntry X Y, J e.i => ⟨⟨p.1.i, p.2⟩, p.1.x, p.1.y⟩))
  charge := by
    simp only [Mat.sum_apply]
    exact .sum ((hc.comp Entry.i).mono (Entry.poly u))
      (h.charge.reindex (fun p : Σ e : MEntry X Y, J e.i => ⟨⟨p.1.i, p.2⟩, p.1.x, p.1.y⟩))

omit [T.Law] in
theorem smul {R : Type*} [Semiring R] [Linear R C] [T.Scalars R]
    (h : RWt T r u l F) (a : R) : RWt T r u l (fun i => a • F i) where
  source := h.source
  target := h.target
  entries := h.entries.smul a
  charge := h.charge.of_rank_le fun e => by
    have k := rk_comp_le_left (F e.i e.y e.x)
      (a • (𝟙 _ : (Y e.i).obj e.y ⟶ (Y e.i).obj e.y))
    rw [Linear.comp_smul, Category.comp_id] at k
    exact k

end RWt

omit [RankCat C] in
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.TameSys.GoodObj.eqToHom [T.Law] {X Y : I → C}
    (hX : T.GoodObj u X) (e : ∀ i, X i = Y i) :
    T.GoodMap u (fun i => eqToHom (e i)) := by
  cases funext e
  exact hX.id

omit [RankCat C] in
theorem RTame.entry_src [T.Law] (hX : RTame T u X) (r : Regime) (Y) :
    T.GoodObj (Entry.rparam u r) (fun e : MEntry X Y => (X e.i).obj e.x) :=
  ((hX.reindex (fun e : MEntry X Y => e.i)).mono ((Entry.poly u).mono (Entry.poly_rparam_param u r))).get
    Entry.x ((Entry.moderate_x u).mono (Entry.poly_rparam_param u r))

omit [RankCat C] in
theorem RTame.entry_tgt [T.Law] (hY : RTame T u Y) (r : Regime) (X) :
    T.GoodObj (Entry.rparam u r) (fun e : MEntry X Y => (Y e.i).obj e.y) :=
  ((hY.reindex (fun e : MEntry X Y => e.i)).mono ((Entry.poly u).mono (Entry.poly_rparam_param u r))).get
    Entry.y ((Entry.moderate_y u).mono (Entry.poly_rparam_param u r))

variable [T.Law]

theorem RWt.of_partial_id (hX : RTame T u X) (hY : RTame T u Y)
    (h : ∀ i y x, F i y x ≠ 0 →
      (∃ e, F i y x = eqToHom e) ∧ ↑((X i).d x) ≤ (l i).s ((Y i).d y)) :
    RWt T r u l F where
  source := hX
  target := hY
  entries := by
    apply TameSys.Law.glue fun e => F e.i e.y e.x = 0
    · exact TameSys.Law.zero.congr fun i => i.property.symm
    · choose e he using fun i : {e : MEntry X Y // F e.i e.y e.x ≠ 0} => (h _ _ _ i.property).1
      exact (((hX.entry_src r Y).reindex Subtype.val).eqToHom e).congr fun i => (he i).symm
  charge := .of_literal (.const _ 0) fun e hn => by
    rw [Label.phi_eq_zero (h _ _ _ hn).2]; simp

theorem RWt.id (hX : RTame T u X) :
    RWt T r u (fun _ => Label.basic) (fun i => Mat.id (X i)) :=
  .of_partial_id hX hX fun i y x hn => by
    obtain rfl : y = x := by_contra fun ne => hn (Mat.id_ne ne)
    exact ⟨⟨rfl, Mat.id_self _⟩, by simp⟩

/-- H → L if source nonnegative. -/
theorem RWt.upgrade_L (h : RWt T .H u l F) (hp : ∀ i x, 0 ≤ (X i).d x) :
    RWt T .L u l F where
  source := h.source
  target := h.target
  entries := by
    refine h.entries.mono ((Poly.refl _).congr ?_)
    intro e
    have hx : 0 ≤ (e.dx : ℝ) := by exact_mod_cast hp e.i e.x
    simp [Entry.rparam, Regime.param, hx]
  charge := h.charge

/-- G → H if target nonpositive. -/
theorem RWt.upgrade_H (h : RWt T .G u l F) (hp : ∀ i x, (Y i).d x ≤ 0) :
    RWt T .H u l F where
  source := h.source
  target := h.target
  entries := by
    refine h.entries.mono ((Poly.refl _).congr ?_)
    intro e
    have hx : (e.dy : ℝ) ≤ 0 := by exact_mod_cast hp e.i e.y
    simp [Entry.rparam, Regime.param, hx]
  charge := h.charge

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
