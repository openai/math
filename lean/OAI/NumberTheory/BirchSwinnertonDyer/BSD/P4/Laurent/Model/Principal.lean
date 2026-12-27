module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Edge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.Model.ModelTail

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
open BSD.P4.Wide

universe v w
variable {C : Type w} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [BSD.IsTopCat C]
variable {V : Type}

namespace BSD.P4.Laurent.Model

namespace Principal
section

variable {X : Wide V C} {c : X.Coords} {s : Finset V} {a b : Pole V}
variable (M : Model c s a) (F : X.Frame) {k : s → ℤ}
variable (e : M.Edge b k)

/-! A left inverse: enlarge to any sufficiently wide uniform cap,
where sections are an actual Γ tail. -/

def place : s := ⟨_,(Classical.choose_spec M.nonempty)⟩

include e in
lemma edge_le : b ≤ fill s a (M.cost k) := by
  intro v
  by_cases h : v ∈ s
  · have hp := (M.abs_le_cost (k := k) ⟨v,h⟩)
    have hp' : -(k ⟨v,h⟩ : ℝ) ≤ M.cost k := by
      exact_mod_cast (neg_le.mpr (abs_le.mp hp).1)
    rw [e.edge,neg_neg] at hp'
    simpa [h] using hp'
  · rw [fill_notMem _ _ _ h,e.closed h]

def left : M.Γ ⟶ core (X.E b) :=
  M.Γ.proj _ ≫ M.fullInv (M.H_le_cost (k := k)) ≫
    coreMap (F.pull e.high (edge_le M e) (place M)).retraction

lemma embed_left : M.embed e.high e.covers ≫ left M F e = 𝟙 _ := by
  have h := edge_le M e
  rw [← M.inc_embed e.high h (covers_fill ..),Category.assoc,left]
  have t := (M.tailIso (M.H_le_cost (k := k))).hom_inv_id
  change (M.embed (e.high.mono h) (covers_fill ..) ≫ M.Γ.proj _) ≫ M.fullInv M.H_le_cost = _ at t
  rw [← Category.assoc (M.embed ..), ← Category.assoc (_ ≫ M.Γ.proj _), t,
    Category.id_comp,coreMap_comp,(F.pull e.high h (place M)).id,coreMap_id]

/-! Image of sections: no principal parts. -/

lemma kernelCore {U : C} (f : core U ⟶ M.Γ)
    (h : f ≫ M.principal k = 0) :
    ∃ g, g ≫ M.embed e.high e.covers = f := by
  obtain ⟨z,hz,hc,u,rfl⟩ := M.exists_embed f
  have hb : (Global.of hz u).Bound b := by
    intro v
    by_cases hv : v ∈ s
    · let w : s := ⟨v,hv⟩
      change (atBand hz u w).Depth (-b w)
      rw [← e.edge w, ← (c.band w).col_allows, c.col_atBand]
      rw [principal,Category.assoc,M.embed_incl_assoc, ← Category.assoc] at h
      intro y x ne _
      by_contra! bad
      have t := ent_congr h (⟨⟨w,y⟩,bad⟩) x
      rw [comp_proj_apply] at t
      rw [← c.expandAll_σπ _ _ w, ← Category.assoc,comp_σπ_apply] at ne
      exact ne t
    · rw [e.closed hv]
      exact (Global.of_bound hz u v).mono (neg_le_neg (hc hv))
  obtain ⟨g,p⟩ := hb.exists_of e.high
  refine ⟨coreMap g, ?_⟩
  rw [← cancel_mono (M.exp (place M)),Category.assoc,Category.assoc,M.embed_exp,M.embed_exp,
    ← c.col_atBand, ← c.col_atBand, ← Global.of_view, ← Global.of_view,p]


include F in
lemma kernel {D : DSeq C} (f : D ⟶ M.Γ) (h : f ≫ M.principal k = 0) :
    ∃ g, g ≫ M.embed e.high e.covers = f := by
  refine ⟨f ≫ left M F e, ιCore_ext (fun x => ?_)⟩
  obtain ⟨g,p⟩ := kernelCore M e (D.ιCore x ≫ f) (by simp [h])
  rw [Category.assoc f, ← Category.assoc, ← p, Category.assoc,
    ← Category.assoc (M.embed ..), embed_left, Category.id_comp]

/-! Each coordinate of fronts lifts by bumping just there. -/

section
variable (x : (M.fronts k).ι)

abbrev v : s := x.1.1
abbrev n : ℤ := x.1.2

abbrev pole (_e : M.Edge b k) (x : (M.fronts k).ι) : Pole V :=
  b.update (v M x) (- (n M x : ℝ))

lemma bump : Bump (v M x).val b (pole M e x) :=
  Bump.update (le_neg.mpr (by
    rw [← e.edge (v M x)]
    exact Int.cast_le.mpr x.2.le))

lemma covers : Covers s a (pole M e x) :=
  fun w hw => by
    rw [pole,update_of_ne,e.closed hw]
    rintro rfl; exact hw (v M x).property

lemma high : X.High (pole M e x) := e.high.mono (bump M e x).le

lemma neg : (n M x : ℝ) = -pole M e x (v M x) := by
  rw [pole,update_self_apply,neg_neg]

def transfer : Splitting (X.inc e.high (bump M e x).le)
    (X.read _ (k (v M x)) (high M e x) (neg M e x).le) :=
  F.bump' e.high (bump M e x) (neg M e x) (e.edge (v M x))

def insert : core ((M.fronts k).obj x) ⟶ core (X.E (pole M e x)) :=
  (X.areas s (v M x)).ιCore (n M x) ≫
    (c.band (v M x)).proj (n M x) (k (v M x)) ≫
    coreMap (transfer M F e x).s

/-- Lift of one column. -/
def column : core ((M.fronts k).obj x) ⟶ M.Γ :=
  insert M F e x ≫ M.embed (high M e x) (covers M e x)

lemma band_copy :
    column M F e x ≫ M.exp (v M x) ≫
      (X.areas s (v M x)).mask ((X.areas s (v M x)).mid (n M x) (k (v M x))) =
    (X.areas s (v M x)).ιCore (n M x) := by
  rw [column,insert]
  simp only [Category.assoc]
  rw [M.embed_exp_assoc, ← (c.band _).proj_incl (n M x) (k (v M x)),
      c.expand_proj_assoc _ _ (neg M e x).le,coreMap_comp_assoc,
      (transfer M F e x).s_p,coreMap_id,Category.id_comp,
      Band.Coords.proj_incl, ιCore_mask]
  exact ⟨le_rfl,x.2⟩

lemma insert_allows : (insert M F e x).Allows 0 0 :=
  fun _ _ _ _ => le_rfl

lemma column_allows (p : V) {d : ℤ} (hd : (d : ℝ) ≤ -pole M e x p) :
    (column M F e x ≫ M.exp p).Allows 0 d := by
  rw [column, Category.assoc,M.embed_exp]
  exact (insert_allows ..).comp (c.expand_allows p _ hd)

lemma component (y : (X.areas s (v M x)).ι) (hy : y < k (v M x)) :
    (column M F e x ≫ M.exp (v M x)) y () =
    (X.areas s (v M x)).ιCore (n M x) y () := by
  rcases le_or_gt (n M x) y with h|h
  · rw [← band_copy M F e x, ← Category.assoc,comp_mask_apply _ _ _ _ ⟨h,hy⟩]
  · rw [(column_allows M F e x (v M x) (neg M e x).le).eq_zero le_rfl h]
    simp [h.ne]


lemma column_principal :
    column M F e x ≫ M.principal k = (M.fronts k).ιCore x := by
  rw [principal, ← Category.assoc,
    ← ιCore_proj (X.LA s) (M.before k) x.2]
  refine col_ext ?_
  rintro ⟨⟨p,y⟩,hy⟩
  rw [comp_proj_apply,comp_proj_apply, ← comp_σπ_apply, ← comp_σπ_apply,
    Category.assoc,M.incl_σπ,
    ← ιCore_σι (X.areas s) (v M x) (n M x),Category.assoc]
  obtain rfl|hp := eq_or_ne p (v M x)
  · rw [σι_σπ,Category.comp_id]
    exact component M F e x y hy
  · rw [σι_σπ_ne _ (Ne.symm hp),Limits.comp_zero]
    have a : (k p : ℝ) ≤ -pole M e x p := by
      rw [e.edge p,pole,update_of_ne _ _ (Subtype.coe_injective.ne hp)]
    exact (column_allows M F e x p a).eq_zero le_rfl hy


lemma n_lt_cost : n M x < M.cost k :=
  x.2.trans_le (abs_le.mp (M.abs_le_cost _)).2

lemma column_low : (column M F e x).Allows 0 (n M x - 2*M.cost k) := by
  have t : n M x - 2*M.cost k ≤ -M.cost k := by have := n_lt_cost M x; omega
  apply (insert_allows M F e x).comp
  apply M.embed_allows _ _ (t.trans (neg_nonpos.mpr M.cost_pos.le))
  intro p hp
  obtain rfl|hne := eq_or_ne p (v M x).val
  · rw [← neg,Int.cast_le]
    exact sub_le_self _ (by have pos : 0 < M.cost k := M.cost_pos; omega)
  · rw [pole,update_of_ne _ _ hne, ← e.edge ⟨p,hp⟩,Int.cast_le]
    exact t.trans (abs_le.mp (M.abs_le_cost _)).1

end

def right : M.fronts k ⟶ M.Γ :=
  fromCols (column M F e) fun _ => ⟨M.cost k, fun x hx => ((n_lt_cost M x).not_ge hx).elim⟩

lemma right_principal : right M F e ≫ M.principal k = 𝟙 _ := by
  apply ιCore_ext
  intro x
  rw [right,ιCore_fromCols_assoc,column_principal,Category.comp_id]

def split : Splitting (M.embed e.high e.covers) (M.principal k) :=
  Splitting.adjust (left M F e) (right M F e)
    (embed_left M F e) (right_principal M F e) (M.embed_principal e) (kernel M F e)


lemma right_drop : (right M F e).Drop (2 * (M.cost k : ℝ)) := by
  intro y x ne
  rw [right,fromCols_apply] at ne
  have t : (M.fronts k).d x - 2*M.cost k ≤ M.Γ.d y :=
    column_low M F e x ne le_rfl
  norm_cast
  omega
end

/-! Tameness. -/
section

variable {I J : Type} {T : TameSys C} [T.Law] {h : V → ℝ} {u : I → ℝ}
  {X : I → Wide V C} {c : ∀ i, (X i).Coords}
  {s : I → Finset V} {a b : I → Pole V}
  {M : ∀ i, Model (c i) (s i) (a i)} {F : ∀ i, (X i).Frame}
  {k : ∀ i, s i → ℤ}
  (hM : Tame T h u M) (hF : Frame.Tame T h u F) (mb : SmallPole h u b)
  (e : ∀ i, (M i).Edge (b i) (k i))

include hM hF mb

lemma tame_left : DSeq.Tame T u (fun i => left (M i) (F i) (e i)) := by
  have md := hM.cost mb e
  have mv := hM.ms.mem (v := fun i => (place (M i)).val) (fun i => (place (M i)).property)
  exact (DSeq.Tame.proj hM.Γ _).comp ((hM.fullInv md (fun i => (M i).H_le_cost)).comp
    (.coreMap
      (hM.obj.here.E (hM.fill md) (fun i => (M i).high_int (M i).H_le_cost))
      (hM.obj.here.E mb (fun i => (e i).high))
      (hF.pull mv mb (hM.fill md) _ _)))

lemma tame_column (x : ∀ i, ((M i).fronts (k i)).ι)
    (mx : Moderate u fun i => n (M i) (x i)) :
    DSeq.Tame T u (fun i => column (M i) (F i) (e i) (x i)) := by
  have mv := hM.ms.mem (v := fun i => (v (M i) (x i)).val)
    (fun _ => (v _ _).property)
  have mk : Moderate u (fun i => k i (v (M i) (x i))) :=
    (mb.eval _).neg.congr (fun i => ((e i).edge _).symm)
  have mp : SmallPole h u (fun i => pole (M i) (e i) (x i)) :=
    mb.update mv mx.neg
  refine DSeq.Tame.comp ?_ (hM.embed mp (fun i => high _ _ _) _)
  have hc := hM.coords.band mv
  exact (DSeq.Tame.ιCore hc.LA (fun i => n _ (x i)) mx).comp
    ((hc.proj mx mk).comp (.coreMap (hc.obj.here.B mx mk)
      (hM.obj.here.E mp (fun i => high _ _ _))
      (hF.here.bump' mv mb mp (fun i => (e i).high)
        (fun _ => bump _ _ _) (fun _ => neg _ _ _) (fun i => (e i).edge _)).s))


lemma tame_right : DSeq.Tame T u (fun i => right (M i) (F i) (e i)) := by
  apply DSeq.Tame.of_test (hM.LA.restr _) hM.Γ
    (.of_drop ((Moderate.const u 2).mul (hM.cost mb e)) (fun _ => right_drop ..))
  intro J w r hr y x my mx
  have h := tame_column (hM.test r hr) ((hF.reindex r).mono hr) ((mb.comp r).mono hr)
    (fun i => e (r i)) x mx
  simp only [right,fromCols_apply]
  exact h.get _ _ my (.const _ (0:ℤ))

lemma tame : Splitting.LiteralTame T u (fun i => split (M i) (F i) (e i)) where
  incl := hM.embed mb _ _
  proj := hM.principal k
  r := ((DSeq.Tame.id hM.Γ).sub ((hM.principal k).comp (tame_right hM hF mb e))).comp
    (tame_left hM hF mb e)
  s := tame_right hM hF mb e

end
end Principal

theorem principal_charter : Nonempty (Charter V C) :=
  ⟨⟨fun M F e => Principal.split M F e,fun h f b e => Principal.tame h f b e⟩⟩

end BSD.P4.Laurent.Model

end OAI.NumberTheory.BirchSwinnertonDyer
