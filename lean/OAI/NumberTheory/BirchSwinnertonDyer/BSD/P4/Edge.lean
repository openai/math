module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.ModelTame

/-!
The high sequence over a Laurent model: interfaces.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
open BSD.P4.Wide

universe v w
variable {C : Type w} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [BSD.IsTopCat C]
variable {V : Type}

namespace BSD.P4.Wide.Splitting

variable {I : Type} {A B D : I → DSeq C}

structure LiteralTame (T : TameSys C) (u : I → ℝ) {f : ∀ i, A i ⟶ B i} {g : ∀ i, B i ⟶ D i}
    (s : ∀ i, Splitting (f i) (g i)) : Prop where
  incl : DSeq.Tame T u f
  proj : DSeq.Tame T u g
  r : DSeq.Tame T u (fun i => (s i).r)
  s : DSeq.Tame T u (fun i => (s i).s)

end BSD.P4.Wide.Splitting

namespace BSD.P4.Laurent.Model
section

variable {X : Wide V C} {c : X.Coords} {s : Finset V} {a b : Pole V}
variable (M : Model c s a) (F : X.Frame) {k : s → ℤ}

/-- A high cutoff, matching the closed pole and integral on the open places. -/
structure Edge (M : Model c s a) (b : Pole V) (k : s → ℤ) : Prop where
  high : X.High b
  closed : ∀ ⦃v⦄, v ∉ s → b v = a v
  edge (v : s) : (k v : ℝ) = -b v

theorem Edge.covers {M : Model c s a} (e : M.Edge b k) : Covers s a b :=
  fun _ h => le_of_eq (e.closed h)

theorem edge_fill {d : ℤ} (hd : M.H ≤ d) :
    M.Edge (fill s a d) (fun _ => -d) where
  high := M.high_of_le (Int.cast_le.mpr hd)
  closed _ hv := fill_notMem _ _ _ hv
  edge _ := by simp

abbrev here (_M : Model c s a) (k : s → ℤ) (x : (X.LA s).ι) := k x.1 ≤ x.2
abbrev before (_M : Model c s a) (k : s → ℤ) (x : (X.LA s).ι) := x.2 < k x.1

abbrev tails (k : s → ℤ) := (X.LA s).restr (M.here k)
abbrev fronts (k : s → ℤ) := (X.LA s).restr (M.before k)

def principal (k : s → ℤ) : M.Γ ⟶ M.fronts k :=
  M.incl ≫ (X.LA s).proj _

def tailIn (e : M.Edge b k) : core (X.E b) ⟶ M.tails k :=
  c.expandAll s e.high ≫ (X.LA s).proj _

def tailOut (k : s → ℤ) : M.tails k ⟶ M.Y :=
  (X.LA s).incl _ ≫ M.proj

lemma expandAll_here (e : M.Edge b k) {x} {j}
    (h : c.expandAll s e.high x j ≠ 0) : M.here k x := by
  rcases x with ⟨v,n⟩
  refine c.expand_allows v e.high (e.edge v).le (x:=j) ?_ le_rfl
  rwa [← c.expandAll_σπ _ _ v, comp_σπ_apply]

@[reassoc] theorem tailIn_incl (e : M.Edge b k) :
    M.tailIn e ≫ (X.LA s).incl _ = c.expandAll s e.high := by
  rw [tailIn, Category.assoc, proj_incl, comp_mask_eq_self_iff]
  intro x j
  exact M.expandAll_here e

@[reassoc] theorem here_before :
    (X.LA s).incl (M.here k) ≫ (X.LA s).proj (M.before k) = 0 :=
  incl_proj_zero _ _ _ (fun _ hv => not_lt.mpr hv)

@[reassoc] theorem embed_principal (e : M.Edge b k) :
    M.embed e.high e.covers ≫ M.principal k = 0 := by
  rw [principal,embed_incl_assoc, ← M.tailIn_incl e,
    Category.assoc,M.here_before,Limits.comp_zero]

/-- Depth loss through the edge. -/
def cost (k : s → ℤ) : ℤ :=
  max M.H (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr
    (by obtain ⟨v,h⟩ := M.nonempty; exact ⟨⟨v,h⟩⟩)) (fun v => |k v|))

lemma H_le_cost : M.H ≤ M.cost k := le_max_left ..

lemma abs_le_cost (v : s) : |k v| ≤ M.cost k :=
  le_sup_of_le_right (Finset.le_sup' (fun v => |k v|) (Finset.mem_univ v))

lemma cost_pos : 0 < M.cost k :=
  M.pos.trans_le (M.H_le_cost)

theorem cost_le {d : ℤ} (hd : M.H ≤ d) (h : ∀ v, |k v| ≤ d) : M.cost k ≤ d :=
  max_le hd (Finset.sup'_le _ _ fun v _ => h v)

end

namespace Tame

variable {I J : Type} {T : TameSys C} [T.Law] {h : V → ℝ} {u : I → ℝ}
  {X : I → Wide V C} {c : ∀ i, (X i).Coords}
  {s : I → Finset V} {a b : I → Pole V}
  {M : ∀ i, Model (c i) (s i) (a i)} {F : ∀ i, (X i).Frame}
  {k : ∀ i, s i → ℤ}
  (hM : Tame T h u M) (hF : Frame.Tame T h u F) (mb : SmallPole h u b)
  (e : ∀ i, (M i).Edge (b i) (k i))

include hM in
lemma principal (k : ∀ i, s i → ℤ) :
    DSeq.Tame T u (fun i => (M i).principal (k i)) :=
  hM.incl.comp (.proj hM.LA _)

include hM mb in
lemma tailIn :
    DSeq.Tame T u (fun i => (M i).tailIn (e i)) :=
  (hM.coords.expandAll hM.ms mb (fun i => (e i).high)).comp (.proj hM.LA _)

include hM in
lemma tailOut (k : ∀ i, s i → ℤ) :
    DSeq.Tame T u (fun i => (M i).tailOut (k i)) :=
  (DSeq.Tame.incl hM.LA _).comp hM.proj

include hM mb e in
omit [T.Law] in
lemma cost :
    Moderate u (fun i => (M i).cost (k i)) := by
  refine (hM.mH.int_max mb.moderate.ceil).of_le' (fun i => ?_)
  rw [← Int.cast_abs,Int.cast_le,abs_of_nonneg (M i).cost_pos.le]
  apply cost_le _ (le_max_left ..)
  intro v
  refine le_trans ?_ (le_max_right ..)
  rw [← Int.cast_le (R := ℝ),Int.cast_abs,(e i).edge v,abs_neg]
  exact (abs_le_height ..).trans (Int.le_ceil _)

end Tame

structure Charter (V : Type) (C : Type w) [Category.{v} C] [Preadditive C]
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] where
  split {X : Wide V C} {c : X.Coords} {s : Finset V} {a b : Pole V} {k : s → ℤ}
      (M : Model c s a) (F : X.Frame) (e : M.Edge b k) :
      Splitting (M.embed e.high e.covers) (M.principal k)
  tame {I : Type} {T : TameSys C} [T.Law] {h : V → ℝ} {u : I → ℝ}
    {X : I → Wide V C} {c : ∀ i, (X i).Coords}
    {s : I → Finset V} {a b : I → Pole V}
    {M : ∀ i, Model (c i) (s i) (a i)} {F : ∀ i, (X i).Frame}
    {k : ∀ i, s i → ℤ}
    (hM : Tame T h u M) (hF : Frame.Tame T h u F) (mb : SmallPole h u b)
    (e : ∀ i, (M i).Edge (b i) (k i)) :
    Splitting.LiteralTame T u (fun i => split (M i) (F i) (e i))

end BSD.P4.Laurent.Model

end OAI.NumberTheory.BirchSwinnertonDyer
