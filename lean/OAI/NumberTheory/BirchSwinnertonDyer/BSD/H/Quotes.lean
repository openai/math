module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Delay

/-!
# Quotes

Our potential discount assignment is a maximal feasible one
by Zorn's lemma. We introduce a judgement saying that a state can be
produced from stocks having a given total discount, exposing a given
output symbol. Rules for stacking and post-processing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I : Type}

namespace HeightGame
open PState Set

/-! ## Maximal feasibility -/

lemma feasible_zero : Feasible (0 : Box F → ℝ) where
  nonneg := le_rfl
  bound u k d R _ _ := by simpa using (u.batch k d R).potential_nonneg

@[instance_reducible]
def Box.inputs (x : Box F) : Inputs F x.X.Label Unit where
  box _ := x
  lab _ := id
  bij := ⟨fun _ _ e => congrFun e (), fun f => ⟨f (), rfl⟩⟩

lemma Box.valid (x : Box F) {b} (h : x.X.bound ≤ b) :
    x.inputs.Valid 0 0 0 b :=
  Inputs.valid (fun _ => (Nat.zero_add _).trans_le h) (fun _ => Coeff.supp_zero _) (.zero ..)

lemma Box.unit (x : Box F) : x.inputs.batch 0 0 0 = x.X.state := by
  simp [Inputs.batch,Box.inputs]

lemma Feasible.le {f : Box F → ℝ} (h : Feasible f) (x : Box F) :
    f x ≤ x.X.state.potential := by
  have g := h.bound _ (x.valid le_rfl)
  rw [x.unit,Fintype.sum_unique] at g
  exact g

lemma discount_maximal : Maximal Feasible (discount : Box F → ℝ) := by
  apply Classical.epsilon_spec
  refine (zorn_le_nonempty₀ {f : Box F → ℝ | Feasible f} ?_ 0 feasible_zero).imp
    (fun _ h => h.2)
  intro c sub ch y hy
  have : Nonempty c := ⟨⟨y,hy⟩⟩
  have : IsDirectedOrder c := ⟨directedOn_iff_directed.mp ch.directedOn⟩
  have hf (z : c) : Feasible z.val := sub z.property
  have bd x : BddAbove (range fun z : c => z.val x) :=
    ⟨_, forall_mem_range.mpr fun z => (hf z).le x⟩
  have t x := tendsto_atTop_ciSup (fun (a b : c) h => (show a.val ≤ b.val from h) x) (bd x)
  refine ⟨fun x => ⨆ z : c, z.val x, ⟨?_,?_⟩, fun z hz x => le_ciSup (bd x) ⟨z,hz⟩⟩
  · exact fun x => ge_of_tendsto (t x) (.of_forall fun z => (hf z).nonneg x)
  · intro Λ I _ _ _ u k d R b h
    exact le_of_tendsto (tendsto_finsetSum _ (fun _ _ => t _))
      (.of_forall fun z => (hf z).bound u h)

lemma feasible : Feasible (discount : Box F → ℝ) := discount_maximal.1

/-! ## Quoted discounts -/

end HeightGame

namespace Stock
open HeightGame PState

def box (X : Stock F A) : Box F := ⟨_,X⟩

def rebate (X : Stock F A) : ℝ := discount X.box

lemma rebate_nonneg (X : Stock F A) : 0 ≤ X.rebate :=
  feasible.nonneg X.box

lemma height_def (X : Stock F A) : X.height = X.state.potential - X.rebate := rfl

lemma CoreImpl.height_nonneg (X : Stock F A) : 0 ≤ X.height :=
  sub_nonneg.mpr (feasible.le X.box)

end Stock
namespace PState
open HeightGame

/-- Produce S from inputs through the cut b with total discount d,
with input symbols reading f. -/
def Quote (S : PState F Λ) (b : ℕ) (f : Λ → A) (d : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (u : Inputs F Λ I) (k : I → ℕ) (v : I → Coeff Base)
    (R : PState F Λ),
    u.Valid k v R b ∧ S = u.batch k v R ∧ Reads u.tuple f ∧ d = ∑ i, discount (u.box i)

namespace Quote
variable {S : PState F Λ} {b : ℕ} {f : Λ → A} {d : ℝ}

lemma le [Finite Λ] [Nonempty Λ] (h : S.Quote b f d) : d ≤ S.potential := by
  obtain ⟨_,_,u,_,_,_,h,rfl,_,rfl⟩ := h
  exact feasible.bound u h

lemma read (h : S.Quote b f d) {g : Λ → B} (r : Reads f g) : S.Quote b g d := by
  obtain ⟨_,_,_,_,_,_,h,rfl,p,rfl⟩ := h
  exact ⟨_,_,_,_,_,_,h,rfl,p.trans r,rfl⟩

lemma delay (h : S.Quote b f d) (k : ℕ) : (S.delay k).Quote (k+b) f d := by
  obtain ⟨_,_,_,_,_,_,h,rfl,p,rfl⟩ := h
  exact ⟨_,_,_,_,_,_,h.delay k, Inputs.batch_delay .., p,rfl⟩

lemma shift (h : S.Quote b f d) {v : Coeff Base} (g : v.Supp (Set.Ici b)) :
    (S.shift v).Quote b f d := by
  obtain ⟨_,_,_,_,_,_,h,rfl,p,rfl⟩ := h
  exact ⟨_,_,_,_,_,_,h.move g, Inputs.batch_shift .., p,rfl⟩

lemma add (h : S.Quote b f d) {R : PState F Λ} (r : R.Later b f) :
    Quote (S+R) b f d := by
  obtain ⟨_,_,_,_,_,_,h,rfl,p,rfl⟩ := h
  exact ⟨_,_,_,_,_,_,h.add (r.mono le_rfl p), add_assoc .., p,rfl⟩

lemma of_stock (X : Stock F A) (e : X.bound ≤ b) :
    X.state.Quote b X.sym X.rebate :=
  ⟨_,_,_,_,_,_, X.box.valid e, X.box.unit.symm,
    fun _ _ h => congrFun h (), by rw [Fintype.sum_unique]; rfl⟩

lemma send (X : Stock F A) {k : ℕ} {v : Coeff Base}
    (e : k + X.bound ≤ b) (g : v.Supp (Set.Ici b)) :
    (X.send k v).Quote b X.sym X.rebate := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ b by omega)
  exact ((of_stock X (Nat.le_of_add_le_add_left e)).delay _).shift g

end Quote
end PState

/-! ## Stacking quotes -/

namespace PState.Rack
open HeightGame

variable {D E : I → Type} (g : Rack Λ D)
  {J : I → Type} (u : ∀ i, Inputs F (D i) (J i))

private def combine : Inputs F Λ (Sigma J) where
  box j := (u j.1).box j.2
  lab j l := (u j.1).lab j.2 (g.p j.1 l)
  bij := by
    constructor
    · intro _ _ h
      exact g.bij.1 <| funext fun i => (u i).bij.1 (funext fun j => congrFun h ⟨i,j⟩)
    · intro f
      choose a ha using fun i => (u i).bij.2 (fun j => f ⟨i,j⟩)
      obtain ⟨l,e⟩ := g.bij.2 a
      refine ⟨l,funext ?_⟩
      rintro ⟨i,j⟩
      change (u i).lab j (g.p i l) = _
      rw [show g.p i l = a i from congrFun e i]
      exact congrFun (ha i) j

private lemma tracks (i) : Reads (g.combine u).tuple ((u i).tuple ∘ g.p i) :=
  fun _ _ h => funext fun j => congrFun h ⟨i,j⟩

variable [Fintype I] {b : ℕ} (k : ∀ i, J i → ℕ) (v : ∀ i, J i → Coeff Base)
  (R : ∀ i, PState F (D i))

private lemma valid (h : ∀ i, (u i).Valid (k i) (v i) (R i) b) :
    (g.combine u).Valid (fun j => k j.1 j.2) (fun j => v j.1 j.2) (g.pile R) b :=
  Inputs.valid (fun _ => (h _).ends _) (fun _ => (h _).shift _)

    (.sum fun i _ => ((h i).later.pull _).mono le_rfl (g.tracks u i))

private lemma batch [∀ i, Fintype (J i)] :
    g.pile (fun i => (u i).batch (k i) (v i) (R i)) =
      (g.combine u).batch (fun j => k j.1 j.2) (fun j => v j.1 j.2) (g.pile R) := by
  simp only [pile,Inputs.batch,pull_add_state,pull_sum,pull_pull,
    Finset.sum_add_distrib,Fintype.sum_sigma]
  rfl

lemma pile_quote {S : ∀ i, PState F (D i)} {f : ∀ i, D i → E i} {d : I → ℝ}
    (h : ∀ i, (S i).Quote b (f i) (d i)) :
    (g.pile S).Quote b (g.vec f) (∑ i, d i) := by
  choose J jfin u k v R hv e reads sum using h
  refine ⟨Sigma J,inferInstance,_,_,_,_,g.valid u k v R hv,?_,?_,?_⟩
  · rw [funext e]
    exact g.batch ..
  · exact g.vec_reads fun i => (g.tracks u i).trans ((reads i).pull _)
  · rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl (fun i _ => sum i)

end PState.Rack

namespace PState.Sockets

variable [Fintype I] (g : Rack Λ (Sockets (I := I) A B)) {D : Type}
    {S : PState F A} {T : I → PState F B}
    {x : A → C} {y : I → B → D} {b : ℕ}
    {d : ℝ} {m : I → ℝ}

lemma quote (a : S.Quote b x d) (h : ∀ i, (T i).Quote b (y i) (m i)) :
    (g.pile (states S T)).Quote b (g.vec (funcs x y)) (d + ∑ i, m i) := by
  let t (i : Option I) := i.elim d m
  rw [show d + ∑ i, m i = ∑ j, t j from (Fintype.sum_option t).symm]
  apply g.pile_quote
  rintro (_|i)
  · exact a
  · exact h i

lemma cut (a : S.Cut b x) (h : ∀ i, (T i).Cut b (y i)) :
    (g.pile (states S T)).Cut b (g.vec (funcs x y)) := by
  apply g.cut
  rintro (_|i)
  · exact a
  · exact h i

lemma later (a : S.Later b x) (h : ∀ i, (T i).Later b (y i)) :
    (g.pile (states S T)).Later b (g.vec (funcs x y)) := by
  apply g.later
  rintro (_|i)
  · exact a
  · exact h i

end PState.Sockets

/-! ## Extractors (definitions) -/

open PState Set

namespace HeightGame

/-- Auxiliary-slot background. -/
structure Sidecar (F : Type) [Field F] [NumberField F] [Places F] where
  D : Type
  [finite : Finite D]
  [nonempty : Nonempty D]
  S : PState F D
  A : Type
  f : D → A
  discount : ℝ

attribute [instance] Sidecar.finite Sidecar.nonempty

/-- An extractor stage driven by Y-copies and an auxiliary stratum.
Y-copies synchronized; auxiliary production completes before copies
start. The auxiliary discount is quotable over that whole range of cuts. -/
structure Extractor (Y : Stock F A) where
  I : Type
  [lanes : Fintype I]
  [pos : Nonempty I]
  aux : Sidecar F
  m : ℕ
  cut_aux : aux.S.Cut (m+Y.bound) aux.f
  quote_aux (c : ℕ) (hc : c ≤ Y.bound) : aux.S.Quote (m+c) aux.f aux.discount
  d : I → Coeff Base
  shift (i : I) : (d i).Supp (Ici (m+Y.bound))
  Λ : Type
  [finite : Finite Λ]
  [nonempty : Nonempty Λ]
  rack : Rack Λ (Sockets (I := I) aux.D Y.Label)
  extra : PState F Λ
  late : extra.Later (m+Y.bound) (rack.vec (Sockets.funcs aux.f (fun _ => Y.sym)))

attribute [instance] Extractor.lanes Extractor.pos Extractor.finite Extractor.nonempty

namespace Extractor
variable {Y : Stock F A} (p : Extractor Y)

abbrev key := p.rack.vec (Sockets.funcs p.aux.f (fun _ => Y.sym))

def heap (S : p.I → PState F Y.Label) := p.rack.pile (Sockets.states p.aux.S S)

def load (S : p.I → PState F Y.Label) : PState F p.Λ := p.heap S + p.extra

def start (i : p.I) := Y.send p.m (p.d i)

lemma heap_cut {S : p.I → PState F Y.Label} (h : ∀ i, (S i).Cut (p.m+Y.bound) Y.sym) :
    (p.heap S).Cut (p.m+Y.bound) p.key :=
  Sockets.cut p.rack p.cut_aux h

lemma cut_start : (p.heap p.start).Cut (p.m+Y.bound) p.key :=
  p.heap_cut (fun i => Y.cut_send le_rfl (p.shift i))

lemma load_quote {S : p.I → PState F Y.Label} {c : ℕ} {d : ℝ}
    (hc : c ≤ Y.bound) (h : ∀ i, (S i).Quote (p.m+c) Y.sym d) :
    (p.load S).Quote (p.m+c) p.key (p.aux.discount + Fintype.card p.I * d) := by
  apply PState.Quote.add _ (p.late.mono (Nat.add_le_add_left hc _) (Reads.self p.key))
  simpa using! Sockets.quote p.rack (p.quote_aux c hc) h

/-- The budget expenditure is small compared with the number of lanes. -/
def Extracts (ε : ℝ) : Prop :=
  (p.load p.start).potential < p.aux.discount + Fintype.card p.I * (Y.rebate + ε)

lemma discount_bound {ε : ℝ} (e : p.Extracts ε)
    {c : ℕ} (hc : c ≤ Y.bound) {d : ℝ} (h : Y.state.Quote c Y.sym d) :
    d < Y.rebate + ε := by
  have g (i : p.I) : (p.start i).Quote (p.m+c) Y.sym d :=
    (h.delay p.m).shift ((p.shift i).mono
      (Ici_subset_Ici.mpr (Nat.add_le_add_left hc p.m)))
  have := (p.load_quote hc g).le.trans_lt e
  exact lt_of_mul_lt_mul_left ((add_lt_add_iff_left _).mp this) (by positivity)

end Extractor
end HeightGame
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
