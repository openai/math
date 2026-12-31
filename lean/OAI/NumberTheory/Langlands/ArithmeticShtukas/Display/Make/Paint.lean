module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Panel
import OAI.NumberTheory.Langlands.Wires.Lattice

/-!
Paint calculus for the patch proof.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

open Filter bip
open scoped Topology
variable [Serre.Available.{0}] [Brew]

variable {B : Cloud} {D : DiskChart}

variable [B.Central] {P : Pod B D} {a : Band D}
variable {I : Type} {U : UFrame I}
local notation "bb" => fun _ : I => B
local notation "E" => U.brew bb
local notation "see" => U.pass bb

variable {X Y Z : (U.brew fun _ => B).N} {d ε δ : ℝ}

/-- Representable by a panel within a given oscillation budget. -/
def Paint (P : Pod B D) (p : a.Ends I → Sb ((E).W.eval d X)) (ε : ℝ) : Prop :=
  ∃ f : Panel P U X d, (∀ z, f.wave z = p z) ∧ f.Bill a ε

/-- Arrow families with painted graph at zero budget. -/
def Line (P : Pod B D) (m : a.Ends I → Mor ((E).W.eval d X) ((E).W.eval d Y)) : Prop :=
  Paint P (fun z => ((E).W.eval d).graphSb (m z)) 0

omit [Serre.Available.{0}] [Brew] in
lemma nn {C : Ac} [Abel C] [Measured C] {A : C} (p : Sb A) :
    0 ≤ rk p := (len C).nonneg _

namespace Paint
-- avoid notation in binders via aliases?
variable {p q : a.Ends I → Sb ((U.brew fun _ => B).W.eval d X)}

lemma eq_of (h : Paint P p ε) (k : ∀ z, p z = q z) : Paint P q ε := funext k ▸ h

lemma weaken (h : Paint P p ε) (k : ε ≤ δ) : Paint P p δ :=
  let ⟨f,hf,c⟩ := h; ⟨f,hf,c.weaken k⟩

lemma const (r : Sb ((E).W.eval d X)) :
    Paint P (fun _ : a.Ends I => r) 0 := by
  obtain ⟨s,rfl⟩ := U.bsub_surjective bb d X r
  choose g hg using fun i => B.W.column (s i)
  let f : Panel P U X d := ⟨fun i => Form.image d (.const (g i))⟩
  have e (i z) : (f.cell i).spot z = (B.W.coeff (g i) d).range :=
    Form.val_image d (.const _) (pt P z)
  refine ⟨f, fun z => congrArg (U.bsub bb d X) (funext fun i => (e i (z i)).trans (hg i)), ?_⟩
  have eq (i z) : (f.cell i).bill (pt P z) = rk (B.W.coeff (g i) d).range := by
    rw [← eq_sub_iff_add_eq.mp ((f.cell i).spot_length z), e]
    simp only [f, Form.gross_image, add_zero]
  intro z y
  simp only [eq, sub_self]
  exact near_of_lim tendsto_const_nhds

lemma meet (h : Paint P p ε) (k : Paint P q δ) :
    Paint P (fun z => p z ⊓ q z) (ε+δ) := by
  obtain ⟨f,r,c⟩ := h
  obtain ⟨g,s,b⟩ := k
  exact ⟨_, fun z => by rw [Panel.wave_meet, r, s], c.meet b⟩

lemma inf {α : Type} (s : Finset α)
    (r : α → a.Ends I → Sb ((E).W.eval d X))
    (h : ∀ i ∈ s, Paint P (r i) 0) :
    Paint P (fun z => s.inf (fun i => r i z)) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Paint.const ⊤
  | @insert i s _ ih =>
    simpa only [Finset.inf_insert, add_zero] using
      (h i (Finset.mem_insert_self ..)).meet (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

lemma pull (h : Paint P p ε) (n : Mor Y X) :
    Paint P (fun z => (((E).W.eval d).map n).pull (p z)) ε := by
  obtain ⟨f,r,c⟩ := h
  refine ⟨_,fun z => ?_, c.pull n⟩
  dsimp only
  rw [← r]
  exact f.spots_pull n (fun i => z i)

lemma post (h : Paint P p ε) (n : Mor X Y)
    (cost : ∀ z, rk (p z ⊓ (((E).W.eval d).map n).ker) ≤ δ) :
    Paint P (fun z => (((E).W.eval d).map n).push (p z)) (ε+δ) := by
  obtain ⟨f,r,c⟩ := h
  refine ⟨_,fun z => ?_, (f.posts_post n).bill c ?_⟩
  · dsimp only
    rw [← r]
    exact f.spots_post n (fun i => z i)
  intro z y
  rw [U.bedge_map, r]
  exact (cost z).trans (le_add_of_nonneg_left (nn _))

lemma proj (h : Paint P p ε) (n : Mor X Y)
    (inj : ∀ z, p z ⊓ (((E).W.eval d).map n).ker ≤ ⊥) :
    Paint P (fun z => (((E).W.eval d).map n).push (p z)) ε := by
  simpa only [add_zero] using h.post n (δ := 0) (fun z => by rw [le_bot_iff.mp (inj z), Sb.rk_bot])

end Paint

namespace Line

variable {m : a.Ends I → Mor (((U.brew fun _ => B).W.eval d) X)
  (((U.brew fun _ => B).W.eval d) Y)}

local notation "L" => Wires.eval (Cloud.W E) d

lemma const (g : Mor ((L) X) ((L) Y)) :
    Line P (fun _ : a.Ends I => g) :=
  Paint.const _

/-- Substitute a line value in a painted predicate. -/
lemma bind (h : Line P m) (u : Mor Z X)
    {p : a.Ends I → Sb ((L) (bip Z Y))} (hp : Paint P p ε)
    {q : a.Ends I → Sb ((L) Z)}
    (mem : ∀ z x, (L).pair x (m z ((L).map u x)) ∈ p z ↔ x ∈ q z) :
    Paint P q ε := by
  let r z := ((L).map (@lift _ (bip Z Y) _ _ (fst ≫ₐ u) snd)).pull ((L).graphSb (m z))
  have hr : Paint P r 0 := Paint.pull h _
  have read (z x y) : (L).pair x y ∈ r z ↔ m z ((L).map u x) = y := by
    simp only [r, Mor.mem_pull, AF.map_lift_apply, AF.map_seq, Mor.seq_apply,
      AF.fst_pair, AF.snd_pair, AF.pair_mem_graphSb]
  have inj : ∀ z, p z ⊓ r z ⊓ ((L).map fst).ker ≤ ⊥ := by
    rintro z v ⟨⟨-,hv⟩,hx⟩
    rw [← (L).pair_eta v, read, Mor.mem_ker.mp hx, Mor.map_zero, Mor.map_zero] at hv
    rw [Sb.mem_bot, ← (L).pair_eta v, ← hv, Mor.mem_ker.mp hx, AF.pair_zero_zero]
  refine Paint.eq_of (((hp.meet hr).weaken (by rw [add_zero])).proj fst inj) ?_
  intro z
  ext x
  rw [← mem, Mor.mem_push]
  constructor
  · rintro ⟨v,⟨hp,hv⟩,rfl⟩
    rw [← (L).pair_eta v, read] at hv
    rwa [hv, AF.pair_eta]
  · exact fun hx => ⟨_, ⟨hx, (read ..).mpr rfl⟩, (L).fst_pair ..⟩

lemma seq (h : Line P m)
    {n : a.Ends I → Mor ((L) Y) ((L) Z)} (k : Line P n) :
    Line P (fun z => m z ≫ₐ n z) := by
  apply h.bind (@fst _ X Z) (Paint.pull k (lift snd (fst ≫ₐ snd)))
  intro z x
  simp [AF.map_lift_apply]

lemma solve (h : Line P m)
    {n : a.Ends I → Mor ((L) Z) ((L) Y)} (k : Line P n)
    {g : a.Ends I → Mor ((L) X) ((L) Z)}
    (mono : ∀ z, (n z).Monic)
    (eqn : ∀ z, g z ≫ₐ n z = m z) :
    Line P g := by
  apply h.bind (@fst _ X Z) (Paint.pull k (lift (fst ≫ₐ snd) snd))
  intro z x
  simp only [Mor.mem_pull, AF.map_lift_apply, AF.map_seq, Mor.seq_apply,
    AF.fst_pair, AF.snd_pair, AF.mem_graphSb]
  rw [← eqn, Mor.seq_apply, Function.Injective.eq_iff (mono z), eq_comm]

lemma pull (h : Line P m)
    {p : a.Ends I → Sb ((L) Y)} (k : Paint P p ε) :
    Paint P (fun z => (m z).pull (p z)) ε := by
  apply h.bind (aid X) (k.pull snd)
  simp

lemma ker (h : Line P m) :
    Paint P (fun z => (m z).ker) 0 := by
  simpa using h.pull (Paint.const ⊥)

lemma push (h : Line P m)
    {p : a.Ends I → Sb ((L) X)} (k : Paint P p ε)
    (cost : ∀ z, rk (p z ⊓ (m z).ker) ≤ δ) :
    Paint P (fun z => (m z).push (p z)) (ε+δ) := by
  let r z := ((L).map fst).pull (p z) ⊓ (L).graphSb (m z)
  have hr : Paint P r ε := by simpa only [add_zero] using (k.pull fst).meet h
  have le z : r z ⊓ ((L).map snd).ker ≤
      ((L).map (@inl _ X Y)).push (p z ⊓ (m z).ker) := by
    rintro v ⟨⟨hv,g⟩,hy⟩
    rw [AF.mem_graphSb, Mor.mem_ker.mp hy] at g
    refine ⟨(L).map fst v, ⟨hv, Mor.mem_ker.mpr g⟩, ?_⟩
    simpa [AF.pair, Mor.mem_ker.mp hy] using (L).pair_eta v
  refine Paint.eq_of (hr.post snd (fun z =>
    (rk_mono (le z)).trans ((rk_push_le ..).trans (cost z)))) ?_
  intro z
  ext y
  rw [Mor.mem_push, Mor.mem_push]
  constructor
  · rintro ⟨v,⟨hv,g⟩,rfl⟩
    exact ⟨(L).map fst v,hv,(L).mem_graphSb.mp g⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨(L).pair x _, ⟨?_, (L).pair_mem_graphSb.mpr rfl⟩, (L).snd_pair ..⟩
    rwa [Mor.mem_pull, AF.fst_pair]

end Line
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
