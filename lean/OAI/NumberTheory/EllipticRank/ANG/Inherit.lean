module

public import OAI.NumberTheory.EllipticRank.ANG.Typed
public import OAI.NumberTheory.EllipticRank.LEX.Coin
public import OAI.NumberTheory.RankCircuits.DeskTheory.Grading

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Config DeskTheory DeskTheory.Proof Wind

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {α β A B : Type} {ι : Type} [Fintype ι]
variable {a : Chart S ι} {k : Sector ι} {x : Station C α} {y : Station C β}

lemma Hue.lower (f : α → β) {g : β → A} (h : Hue a x k (g ∘ f))
    (j : ∀ T : Config S K β, T.Good →
      y.reel.price .cold T ≤ x.reel.price .cold (pull f T)) :
    Hue a y k g := by
  intro p hp
  apply le_antisymm _ (solo_nonneg ..)
  refine (j _ good_record).trans ?_
  rw [pull_record]
  exact (h p hp).le

lemma Typed.tint {E : Studio ι} {f : E.Ω → α} {g : α → A}
    {c : E.lex.Chart} {d : Station E.C α}
    (h : Typed k (g ∘ f)) (j : c.Colors f d) :
    Hue E.a d k g :=
  Hue.lower (f ∘ c.emb) (h.every (j.uses.map g)) fun _ => j.cold

open Reel

variable {Ω : Type} [Finite Ω] [Nonempty Ω]
variable {u : Reel C Ω α} {v : Reel C Ω β} {f : α → β}

def Colder (u : Reel C Ω α) (v : Reel C Ω β) (f : α → β) : Prop :=
  ∀ T : Config S K β, T.Good → v.price .cold T ≤ u.price .cold (pull f T)

lemma colder_script (hu : u.Stock) (hv : v.Stock) (b : Scripted u v f) : Colder u v f := by
  obtain ⟨T,m⟩ := b.zero
  intro U g
  refine (m.price b.port hu.roll hv.roll .cold g).trans ?_
  simp only [shift_zero, sub_zero]
  rw [add_comm, hu.roll.collapse hu.ported ((good_pull _).mpr g)]

lemma colder_attach (hu : u.Stock) {T : Config S K α} (g : T.Good) :
    Colder u (u.attach T) id :=
  colder_script hu (hu.attach g) (attach_scripted _ g)

lemma colder_flight (hu : u.Stock) (hf : Function.Surjective f)
    {T : Config S K α} (g : T.Good) :
    Colder u (u.flight f T) f :=
  colder_script hu (hu.flight hf g).toStock (flight_scripted _ f g)

lemma Hue.flight {g : β → A} (h : Hue a x k (g ∘ f)) (hf : Function.Surjective f)
    {T : Config S K α} (j : T.Good) :
    Hue a (x.ready.flight hf j).box k g :=
  h.lower f (colder_flight x.ready.toStock hf j)

lemma Hue.residual (f : α → β) {g : α → A} (h : Hue a x k g) :
    Hue a (x.ready.residual f).box k g :=
  Hue.lower id h (colder_attach x.ready.toStock good_send)

/-- Explicit station image. -/
abbrev imageSt (x : Station C α) (f : α → β) : Station C (Set.range f) :=
  (x.ready.flight (Set.rangeFactorization_surjective (f := f)) good_zero).box

lemma Hue.image (f : α → β) {g : Set.range f → A} (h : Hue a x k (g ∘ Set.rangeFactorization f)) :
    Hue a (imageSt x f) k g :=
  h.flight Set.rangeFactorization_surjective good_zero

lemma imageSt_spec {kit : Kit C} (tr : kit.Traffic) (x : Station C α) (f : α → β) :
    Image (kit.box x) f (kit.box (imageSt x f)) := by
  -- construction from RC Grading
  have s : Function.Surjective (Set.rangeFactorization f) := Set.rangeFactorization_surjective
  let r := x.ready.flight s good_zero
  refine ⟨(tr.flight x.ready s good_zero).comp Subtype.val,
    (kit.dom_of_extension x.ready r (x.ready.flight_ext s good_zero)).comp Subtype.val,
    ?_,?_⟩
  · exact (kit.desk_e r).trans (((x.ready.flight_result s good_zero).2.trans
      (Reel.H_range f)).trans (kit.desk_H x.ready f).symm)
  · exact (kit.desk_ht r).le.trans ((x.ready.short_ht s).trans (kit.desk_ht x.ready).ge)

lemma Hue.output {A B} {n : ℕ} {f : α → A} (y : Station C β)
    (hf : Function.Surjective f)
    {T : Config S K ((Fin n → α) × β)} (hT : T.Good)
    {g : A → B} (q : Hue a x k (g ∘ f)) (i : Fin n) :
    Hue a (x.ready.output_ready hf y.ready hT).box k (fun z => g (z i)) :=
  let copies := piSt (fun _ : Fin n => x)
  Hue.flight (x := prodSt copies y) (f := senders n f) (g := fun z => g (z i))
    ((hue_fst a copies y (fun z => (g ∘ f) (z i))).mpr ((hue_pi a _ i _).mpr q))
    (y.ready.senders_onto hf) hT

open Kit

-- Refines Traffic.block in OAI.NumberTheory.RankCircuits.DeskTheory.Grading.
lemma colored_block (a : Chart S ι) {kit : Kit C} (tr : kit.Traffic)
    {Ω : Type} [Finite Ω] [Nonempty Ω] {x : Reel C Ω α}
    (hx : x.Ready) (f : α → β) (ε : ℝ) (hε : 0 < ε) :
    ∃ b : Block (kit.desk hx) f (hx.rate f) ε,
      ∀ (i : b.I) {A : Type} {k} (g : Set.range f → A),
      Hue a hx.box k (g ∘ Set.rangeFactorization f) →
      Hue a (st b.y) k (fun z => g (z i)) := by
  have s : Function.Surjective (Set.rangeFactorization f) := Set.rangeFactorization_surjective
  obtain ⟨n,z,T,hT,hn,h⟩ := hx.factory s ε hε
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨{
    I := Fin n
    y := kit.desk (hx.output_ready s z.st.ready hT)
    carry := fun i => (kit.output_carry hx s z.st.ready hT tr i).comp Subtype.val
    dom := kit.output_dom hx s z.st.ready hT
    e := ?_
    ht := ?_ }, (fun i _ _ _ q => q.output z.st s hT i)⟩
  · rw [desk_e,desk_H,Fintype.card_fin,hx.output_e s z.st.ready hT,Reel.H_range]
  · rw [desk_ht,Fintype.card_fin,← hx.rate_range]
    exact h

lemma Hue.upgrade {T : Config S K α} {g : α → A}
    (h : Hue a x k g) (j : T.Good) :
    Hue a (x.ready.upgrade j).box k g := by
  refine Hue.lower id h fun U m => ?_
  rw [Config.pull_id]
  exact x.ready.upgrade_na (by constructor) j m

end OAI.NumberTheory.EllipticRank.ANG
