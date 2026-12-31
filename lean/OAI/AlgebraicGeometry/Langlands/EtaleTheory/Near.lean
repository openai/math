module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafSh

/-! # The near-at-a-point quantifier -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG.Space

namespace Site.Pt

variable {S : Site} {X Y : Spc} {p : S.Pt X} {P Q : ∀ {U}, (U ⟶ X) → Prop}

@[simp] lemma map_id (p : S.Pt X) : p.map (𝟙 _) = p := rfl

lemma map_comp {Z} (p : S.Pt X) (u : X ⟶ Y) (v : Y ⟶ Z) :
    p.map (u ≫ v) = (p.map u).map v := rfl

lemma exists_pb {Z} {u : X ⟶ Z} {v : Y ⟶ Z} {q : S.Pt Y} (h : p.map u = q.map v) :
    ∃ r : S.Pt (pb u v), r.map (pb.fst u v) = p ∧ r.map (pb.snd u v) = q := by
  cases p; cases q
  unfold map at h
  obtain ⟨e,h⟩ := Pt.mk.inj h
  cases e
  exact ⟨⟨_, pb.lift _ _ (eq_of_heq h)⟩, rfl, rfl⟩

lemma Near.id (h : P (𝟙 X)) : p.Near P :=
  ⟨_, _, S.id _, h, p, rfl⟩

lemma Near.mono (h : p.Near P) (e : ∀ {U} (u : U ⟶ X), P u → Q u) :
    p.Near Q := by
  obtain ⟨U,u,hu,h,lift⟩ := h
  exact ⟨_, _, hu, e u h, lift⟩

lemma Near.post {u : Y ⟶ X} (hu : S.Chart u) {q : S.Pt Y}
    (h : q.Near (fun f => P (f ≫ u))) : (q.map u).Near P := by
  obtain ⟨_, f, hf, h, r, rfl⟩ := h
  exact ⟨_, _, S.comp hf hu, h, r, rfl⟩

lemma Near.bind (h : p.Near P)
    (e : ∀ {U} (u : U ⟶ X), P u → ∀ q : S.Pt U, q.map u = p →
      q.Near (fun f => Q (f ≫ u))) :
    p.Near Q := by
  obtain ⟨_, u, hu, h, q, rfl⟩ := h
  exact Near.post hu (e u h q rfl)

def Stable (P : ∀ {U}, (U ⟶ X) → Prop) : Prop :=
  ∀ {U V} (u : U ⟶ X), P u → ∀ f : V ⟶ U, P (f ≫ u)

lemma Near.pull {u : Y ⟶ X} {q : S.Pt Y} (h : (q.map u).Near P) (e : Stable P) :
    q.Near (fun f => P (f ≫ u)) := by
  obtain ⟨_, v, hv, h, r, w⟩ := h
  obtain ⟨t, _, ht⟩ := exists_pb w
  exact ⟨_, _, S.snd u hv, (congrArg P (pb.condition v u)).mp (e v h (pb.fst v u)), _, ht⟩

lemma Near.and (h : p.Near P) (k : p.Near Q) (hp : Stable P) (hq : Stable Q) :
    p.Near (fun u => P u ∧ Q u) := by
  refine h.bind ?_
  rintro U u hu q rfl
  exact (k.pull hq).mono fun f h => ⟨hp u hu f, h⟩

lemma Near.all {ι : Type*} [Finite ι] {P : ι → ∀ {U}, (U ⟶ X) → Prop}
    (h : ∀ i, p.Near (P i)) (e : ∀ i, Stable (P i)) :
    p.Near (fun u => ∀ i, P i u) := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, p.Near (fun u => ∀ i ∈ s, P i u) from
    (this Finset.univ).mono fun _ h i => h i (Finset.mem_univ _)
  intro s
  induction s using Finset.induction_on with
  | empty => exact Near.id (by simp)
  | @insert i s _ ih =>
    have e' : Stable (fun u => ∀ i ∈ s, P i u) :=
      fun u h f i hi => e i u (h i hi) f
    simpa only [Finset.forall_mem_insert] using (h i).and ih (e i) e'

end Site.Pt
open Site

namespace Sh

variable {S : Site} {X Y : Spc}

/-- Predicate on would-be sections; for instance a rule generating sections. -/
abbrev Rule (A : S.Pt X → Type*) :=
  ∀ ⦃U⦄ (u : U ⟶ X), (∀ p, A (Pt.map p u)) → Prop

namespace Rule

variable {A : S.Pt X → Type*} (P : Rule A)

def Stable : Prop :=
  ∀ {U V} (u : U ⟶ X) {s}, P u s → ∀ f : V ⟶ U, P (f ≫ u) (fun q => s (q.map f))

/-- Representable by a section near the point. -/
inductive Reach (P : Rule A) : ∀ p, A p → Prop where
  | mk {U} {u : U ⟶ X} (hu : S.Chart u) {s} (h : P u s) (q : S.Pt U) :
      Reach P (q.map u) (s q)

variable (f : Y ⟶ X)

def pull : Rule (fun p : S.Pt Y => A (p.map f)) :=
  fun _ u => P (u ≫ f)

lemma Reach.of_chart {v : Y ⟶ X} (hv : S.Chart v) {s} (hs : P v s) (p : S.Pt Y)
    {t a} (e : (⟨p.map v, s p⟩ : Sigma A) = ⟨t, a⟩) :
    Reach P t a := by
  cases e
  exact .mk hv hs p

lemma pull_reach (hP : P.Stable) (q : S.Pt Y) (a)
    (h : P.Reach (q.map f) a) :
    (P.pull f).Reach q a := by
  suffices ∀ p b, P.Reach p b → (⟨p,b⟩ : Sigma A) = ⟨q.map f, a⟩ →
      (P.pull f).Reach q a from this _ _ h rfl
  rintro _ _ ⟨hu,hs,r⟩ e
  rename_i U u s
  obtain ⟨t, ht, rfl⟩ := Pt.exists_pb (congrArg Sigma.fst e)
  subst r
  have h' : ∀ g : pb u f ⟶ X, ∀ s', P g s' →
      (⟨t.map g,s' t⟩ : Sigma A) = ⟨_,a⟩ → g = pb.snd u f ≫ f →
      (P.pull f).Reach _ a := by
    rintro _ s' hs' e' rfl
    have : s' t = a := eq_of_heq (Sigma.mk.inj e').2
    cases this
    exact Reach.mk (S.snd f hu) hs' t
  exact h' _ _ (hP u hs (pb.fst _ _)) e (pb.condition ..)

end Rule
variable (F : Sh S X)
abbrev rule : Rule (fun p => F.pt p) := fun _ u => F.Mem u

lemma reach : ∀ p x, F.rule.Reach p x :=
  F.induction_pt _ (fun _ hu _ h q => .mk hu h q)

lemma rule_stable : F.rule.Stable := fun _ => F.mem_pull

lemma eq_local {u : Y ⟶ X} {s t} (hs : F.Mem u s) (ht : F.Mem u t)
    (p : S.Pt Y) (e : s p = t p) :
    p.Near (fun f => ∀ q, s (Pt.map q f) = t (Pt.map q f)) :=
  (F.zero_local (F.sub_mem hs ht) p (sub_eq_zero.mpr e)).mono fun _ h q =>
    sub_eq_zero.mp (h q)

/--
If a hereditary class of sections represents a given germ, then any section
taking that germ does so locally via the class.
-/
lemma near_of_reach (P : Rule (fun p => F.pt p)) (hp : P.Stable)
    (m : ∀ {U} (u : U ⟶ X) {s}, P u s → F.Mem u s)
    {u : Y ⟶ X} {s} (hs : F.Mem u s) (p : S.Pt Y) (h : P.Reach (p.map u) (s p)) :
    p.Near (fun f => P (f ≫ u) (fun q => s (q.map f))) := by
  suffices ∀ p a, (P.pull u).Reach p a → s p = a →
      p.Near (fun f => P (f ≫ u) (fun q => s (q.map f))) from
    this _ _ (P.pull_reach u hp _ _ h) rfl
  rintro _ _ ⟨hf,ht,q⟩ e
  rename_i V f t
  apply Pt.Near.post hf
  refine (F.eq_local (F.mem_pull hs f) (m (f ≫ u) ht) q e).mono fun g he => ?_
  exact (congrArg (P (g ≫ f ≫ u)) (funext he)).mpr (hp (f ≫ u) ht g)

lemma near_of_chart (P : Rule (fun p => F.pt p)) (hp : P.Stable)
    (h : ∀ {U} (u : U ⟶ X), S.Chart u → ∀ s, F.Mem u s → P u s)
    {u : Y ⟶ X} {s} (hs : F.Mem u s) (p : S.Pt Y) :
    p.Near (fun f => P (f ≫ u) (fun q => s (q.map f))) := by
  let Q : Rule (fun p => F.pt p) := fun _ u s => F.Mem u s ∧ P u s
  have hq : Q.Stable := fun _ _ h g => ⟨F.mem_pull h.1 g, hp _ h.2 g⟩
  have r : ∀ p x, Q.Reach p x :=
    F.induction_pt _ fun u hu _ ht q => .mk hu ⟨ht, h u hu _ ht⟩ q
  exact (F.near_of_reach Q hq (fun _ _ h => h.1) hs p (r _ _)).mono fun _ h => h.2

end Sh
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
