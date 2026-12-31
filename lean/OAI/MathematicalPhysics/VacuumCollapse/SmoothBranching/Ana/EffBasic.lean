module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.EffDefs
public meta import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# Effective analysis: the operational core

Category laws for information given by enumeration, application, currying, basic logic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana

set_option autoImplicit false

@[expose] public section

section

open Encodable Primrec

variable {A B : Type}

private lemma collect (P : A → B → Prop) (init : B)
    (dir : ∀ x y, ∃ z, ∀ a, P a x ∨ P a y → P a z) (l : List A) :
    (∃ b, ∀ a ∈ l, P a b) ↔ ∀ a ∈ l, ∃ b, P a b := by
  refine ⟨fun ⟨b, h⟩ a ha => ⟨b, h a ha⟩, ?_⟩
  induction l with
  | nil => exact fun _ => ⟨init, by simp⟩
  | cons a l ih =>
    simp only [List.forall_mem_cons]
    rintro ⟨⟨x, hx⟩, h⟩
    obtain ⟨y, hy⟩ := ih h
    obtain ⟨z, hz⟩ := dir x y
    exact ⟨z, hz _ (.inl hx), fun b hb => hz _ (.inr (hy b hb))⟩

variable [Primcodable A] [Primcodable B]

/-! ### Some closure properties -/

namespace RE

variable {P Q : A → Prop}

lemma comp (h : REPred P) {f : B → A} (hf : Primrec f) : REPred fun b => P (f b) :=
  Partrec.comp h hf.to_comp

lemma conj (h : REPred P) (g : REPred Q) : REPred fun a => P a ∧ Q a :=
  (Partrec.bind h (Partrec.comp g Computable.fst).to₂).dom_re.of_eq (fun _ => by simp [Part.dom_iff_mem])

lemma disj (h : REPred P) (g : REPred Q) : REPred fun a => P a ∨ Q a := by
  obtain ⟨k, hk, H⟩ := Partrec.merge' h g
  refine hk.dom_re.of_eq (fun a => ?_)
  rw [(H a).2]
  simp [Part.dom_iff_mem]

open Nat.Partrec.Code in
lemma stages (h : REPred P) :
    ∃ r : A × ℕ → Prop, PrimrecPred r ∧ (∀ a, P a ↔ ∃ n, r (a, n)) ∧
      ∀ a i j, i ≤ j → r (a, i) → r (a, j) := by
  obtain ⟨c, ec⟩ := exists_code.1 h
  refine ⟨fun t => encode () ∈ c.evaln t.2 (encode t.1), Primrec.eq.comp
    (primrec_evaln.comp ((snd.pair (const c)).pair (Primrec.encode.comp fst))) (const _),
    fun a => ?_, fun _ _ _ hij => evaln_mono hij⟩
  dsimp only
  rw [← evaln_complete, ec]
  simp
  exact fun _ => ⟨(), rfl⟩

variable {R : A × B → Prop}

lemma search (h : REPred R) :
    ∃ f : A →. B, Partrec f ∧ (∀ a, (f a).Dom ↔ ∃ b, R (a, b)) ∧ ∀ a, ∀ b ∈ f a, R (a, b) := by
  classical
  obtain ⟨r, hr, H, -⟩ := stages h
  let g (a : A) (n : ℕ) := (decode n).bind fun t : B × ℕ =>
    if r ((a, t.1), t.2) then some t.1 else none
  have pg : Primrec₂ g :=
    option_bind (Primrec.decode.comp snd)
      (Primrec.ite (hr.comp (((fst.comp fst).pair (fst.comp snd)).pair (snd.comp snd)))
        (option_some.comp (fst.comp snd)) (const none))
  have spec (a : A) (n : ℕ) (b : B) (hb : b ∈ g a n) : R (a, b) := by
    obtain ⟨t, -, hb⟩ := Option.mem_bind_iff.mp hb
    split at hb
    · cases hb
      exact (H _).2 ⟨_, by assumption⟩
    · cases hb
  refine ⟨_, Partrec.rfindOpt pg.to_comp, fun a => ?_, fun a b hb => ?_⟩
  · rw [Nat.rfindOpt_dom]
    refine ⟨fun ⟨n, b, hb⟩ => ⟨b, spec _ n b hb⟩, ?_⟩
    rintro ⟨b, hb⟩
    obtain ⟨k, hk⟩ := (H _).1 hb
    exact ⟨encode (b, k), b, by simp [g, hk]⟩
  · obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hb
    exact spec _ n b hn

lemma ex (h : REPred R) : REPred fun a => ∃ b, R (a, b) := by
  obtain ⟨_, hf, eqn, -⟩ := search h
  exact hf.dom_re.of_eq eqn

lemma choose (h : REPred R) (tot : ∀ a, ∃ b, R (a, b)) :
    ∃ f, Computable f ∧ ∀ a, R (a, f a) := by
  obtain ⟨f, hf, d, spec⟩ := search h
  let D (a) := (d a).mpr (tot a)
  exact ⟨fun a => (f a).get (D a), hf.of_eq_tot (fun a => ⟨D a, rfl⟩),
    fun a => spec _ _ ⟨D a, rfl⟩⟩

lemma prim (h : PrimrecPred P) : REPred P := h.computablePred.to_re

lemma ball (h : REPred R) {l : A → List B} (hl : Primrec l) :
    REPred fun a => ∀ b ∈ l a, R (a, b) := by
  obtain ⟨r, hr, H, mono⟩ := stages h
  have p : PrimrecRel fun b (t : A × ℕ) => r ((t.1, b), t.2) :=
    hr.comp (((fst.comp snd).pair fst).pair (snd.comp snd))
  refine (ex (prim (p.forall_mem_list.comp (hl.comp fst) .id))).of_eq fun a => ?_
  simp only [H]
  exact collect _ 0 (fun i j => ⟨max i j, fun b h =>
    h.elim (mono (a, b) _ _ (le_max_left ..)) (mono _ _ _ (le_max_right ..))⟩) _

end RE

/-! ### Positive information, finitary -/

def Info.table (l : List ℕ) : Info := fun i => i ∈ l

/-- A truth is substantiated already by some finite information. -/
def Scott (P : Info → Prop) : Prop :=
  ∀ p, P p → ∃ l, Info.table l ≤ p ∧ ∀ q, Info.table l ≤ q → P q

namespace Scott

variable {P Q : Info → Prop}

lemma subst (h : Scott P) (p : Info) : P p ↔ ∃ l, P (Info.table l) ∧ Info.table l ≤ p := by
  refine ⟨fun hp => ?_, ?_⟩
  · obtain ⟨l, hl, g⟩ := h p hp
    exact ⟨l, g _ le_rfl, hl⟩
  · rintro ⟨l, hl, g⟩
    obtain ⟨_, h', H⟩ := h _ hl
    exact H p (h'.trans g)

lemma const (T : Prop) : Scott fun _ => T :=
  fun _ h => ⟨[], fun _ hi => False.elim (List.not_mem_nil hi), fun _ _ => h⟩

lemma bit (i : ℕ) : Scott fun p => p i :=
  fun _ h => ⟨[i], fun _ hj => (List.mem_singleton.mp hj).symm ▸ h, fun _ g => g i (by simp [Info.table])⟩

protected lemma and (h : Scott P) (k : Scott Q) : Scott fun p => P p ∧ Q p := by
  rintro p ⟨hp, hq⟩
  obtain ⟨l, hl, a⟩ := h _ hp
  obtain ⟨s, hs, b⟩ := k _ hq
  exact ⟨l ++ s, fun i hi => (List.mem_append.mp hi).elim (hl i) (hs i), fun q g =>
    ⟨a q (fun i hi => g i (List.mem_append.mpr (.inl hi))),
      b q (fun i hi => g i (List.mem_append.mpr (.inr hi)))⟩⟩

protected lemma or (h : Scott P) (k : Scott Q) : Scott fun p => P p ∨ Q p := by
  rintro p (hp|hq)
  · obtain ⟨l, hl, a⟩ := h _ hp
    exact ⟨l, hl, fun q g => .inl (a q g)⟩
  · obtain ⟨l, hl, a⟩ := k _ hq
    exact ⟨l, hl, fun q g => .inr (a q g)⟩

variable {ι : Type} {R : ι → Info → Prop}

lemma ex (h : ∀ i, Scott (R i)) : Scott fun p => ∃ i, R i p := by
  rintro p ⟨i, hi⟩
  obtain ⟨l, hl, a⟩ := h i p hi
  exact ⟨l, hl, fun q g => ⟨i, a q g⟩⟩

lemma ball (h : ∀ i, Scott (R i)) (l : List ι) : Scott fun p => ∀ i ∈ l, R i p := by
  induction l with
  | nil =>
    simp only [List.not_mem_nil, false_implies, implies_true]
    exact const _
  | cons i _ ih => simpa only [List.forall_mem_cons] using (h i).and ih

end Scott

/-- Open algorithm with an auxiliary discrete parameter. -/
structure EOpen (f : Info → A → Prop) : Prop where
  scott (a : A) : Scott fun p => f p a
  re : REPred fun t : List ℕ × A => f (Info.table t.1) t.2

namespace EOpen

variable {f g : Info → A → Prop}

lemma of_re {P : A → Prop} (h : REPred P) : EOpen fun _ => P :=
  ⟨fun _ => Scott.const _, RE.comp h snd⟩

lemma eq {u v : A → B} (hu : Primrec u) (hv : Primrec v) : EOpen fun _ a => u a = v a :=
  of_re (RE.prim (Primrec.eq.comp hu hv))

lemma prim_mem {u : A → ℕ} {l : A → List ℕ} (hu : Primrec u) (hl : Primrec l) :
    PrimrecPred fun a => Info.table (l a) (u a) :=
  (Primrec.eq.exists_mem_list.comp hl hu).of_eq (fun a => by simp [Info.table])

protected lemma id : EOpen (fun p => p) :=
  ⟨Scott.bit, RE.prim (prim_mem snd fst)⟩

lemma pre (h : EOpen f) {v : B → A} (hv : Primrec v) :
    EOpen fun p b => f p (v b) :=
  ⟨fun _ => h.scott _, RE.comp h.re (fst.pair (hv.comp snd))⟩

protected lemma and (h : EOpen f) (k : EOpen g) : EOpen fun p a => f p a ∧ g p a :=
  ⟨fun a => (h.scott a).and (k.scott a), RE.conj h.re k.re⟩

protected lemma or (h : EOpen f) (k : EOpen g) : EOpen fun p a => f p a ∨ g p a :=
  ⟨fun a => (h.scott a).or (k.scott a), RE.disj h.re k.re⟩

variable {R : Info → A → B → Prop}

lemma ex (h : EOpen fun p (t : A × B) => R p t.1 t.2) : EOpen fun p a => ∃ b, R p a b :=
  ⟨fun a => Scott.ex (R := fun b p => R p a b) (fun b => h.scott (a, b)),
    RE.ex (RE.comp h.re ((fst.comp fst).pair ((snd.comp fst).pair snd)))⟩

lemma ball {l : A → List B} (hl : Primrec l) (h : EOpen fun p (t : A × B) => R p t.1 t.2) :
    EOpen fun p a => ∀ b ∈ l a, R p a b :=
  ⟨fun a => Scott.ball (R := fun b p => R p a b) (fun b => h.scott (a, b)) _,
    RE.ball (RE.comp h.re ((fst.comp fst).pair ((snd.comp fst).pair snd))) (hl.comp snd)⟩

lemma app' {u : Info → Info} {v : Info → A → Info} {i : A → ℕ}
    (hu : EOpen u) (hv : EOpen fun p (t : A × ℕ) => v p t.1 t.2) (hi : Primrec i) :
    EOpen fun p a => (u p).app (v p a) (i a) := by
  unfold Info.app
  apply ex
  exact (hu.pre (Primrec.encode.comp (snd.pair (hi.comp fst)))).and
    (ball snd (hv.pre ((fst.comp fst).pair snd)))

lemma app {u v : Info → Info} (hu : EOpen u) (hv : EOpen v) :
    EOpen fun p => (u p).app (v p) := app' hu (hv.pre snd) .id

lemma eval (h : EOpen f) {p : Info} (hp : REPred p) : REPred (f p) := by
  have r : REPred fun t : A × List ℕ => f (Info.table t.2) t.1 ∧ Info.table t.2 ≤ p :=
    RE.conj (RE.comp h.re (snd.pair fst)) (RE.ball (RE.comp hp snd) snd)
  exact (RE.ex r).of_eq fun a => ((h.scott a).subst p).symm

end EOpen

def Info.code (F : Info → Info) : Info :=
  fun k => ∃ t : List ℕ × ℕ, k = encode t ∧ F (Info.table t.1) t.2

lemma Info.code_bit (F : Info → Info) (l : List ℕ) (n : ℕ) :
    Info.code F (encode (l, n)) ↔ F (Info.table l) n := by
  unfold Info.code
  simp

lemma Info.code_app {F : Info → Info} (h : ∀ n, Scott fun p => F p n) (p : Info) :
    (Info.code F).app p = F p := by
  funext n
  simp only [Info.app, code_bit]
  exact propext ((h n).subst p).symm

lemma EOpen.code {F : Info → Info} (h : EOpen F) : REPred (Info.code F) :=
  RE.ex (RE.conj (RE.prim (Primrec.eq.comp fst (Primrec.encode.comp snd))) (RE.comp h.re snd))

def Info.pair (p q : Info) : Info := fun n =>
  (n.unpair.1 = 0 ∧ p n.unpair.2) ∨ (n.unpair.1 = 1 ∧ q n.unpair.2)

lemma Info.pair_col (p q : Info) :
    (p.pair q).col 0 = p ∧ (p.pair q).col 1 = q := by
  constructor <;> funext <;> simp [pair, col]

lemma EOpen.pair_bit {u v : Info → A → Info} {n : A → ℕ}
    (hu : EOpen fun p (t : A × ℕ) => u p t.1 t.2) (hv : EOpen fun p (t : A × ℕ) => v p t.1 t.2)
    (hn : Primrec n) :
    EOpen fun p a => (u p a).pair (v p a) (n a) := by
  have h := fst.comp (unpair.comp hn)
  have k := (Primrec.id).pair (snd.comp (unpair.comp hn))
  exact ((EOpen.eq h (const _)).and (hu.pre k)).or ((EOpen.eq h (const _)).and (hv.pre k))

lemma EOpen.pair {u v : Info → Info} (hu : EOpen u) (hv : EOpen v) :
    EOpen fun p => (u p).pair (v p) :=
  pair_bit (hu.pre snd) (hv.pre snd) .id

lemma EOpen.col (i : ℕ) : EOpen fun p => p.col i :=
  EOpen.id.pre (Primrec₂.natPair.comp (const _) .id)

def Info.curry (r p : Info) : Info := Info.code fun q => r.app (p.pair q)

lemma Info.curry_app (r p q : Info) : (r.curry p).app q = r.app (p.pair q) := by
  refine Info.code_app (F := fun q => r.app (p.pair q)) (fun n => ?_) q
  unfold Info.app
  apply Scott.ex (R := fun l q => r (encode (l, n)) ∧ ∀ i ∈ l, p.pair q i)
  intro l
  refine (Scott.const _).and (Scott.ball (R := fun i q => p.pair q i) (fun i => ?_) l)
  exact (Scott.const _).or ((Scott.const _).and (Scott.bit _))

lemma EOpen.curry {r : Info} (hr : REPred r) : EOpen r.curry := by
  unfold Info.curry Info.code
  apply EOpen.ex
  refine (EOpen.eq fst (Primrec.encode.comp snd)).and ?_
  refine EOpen.app' (of_re hr) ?_ (snd.comp snd)
  apply EOpen.pair_bit _ _ snd
  · exact EOpen.id.pre snd
  · exact of_re (RE.prim (prim_mem snd (fst.comp (snd.comp (fst.comp fst)))))

/-! ### Effective functions -/

variable {W X Y Z : Type} [Rep W] [Rep X] [Rep Y] [Rep Z]

def Named (x : X) : Prop := ∃ p, names p x

lemma Eff.named {x : X} (h : Eff x) : Named x :=
  let ⟨p, _, h⟩ := h.out
  ⟨p, h⟩

lemma Named.app {f : X → Y} {x : X} (hf : Named f) (hx : Named x) : Named (f x) :=
  let ⟨_, hf⟩ := hf
  let ⟨_, hx⟩ := hx
  ⟨_, hf _ _ hx⟩

lemma Info.pair_names {p q : Info} {x : X} {y : Y} (hx : names p x) (hy : names q y) :
    names (p.pair q) (x, y) :=
  ⟨by rw [(pair_col p q).1]; exact hx, by rw [(pair_col p q).2]; exact hy⟩

namespace Eff

lemma app {f : X → Y} {x : X} (hf : Eff f) (hx : Eff x) : Eff (f x) :=
  let ⟨_, hr, H⟩ := hf.out
  let ⟨p, hp, hx⟩ := hx.out
  ⟨_, ((EOpen.of_re hr).app EOpen.id).eval hp, H p x hx⟩

lemma of_open {u : Info → Info} {f : X → Y} (hu : EOpen u)
    (H : ∀ p x, names p x → names (u p) (f x)) : Eff f := by
  refine ⟨_, hu.code, fun p x hx => ?_⟩
  rw [Info.code_app hu.scott]
  exact H p x hx

lemma to_open {f : X → Y} (hf : Eff f) :
    ∃ u : Info → Info, EOpen u ∧ ∀ p x, names p x → names (u p) (f x) :=
  let ⟨_, hr, H⟩ := hf.out
  ⟨_, (EOpen.of_re hr).app EOpen.id, H⟩

protected lemma id : Eff fun x : X => x :=
  of_open EOpen.id fun _ _ hx => hx

lemma const {y : Y} (h : Eff y) : Eff fun _ : X => y :=
  let ⟨_, h, g⟩ := h.out
  of_open (EOpen.of_re h) fun _ _ _ => g

lemma apps {f : X → Y → Z} {g : X → Y} (hf : Eff f) (hg : Eff g) :
    Eff fun x => f x (g x) :=
  let ⟨_, hf, H⟩ := hf.to_open
  let ⟨_, hg, G⟩ := hg.to_open
  of_open (hf.app hg) fun _ _ hx => H _ _ hx _ _ (G _ _ hx)

lemma comp {f : Y → Z} {g : X → Y} (hf : Eff f) (hg : Eff g) : Eff fun x => f (g x) :=
  hf.const.apps hg

lemma prod {f : X → Y} {g : X → Z} (hf : Eff f) (hg : Eff g) :
    Eff fun x => (f x, g x) :=
  let ⟨_, hf, H⟩ := hf.to_open
  let ⟨_, hg, G⟩ := hg.to_open
  of_open (hf.pair hg) fun _ _ hx => Info.pair_names (H _ _ hx) (G _ _ hx)

lemma fst : Eff fun z : X × Y => z.1 :=
  of_open (EOpen.col 0) fun _ _ h => h.1

lemma snd : Eff fun z : X × Y => z.2 :=
  of_open (EOpen.col 1) fun _ _ h => h.2

lemma curry {f : X → Y → Z} (h : Eff fun t : X × Y => f t.1 t.2) : Eff f := by
  obtain ⟨_, hr, H⟩ := h.out
  refine of_open (EOpen.curry hr) fun p x hx q y hy => ?_
  rw [Info.curry_app]
  exact H _ _ (Info.pair_names hx hy)

lemma uncurry {f : X → Y → Z} (h : Eff f) : Eff fun t : X × Y => f t.1 t.2 :=
  (h.comp fst).apps snd

lemma pair : Eff (@Prod.mk X Y) :=
  curry (fst.prod snd)

lemma mk_prod {x : X} {y : Y} (hx : Eff x) (hy : Eff y) : Eff (x, y) :=
  (pair.app hx).app hy

lemma congr {f g : X → Y} (h : Eff f) (H : ∀ x, f x = g x) : Eff g :=
  funext H ▸ h

lemma agree {f g : X → Y} (h : Eff f) (H : ∀ x, Named x → f x = g x) : Eff g := by
  obtain ⟨_, hr, G⟩ := h.out
  refine ⟨_, hr, fun p x hx => ?_⟩
  rw [← H x ⟨_, hx⟩]
  exact G _ _ hx

lemma subtype_val {P : X → Prop} : Eff fun x : Subtype P => x.val :=
  of_open EOpen.id fun _ _ h => h

lemma subtype {P : Y → Prop} {f : X → Subtype P} (h : Eff fun x => (f x).val) : Eff f :=
  ⟨h.out⟩

lemma via (f : X → Y) (hv : (inferInstance : Rep X) = Rep.via f := by rfl) : Eff f := by
  rename_i instX instY
  change instX = _ at hv
  subst instX
  let := Rep.via f
  exact of_open EOpen.id fun _ _ h => h

lemma of_via (u : Y → Z) {f : X → Y} (h : Eff fun x => u (f x))
    (hv : (inferInstance : Rep Y) = Rep.via u := by rfl) : Eff f := by
  rename_i instX instY instZ
  change instY = _ at hv
  subst instY
  let := Rep.via u
  exact ⟨h.out⟩

end Eff

/-! ### Logic and promises -/

/-- All elements effective as individual constants (discrete spaces in particular). -/
class EffAny (X : Type) [Rep X] : Prop where
  any (x : X) : Eff x

lemma Eff.any [EffAny X] (x : X) : Eff x := EffAny.any x

lemma RE.const (P : Prop) : REPred fun _ : A => P := by
  classical exact prim ⟨fun _ => inferInstance, Primrec.const _⟩

instance : EffAny Prop where
  any P := ⟨_, RE.const P, Iff.rfl⟩

namespace Eff

variable {P Q : X → Prop}

lemma iff (h : Eff P) (H : ∀ x, P x ↔ Q x) : Eff Q :=
  h.congr fun x => propext (H x)

lemma and_guard (h : Eff P) {q : Subtype P → Prop} (k : Eff q) :
    Eff fun x => ∃ hp : P x, q ⟨x, hp⟩ := by
  obtain ⟨_, h, H⟩ := h.to_open
  obtain ⟨_, k, K⟩ := k.to_open
  refine of_open (h.and k) (fun p x hx => Iff.intro ?_ ?_)
  · rintro ⟨a, b⟩
    have hp := (H p x hx).mp a
    exact ⟨hp, (K p ⟨x, hp⟩ hx).mp b⟩
  · rintro ⟨hp, b⟩
    exact ⟨(H p x hx).mpr hp, (K p ⟨x, hp⟩ hx).mpr b⟩

lemma imp_guard (h : Eff fun x => ¬ P x) {q : Subtype P → Prop} (k : Eff q) :
    Eff fun x => ∀ hp : P x, q ⟨x, hp⟩ := by
  obtain ⟨_, h, H⟩ := h.to_open
  obtain ⟨_, k, K⟩ := k.to_open
  refine of_open (h.or k) (fun p x hx => Iff.intro ?_ ?_)
  · rintro (a|b) hp
    · exact ((H p x hx).mp a hp).elim
    · exact (K p ⟨x, hp⟩ hx).mp b
  · intro b
    by_cases hp : P x
    · exact .inr ((K p ⟨x, hp⟩ hx).mpr (b hp))
    · exact .inl ((H p x hx).mpr hp)

lemma and_then (h : Eff P) (k : Eff fun x : Subtype P => Q x.val) :
    Eff fun x => P x ∧ Q x :=
  (h.and_guard k).iff fun _ => by simp

protected lemma and (h : Eff P) (k : Eff Q) : Eff fun x => P x ∧ Q x :=
  h.and_then (k.comp subtype_val)

protected lemma imp (h : Eff fun x => ¬ P x) (k : Eff Q) : Eff fun x => P x → Q x :=
  h.imp_guard (k.comp subtype_val)

lemma or_else (h : Eff P) (k : Eff fun x : {x // ¬ P x} => Q x.val) :
    Eff fun x => P x ∨ Q x :=
  (imp_guard (P := fun x => ¬ P x) (h.iff (fun _ => not_not.symm)) k).iff fun _ =>
    by dsimp only; exact Classical.or_iff_not_imp_left.symm

protected lemma or (h : Eff P) (k : Eff Q) : Eff fun x => P x ∨ Q x :=
  h.or_else (k.comp subtype_val)

lemma split {f : X → Y} (h : Eff P) (k : Eff fun x => ¬ P x)
    (l : Eff fun x : Subtype P => f x.val)
    (r : Eff fun x : {x // ¬ P x} => f x.val) : Eff f := by
  obtain ⟨a, h, H⟩ := h.to_open
  obtain ⟨b, k, K⟩ := k.to_open
  obtain ⟨u, l, L⟩ := l.to_open
  obtain ⟨v, r, R⟩ := r.to_open
  refine of_open (((h.pre (Primrec.const 0)).and l).or ((k.pre (Primrec.const 0)).and r))
    (fun p x hx => ?_)
  have ha : a p 0 ↔ P x := H p x hx
  have hb : b p 0 ↔ ¬ P x := K p x hx
  by_cases hp : P x
  · simpa [ha, hb, hp] using L p ⟨x, hp⟩ hx
  · simpa [ha, hb, hp] using R p ⟨x, hp⟩ hx

protected lemma dite [DecidablePred P] {f : ∀ x, P x → Y} {g : ∀ x, ¬ P x → Y}
    (h : Eff P) (k : Eff fun x => ¬ P x)
    (l : Eff fun x : Subtype P => f _ x.property)
    (r : Eff fun x : {x // ¬ P x} => g _ x.property) :
    Eff fun x => if hp : P x then f x hp else g x hp :=
  split h k (l.congr fun x => (dite_eq_left x.property).symm)
    (r.congr fun x => (dite_eq_right x.property).symm)

protected lemma ite [DecidablePred P] {f g : X → Y}
    (h : Eff P) (k : Eff fun x => ¬ P x) (l : Eff f) (r : Eff g) :
    Eff fun x => if P x then f x else g x :=
  Eff.dite h k (l.comp subtype_val) (r.comp subtype_val)

lemma all [KC Y] {R : X → Y → Prop} (h : Eff R) : Eff fun x => ∀ y, R x y :=
  KC.all.comp h

lemma ex [Overt Y] {R : X → Y → Prop} (h : Eff R) : Eff fun x => ∃ y, R x y :=
  Overt.ex.comp h

end Eff

/-! ### Discrete types: exactly mathlib computability -/

lemma EOpen.sub {f : Info → A → Prop} {v : Info → A → Info} (h : EOpen f)
    (hv : EOpen fun p (t : A × ℕ) => v p t.1 t.2) :
    EOpen fun p a => f (v p a) a := by
  have k : EOpen fun p a => ∃ l : List ℕ, f (Info.table l) a ∧ ∀ i ∈ l, v p a i :=
    EOpen.ex (((of_re h.re).pre (snd.pair fst)).and (ball snd (hv.pre ((fst.comp fst).pair snd))))
  exact (show (fun p a => ∃ l : List ℕ, f (Info.table l) a ∧ ∀ i ∈ l, v p a i) =
      (fun p a => f (v p a) a) from
    funext fun p => funext fun a => propext ((h.scott a).subst (v p a)).symm) ▸ k

lemma EOpen.drop {P : A → Prop} (h : EOpen fun _ => P) : REPred P := h.eval (RE.const True)

/-- A discrete representation equivalent for effectiveness to the standard mathlib
encoding convention. -/
class StdRep (A : Type) [Primcodable A] [Rep A] : Prop where
  uniform : ∃ u : A → Info, REPred (fun t : A × ℕ => u t.1 t.2) ∧ ∀ a, names (u a) a
  test : ∃ f : Info → A → Prop, EOpen f ∧ ∀ p a, names p a → ∀ b, f p b ↔ b = a

variable [Rep A] [Rep B]

namespace StdRep

open EOpen

lemma of_code (c : A → ℕ) (hc : Primrec c) (hi : Function.Injective c)
    (h : ∀ p a, names p a ↔ ∀ i, p i ↔ i = c a) : StdRep A where
  uniform := ⟨fun a i => i = c a, RE.prim (Primrec.eq.comp snd (hc.comp fst)),
    fun _ => (h _ _).mpr fun _ => .rfl⟩
  test := ⟨_, EOpen.id.pre hc, fun _ _ ha _ => ((h _ _).mp ha _).trans hi.eq_iff⟩

lemma of_encode (h : ∀ p (a : A), names p a ↔ ∀ i, p i ↔ i = encode a := by intros; rfl) :
    StdRep A :=
  of_code _ .encode encode_injective h

instance : StdRep ℕ := of_encode
instance : StdRep ℤ := of_encode
instance : StdRep Bool := of_encode
instance : StdRep Unit := of_encode
instance {n : ℕ} : StdRep (Fin n) := of_encode

variable [StdRep A] [StdRep B]

instance {n : ℕ} : StdRep (List (Fin n)) :=
  of_code (fun l => encode (l.map Fin.val)) (Primrec.encode.comp (list_map .id (fin_val.comp snd)))
    (encode_injective.comp (List.map_injective_iff.mpr Fin.val_injective))
    (fun _ _ => .rfl)

instance : StdRep (A × B) where
  uniform := by
    obtain ⟨u, hu, U⟩ := uniform (A := A)
    obtain ⟨v, hv, V⟩ := uniform (A := B)
    refine ⟨fun t => (u t.1).pair (v t.2), EOpen.drop ?_, fun _ => Info.pair_names (U _) (V _)⟩
    refine pair_bit ?_ ?_ snd
    · exact (of_re hu).pre ((fst.comp (fst.comp fst)).pair snd)
    · exact (of_re hv).pre ((snd.comp (fst.comp fst)).pair snd)
  test := by
    obtain ⟨f, hf, F⟩ := test (A := A)
    obtain ⟨g, hg, G⟩ := test (A := B)
    have h := hf.sub (v := fun p _ => p.col 0) ((col 0).pre snd)
    have k := hg.sub (v := fun p _ => p.col 1) ((col 1).pre snd)
    exact ⟨_, (h.pre fst).and (k.pre snd), fun p a ha b =>
      ((F _ _ ha.1 _).and (G _ _ ha.2 _)).trans Prod.ext_iff.symm⟩

end StdRep

variable [StdRep A] [StdRep B]

lemma eff_uniform {f : A → X} :
    Eff f ↔ ∃ u : A → Info, REPred (fun t : A × ℕ => u t.1 t.2) ∧ ∀ a, names (u a) (f a) := by
  constructor
  · intro h
    obtain ⟨u, hu, U⟩ := StdRep.uniform (A := A)
    obtain ⟨_, hr, R⟩ := h.out
    refine ⟨_, EOpen.drop ?_, fun a => R _ _ (U a)⟩
    refine EOpen.app' (EOpen.of_re hr) ?_ snd
    exact (EOpen.of_re hu).pre ((fst.comp fst).pair snd)
  · rintro ⟨u, hu, U⟩
    obtain ⟨g, hg, G⟩ := StdRep.test (A := A)
    have h : EOpen fun p i => ∃ a, g p a ∧ u a i :=
      EOpen.ex ((hg.pre snd).and ((EOpen.of_re hu).pre (snd.pair fst)))
    refine Eff.of_open h fun p a ha => ?_
    simpa [G p a ha] using U a

lemma eff_RE {P : A → Prop} : Eff P ↔ REPred P := by
  rw [eff_uniform]
  exact ⟨fun ⟨_, hu, U⟩ => (RE.comp hu (Primrec.id.pair (const 0))).of_eq U,
    fun h => ⟨fun a _ => P a, RE.comp h fst, fun _ => Iff.rfl⟩⟩

lemma eff_eq : Eff (@Eq A) :=
  Eff.curry (eff_RE.mpr (RE.prim Primrec.eq))

lemma eff_ne : Eff (@Ne A) :=
  Eff.curry (eff_RE.mpr (RE.prim (PrimrecPred.not Primrec.eq)))

lemma eff_computable {f : A → B} : Eff f ↔ Computable f := by
  constructor
  · intro h
    obtain ⟨g, hg, G⟩ := RE.choose (eff_RE.mp ((eff_eq.comp (h.comp Eff.fst)).apps Eff.snd))
      (fun a => ⟨_, rfl⟩)
    exact hg.of_eq fun a => (G a).symm
  · intro h
    obtain ⟨u, hu, U⟩ := StdRep.uniform (A := B)
    exact eff_uniform.mpr ⟨fun a => u (f a),
      Partrec.comp hu ((h.comp Computable.fst).pair Computable.snd), fun _ => U _⟩

lemma Eff.prim {f : A → B} (h : Primrec f) : Eff f :=
  eff_computable.mpr h.to_comp

lemma Eff.prim₂ {C : Type} [Primcodable C] [Rep C] [StdRep C] {f : A → B → C} (h : Primrec₂ f) :
    Eff f :=
  Eff.curry (Eff.prim h)

lemma StdRep.any : EffAny A where
  any a :=
    let ⟨_, hu, U⟩ := StdRep.uniform (A := A)
    ⟨_, RE.comp hu ((const a).pair .id), U a⟩

lemma StdRep.overt : Overt A where
  ex := by
    obtain ⟨u, hu, U⟩ := StdRep.uniform (A := A)
    have h : EOpen fun p (_ : ℕ) => ∃ a, p.app (u a) 0 :=
      EOpen.ex (EOpen.app' EOpen.id ((EOpen.of_re hu).pre ((snd.comp fst).pair snd)) (const _))
    exact Eff.of_open h fun p P hp => exists_congr fun a => hp _ _ (U a)

/-- Inequality is semidecidable. -/
class EffT2 (X : Type) [Rep X] : Prop where
  ne : Eff (@Ne X)

/-- All points effective, equality decidable. -/
class EffDiscrete (X : Type) [Rep X] : Prop extends EffAny X, EffT2 X where
  eq : Eff (@Eq X)

lemma StdRep.discrete : EffDiscrete A where
  toEffAny := StdRep.any
  ne := eff_ne
  eq := eff_eq

instance : EffDiscrete ℕ := StdRep.discrete
instance : Overt ℕ := StdRep.overt

instance : EffDiscrete ℤ := StdRep.discrete
instance : Overt ℤ := StdRep.overt

instance : EffDiscrete Bool := StdRep.discrete
instance : Overt Bool := StdRep.overt

instance : EffDiscrete Unit := StdRep.discrete
instance : Overt Unit := StdRep.overt

instance {n : ℕ} : EffDiscrete (Fin n) := StdRep.discrete
instance {n : ℕ} : Overt (Fin n) := StdRep.overt

instance {n : ℕ} : EffDiscrete (List (Fin n)) := StdRep.discrete
instance {n : ℕ} : Overt (List (Fin n)) := StdRep.overt

/-! ### Reifying names and recursion -/

structure Raw where
  bits : Info

instance : Rep Raw := ⟨fun p r => p = r.bits⟩

lemma Eff.raw_bits : Eff Raw.bits := by
  apply Eff.curry
  have h : EOpen fun p (_ : ℕ) => ∃ i, p.col 0 i ∧ p.col 1 i :=
    EOpen.ex (((EOpen.col 0).and (EOpen.col 1)).pre Primrec.snd)
  refine Eff.of_open h fun p t ht => ?_
  change (∃ i, p.col 0 i ∧ p.col 1 i) ↔ t.1.bits t.2
  simp [show p.col 0 = t.1.bits from ht.1, show ∀ i, p.col 1 i ↔ i = t.2 from ht.2]

lemma Eff.raw_mk : Eff Raw.mk := by
  obtain ⟨u, hu, U⟩ := StdRep.uniform (A := ℕ)
  have h : EOpen fun p i => p.app (u i) 0 :=
    EOpen.app' EOpen.id (EOpen.of_re hu) (Primrec.const _)
  exact Eff.of_open h fun _ _ hx => funext fun i => propext (hx _ _ (U i))

lemma Eff.by_names {f : X → Y} (u : X → Info) (hu : Eff u) (H : ∀ x, names (u x) (f x)) :
    Eff f := by
  obtain ⟨v, h, K⟩ := (Eff.raw_mk.comp hu).to_open
  refine Eff.of_open h fun p x hx => ?_
  rw [show v p = u x from K p x hx]
  exact H x

lemma Eff.on_names {f : X → Y} (g : Info → Y) (hg : Eff g)
    (H : ∀ p x, names p x → g p = f x) : Eff f := by
  obtain ⟨_, h, K⟩ := (hg.comp Eff.raw_bits).to_open
  refine Eff.of_open h fun p x hx => ?_
  rw [← H p x hx]
  exact K p ⟨p⟩ rfl

lemma Eff.info_app : Eff Info.app := by
  have h : Eff fun t : Raw × Raw => Raw.mk (t.1.bits.app t.2.bits) :=
    Eff.of_open ((EOpen.col 0).app (EOpen.col 1)) fun _ _ ht =>
      congrArg₂ Info.app ht.1 ht.2
  exact Eff.curry ((Eff.raw_bits.comp h).comp
    ((Eff.raw_mk.comp Eff.fst).prod (Eff.raw_mk.comp Eff.snd)))

/-- Self-application supplies the would-be evaluator to its own step. -/
private lemma diagonal {r : Info} (hr : REPred r) :
    ∃ e : Info, REPred e ∧ ∀ p, e.app p = r.app (p.pair e) := by
  have h : Eff fun w p : Raw => Raw.mk (r.app (p.bits.pair (w.bits.app w.bits))) :=
    Eff.curry (Eff.of_open ((EOpen.of_re hr).app
      ((EOpen.col 1).pair ((EOpen.col 0).app (EOpen.col 0)))) fun _ _ ht =>
        congrArg r.app (congrArg₂ Info.pair ht.2 (congrArg₂ Info.app ht.1 ht.1)))
  obtain ⟨d, hd, D⟩ := h.out
  exact ⟨Info.app d d, (EOpen.id.app EOpen.id).eval hd, fun p => D d ⟨d⟩ rfl p ⟨p⟩ rfl⟩

/-- A subproblem, with the oracle to solve any predecessor. -/
structure Recur {X Y : Type} (_f : X → Y) (_rel : X → X → Prop) where
  val : X

section
variable {f : X → Y} {rel : X → X → Prop}

instance : Rep (Recur f rel) where
  names p t := names (p.col 0) t.val ∧
    ∀ q x, rel x t.val → names q x → names ((p.col 1).app q) (f x)

lemma Eff.by_rec (wf : WellFounded rel) (step : Eff fun t : Recur f rel => f t.val) :
    Eff f := by
  obtain ⟨_, hr, H⟩ := step.out
  obtain ⟨e, he, E⟩ := diagonal hr
  refine ⟨e, he, fun p x hx => ?_⟩
  induction x using wf.induction generalizing p with
  | h x ih =>
    rw [E]
    apply H _ ⟨x⟩
    exact ⟨by rw [(Info.pair_col p e).1]; exact hx,
      fun _ _ h g => by rw [(Info.pair_col p e).2]; exact ih _ h _ g⟩

def Recur.call (t : Recur f rel) (x : X) (_ : rel x t.val) : Y := f x

lemma Eff.recur_val : Eff fun t : Recur f rel => t.val :=
  Eff.of_open (EOpen.col 0) fun _ _ ht => ht.1

lemma Eff.call {t : W → Recur f rel} {x : W → X} {h : ∀ w, rel (x w) (t w).val}
    (ht : Eff t) (hx : Eff x) : Eff fun w => (t w).call (x w) (h w) := by
  obtain ⟨u, hu, U⟩ := ht.to_open
  obtain ⟨_, hv, V⟩ := hx.to_open
  have c : EOpen fun p => (u p).col 1 :=
    hu.pre (Primrec₂.natPair.comp (Primrec.const 1) .id)
  exact Eff.of_open (c.app hv) fun p w hw => (U p w hw).2 _ _ (h w) (V p w hw)

end
end

namespace EffTactic

variable {Y Z : Type} [Rep Y] [Rep Z]

lemma effConst (X : Type) [Rep X] {y : Y} (h : Eff y) : Eff fun _ : X => y := Eff.const h

lemma effCurry {X : Type} [Rep X] (f : X → Y → Z) (h : Eff fun t : X × Y => f t.1 t.2) :
    Eff f := Eff.curry h

lemma effUnit {f : Unit → Y} (h : Eff f) : Eff (f ()) := h.app (Eff.any _)

end EffTactic

end

/-! ### Tactic -/

public meta section

namespace EffTactic

open Lean Meta

/-!
Structural tactic with keyed rules. Rules conclude

* `Eff foo` — element rule; `foo` not lambda
* `Eff (fun x => bar)` — map rule; `bar` not lambda

(classification after simple eta reduction). In the latter case we also try it
to prove `Eff bar` via the constant function on Unit.

These should be patterns that supply all data arguments by unification.
Instance-implicit arguments must be inferred or synthesizable, else
the rule won't fire. Propositional premises become subgoals; only those
syntactically `Eff _` are recursively processed.
-/

inductive Head where
  | fn (name : Name)
  | quant
deriving BEq, Hashable, Inhabited

structure Key where
  head : Head
  arity : Nat
  neg : Bool
deriving BEq, Hashable, Inhabited

/-- Simple head normalization. Do not expand the user's local lets. -/
partial def beta (e : Expr) : Expr :=
  match e.getAppFn with
  | .lam .. => if e.isApp then beta e.headBeta else e
  | .mdata _ f => beta (mkAppN f e.getAppArgs)
  | .letE _ _ v b _ => beta (mkAppN (b.instantiate1 v) e.getAppArgs)
  | _ => e

def normalize (e : Expr) : Expr :=
  match beta e with
  | .lam n d b i => .lam n d (beta b) i
  | e' => e'

def key? (e : Expr) (allowVar := true) : Option Key := do
  let neg := e.isAppOfArity ``Not 1
  let u := if neg then beta e.appArg! else e
  let head ← match u.getAppFn with
    | .const n _ => some (Head.fn n)
    | .fvar f => if allowVar then some (Head.fn f.name) else none
    | .forallE .. => some Head.quant
    | _ => none
  return ⟨head, u.getAppNumArgs, neg⟩

structure Rule where
  key : Key
  decl : Name
  map : Bool
  guarded : Bool
  priority : Nat
deriving Inhabited

def Rule.before (a b : Rule) : Bool :=
  if a.guarded != b.guarded then a.guarded
  else if a.priority != b.priority then a.priority > b.priority
  else Name.lt a.decl b.decl

def insertRule (r : Rule) : List Rule → List Rule
  | [] => [r]
  | x :: xs => if r.before x then r :: x :: xs else x :: insertRule r xs

initialize ruleExt : SimpleScopedEnvExtension Rule (Std.HashMap Key (List Rule)) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun m r => m.insert r.key (insertRule r (m.getD r.key []))
  }

def effArg? (type : Expr) : Option Expr :=
  let type := type.consumeMData
  if type.isAppOfArity ``Eff 3 then some type.appArg! else none

/-- Rule for the `effective` tactic (see rule forms in this file). Modifier
`guard`: only in `effective_guard`, and there takes priority over regular rules. -/
scoped syntax (name := effAttr) &"effective" (&" guard")? (ppSpace prio)? : attr
attribute [macro effAttr] Attributes.qualified

initialize Attributes.register {
  name := ``effAttr
  descr := "rule for the effective tactic"
  add := fun decl stx kind => do
    let guarded := !stx[1].isNone
    let priority ← getAttrParamOptPrio stx[2]
    let rule ← MetaM.run' do
      forallTelescope (← getConstInfo decl).type fun _ type => do
        let some t := effArg? type | throwError "expected conclusion Eff ..."
        let t := (normalize t).eta
        let some key := key? (if t.isLambda then t.bindingBody! else t) false |
          throwError "expected a constant head or universal quantifier, after at most one lambda"
        return Rule.mk key decl t.isLambda guarded priority
    ruleExt.add rule kind
}

structure Pattern where
  term : Expr
  proof : Expr

/-- Local Eff hypotheses broken out by head for direct matching or
precomposition. -/
structure Index where
  direct : Std.HashMap Key (List Pattern) := {}
  maps : Std.HashMap Key (List Pattern) := {}
  exactTerms : Std.HashMap Expr Expr := {}

partial def mapKey? (t : Expr) : Option Key :=
  if !t.isLambda then key? t else mapKey? (beta t.bindingBody!)

def Index.add (i : Index) (term proof : Expr) : Index := Id.run do
  let i := { i with exactTerms := i.exactTerms.insert term proof }
  if term.isLambda then
    if let some k := mapKey? term then
      return { i with maps := i.maps.insert k (⟨term, proof⟩ :: i.maps.getD k []) }
  else if let some k := key? term then
    return { i with direct := i.direct.insert k (⟨term, proof⟩ :: i.direct.getD k []) }
  return i

def indexHyps : MetaM Index := do
  let mut i := {}
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if let some t := effArg? (← instantiateMVars decl.type) then
      let u := normalize t
      if u.eta != u then i := i.add u.eta decl.toExpr
      i := i.add u decl.toExpr
  return i

inductive Arg where
  | value (v : Expr)
  | goal (type : Expr)

structure Plan where
  fn : Expr
  args : Array Arg

-- Just like applying a lemma; here we want independent propositional
-- premises *only*, to make it easy to collect/reuse side goals.

def matchRule? (r : Rule) (tgt : Expr) : MetaM (Option Plan) :=
  withNewMCtxDepth do
    let c ← mkConstWithFreshMVarLevels r.decl
    let (xs, bis, type) ← forallMetaTelescope (← inferType c)
    unless ← withImplicit (isDefEq type tgt) do return none
    for x in xs, bi in bis do
      if bi.isInstImplicit && !(← x.mvarId!.isAssigned) then
        let .some val ← trySynthInstance (← instantiateMVars (← inferType x)) | return none
        unless ← isDefEq x val do return none
    let c ← instantiateMVars c
    if ← hasAssignableMVar c then return none
    let mut args := #[]
    for x in xs do
      if ← x.mvarId!.isAssigned then
        let v ← instantiateMVars x
        if ← hasAssignableMVar v then return none
        args := args.push (.value v)
      else
        let ty ← instantiateMVars (← inferType x)
        if (← hasAssignableMVar ty) || !(← isProp ty) then return none
        args := args.push (.goal ty)
    return some ⟨c, args⟩

/-- Try obtaining `t` from the curried local hypothesis pointwise. -/
def matchLocal? (pat : Pattern) (ctx? : Option Expr) (t : Expr) : MetaM (Option (Array Expr)) :=
  withNewMCtxDepth do
    let mut tail := pat.term
    let mut shape := pat.term
    let mut gs := #[]
    while tail.isLambda do
      let d := tail.bindingDomain!
      if d.hasLooseBVars then return none
      if let some x := ctx? then
        let g ← mkFreshExprMVar (← mkArrow x d)
        shape := mkApp shape (mkApp g (.bvar 0))
        gs := gs.push g
      else
        let g ← mkFreshExprMVar d
        shape := mkApp shape g
        gs := gs.push g
      tail := beta tail.bindingBody!
    if let some x := ctx? then
      shape := .lam `x x shape .default
    unless ← withImplicit (isDefEq shape t) do return none
    gs ← gs.mapM instantiateMVars
    if ← gs.anyM hasAssignableMVar then return none
    if gs.any (fun g => normalize g == t) then return none
    return some gs

structure Config where
  guarded : Bool
  ix : Index

-- Everything in one local context; share subterms and side conditions.

structure Cache where
  proofs : Std.HashMap Expr (Option Expr) := {}
  holes : Std.HashMap Expr MVarId := {}
  goals : Array MVarId := #[]

abbrev M := ReaderT Config (StateT Cache MetaM)

def effType (t : Expr) := mkAppM ``Eff #[t]

def obligation (type : Expr) : M Expr := do
  if let some g := (← get).holes[type]? then return .mvar g
  let goal ← mkFreshExprSyntheticOpaqueMVar type
  let g := goal.mvarId!
  modify fun s => { s with holes := s.holes.insert type g, goals := s.goals.push g }
  return goal

def checkAt (type proof : Expr) : MetaM Unit := do
  let inferred ← inferType proof
  unless ← isDefEq inferred type do
    throwError "effective proof mismatch: got{indentExpr inferred}\nexpected{indentExpr type}"

-- From t, get a proof of Eff t, without backtracking.

abbrev Derive := Expr → M Expr

def premise (derive : Derive) (type : Expr) : M Expr := do
  let some t := effArg? type | return ← obligation type
  let pr ← derive t
  checkAt type pr
  return pr

def planProof (derive : Derive) (plan : Plan) : M Expr := do
  let args ← plan.args.mapM fun
    | .value v => pure v
    | .goal ty => premise derive ty
  return mkAppN plan.fn args

def global? (derive : Derive) (map unit : Bool) (key? : Option Key) (t : Expr) :
    M (Option Expr) := do
  let some k := key? | return none
  let g := (← read).guarded
  let rules := ((ruleExt.getState (← getEnv)).getD k []).filter fun r =>
    map == r.map && (g || !r.guarded)
  if rules.isEmpty then return none
  let tgt ← effType (if unit then mkLambda `x .default (mkConst ``Unit) t else t)
  for r in rules do
    if !(← getEnv).contains r.decl then continue
    if let some plan ← matchRule? r tgt then
      let pr ← planProof derive plan
      return some (← if unit then mkAppM ``effUnit #[pr] else pure pr)
  return none

def viaMaps? (derive : Derive) (ctx? : Option Expr) (key? : Option Key) (t : Expr) :
    M (Option Expr) := do
  let some k := key? | return none
  for pat in (← read).ix.maps.getD k [] do
    if let some gs ← matchLocal? pat ctx? t then
      let mut pr := pat.proof
      if let some x := ctx? then
        pr ← mkAppM ``effConst #[x, pr]
      for g in gs do
        pr ← mkAppM (if ctx?.isSome then ``Eff.apps else ``Eff.app) #[pr, ← derive g]
      return some pr
  global? derive true ctx?.isNone key? t

def canEff (t : Expr) : MetaM Bool := do
  return (← observing? (effType t)).isSome

def elementProof (derive : Derive) (t : Expr) : M Expr := do
  let key := key? t
  if let some k := key then
    for pat in (← read).ix.direct.getD k [] do
      if ← withNewMCtxDepth (withImplicit (isDefEq t pat.term)) then
        return pat.proof
  if let some pr ← global? derive false false key t then return pr
  if let some pr ← (observing? (mkAppM ``Eff.any #[t]) : MetaM _) then return pr
  if let some pr ← viaMaps? derive none key t then return pr
  if let .app f x := t then
    if ← canEff f then
      return ← mkAppM ``Eff.app #[← derive f, ← derive x]
  obligation (← effType t)

def lambdaProof (derive : Derive) (t : Expr) : M Expr := do
  let x := t.bindingDomain!
  let b := t.bindingBody!
  if !b.hasLooseBVars then return ← mkAppM ``effConst #[x, ← derive b]
  if b.isBVar then return ← mkAppOptM ``Eff.id #[some x, none]
  if b.isLambda then
    let pr ← mkAppM ``effCurry #[t]
    return mkApp pr (← premise derive (← inferType pr).bindingDomain!)
  if let some pr ← viaMaps? derive (some x) (key? b) t then return pr
  if let .app f a := b then
    let dep := f.hasLooseBVars
    let lf := if dep then t.updateLambdaE! x f else f
    if ← canEff lf then
      let hf ← derive lf
      if !dep && a.isBVar then return hf
      let ha ← derive (t.updateLambdaE! x a)
      return ← mkAppM (if dep then ``Eff.apps else ``Eff.comp) #[hf, ha]
  obligation (← effType t)

def inc (k : M Expr) : M Expr := fun cfg s => withIncRecDepth (k cfg s)

partial def derive (t : Expr) : M Expr := inc do
  let t := normalize t
  if let some pr := (← read).ix.exactTerms[t]? then return pr
  if let some hit := (← get).proofs[t]? then
    if let some pr := hit then return pr
    throwError "loop applying effective rules to{indentExpr t}"
  modify fun s => { s with proofs := s.proofs.insert t none }
  let pr ← if t.isLambda then lambdaProof derive t else elementProof derive t
  modify fun s => { s with proofs := s.proofs.insert t (some pr) }
  return pr

def run (g : Bool) (goal : MVarId) : MetaM (List MVarId) := goal.withContext do
  let tgt ← instantiateMVars (← goal.getType)
  let some t := effArg? (beta tgt) | throwError "expected goal Eff _"
  let (pr, s) ← derive t ⟨g, ← indexHyps⟩ |>.run {}
  if pr.isMVar then throwError "effective made no progress"
  checkAt tgt pr
  unless ← goal.checkedAssign pr do throwError "could not assign proof"
  return s.goals.toList

/-- Structural tactic to prove `Eff` goals (effective elements or maps).
Leaves side goals where necessary. -/
scoped elab &"effective" : tactic => Lean.Elab.Tactic.liftMetaTactic (run false)

/-- Like `effective` but also use guarded rules, propagating promises. -/
scoped elab &"effective_guard" : tactic => Lean.Elab.Tactic.liftMetaTactic (run true)

end EffTactic

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana
