module
public import OAI.NumberTheory.BSD.Cat.Ultra.Bind
public import OAI.NumberTheory.BSD.Cat.Ultra.Limit
public import OAI.NumberTheory.BSD.Cat.Zero
public import OAI.NumberTheory.BSD.UltrafilterSum

/-!
# Flattening

Iterated transport for a family of inner transports Q and outer P,
along an ultrafilter u on the outer index. A family X in the flat
transport has a family Y in P to which *eventually* the rows of X link.
The eventual qualifier is important when applying to ultraproducts,
to have all essentially bounded families in the domain.

* `Rows u Q X Y`: the inner links on some large set;
  `Rows.relHom` asserts that arrows correspond almost everywhere.
* `Flattens`: extension of the link calculus of `Composes` to such
  partial row links.
* `Limit.flatten`: construction of the flat transport.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport
open Obj Filter BSD
open scoped Topology

variable {ι : Type*} {τ : ι → Type*}
variable {C : (Σ i, τ i) → Stage} {D : ι → Stage} {E : Stage}
variable {P : Transport D E}
variable {u : Ultrafilter ι} {Q : ∀ i, Transport (fun j => C ⟨i,j⟩) (D i)}
variable {R : Transport C E}
variable {X X' X'' : ∀ k, (C k).Obj} {Y Y' Y'' : ∀ i, (D i).Obj} {x x' x'' : E.Obj}

variable (u Q)

structure Rows (X : ∀ k, (C k).Obj) (Y : ∀ i, (D i).Obj) where
  dom : ι → Prop
  large : ∀ᶠ i in (u : Filter ι), dom i
  link (i) : dom i → (Q i).Link (fun j => X ⟨i,j⟩) (Y i)

namespace Rows

variable {u Q}

def all (l : ∀ i, (Q i).Link (fun j => X ⟨i,j⟩) (Y i)) : Rows u Q X Y :=
  ⟨fun _ => True, .of_forall (fun _ => trivial), fun i _ => l i⟩

variable (l : Rows u Q X Y) (m : Rows u Q X' Y') (n : Rows u Q X'' Y'')

def prod : Rows u Q (fun k => X k ×ₒ X' k) (fun i => Y i ×ₒ Y' i) :=
  ⟨_, l.large.and m.large, fun i hi => (l.link i hi.1).prod (m.link i hi.2)⟩

def pre (e : ∀ k, X' k ≅ₒ X k) : Rows u Q X' Y :=
  ⟨_, l.large, fun i hi => (l.link i hi).pre (fun _ => e _)⟩

def relHom (f : ∀ k, X k ⟶ₒ X' k) (g : ∀ i, Y i ⟶ₒ Y' i) : Prop :=
  ∀ᶠ i in (u : Filter ι), ∀ hi hi', (l.link i hi).relHom (m.link i hi') (fun j => f ⟨i,j⟩) (g i)

theorem rel_id : l.relHom l (fun k => (X k).id) (fun i => (Y i).id) :=
  Eventually.of_forall fun i hi _ => (l.link i hi).rel_id

theorem exists_map (f : ∀ k, X k ⟶ₒ X' k) : ∃ g, l.relHom m f g := by
  classical
  refine ⟨fun i => if h : l.dom i ∧ m.dom i then
    (l.link i h.1).map (m.link i h.2) (fun j => f ⟨i,j⟩) else 0, ?_⟩
  exact Eventually.of_forall fun i hi hi' => by simp only [dite_eq_left (And.intro hi hi'), Link.relHom]

def map (f : ∀ k, X k ⟶ₒ X' k) : ∀ i, Y i ⟶ₒ Y' i :=
  (l.exists_map m f).choose

theorem rel_map (f : ∀ k, X k ⟶ₒ X' k) : l.relHom m f (l.map m f) :=
  (l.exists_map m f).choose_spec

variable {l m n}
variable {f p : ∀ k, X k ⟶ₒ X' k} {g q : ∀ i, Y i ⟶ₒ Y' i}
variable {f' : ∀ k, X' k ⟶ₒ X'' k} {g' : ∀ i, Y' i ⟶ₒ Y'' i}

namespace relHom

theorem eq (h : l.relHom m f g) (k : l.relHom m f q) :
    ∀ᶠ i in (u : Filter ι), g i = q i := by
  unfold Rows.relHom at h k
  filter_upwards [l.large, m.large, h, k] with i hi hi' hi₁ hi₂
  exact (hi₁ hi hi').unique (hi₂ hi hi')

theorem add (h : l.relHom m f g) (k : l.relHom m p q) :
    l.relHom m (f + p) (g + q) :=
  (Eventually.and h k).mono fun _ a hi hi' => (a.1 hi hi').add (a.2 hi hi')

theorem comp (k : m.relHom n f' g') (h : l.relHom m f g) :
    l.relHom n (fun i => f' i ∘ₒ f i) (fun i => g' i ∘ₒ g i) := by
  unfold Rows.relHom at h k ⊢
  filter_upwards [m.large, h, k] with i h' hi ki
  exact fun a b => (ki h' b).comp (hi a h')

theorem bijective (h : l.relHom m f g) (k : ∀ i, Function.Bijective (f i)) :
    ∀ᶠ i in (u : Filter ι), Function.Bijective (g i) := by
  unfold Rows.relHom at h
  filter_upwards [l.large, m.large, h] with i a b hi
  rw [← (hi a b).eq]
  exact Link.map_bijective _ _ _ fun _ => k _

end relHom

section Exact
variable [∀ i, (Q i).Exact]

theorem relHom.exact (h : l.relHom m f g) (k : m.relHom n f' g')
    (hf : ∀ i, (f i).Exact (f' i)) :
    ∀ᶠ i in (u : Filter ι), (g i).Exact (g' i) := by
  unfold Rows.relHom at h k
  filter_upwards [l.large, m.large, n.large, h, k] with i a b c hi ki
  exact (hi a b).exact (ki b c) fun _ => hf _

variable (l)
variable {U : ∀ k, (X k).Cut} {V : ∀ i, (Y i).Cut}

def relCut (U : ∀ k, (X k).Cut) (V : ∀ i, (Y i).Cut) : Prop :=
  ∀ᶠ i in (u : Filter ι), ∀ hi, (l.link i hi).relCut (fun j => U ⟨i,j⟩) (V i)

theorem exists_cut (U : ∀ k, (X k).Cut) : ∃ V, l.relCut U V := by
  classical
  exact ⟨fun i => if h : l.dom i then (l.link i h).cut (fun j => U ⟨i,j⟩) else ⊥,
    Eventually.of_forall fun i hi => by simp only [dite_eq_left hi, Link.relCut]⟩

def sub (h : l.relCut U V) : Rows u Q (fun k => (U k).sub) (fun i => (V i).sub) :=
  ⟨_, l.large.and h, fun i a => (l.link i a.1).sub (a.2 a.1)⟩

def quot (h : l.relCut U V) : Rows u Q (fun k => (U k).quot) (fun i => (V i).quot) :=
  ⟨_, l.large.and h, fun i a => (l.link i a.1).quot (a.2 a.1)⟩

theorem rel_incl (h : l.relCut U V) :
    (l.sub h).relHom l (fun k => (U k).incl) (fun i => (V i).incl) :=
  Eventually.of_forall fun i a b => (l.link i b).rel_incl (a.2 b)

theorem rel_proj (h : l.relCut U V) :
    l.relHom (l.quot h) (fun k => (U k).proj) (fun i => (V i).proj) :=
  Eventually.of_forall fun i a b => (l.link i a).rel_proj (b.2 a)

end Exact

variable [∀ k, (C k).Tensor] [∀ i, (D i).Tensor] [∀ i, (Q i).Monoidal]
variable (l m)

def tens : Rows u Q (fun k => X k ⊗ₒ X' k) (fun i => Y i ⊗ₒ Y' i) :=
  ⟨_, l.large.and m.large, fun i hi => (l.link i hi.1).tens (m.link i hi.2)⟩

variable {l m}

theorem relHom.tens
    {W W' : ∀ k, (C k).Obj} {Z Z' : ∀ i, (D i).Obj}
    {r : Rows u Q W Z} {s : Rows u Q W' Z'}
    {f' : ∀ k, W k ⟶ₒ W' k} {g' : ∀ i, Z i ⟶ₒ Z' i}
    (h : l.relHom m f g) (k : r.relHom s f' g') :
    (l.tens r).relHom (m.tens s) (fun i => f i ⊗ₕ f' i) (fun i => g i ⊗ₕ g' i) :=
  (Eventually.and h k).mono fun _ a hi hi' => (a.1 hi.1 hi'.1).tens (a.2 hi.2 hi'.2)

end Rows

variable (P R)

/-- Composition with partial rows, and all links obtained. -/
structure Flattens where
  link {X : ∀ k, (C k).Obj} {Y : ∀ i, (D i).Obj} {x : _}
    (l : Rows u Q X Y) (b : P.Link Y x) : R.Link X x
  relHom {X X' : ∀ k, (C k).Obj} {Y Y' : ∀ i, (D i).Obj} {x x' : _}
    {l : Rows u Q X Y} {l' : Rows u Q X' Y'}
    {b : P.Link Y x} {b' : P.Link Y' x'} {f g a} :
    l.relHom l' f g → b.relHom b' g a → (link l b).relHom (link l' b') f a
  exists_rows {X : _} (h : R.adm X) : ∃ Y, Nonempty (Rows u Q X Y) ∧ P.adm Y

variable {P u Q R}

namespace Flattens

variable (A : P.Flattens u Q R)
variable {l : Rows u Q X Y} {b : P.Link Y x}
variable {l' : Rows u Q X' Y'} {b' : P.Link Y' x'}

def composes : P.Composes Sigma.mk Q R where
  link m c := A.link (.all m) c
  relHom hl hb := A.relHom (Eventually.of_forall fun i _ _ => hl i) hb

theorem relHom_iff {f g} {a : x ⟶ₒ x'} (hl : l.relHom l' f g) :
    (A.link l b).relHom (A.link l' b') f a ↔ b.relHom b' g a := by
  rw [Link.relHom, Link.relHom, (A.relHom hl (b.rel_map b' g)).eq]

theorem relCut [P.Exact] [∀ i, (Q i).Exact] [R.Exact] {U V a}
    (hl : l.relCut U V) (hb : b.relCut V a) :
    (A.link l b).relCut U a := by
  simpa only [Cut.range_incl] using (A.relHom (l.rel_incl hl) (b.rel_incl hb)).range

theorem exists_factor (r : R.Link X x) (l : Rows u Q X Y) (h : P.adm Y) :
    ∃ b : P.Link Y x, A.link l b = r := by
  obtain ⟨w, ⟨b⟩⟩ := P.has h
  let e := (A.link l b).change r
  exact ⟨_, Link.eq_of_epi (A.relHom l.rel_id (b.rel_relink e).hom)
    ((A.link l b).rel_change r).hom e.surjective⟩

theorem complete (r : R.Link X x) :
    ∃ (Y : _) (l : Rows u Q X Y) (b : P.Link Y x), A.link l b = r := by
  obtain ⟨Y, ⟨l⟩, h⟩ := A.exists_rows r.adm
  exact ⟨_, l, A.exists_factor r l h⟩

theorem link_inj {c : P.Link Y x} :
    A.link l b = A.link l c ↔ b = c := by
  constructor
  · intro h
    apply Link.eq_of_rel_id
    rw [← A.relHom_iff l.rel_id, h]
    exact Link.rel_id _
  · rintro rfl; rfl

section

variable [P.Exact] {s : ι → ℝ}

include A in
theorem adm_of_rows (h : P.Ultra u s) (r : R.adm X) (l : Rows u Q X Y) :
    P.adm Y := by
  obtain ⟨Z, ⟨m⟩, k⟩ := A.exists_rows r
  exact h.adm_of_iso k ((m.large.and l.large).mono fun i hi =>
    ⟨(m.link i hi.1).change (l.link i hi.2)⟩)

def factor (h : P.Ultra u s) (r : R.Link X x) (l : Rows u Q X Y) : P.Link Y x :=
  (A.exists_factor r l (A.adm_of_rows h r.adm l)).choose

@[simp] theorem link_factor (h : P.Ultra u s) (r : R.Link X x) (l : Rows u Q X Y) :
    A.link l (A.factor h r l) = r :=
  (A.exists_factor r l (A.adm_of_rows h r.adm l)).choose_spec

@[simp] theorem factor_link (h : P.Ultra u s) (l : Rows u Q X Y) (b : P.Link Y x) :
    A.factor h (A.link l b) l = b :=
  A.link_inj.mp (A.link_factor h _ l)

end

section Monoidal

variable (l b)
variable [∀ k, (C k).Tensor] [∀ i, (D i).Tensor] [E.Tensor]
variable [P.Monoidal] [∀ i, (Q i).Monoidal]

structure IsMonoidal [R.Monoidal] : Prop where
  link_unit : A.link (.all fun i => (Q i).unitLink) P.unitLink = R.unitLink
  link_tens {X X' : ∀ k, (C k).Obj} {Y Y' : ∀ i, (D i).Obj} {x x'}
    (l : Rows u Q X Y) (b : P.Link Y x)
    (l' : Rows u Q X' Y') (b' : P.Link Y' x') :
    A.link (l.tens l') (b.tens b') =
      (A.link l b).tens (A.link l' b')

variable {W W' : ∀ k, (C k).Obj} {Z Z' : ∀ i, (D i).Obj} {w w' : E.Obj}

theorem tens_aux
    {l : Rows u Q X Y} {b : P.Link Y x}
    {l' : Rows u Q X' Y'} {b' : P.Link Y' x'}
    {m : Rows u Q W Z} {c : P.Link Z w}
    {m' : Rows u Q W' Z'} {c' : P.Link Z' w'}
    {f : ∀ k, X k ⟶ₒ X' k} {g : ∀ k, W k ⟶ₒ W' k} {a : x ⟶ₒ x'} {d : w ⟶ₒ w'}
    (h : (A.link l b).relHom (A.link l' b') f a)
    (k : (A.link m c).relHom (A.link m' c') g d) :
    (A.link (l.tens m) (b.tens c)).relHom
      (A.link (l'.tens m') (b'.tens c'))
      (fun j => f j ⊗ₕ g j) (a ⊗ₕ d) := by
  have s := l.rel_map l' f
  have t := m.rel_map m' g
  exact A.relHom (s.tens t)
    (((A.relHom_iff s).mp h).tens ((A.relHom_iff t).mp k))

theorem exists_tens (r : R.Link X x) (r' : R.Link X' x') :
    ∃ p : R.Link (fun k => X k ⊗ₒ X' k) (x ⊗ₒ x'),
    ∀ {Y Y' : ∀ i, (D i).Obj}
      (l : Rows u Q X Y) (b : P.Link Y x)
      (l' : Rows u Q X' Y') (b' : P.Link Y' x'),
      A.link l b = r → A.link l' b' = r' →
      p = A.link (l.tens l') (b.tens b') := by
  obtain ⟨_,m,c,rfl⟩ := A.complete r
  obtain ⟨_,m',c',rfl⟩ := A.complete r'
  refine ⟨A.link (m.tens m') (c.tens c'), ?_⟩
  intro Y Y' l b l' b' e e'
  apply Link.eq_of_rel_id
  have s : (A.link m c).relHom (A.link l b) (fun k => (X k).id) x.id := by
    rw [e]; exact Link.rel_id _
  have t : (A.link m' c').relHom (A.link l' b') (fun k => (X' k).id) x'.id := by
    rw [e']; exact Link.rel_id _
  simpa only [id_tens_id] using A.tens_aux s t

@[implicit_reducible]
def monoidal : R.Monoidal :=
  let t {X X' : ∀ k, (C k).Obj} {x x'} (r : R.Link X x) (r' : R.Link X' x') :=
    (A.exists_tens r r').choose
  have ht {X X' : ∀ k, (C k).Obj} {Y Y' : ∀ i, (D i).Obj} {x x'}
      (l : Rows u Q X Y) (b : P.Link Y x)
      (l' : Rows u Q X' Y') (b' : P.Link Y' x') :
      t (A.link l b) (A.link l' b') =
        A.link (l.tens l') (b.tens b') :=
    (A.exists_tens _ _).choose_spec _ _ _ _ rfl rfl
  { tens := t
    unit := A.link (.all fun i => (Q i).unitLink) P.unitLink
    rel_tens {_ _ _ _ _ _ _ _ r r' s s' _ _ _ _} a b := by
      obtain ⟨_,_,_,rfl⟩ := A.complete r
      obtain ⟨_,_,_,rfl⟩ := A.complete r'
      obtain ⟨_,_,_,rfl⟩ := A.complete s
      obtain ⟨_,_,_,rfl⟩ := A.complete s'
      rw [ht, ht]
      exact A.tens_aux a b
    rel_assoc r s u := by
      obtain ⟨_,l,b,rfl⟩ := A.complete r
      obtain ⟨_,m,c,rfl⟩ := A.complete s
      obtain ⟨_,n,d,rfl⟩ := A.complete u
      rw [ht, ht, ht, ht]
      refine A.relHom ?_ (b.rel_assoc c d).hom
      exact Eventually.of_forall fun i h _ =>
        ((l.link i h.1.1).rel_assoc (m.link i h.1.2) (n.link i h.2)).hom
    rel_braid r s := by
      obtain ⟨_,l,b,rfl⟩ := A.complete r
      obtain ⟨_,m,c,rfl⟩ := A.complete s
      rw [ht, ht]
      refine A.relHom ?_ (b.rel_braid c).hom
      exact Eventually.of_forall fun i h _ =>
        ((l.link i h.1).rel_braid (m.link i h.2)).hom
    rel_unitLeft r := by
      obtain ⟨_,l,b,rfl⟩ := A.complete r
      rw [ht]
      refine A.relHom ?_ b.rel_unitLeft.hom
      exact Eventually.of_forall fun i _ h => (l.link i h).rel_unitLeft.hom
    rel_unitRight r := by
      obtain ⟨_,l,b,rfl⟩ := A.complete r
      rw [ht]
      refine A.relHom ?_ b.rel_unitRight.hom
      exact Eventually.of_forall fun i _ h => (l.link i h).rel_unitRight.hom }

theorem isMonoidal :
    letI := A.monoidal
    A.IsMonoidal := by
  let := A.monoidal
  exact ⟨rfl, fun _ _ _ _ => ((A.exists_tens _ _).choose_spec _ _ _ _ rfl rfl).symm⟩

theorem IsMonoidal.composes {A : P.Flattens u Q R} [R.Monoidal] (h : A.IsMonoidal) :
    A.composes.IsMonoidal where
  link_unit := h.link_unit
  link_tens l b l' b' := by
    dsimp only [Flattens.composes]
    rw [← h.link_tens]
    exact Link.eq_of_rel_id (A.relHom
      (Eventually.of_forall fun i _ _ => ((l i).tens (l' i)).rel_id) (b.tens b').rel_id)

end Monoidal

end Flattens

variable {s : ι → ℝ} {v : ∀ i, Ultrafilter (τ i)} {t : ∀ i, τ i → ℝ}
variable {w : (Σ i, τ i) → ℝ}

section

variable [P.Exact] [∀ i, (Q i).Exact]

theorem Ultra.exists_rows (h : P.Ultra u s) (k : ∀ i, (Q i).Ultra (v i) (t i))
    (hw : ∀ z, w z = s z.1 * t z.1 z.2)
    (hb : ∃ r : ℝ, ∀ᶠ z in (uSum u v : Filter _), w z * (X z).vol ≤ r) :
    ∃ Y, Nonempty (Rows u Q X Y) ∧ P.adm Y := by
  classical
  obtain ⟨r, hr⟩ := hb
  let p i := ∀ᶠ j in (v i : Filter _), t i j * (X ⟨i,j⟩).vol ≤ r / s i
  have hp : ∀ᶠ i in (u : Filter ι), p i :=
    (eventually_uSum.mp hr).mono fun i hi => hi.mono fun j hj => by
      rw [hw, mul_assoc] at hj
      exact (le_div_iff₀' (h.scale_pos i)).mpr hj
  have aux i : ∃ Y, p i → Nonempty ((Q i).Link (fun j => X ⟨i,j⟩) Y) := by
    by_cases hi : p i
    · obtain ⟨y, hy⟩ := (Q i).has ((k i).adm ⟨_, hi⟩)
      exact ⟨y, fun _ => hy⟩
    exact ⟨0, fun h => (hi h).elim⟩
  choose Y hY using aux
  let l : Rows u Q X Y := ⟨p, hp, fun i hi => (hY i hi).some⟩
  exact ⟨Y, ⟨l⟩, h.adm ⟨r, hp.mono fun i hi =>
    (le_div_iff₀' (h.scale_pos i)).mp
      (le_of_tendsto ((k i).tendsto_vol (l.link i hi)) hi)⟩⟩

theorem Rows.cut_lift (l : Rows u Q X Y) (k : ∀ i, (Q i).Ultra (v i) (t i)) (V : ∀ i, (Y i).Cut) :
    ∃ U, l.relCut U V := by
  classical
  have aux i : ∃ U, ∀ hi, (l.link i hi).relCut U (V i) := by
    by_cases hi : l.dom i
    · obtain ⟨U, hu⟩ := (k i).cut_lift (l.link i hi) (V i)
      exact ⟨U, fun _ => hu⟩
    exact ⟨fun _ => ⊥, fun h => (hi h).elim⟩
  choose U hu using aux
  exact ⟨fun z => U z.1 z.2, Eventually.of_forall hu⟩

theorem Flattens.ultra [R.Exact] (A : P.Flattens u Q R)
    (h : P.Ultra u s) (k : ∀ i, (Q i).Ultra (v i) (t i))
    (hw : ∀ z, w z = s z.1 * t z.1 z.2) :
    R.Ultra (uSum u v) w where
  scale_pos z := by rw [hw]; exact mul_pos (h.scale_pos z.1) ((k z.1).scale_pos z.2)
  tendsto_vol r := by
    obtain ⟨_,l,b,rfl⟩ := A.complete r
    refine tendsto_uSum (l.large.mono ?_) (h.tendsto_vol b)
    intro i hi
    simp only [hw, mul_assoc]
    exact ((k i).tendsto_vol (l.link i hi)).const_mul _
  strict := h.strict
  adm hb := by
    obtain ⟨Y, ⟨l⟩, b⟩ := h.exists_rows k hw hb
    exact (A.link l (P.root b)).adm
  lift x := by
    obtain ⟨Y, ⟨b⟩⟩ := h.lift x
    choose X hl using fun i => (k i).lift (Y i)
    exact ⟨fun z => X z.1 z.2, ⟨A.link (.all fun i => (hl i).some) b⟩⟩
  cut_surj r := by
    obtain ⟨_,l,b,rfl⟩ := A.complete r
    intro a
    obtain ⟨V, hb⟩ := h.cut_lift b a
    obtain ⟨U, hl⟩ := l.cut_lift k V
    exact ⟨U, A.relCut hl hb⟩

end

/-! ## Construction -/

variable (P u Q)

/-- A presentation by rows and then an outer link. -/
structure RowComp (X : ∀ k, (C k).Obj) (x : E.Obj) where
  mid : ∀ i, (D i).Obj
  rows : Rows u Q X mid
  outer : P.Link mid x

variable {P u Q}

namespace RowComp

variable (a : RowComp P u Q X x) (b : RowComp P u Q X' x') (c : RowComp P u Q X'' x'')

def map (f : ∀ k, X k ⟶ₒ X' k) : x ⟶ₒ x' :=
  a.outer.map b.outer (a.rows.map b.rows f)

variable [P.Exact] [E.Strict] (h : P.Limit u s)
include h

theorem eq {f : ∀ k, X k ⟶ₒ X' k} {g p}
    (hl : a.rows.relHom b.rows f g) (hk : a.outer.relHom b.outer g p) :
    a.map b f = p :=
  h.hom_eq (a.outer.rel_map _ _) hk ((a.rows.rel_map b.rows f).eq hl)

theorem map_id : a.map a (fun k => (X k).id) = x.id :=
  a.eq a h a.rows.rel_id a.outer.rel_id

theorem map_add (f g : ∀ k, X k ⟶ₒ X' k) :
    a.map b (f + g) = a.map b f + a.map b g :=
  a.eq b h ((a.rows.rel_map b.rows f).add (a.rows.rel_map b.rows g))
    ((a.outer.rel_map b.outer _).add (a.outer.rel_map b.outer _))

theorem map_comp (g : ∀ k, X' k ⟶ₒ X'' k) (f : ∀ k, X k ⟶ₒ X' k) :
    a.map c (fun k => g k ∘ₒ f k) = b.map c g ∘ₒ a.map b f :=
  a.eq c h ((b.rows.rel_map c.rows g).comp (a.rows.rel_map b.rows f))
    ((b.outer.rel_map c.outer _).comp (a.outer.rel_map b.outer _))

theorem map_bijective (f : ∀ k, X k ⟶ₒ X' k) (hf : ∀ k, Function.Bijective (f k)) :
    Function.Bijective (a.map b f) :=
  h.bijective (a.outer.rel_map _ _) ((a.rows.rel_map b.rows f).bijective hf)

variable [∀ i, (Q i).Exact]

theorem map_exact (f : ∀ k, X k ⟶ₒ X' k) (g : ∀ k, X' k ⟶ₒ X'' k)
    (hf : ∀ k, (f k).Exact (g k)) :
    (a.map b f).Exact (b.map c g) :=
  h.eq (a.outer.rel_map b.outer _).range (b.outer.rel_map c.outer _).ker
    ((a.rows.rel_map b.rows f).exact (b.rows.rel_map c.rows g) hf)

end RowComp

variable (P u Q)

def rowAdmission : Admission C where
  adm X := ∃ x, Nonempty (RowComp P u Q X x)
  adm_prod := by
    rintro _ _ ⟨x,⟨a⟩⟩ ⟨x',⟨b⟩⟩
    exact ⟨_,⟨⟨_, a.rows.prod b.rows, a.outer.prod b.outer⟩⟩⟩
  adm_zero {X} hx := by
    have hi i : (Q i).adm (fun j => X ⟨i,j⟩) := (Q i).adm_zero fun _ => hx _
    let l i := (Q i).root (hi i)
    exact ⟨_,⟨⟨_, .all l, P.root (P.adm_zero fun i => (l i).subsingleton fun _ => hx _)⟩⟩⟩
  adm_iso := by
    rintro _ _ ⟨x,⟨a⟩⟩ e
    exact ⟨_,⟨⟨_, a.rows.pre (fun i => (e i).symm), a.outer⟩⟩⟩

variable {P u Q}

def rowRoot (h : (P.rowAdmission u Q).adm X) : RowComp P u Q X h.choose :=
  h.choose_spec.some

namespace Limit

variable [P.Exact] [E.Strict] (h : P.Limit u s)

variable (Q) in
def flatten : Transport C E where
  toAdmission := P.rowAdmission u Q
  obj p := p.choose
  map p q := (rowRoot p).map (rowRoot q)
  map_id p := (rowRoot p).map_id h
  map_add p q := (rowRoot p).map_add (rowRoot q) h
  map_comp p q r := (rowRoot p).map_comp (rowRoot q) (rowRoot r) h

instance [∀ i, (Q i).Exact] : (h.flatten Q).Exact where
  adm_sub p U := by
    let a := rowRoot p
    obtain ⟨V, k⟩ := a.rows.exists_cut U
    exact ⟨_,⟨⟨_, a.rows.sub k, a.outer.sub (a.outer.rel_cut V)⟩⟩⟩
  adm_quot p U := by
    let a := rowRoot p
    obtain ⟨V, k⟩ := a.rows.exists_cut U
    exact ⟨_,⟨⟨_, a.rows.quot k, a.outer.quot (a.outer.rel_cut V)⟩⟩⟩
  map_exact p q r := (rowRoot p).map_exact (rowRoot q) (rowRoot r) h

def flattenLink (a : RowComp P u Q X x) : (h.flatten Q).Link X x :=
  have ha : (h.flatten Q).adm X := ⟨x,⟨a⟩⟩
  ⟨ha, ⟨_, (rowRoot ha).map_bijective a h (fun k => (X k).id) (fun _ => Function.bijective_id)⟩⟩

theorem flattenLink_rel (a : RowComp P u Q X x) (b : RowComp P u Q X' x')
    (f : ∀ k, X k ⟶ₒ X' k) :
    (h.flattenLink a).relHom (h.flattenLink b) f (a.map b f) := by
  apply (Link.relHom_iff ..).mpr
  let c := rowRoot (h.flattenLink a).adm
  let d := rowRoot (h.flattenLink b).adm
  exact (c.map_comp d b h (fun k => (X' k).id) f).symm.trans
    (c.map_comp a b h f (fun k => (X k).id))

variable (Q) in
def flattens : P.Flattens u Q (h.flatten Q) where
  link l b := h.flattenLink ⟨_,l,b⟩
  relHom {_ _ _ _ _ _ l l' b b' f _ _} hl hb :=
    ((h.flattenLink_rel ⟨_,l,b⟩ ⟨_,l',b'⟩ f).eq.trans
      (RowComp.eq _ _ h hl hb))
  exists_rows p :=
    let a := rowRoot p
    ⟨_, ⟨a.rows⟩, a.outer.adm⟩

variable [∀ k, (C k).Tensor] [∀ i, (D i).Tensor] [E.Tensor]
variable [P.Monoidal] [∀ i, (Q i).Monoidal]

instance : (h.flatten Q).Monoidal := (h.flattens Q).monoidal

theorem flattens_isMonoidal : (h.flattens Q).IsMonoidal :=
  (h.flattens Q).isMonoidal

end Limit

variable [P.Exact] [∀ i, (Q i).Exact]

namespace Ultra

theorem exists_flatten_scaled (h : P.Ultra u s) (k : ∀ i, (Q i).Ultra (v i) (t i))
    (hw : ∀ z, w z = s z.1 * t z.1 z.2) :
    ∃ (R : Transport C E) (_ : R.Exact), R.Ultra (uSum u v) w ∧
      Nonempty (P.Composes Sigma.mk Q R) := by
  let := h.strict
  exact ⟨_, inferInstance, (h.flattens Q).ultra h k hw, ⟨(h.flattens Q).composes⟩⟩

theorem exists_flatten (h : P.Ultra u) (k : ∀ i, (Q i).Ultra (v i)) :
    ∃ (R : Transport C E) (_ : R.Exact), R.Ultra (uSum u v) ∧
      Nonempty (P.Composes Sigma.mk Q R) :=
  h.exists_flatten_scaled k (fun _ => (one_mul _).symm)

variable [∀ z, (C z).Tensor] [∀ i, (D i).Tensor] [E.Tensor]
variable [P.Monoidal] [∀ i, (Q i).Monoidal]

theorem exists_flatten_monoidal_scaled (h : P.Ultra u s) (k : ∀ i, (Q i).Ultra (v i) (t i))
    (hw : ∀ z, w z = s z.1 * t z.1 z.2) :
    ∃ (R : Transport C E) (_ : R.Exact) (_ : R.Monoidal) (A : P.Composes Sigma.mk Q R),
      R.Ultra (uSum u v) w ∧ A.IsMonoidal := by
  let := h.strict
  exact ⟨_, inferInstance, inferInstance, (h.flattens Q).composes,
    (h.flattens Q).ultra h k hw, h.flattens_isMonoidal.composes⟩

theorem exists_flatten_monoidal (h : P.Ultra u) (k : ∀ i, (Q i).Ultra (v i)) :
    ∃ (R : Transport C E) (_ : R.Exact) (_ : R.Monoidal) (A : P.Composes Sigma.mk Q R),
      R.Ultra (uSum u v) ∧ A.IsMonoidal :=
  h.exists_flatten_monoidal_scaled k (fun _ => (one_mul _).symm)

end Ultra

end OAI.NumberTheory.ShaFiniteness.Stage.Transport
