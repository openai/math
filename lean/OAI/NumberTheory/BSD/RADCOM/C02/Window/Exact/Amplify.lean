module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Exact

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Cell
open OAI.NumberTheory.HeckeWeil.G SlotsLA
open scoped Classical

variable {I J K L : Slots}
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {P : Slots → Type 1} [∀ I, Lattice (P I)] [∀ I, BoundedOrder (P I)]

/-- A way to include a block of slots by padding, allowing permutations. -/
structure Port (I K : Slots) where
  rows : Slots
  here : rows
  place : rows.prod I ≃ K

namespace Port

def idx (p : Port I K) (i : I) : K := p.place (p.here, i)

def comp (q : Port J K) (p : Port I J) : Port I K where
  rows := q.rows.prod p.rows
  here := (q.here, p.here)
  place := (Equiv.prodAssoc ..).trans
    ((Equiv.prodCongr (.refl q.rows) p.place).trans q.place)

@[simp] lemma idx_comp (q : Port J K) (p : Port I J) (i : I) :
    (q.comp p).idx i = q.idx (p.idx i) := rfl

theorem diamond (p : Port I J) (q : Port I K) :
    ∃ (M : Slots) (a : Port J M) (b : Port K M),
      (a.comp p).idx = (b.comp q).idx := by
  refine ⟨(q.rows.prod p.rows).prod I,
    ⟨q.rows, q.here, (Equiv.prodCongr (.refl _) p.place.symm).trans
      (Equiv.prodAssoc ..).symm⟩,
    ⟨p.rows, p.here, (Equiv.prodCongr (.refl _) q.place.symm).trans
      ((Equiv.prodAssoc ..).symm.trans (Equiv.prodCongr (.prodComm ..) (.refl _)))⟩,
    ?_⟩
  funext i
  rw [idx_comp, idx_comp]
  simp [idx]

/-- Padding the lattice element. -/
def put (p : Port I K) (c : Cell P) (x : P I) : P K :=
  c.perm _ _ p.place (c.pad _ _ p.here x)

variable (V) in
def inRow (J I : Slots) (j : J) : (I → V) →ₗ[ℚ] J × I → V where
  toFun x u := if u.1 = j then x u.2 else 0
  map_add' x y := by funext u; by_cases h : u.1 = j <;> simp [h]
  map_smul' r x := by funext u; by_cases h : u.1 = j <;> simp [h]

@[simp] lemma inRow_apply (j : J) (x : I → V) (a : J) (i : I) :
    inRow V J I j x (a,i) = if a = j then x i else 0 := rfl

lemma inRow_space (j : J) (B : Submodule ℚ (I → V)) :
    B.map (inRow V J I j) = striped V (J.only j B ⊥) := by
  ext y
  rw [mem_striped]
  constructor
  · rintro ⟨x,hx,rfl⟩ a
    by_cases h : a = j
    · simpa [Slots.only, h]
    · simp [Slots.only, h]; rfl
  · intro h
    refine ⟨fun i => y (j,i), by simpa [Slots.only] using h j, ?_⟩
    funext ⟨a,i⟩
    by_cases ha : a = j
    · simp [ha]
    have he : (fun i => y (a,i)) = 0 := by simpa [Slots.only,ha] using h a
    simpa [ha] using congrFun he.symm i

-- binder order convention p.inc V
variable (p : Port I K)

variable (V) in
/-- Padding vectors. -/
def inc : (I → V) →ₗ[ℚ] K → V :=
  (relabel V p.place).toLinearMap.comp (inRow V p.rows I p.here)

@[simp] lemma inc_idx (x : I → V) (i : I) : p.inc V x (p.idx i) = x i := by
  simp [idx, inc]

lemma inc_off (x : I → V) {k : K} (h : k ∉ Set.range p.idx) : p.inc V x k = 0 := by
  obtain ⟨⟨a,i⟩,rfl⟩ := p.place.surjective k
  have ha : a ≠ p.here := by rintro rfl; exact h ⟨i,rfl⟩
  simp [inc, ha]

lemma inc_inj : Function.Injective (p.inc V) := by
  intro _ _ h
  funext i
  simpa only [inc_idx] using congrFun h (p.idx i)

lemma inc_consistent (q : Port I K) (e : p.idx = q.idx) : p.inc V = q.inc V := by
  refine LinearMap.ext fun x => funext fun k => ?_
  by_cases h : k ∈ Set.range p.idx
  · obtain ⟨i,rfl⟩ := h
    rw [inc_idx, e, inc_idx]
  · rw [p.inc_off _ h, q.inc_off _ (e ▸ h)]

lemma inc_comp (q : Port K L) : (q.comp p).inc V = (q.inc V).comp (p.inc V) := by
  refine LinearMap.ext fun x => funext fun l => ?_
  rw [LinearMap.comp_apply]
  by_cases h : l ∈ Set.range (q.comp p).idx
  · obtain ⟨i,rfl⟩ := h
    rw [inc_idx, idx_comp, inc_idx, inc_idx]
  rw [(q.comp p).inc_off _ h]
  by_cases g : l ∈ Set.range q.idx
  · obtain ⟨k,rfl⟩ := g
    rw [inc_idx, inc_off]
    rintro ⟨i,rfl⟩
    exact h ⟨i,rfl⟩
  · rw [q.inc_off _ g]

end Port

namespace Cover

variable {c : Cell P} (w : c.Cover ⊥ ⊤ V)

lemma witness (x : P I) : ∃ B, w.rel x B := w.total x bot_le le_top

lemma put (p : Port I K) {x : P I} {B} (hx : w.rel x B) :
    w.rel (p.put c x) (B.map (p.inc V)) := by
  rw [Port.inc, Submodule.map_comp, Port.inRow_space]
  refine w.perm _ _ _ (w.stack _ _ fun i => ?_)
  unfold Slots.only
  split
  · exact hx
  · exact w.bot _

include w

lemma perm_symm (e : I ≃ J) (x : P I) :
    c.perm J I e.symm (c.perm I J e x) = x := by
  obtain ⟨B,b⟩ := w.witness x
  apply w.uniq _ b
  have h := w.perm J I e.symm (w.perm I J e b)
  have f : (relabel V e.symm).toLinearMap.comp (relabel V e).toLinearMap = LinearMap.id := by
    ext; simp
  rwa [← Submodule.map_comp, f, Submodule.map_id] at h

lemma perm_mono (e : I ≃ J) : Monotone (c.perm I J e) := by
  intro x y h
  obtain ⟨B,b⟩ := w.witness x
  obtain ⟨D,d⟩ := w.witness y
  have b' := w.inf b d
  rw [inf_eq_left.mpr h] at b'
  exact w.le (w.perm I J e b') (w.perm I J e d) (Submodule.map_mono inf_le_right)

lemma put_inj (g : c.Corner) (p : Port I K) : Function.Injective (p.put c) :=
  ((show Function.LeftInverse _ _ from w.perm_symm p.place).injective).comp
    (g.injective p.rows I p.here)

lemma put_fill (g : c.Corner) (p : Port I K) {y} (h : y ≤ p.put c ⊤) :
    ∃ x, p.put c x = y := by
  have h' := w.perm_mono p.place.symm h
  rw [Port.put, w.perm_symm] at h'
  obtain ⟨x,hx⟩ := g.fill _ _ _ h'
  exact ⟨x, by rw [Port.put,hx]; exact w.perm_symm p.place.symm y⟩

lemma put_consistent (p q : Port I K) (e : p.idx = q.idx) (x : P I) :
    p.put c x = q.put c x := by
  obtain ⟨B,b⟩ := w.witness x
  apply w.uniq (w.put p b)
  rw [p.inc_consistent q e]
  exact w.put q b

lemma put_comp (p : Port I J) (q : Port J K) (x : P I) :
    (q.comp p).put c x = q.put c (p.put c x) := by
  obtain ⟨B,b⟩ := w.witness x
  apply w.uniq (w.put _ b)
  rw [Port.inc_comp, Submodule.map_comp]
  exact w.put q (w.put p b)

lemma put_inf (p : Port I K) (x y : P I) :
    p.put c (x ⊓ y) = p.put c x ⊓ p.put c y := by
  obtain ⟨B,b⟩ := w.witness x
  obtain ⟨D,d⟩ := w.witness y
  apply w.uniq (w.put p (w.inf b d))
  rw [Submodule.map_inf _ p.inc_inj]
  exact w.inf (w.put p b) (w.put p d)

lemma put_sup (p : Port I K) (x y : P I) :
    p.put c (x ⊔ y) = p.put c x ⊔ p.put c y := by
  obtain ⟨B,b⟩ := w.witness x
  obtain ⟨D,d⟩ := w.witness y
  apply w.uniq (w.put p (w.sup b d))
  rw [Submodule.map_sup]
  exact w.sup (w.put p b) (w.put p d)

/-- Related after some padding. -/
def Amp (x : P I) (B : Submodule ℚ (I → V)) : Prop :=
  ∃ (K : Slots) (p : Port I K), w.rel (p.put c x) (B.map (p.inc V))

lemma amp {x : P I} {B} (h : w.rel x B) : w.Amp x B :=
  ⟨Slots.two.prod I, ⟨.two,false,.refl _⟩, w.put _ h⟩

lemma bigger {x : P I} {B : Submodule ℚ (I → V)} {p : Port I J}
    (h : w.rel (p.put c x) (B.map (p.inc V))) (q : Port J K) :
    w.rel ((q.comp p).put c x) (B.map ((q.comp p).inc V)) := by
  rw [w.put_comp, Port.inc_comp, Submodule.map_comp]
  exact w.put q h

lemma common {x y : P I} {B D} (hx : w.Amp x B) (hy : w.Amp y D) :
    ∃ (K : Slots) (p : Port I K),
      w.rel (p.put c x) (B.map (p.inc V)) ∧ w.rel (p.put c y) (D.map (p.inc V)) := by
  obtain ⟨_,p,xp⟩ := hx
  obtain ⟨_,q,yq⟩ := hy
  obtain ⟨K,a,b,e⟩ := p.diamond q
  refine ⟨K,a.comp p,w.bigger xp _,?_⟩
  rw [w.put_consistent _ _ e, Port.inc_consistent _ _ e]
  exact w.bigger yq b

lemma amp_total (x : P I) : ∃ B, w.Amp x B :=
  (w.witness x).imp fun _ h => w.amp h

lemma amp_top (I) : w.Amp (⊤ : P I) ⊤ := w.amp (w.top _)
lemma amp_bot (I) : w.Amp (⊥ : P I) ⊥ := w.amp (w.bot _)

lemma amp_inf {x y : P I} {B D} (hx : w.Amp x B) (hy : w.Amp y D) :
    w.Amp (x ⊓ y) (B ⊓ D) := by
  obtain ⟨K,p,b,d⟩ := w.common hx hy
  refine ⟨K,p,?_⟩
  rw [w.put_inf, Submodule.map_inf _ p.inc_inj]
  exact w.inf b d

lemma amp_sup {x y : P I} {B D} (hx : w.Amp x B) (hy : w.Amp y D) :
    w.Amp (x ⊔ y) (B ⊔ D) := by
  obtain ⟨K,p,b,d⟩ := w.common hx hy
  refine ⟨K,p,?_⟩
  rw [w.put_sup, Submodule.map_sup]
  exact w.sup b d

lemma amp_uniq (g : c.Corner) {x y : P I} {B} (hx : w.Amp x B) (hy : w.Amp y B) : x = y := by
  obtain ⟨_,p,b,d⟩ := w.common hx hy
  exact w.put_inj g p (w.uniq b d)

end Cover
end OAI.NumberTheory.BSD.RADCOM.C02.Cell
