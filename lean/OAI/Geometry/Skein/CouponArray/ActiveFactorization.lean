import Mathlib.Data.Fintype.EquivFin
import OAI.Geometry.Skein.CouponArray.Bars

/-!
Inert bars select columns and consecutive rows. Restriction to the contributing inputs factors a bar
into an inert selection and an active bar.
-/

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

variable {m n k : ℕ}

namespace HorizontalBar
variable {H : Type} [Monoid H] [Separation H] {f : HorizontalBar H m n} {g : HorizontalBar H n k}

theorem pick_seq (e : Fin n ↪ Fin m) (d : Fin k ↪ Fin n) :
    (pick H e).seq (pick H d) = pick H (d.trans e) := by
  refine HorizontalBar.ext (Incidence.ext (fun i j => ?_) ?_)
  · change (∃ _, _ ∧ _) ↔ i = e (d j)
    simp [pick_hits]
  · rintro i j ⟨_, p, q⟩ _
    exact mul_one (1 : H)

theorem Inert.seq (i : f.Inert) (j : g.Inert) : (f.seq g).Inert := by
  obtain ⟨e, rfl⟩ := i
  obtain ⟨d, rfl⟩ := j
  exact ⟨_, pick_seq ..⟩

theorem Inert.id : (HorizontalBar.id H n).Inert := ⟨Function.Embedding.refl _, rfl⟩

theorem Inert.left (h : f.Inert) (j) : ∃! i, f.hit i j := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨_, rfl, fun _ x => x⟩

theorem Inert.one (h : f.Inert) {i j} (p : f.hit i j) :
    f.seq (.one H j) = .one H i := by
  obtain ⟨e, rfl⟩ := h
  change i = _ at p; subst i; exact pick_seq ..

variable {N : Type} [Monoid N] [Separation N]

theorem Inert.placementHom (h : f.Inert) (s : PlacementHom H N) : (f.placementHom s).Inert := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e, HorizontalBar.ext (Incidence.ext (fun _ _ => Iff.rfl) (fun _ _ _ _ => s.one))⟩

end HorizontalBar

namespace Offset

theorem vertex_inj (d : Offset m n) : Function.Injective d.vertex :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

def plus (d : Offset m n) (p : Offset n k) : Offset m k :=
  ⟨d.x + p.x, by have := d.le; have := p.le; omega⟩

theorem index_plus (d : Offset m n) (p : Offset n k) (i) :
    (d.plus p).index i = d.index (p.index i) :=
  Fin.ext (Nat.add_assoc ..)

theorem vertex_plus (d : Offset m n) (p : Offset n k) (i) :
    (d.plus p).vertex i = d.vertex (p.vertex i) :=
  Fin.ext (Nat.add_assoc ..)

end Offset

namespace VerticalBar
variable {V : Type} [Monoid V] [Separation V] {f : VerticalBar V m n} {g : VerticalBar V n k}

theorem slice_seq (d : Offset m n) (p : Offset n k) :
    (slice V d).seq (slice V p) = slice V (d.plus p) := by
  refine VerticalBar.ext (Incidence.ext (fun i j => ?_) ?_)
    (funext fun i => (d.vertex_plus p i).symm)
  · change (∃ _, _ ∧ _) ↔ i = _
    simp [slice_hits, Offset.index_plus]
  · rintro i j ⟨_, q, r⟩ _
    exact mul_one (1 : V)

theorem Inert.seq (i : f.Inert) (j : g.Inert) : (f.seq g).Inert := by
  obtain ⟨e, rfl⟩ := i
  obtain ⟨d, rfl⟩ := j
  exact ⟨_, slice_seq ..⟩

theorem slice_zero (V : Type) [Monoid V] [Separation V] (n : ℕ) :
    (slice V (.zero n)) = VerticalBar.id V n := by
  refine VerticalBar.ext (Incidence.ext (fun i j => ?_) (fun _ _ _ _ => rfl)) ?_
  · have z : (Offset.zero n).index j = j := Fin.ext (Nat.zero_add _)
    exact show i = _ ↔ i = j from iff_of_eq (congrArg (i = ·) z)
  · exact funext fun _ => Fin.ext (Nat.zero_add _)

theorem Inert.id : (VerticalBar.id V n).Inert := ⟨_, (slice_zero ..).symm⟩

theorem Inert.left (h : f.Inert) (j) : ∃! i, f.hit i j := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨_, rfl, fun _ x => x⟩

theorem Inert.one (h : f.Inert) {i j} (p : f.hit i j) :
    f.seq (.one V j) = .one V i := by
  obtain ⟨d, rfl⟩ := h
  change i = _ at p; subst i; exact slice_seq ..

variable {N : Type} [Monoid N] [Separation N]

theorem Inert.placementHom (h : f.Inert) (s : PlacementHom V N) : (f.placementHom s).Inert := by
  obtain ⟨d, rfl⟩ := h
  exact ⟨d, VerticalBar.ext (Incidence.ext (fun _ _ => Iff.rfl) (fun _ _ _ _ => s.one)) rfl⟩

end VerticalBar

namespace Bar
variable {H V : Type} [Monoid H] [Separation H] [Monoid V] [Separation V]
  {a b c : ArrayIdx} {f : Bar H V a b} {g : Bar H V b c}

abbrev cell (H V : Type) [Monoid H] [Separation H] [Monoid V] [Separation V] {a : ArrayIdx}
    (i : Cell a) : Bar H V a (1, 1) :=
  edge H V a i.1 i.2

theorem cell_hit (i j : Cell a) (k) : (cell H V i).hit j k ↔ j = i := by
  obtain rfl : k = (0, 0) := @Subsingleton.elim (Fin 1 × Fin 1) _ _ _
  exact Prod.ext_iff.symm

theorem cell_self (H V : Type) [Monoid H] [Separation H] [Monoid V] [Separation V]
    (i : Cell (1, 1)) : cell H V i = .id .. := by
  obtain rfl : i = (0, 0) := @Subsingleton.elim (Fin 1 × Fin 1) _ _ _
  refine Bar.ext (HorizontalBar.ext (Incidence.ext ?_ (fun _ _ _ _ => rfl)))
    (VerticalBar.slice_zero ..)
  intro _ _
  exact iff_of_true (@Subsingleton.elim (Fin 1) _ _ _) (@Subsingleton.elim (Fin 1) _ _ _)

theorem Inert.id : (Bar.id H V a).Inert := ⟨.id, .id⟩

theorem Inert.seq (i : f.Inert) (j : g.Inert) : (f.seq g).Inert :=
  ⟨i.1.seq j.1, i.2.seq j.2⟩

theorem Inert.left (h : f.Inert) (j) : ∃! i, f.hit i j := by
  obtain ⟨u, hu, ku⟩ := h.1.left j.1
  obtain ⟨v, hv, kv⟩ := h.2.left j.2
  exact ⟨(u, v), ⟨hu, hv⟩, fun _ x => Prod.ext (ku _ x.1) (kv _ x.2)⟩

theorem inert_cell (i : Cell a) : (cell H V i).Inert :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem Inert.cell (h : f.Inert) {i j} (p : f.hit i j) :
    f.seq (.cell H V j) = .cell H V i :=
  Bar.ext (h.1.one p.1) (h.2.one p.2)

variable {M N : Type} [Monoid M] [Separation M] [Monoid N] [Separation N]

theorem Inert.placementHom (h : f.Inert) (s : PlacementHom H M) (t : PlacementHom V N) :
    (f.placementHom s t).Inert :=
  ⟨h.1.placementHom s, h.2.placementHom t⟩

end Bar

end

end OAI.Geometry.Skein.CouponArray

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

open Function

variable {l m n k : ℕ}

namespace Incidence
variable {M : Type}

lemma put_eq {f g : Incidence M m n} (e : f = g)
    {i j} (p : f.hit i j) (q : g.hit i j) :
    f.put p = g.put q := by cases e; rfl

def pick (M : Type) [Monoid M] (r : Fin n ↪ Fin m) : Incidence M m n :=
  ⟨fun i j => i = r j, fun a b => r.injective (a.symm.trans b), fun _ => 1⟩

/-- Restrict an operation to a subset of inputs. -/
def focus (f : Incidence M m k) (r : Fin n ↪ Fin m) : Incidence M n k :=
  ⟨fun i => f.hit (r i), fun p => f.right_unique p, fun p => f.put p⟩

variable [Monoid M]

lemma seq_focus (f : Incidence M m k) (r : Fin n ↪ Fin m)
    (h : ∀ i j, f.hit i j → ∃ v, i = r v) :
    (pick M r).seq (f.focus r) = f := by
  apply ext
  · intro i j
    change (∃ v, i = r v ∧ _) ↔ _
    constructor
    · rintro ⟨v, rfl, p⟩; exact p
    · intro p
      obtain ⟨v, rfl⟩ := h i j p
      exact ⟨v, rfl, p⟩

  · rintro i j ⟨v, p, q⟩ u
    rw [put_comp p q]
    change i = r v at p; subst i
    exact mul_one (f.put u)

lemma focus_seq (f : Incidence M n k) (r : Fin n ↪ Fin m) :
    ((pick M r).seq f).focus r = f := by
  refine ext (fun i j => ?_) (fun i j _ u =>
    (put_comp (f := pick M r) rfl u).trans (mul_one _))
  change (∃ v, r i = r v ∧ f.hit v j) ↔ f.hit i j
  simp

lemma cancel_pick (r : Fin n ↪ Fin m) {f g : Incidence M n k}
    (e : (pick M r).seq f = (pick M r).seq g) :
    f = g := by rw [← focus_seq f r, e, focus_seq]

lemma Full.id : (Incidence.id M n).Full := fun i => ⟨i, rfl⟩

end Incidence

variable {H : Type} [Monoid H] [Separation H] {V : Type} [Monoid V] [Separation V]

namespace HorizontalBar

lemma Inert.cancel {p : HorizontalBar H m n} (h : p.Inert)
    {f g : HorizontalBar H n k} (e : p.seq f = p.seq g) :
    f = g := by
  obtain ⟨r, rfl⟩ := h
  exact HorizontalBar.ext (Incidence.cancel_pick r (congrArg toIncidence e))

def focus (g : HorizontalBar H m k) (r : Fin n ↪ Fin m) : HorizontalBar H n k where
  toIncidence := g.toIncidence.focus r
  separated p q ne := g.separated p q (r.injective.ne ne)

lemma trim (f : HorizontalBar H m n) :
    ∃ (k : ℕ) (p : HorizontalBar H m k) (g : HorizontalBar H k n), p.Inert ∧ g.Full ∧ p.seq g =
      f := by
  classical
  let s := {i // ∃ j, f.hit i j}
  let e := (Fintype.equivFin s).symm
  let r := e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨_,pick H r,f.focus r,⟨_,rfl⟩,fun i => (e i).property,?_⟩
  refine HorizontalBar.ext (f.toIncidence.seq_focus r (fun i j h => ⟨e.symm ⟨i, j, h⟩, ?_⟩))
  exact congrArg Subtype.val (e.apply_symm_apply ⟨i, j, h⟩).symm

/-- An alternative extraction maps canonically to a trim. -/
lemma refine_trim {p : HorizontalBar H l m} {g : HorizontalBar H m k} (hp : p.Inert) (hg : g.Full)
    {q : HorizontalBar H l n} {f : HorizontalBar H n k} (hq : q.Inert) (e : q.seq f = p.seq g) :
    ∃ r : HorizontalBar H n m, r.Inert ∧ q.seq r = p := by
  obtain ⟨v, rfl⟩ := hp
  obtain ⟨u, rfl⟩ := hq
  have h (i : Fin m) : ∃ j, v i = u j := by
    obtain ⟨a, s⟩ := hg i
    obtain ⟨j, t, _⟩ : ((pick H u).seq f).hit (v i) a := e.symm ▸ ⟨i, rfl, s⟩
    exact ⟨j, t⟩
  choose r hr using h
  have inj : Injective r := by
    intro i j h
    apply v.injective; rw [hr, hr, h]
  refine ⟨pick H ⟨r, inj⟩, ⟨_, rfl⟩, ?_⟩
  rw [pick_seq]
  exact congrArg (pick H) (Embedding.ext (fun i => (hr i).symm))

lemma cancel_after (irr : ∀ h : H, ¬ away h h)
    {p q : HorizontalBar H m n} {g : HorizontalBar H n k} (hp : p.Inert) (hq : q.Inert)
      (hg : g.Full)
    (e : p.seq g = q.seq g) : p = q := by
  obtain ⟨v, rfl⟩ := hp
  obtain ⟨u, rfl⟩ := hq
  refine congrArg (pick H) (Embedding.ext fun i => ?_)
  obtain ⟨a, s⟩ := hg i
  obtain ⟨j, t, s'⟩ : ((pick H u).seq g).hit (v i) a := e ▸ ⟨i, rfl, s⟩
  have pv : (pick H v).hit (v i) i := rfl
  have e' : (pick H v).toIncidence.seq g.toIncidence = (pick H u).toIncidence.seq g.toIncidence :=
    congrArg toIncidence e
  have z : g.put s = g.put s' :=
    (mul_one _).symm.trans <| (Incidence.put_comp pv s).symm.trans <|
      (Incidence.put_eq e' _ _).trans <| (Incidence.put_comp t s').trans (mul_one _)
  by_cases h : i = j
  · cases h; exact t
  · have b := g.separated s s' h
    rw [z] at b
    exact (irr _ b).elim

end HorizontalBar

namespace Offset

def embed (d : Offset m n) : Fin n ↪ Fin m := ⟨d.index, d.inj⟩

lemma eq {d r : Offset m n} (e : d.x = r.x) : d = r := by
  cases d; cases r; cases e; rfl

lemma over_comp (d : Offset m n) (v : Vertex k → Vertex n)
    (i : Fin n) (j : Fin k) :
    Over (d.vertex ∘ v) (d.index i) j ↔ Over v i j := by
  simp [Over, index, vertex, Fin.lt_def, Fin.le_def]

end Offset

namespace VerticalBar

lemma Inert.cancel {p : VerticalBar V m n} (h : p.Inert)
    {f g : VerticalBar V n k} (e : p.seq f = p.seq g) :
    f = g := by
  obtain ⟨r, rfl⟩ := h
  exact VerticalBar.ext (Incidence.cancel_pick r.embed (congrArg toIncidence e))
    (funext fun i => r.vertex_inj (congrFun (congrArg vertex e) i))

lemma cancel_after {p q : VerticalBar V m n} {g : VerticalBar V n k} (hp : p.Inert) (hq : q.Inert)
    (e : p.seq g = q.seq g) : p = q := by
  obtain ⟨v, rfl⟩ := hp
  obtain ⟨u, rfl⟩ := hq
  have z : v.vertex (g.vertex 0) = u.vertex (g.vertex 0) := congrFun (congrArg vertex e) 0
  exact congrArg (slice V) (Offset.eq (Nat.add_right_cancel (congrArg Fin.val z)))

lemma full_iff (f : VerticalBar V m n) :
    f.Full ↔ f.vertex 0 = 0 ∧ f.vertex (Fin.last n) = Fin.last m := by
  constructor
  · intro h
    cases m with
    | zero => exact ⟨@Subsingleton.elim (Fin 1) _ _ _,@Subsingleton.elim (Fin 1) _ _ _⟩
    | succ m =>
      obtain ⟨j, s⟩ := h 0
      obtain ⟨k, t⟩ := h (Fin.last m)
      refine ⟨le_antisymm ((f.mono (Fin.zero_le _)).trans ((f.span ..).mp s).1)
        (Fin.zero_le _), le_antisymm (Fin.le_last _) ?_⟩
      exact Nat.le_trans ((f.span ..).mp t).2 (f.mono (Fin.le_last _))
  · rintro ⟨a, b⟩ i
    obtain ⟨j, w, _⟩ := Over.find (v := f.vertex) i 0 (Fin.last n) (Fin.zero_le _)
      (a.symm ▸ Fin.zero_le _) (b.symm ▸ (show i.castSucc < Fin.last m from i.isLt))
    exact ⟨j, (f.span ..).mpr w⟩

private lemma trim_vertex (f : VerticalBar V m n) :
    ∃ (k : ℕ) (r : Offset m k) (v : Vertex n → Vertex k), r.vertex ∘ v = f.vertex ∧
      Monotone v ∧ v 0 = 0 ∧ v (Fin.last n) = Fin.last k := by
  let x := (f.vertex 0).val
  let k := (f.vertex (Fin.last n)).val - x
  have h : x ≤ (f.vertex (Fin.last n)).val := f.mono (Fin.zero_le _)
  let v (i : Vertex n) : Vertex k :=
    ⟨(f.vertex i).val - x, Nat.lt_succ_of_le (Nat.sub_le_sub_right (f.mono (Fin.le_last i)) _)⟩
  refine ⟨k, ⟨x, by unfold k; rw [Nat.add_sub_of_le h]; exact Fin.le_last _⟩,
    v, funext fun i => Fin.ext (Nat.add_sub_of_le (f.mono (Fin.zero_le i))), ?_,
    Fin.ext (Nat.sub_self x), rfl⟩
  exact fun _ _ z => Nat.sub_le_sub_right (f.mono z) x

lemma trim (f : VerticalBar V m n) :
    ∃ (k : ℕ) (p : VerticalBar V m k) (g : VerticalBar V k n), p.Inert ∧ g.Full ∧ p.seq g = f := by
  obtain ⟨k, r, v, e, h, a, b⟩ := trim_vertex f
  let g : VerticalBar V k n := {
    toIncidence := f.toIncidence.focus r.embed
    vertex := v
    mono := h
    span := by
      intro i j
      exact (f.span ..).trans ((iff_of_eq (congrArg (fun u =>
        Over u (r.index i) j) e.symm)).trans (r.over_comp ..))
    ordered_placements := fun p q z => f.ordered_placements p q (Nat.add_lt_add_left z _)
  }
  refine ⟨k, slice V r, g, ⟨_, rfl⟩, (full_iff _).mpr ⟨a, b⟩, VerticalBar.ext
    (f.toIncidence.seq_focus r.embed ?_) e⟩
  intro i j p
  rw [f.span, ← e, Over.chain (v := r.vertex) ((slice V r).mono) h] at p
  obtain ⟨i', q, _⟩ := p
  exact ⟨i', (r.over ..).mpr q⟩

lemma refine_trim {p : VerticalBar V l m} {g : VerticalBar V m k} (hp : p.Inert) (hg : g.Full)
    {q : VerticalBar V l n} {f : VerticalBar V n k} (hq : q.Inert) (e : q.seq f = p.seq g) :
    ∃ r : VerticalBar V n m, r.Inert ∧ q.seq r = p := by
  obtain ⟨v, rfl⟩ := hp
  obtain ⟨u, rfl⟩ := hq
  have h (i) : u.x + (f.vertex i).val = v.x + (g.vertex i).val :=
    congrArg Fin.val (congrFun (congrArg vertex e) i)
  obtain ⟨a, b⟩ := (full_iff g).mp hg
  have s : u.x + (f.vertex 0).val = v.x := by rw [h,a]; rfl
  have t : u.x + (f.vertex (Fin.last k)).val = v.x + m := by rw [h,b]; rfl
  have l : (f.vertex (Fin.last k)).val ≤ n := Fin.le_last _
  refine ⟨slice V ⟨(f.vertex 0).val, by omega⟩, ⟨_, rfl⟩, ?_⟩
  rw [slice_seq]
  exact congrArg (slice V) (Offset.eq s)

end VerticalBar

namespace Bar
variable {a b c d : ArrayIdx}

lemma Inert.cancel {p : Bar H V a b} (h : p.Inert)
    {f g : Bar H V b c} (e : p.seq f = p.seq g) :
    f = g :=
  Bar.ext (h.1.cancel (congrArg horizontal e)) (h.2.cancel (congrArg vertical e))

lemma Full.hits {f : Bar H V a b} (h : f.Full) (i) : ∃ j, f.hit i j := by
  obtain ⟨j, p⟩ := h.1 i.1
  obtain ⟨k, q⟩ := h.2 i.2
  exact ⟨(j, k), p, q⟩

lemma trim (f : Bar H V a b) :
    ∃ (c : ArrayIdx) (p : Bar H V a c) (g : Bar H V c b),
      p.Inert ∧ g.Full ∧ p.seq g = f := by
  obtain ⟨m, l, u, hl, hu, e⟩ := f.horizontal.trim
  obtain ⟨n, r, v, hr, hv, d⟩ := f.vertical.trim
  exact ⟨(m, n), ⟨l, r⟩, ⟨u, v⟩, ⟨hl, hr⟩, ⟨hu, hv⟩, Bar.ext e d⟩

lemma refine_trim {p : Bar H V a b} {g : Bar H V b d} (hp : p.Inert) (hg : g.Full)
    {q : Bar H V a c} {f : Bar H V c d} (hq : q.Inert) (e : q.seq f = p.seq g) :
    ∃ r : Bar H V c b, r.Inert ∧ q.seq r = p := by
  obtain ⟨l, hl, el⟩ := HorizontalBar.refine_trim hp.1 hg.1 hq.1 (congrArg horizontal e)
  obtain ⟨r, hr, er⟩ := VerticalBar.refine_trim hp.2 hg.2 hq.2 (congrArg vertical e)
  exact ⟨⟨l, r⟩, ⟨hl, hr⟩, Bar.ext el er⟩

end Bar

lemma HorizontalBar.Inert.end_one {f : HorizontalBar H 1 1} (h : f.Inert) : f = .id .. := by
  obtain ⟨u, rfl⟩ := h
  exact congrArg (HorizontalBar.pick H)
    (show u = Embedding.refl _ from Embedding.ext fun _ => Subsingleton.elim ..)

lemma VerticalBar.Inert.end_eq {f : VerticalBar V n n} (h : f.Inert) : f = .id .. := by
  obtain ⟨u, rfl⟩ := h
  have : u = Offset.zero n := Offset.eq (by have := u.le; change u.x = 0; omega)
  rw [this, VerticalBar.slice_zero]

lemma HorizontalBar.Inert.is_one {f : HorizontalBar H m 1} (h : f.Inert)
    {i} (p : f.hit i 0) : f = .one H i := by
  have e : HorizontalBar.one H (0 : Fin 1) = .id .. := HorizontalBar.Inert.end_one ⟨_, rfl⟩
  rw [← h.one p, e, HorizontalBar.seq_id]

lemma VerticalBar.Inert.is_one {f : VerticalBar V m 1} (h : f.Inert)
    {i} (p : f.hit i 0) : f = .one V i := by
  have e : VerticalBar.one V (0 : Fin 1) = .id .. := VerticalBar.Inert.end_eq ⟨_, rfl⟩
  rw [← h.one p, e, VerticalBar.seq_id]

end

end OAI.Geometry.Skein.CouponArray
