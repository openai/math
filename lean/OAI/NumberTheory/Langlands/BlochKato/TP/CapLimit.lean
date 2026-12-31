module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pane

/-!
# Exactness for caps: limit lemmas
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function Studio DC Local
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric R D) (e : ℝ →+o D) {p : ℕ} [Fact p.Prime]
variable {S T : List (ℝ →+o D)}
variable {K L : Set D} {a b c d : D} {s t : ℝ}

namespace Local
section ML

variable {X : ℝ → Type*}
    (r : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → X t → X s)
    (ident : ∀ {s} (hs : 0 ≤ s) x, r hs le_rfl x = x)
    (comp : ∀ {s t u} (hs : 0 ≤ s) (i : s ≤ t) (j : t ≤ u) x,
      r hs i (r (hs.trans i) j x) = r hs (i.trans j) x)

include ident comp

lemma ray_lift
    (P : ∀ (s : ℝ), 0 ≤ s → X s → Prop)
    (back : ∀ {s t} (hs : 0 ≤ s) (i : s ≤ t) x,
      P t (hs.trans i) x → P s hs (r hs i x))
    (forth : ∀ {s t} (hs : 0 ≤ s) (i : s ≤ t) x,
      P s hs x → ∃ y, P t (hs.trans i) y ∧ r hs i y = x)
    {s : ℝ} (hs : 0 ≤ s) (x : X s) (hx : P s hs x) :
    ∃ a : ∀ (t : ℝ), 0 ≤ t → X t,
      (∀ {t u} (ht : 0 ≤ t) (i : t ≤ u), r ht i (a u (ht.trans i)) = a t ht) ∧
      a s hs = x ∧ ∀ t ht, P t ht (a t ht) := by
  let f : ℕ → ℝ := Nat.rec s (fun _ t => t + 1)
  have hf (n) : f n = s + n := by
    induction n with
    | zero => change s = s + ↑(0 : ℕ); simp
    | succ n ih => change f n + 1 = _; rw [ih, Nat.cast_succ, add_assoc]
  have mono : Monotone f := by
    intro n m h
    simp [hf,h]
  have nn (n) : 0 ≤ f n := hs.trans (mono (Nat.zero_le n))
  let Y (n) := {x : X (f n) // P _ (nn n) x}
  have next (n) (a : Y n) :
      ∃ b : Y (n+1), r (nn n) (mono n.le_succ) b.val = a.val := by
    obtain ⟨y,hy,e⟩ := forth (nn n) (mono n.le_succ) a.val a.property
    exact ⟨⟨y,hy⟩,e⟩
  let a : ∀ n, Y n := Nat.rec ⟨x,hx⟩ fun n a => (next n a).choose
  have chain (n m) (h : n ≤ m) :
      r (nn n) (mono h) (a m).val = (a n).val := by
    induction m, h using Nat.le_induction with
    | base => apply ident
    | succ m h ih =>
      rw [← comp (nn n) (mono h) (mono m.le_succ)]
      exact (congrArg _ (show r (nn m) (mono m.le_succ) (a (m+1)).val = _ from
        (next m (a m)).choose_spec)).trans ih
  have large (t : ℝ) : t ≤ f ⌈t⌉₊ := by
    rw [hf]
    exact (Nat.le_ceil t).trans (le_add_of_nonneg_left hs)
  refine ⟨fun t ht => r ht (large t) (a _).val, ?_, chain 0 _ (Nat.zero_le _),
    fun _ ht => back ht _ _ (a _).property⟩
  intro t u ht i
  rw [comp, ← comp ht (large t) (mono (Nat.ceil_mono i)), chain _ _ (Nat.ceil_mono i)]

omit ident in
lemma ray_unique
    (P : ∀ (s : ℝ), 0 ≤ s → X s → Prop)
    (back : ∀ {s t} (hs : 0 ≤ s) (i : s ≤ t) x,
      P t (hs.trans i) x → P s hs (r hs i x))
    (exists_ : ∀ t ht, ∃ x, P t ht x)
    (unique : ∀ s (hs : 0 ≤ s), ∃ t, ∃ i : s ≤ t,
      ∀ x y, P t (hs.trans i) x → P t (hs.trans i) y → r hs i x = r hs i y) :
    ∃ a : ∀ (t : ℝ), 0 ≤ t → X t,
      (∀ {t u} (ht : 0 ≤ t) (i : t ≤ u), r ht i (a u (ht.trans i)) = a t ht) ∧
      ∀ t ht, P t ht (a t ht) := by
  choose f hf h using unique
  choose x hx using exists_
  let a (t) (ht : 0 ≤ t) := r ht (hf _ ht) (x _ (ht.trans (hf _ ht)))
  have via {t} (ht : 0 ≤ t) {u} (j : f t ht ≤ u) :
      a t ht = r ht ((hf _ ht).trans j) (x _ (ht.trans ((hf _ ht).trans j))) := by
    rw [← comp ht (hf _ ht) j]
    exact h t ht _ _ (hx ..) (back _ j _ (hx ..))
  refine ⟨a, ?_, fun t ht => back ht (hf _ ht) _ (hx ..)⟩
  intro t u ht i
  rw [via (ht.trans i) (le_max_right (f t ht) _), comp,
    via ht (le_max_left _ (f u (ht.trans i)))]

end ML


end Local

namespace Studio.Fabric
variable (S K d)

theorem cap_lift
    (P : ∀ t : ℝ, 0 ≤ t → F.slot (panes S K t) d → Prop)
    (back : ∀ {s t} (hs : 0 ≤ s) (i : s ≤ t) x,
      P t (hs.trans i) x → P s hs ((F.panesTo S K d hs i).map.f x))
    (forth : ∀ {s t} (hs : 0 ≤ s) (i : s ≤ t) x,
      P s hs x → ∃ y, P t (hs.trans i) y ∧ (F.panesTo S K d hs i).map.f y = x)
    (hs : 0 ≤ s) (x) (hx : P s hs x) :
    ∃ z, (F.capEval S K d s hs).f z = x ∧
      ∀ t ht, P t ht ((F.capEval S K d t ht).f z) := by
  obtain ⟨z,hz,e,h⟩ := ray_lift (fun hs i => (F.panesTo S K d hs i).map.f)
    (fun hs => (F.panesTo S K d hs le_rfl).map_self)
    (fun hs i j => (F.panesTo S K d (hs.trans i) j).map_trans (F.panesTo S K d hs i))
    P back forth hs x hx
  exact ⟨F.capMk S K d z hz,by rw [capEval_mk,e],by simpa using h⟩

theorem cap_unique_lift
    (P : ∀ t : ℝ, 0 ≤ t → F.slot (panes S K t) d → Prop)
    (back : ∀ {s t} (hs : 0 ≤ s) (i : s ≤ t) x,
      P t (hs.trans i) x → P s hs ((F.panesTo S K d hs i).map.f x))
    (exists_ : ∀ t ht, ∃ x, P t ht x)
    (unique : ∀ s (hs : 0 ≤ s), ∃ t, ∃ i : s ≤ t,
      ∀ x y, P t (hs.trans i) x → P t (hs.trans i) y →
        (F.panesTo S K d hs i).map.f x = (F.panesTo S K d hs i).map.f y) :
    ∃ z, ∀ t ht, P t ht ((F.capEval S K d t ht).f z) := by
  obtain ⟨z,hz,h⟩ := ray_unique (fun hs i => (F.panesTo S K d hs i).map.f)
    (fun hs i j => (F.panesTo S K d (hs.trans i) j).map_trans (F.panesTo S K d hs i))
    P back exists_ unique
  exact ⟨F.capMk S K d z hz,by simpa using h⟩

theorem capEval_cycles_surj (i : ℤ)
    (h : ∀ {s t} (hs : 0 ≤ s) (hle : s ≤ t),
      Surjective ((F.panesTo S K d hs hle).map.cycles i))
    (s) (hs : 0 ≤ s) : Surjective ((F.capEval S K d s hs).cycles i) := by
  intro x
  let P t (_ : 0 ≤ t) y := y ∈ (F.slot (panes S K t) d).cycles i
  obtain ⟨z,e,hz⟩ := F.cap_lift S K d P
    (fun hs hle y hy => ((F.panesTo S K d hs hle).map.cycles i ⟨y,hy⟩).2)
    (fun hs hle y hy => by
      obtain ⟨z,e⟩ := h hs hle ⟨y,hy⟩
      exact ⟨z,z.2,congrArg Subtype.val e⟩)
    hs x x.2
  exact ⟨⟨z,(F.cap_cycles S K d i z).mpr hz⟩,Subtype.ext e⟩

def capMkNat (x : ∀ n : ℕ, F.slot (panes S K n) d)
    (h : ∀ {n m : ℕ} (i : n ≤ m),
      (F.panesTo S K d (Nat.cast_nonneg n) (Nat.cast_le.mpr i)).map.f (x m) = x n) :
    F.cap S K d :=
  F.capMk S K d (fun t ht => (F.panesTo S K d ht (Nat.le_ceil t)).map.f (x _))
    (by
      intro s t hs i
      rw [To.map_trans, ← h (Nat.ceil_mono i), To.map_trans])

@[simp] theorem capEval_mkNat (x h) (n : ℕ) (hn : (0:ℝ) ≤ n) :
    (F.capEval S K d n hn).f (F.capMkNat S K d x h) = x n := by
  rw [capMkNat,capEval_mk]
  exact h (Nat.cast_le.mp (Nat.le_ceil (n:ℝ)))

variable {F S K d} {G H : Fabric R D} {U : List (ℝ →+o D)} {M : Set D}

/-- A presentation of a map on caps by maps at each level. -/
structure CapBy (f : F.cap S K a ⟶d G.cap T L b) where
  stage : ∀ t, 0 ≤ t → F.slot (panes S K t) a ⟶d G.slot (panes T L t) b
  eval : ∀ t ht x, (G.capEval T L b t ht).f (f.f x) =
    (stage t ht).f ((F.capEval S K a t ht).f x)

namespace CapBy

variable {f : F.cap S K a ⟶d G.cap T L b} (P : CapBy f)

theorem nat (hs : 0 ≤ s) (i : s ≤ t) (x) :
    (G.panesTo T L b hs i).map.f ((P.stage t (hs.trans i)).f x) =
      (P.stage s hs).f ((F.panesTo S K a hs i).map.f x) := by
  obtain ⟨x,rfl⟩ := F.capEval_surj S K a t (hs.trans i) x
  rw [← P.eval, capEval_short _ _ _ _ hs i,capEval_short _ _ _ _ hs i,P.eval]

def ProInj : Prop :=
  ∀ s (hs : 0 ≤ s), ∃ t, ∃ i : s ≤ t,
    ∀ x, (P.stage t (hs.trans i)).f x = 0 → (F.panesTo S K a hs i).map.f x = 0

theorem proInj (h : ∀ t ht, Injective (P.stage t ht).f) : P.ProInj :=
  fun s hs => ⟨s,le_rfl,fun x hx => by rw [h s hs (hx.trans (map_zero _).symm),map_zero]⟩

theorem inj (hp : P.ProInj) : Injective f.f := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  ext s hs
  obtain ⟨t,i,h⟩ := hp s hs
  rw [map_zero,← F.capEval_short S K a hs i]
  apply h
  rw [← P.eval,hx,map_zero]

theorem image (hp : P.ProInj) (y : G.cap T L b)
    (h : ∀ t ht, ∃ x, (P.stage t ht).f x = (G.capEval T L b t ht).f y) :
    ∃ x, f.f x = y := by
  let R' t ht x := (P.stage t ht).f x = (G.capEval T L b t ht).f y
  suffices ∃ x, ∀ t ht, R' t ht ((F.capEval S K a t ht).f x) by
    obtain ⟨x,hx⟩ := this
    exact ⟨x,G.cap_ext T L b (fun t ht => (P.eval t ht x).trans (hx t ht))⟩
  refine F.cap_unique_lift S K a R' ?_ h ?_
  · unfold R'
    intro s t hs i x hx
    rw [← P.nat hs i, hx, capEval_short _ _ _ _ hs i]
  · unfold R'
    intro s hs
    obtain ⟨t,i,u⟩ := hp s hs
    refine ⟨t,i,fun x z hx hz => ?_⟩
    rw [← sub_eq_zero, ← map_sub]
    apply u
    rw [map_sub,hx,hz,sub_self]

theorem surj (h : ∀ t ht, Surjective (P.stage t ht).f)
    (k : ∀ {s t} (hs : 0 ≤ s) (i : s ≤ t) x, (P.stage s hs).f x = 0 →
      ∃ y, (P.stage t (hs.trans i)).f y = 0 ∧ (F.panesTo S K a hs i).map.f y = x) :
    Surjective f.f := by
  intro z
  let R' t ht x := (P.stage t ht).f x = (G.capEval T L b t ht).f z
  obtain ⟨x,hx⟩ := h 0 le_rfl ((G.capEval T L b 0 le_rfl).f z)
  suffices ∃ y, (F.capEval S K a 0 le_rfl).f y = x ∧
      ∀ t ht, R' t ht ((F.capEval S K a t ht).f y) by
    obtain ⟨y,-,hy⟩ := this
    exact ⟨y,G.cap_ext T L b (fun t ht => (P.eval t ht y).trans (hy t ht))⟩
  refine F.cap_lift S K a R' ?_ ?_ le_rfl x hx
  · unfold R'
    intro s t hs i y hy
    rw [← P.nat hs i,hy,capEval_short _ _ _ _ hs i]
  · unfold R'
    intro s t hs i y hy
    have ht := hs.trans i
    obtain ⟨r,hr⟩ := h t ht ((G.capEval T L b t ht).f z)
    obtain ⟨q,hq,eq⟩ := k hs i (y - (F.panesTo S K a hs i).map.f r)
      (by rw [map_sub,hy,← P.nat hs i,hr,capEval_short _ _ _ _ hs i,sub_self])
    exact ⟨q+r, by rw [map_add,hq,zero_add,hr], by rw [map_add,eq,sub_add_cancel]⟩

variable {g : G.cap T L b ⟶d H.cap U M c} (Q : CapBy g)

theorem ses (hp : P.ProInj)
    (he : ∀ t ht, Exact (P.stage t ht).f (Q.stage t ht).f)
    (hsur : ∀ t ht, Surjective (Q.stage t ht).f) :
    SES f.f g.f := by
  refine ⟨P.inj hp, ?_, Q.surj hsur ?_⟩
  · intro x
    constructor
    · intro hx
      refine P.image hp x (fun t ht => (he t ht _).mp ?_)
      rw [← Q.eval,hx,map_zero]
    · rintro ⟨x,rfl⟩
      ext t ht
      rw [Q.eval,P.eval,map_zero]
      exact (he t ht _).mpr ⟨_,rfl⟩
  · intro s t hs i x hx
    obtain ⟨z,rfl⟩ := (he s hs _).mp hx
    obtain ⟨z,rfl⟩ := (F.panesTo S K a hs i).same_surj z
    exact ⟨_, (he _ _ _).mpr ⟨z,rfl⟩,P.nat hs i z⟩

theorem ses_of_ses (h : ∀ t ht, SES (P.stage t ht).f (Q.stage t ht).f) :
    SES f.f g.f :=
  P.ses Q (P.proInj fun t ht => (h t ht).inj)
    (fun t ht => (h t ht).ex) (fun t ht => (h t ht).surj)
