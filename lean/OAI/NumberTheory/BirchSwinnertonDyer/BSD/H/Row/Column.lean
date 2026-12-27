module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Hub

/-!
# Cluster columns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat Filter Topology Mat
open scoped Classical ENNReal

variable {J K : Type} [Field K] {A B C D : Shape J} {m : Hub J K}

/-- Column at the origin cluster. -/
structure Col (m : Hub J K) (A : Shape J) where
  deck : Deck Base A
  inhabited_env (j) : Nonempty (deck.env j)
  near : m.Near {0} deck
  plain : m.Plain deck

namespace Col

variable (F : Col m A) (G : Col m B) (H : Col m C) (I : Col m D)

/-- Column-map charge test. The maps are non-expansive within
and across any number of clusters. -/
def Free (x : Mat A B K) : Prop := m.Free F.deck G.deck x

theorem free_zero : F.Free G 0 := m.free_zero ..

theorem free_one : F.Free F 1 := F.plain

variable {F G H I} {x y : Mat A B K}

theorem Free.raw (hx : F.Free G x) : m.Free F.deck G.deck x := hx

theorem Free.place (hx : F.Free G x) (p) :
    m.Free (F.deck.atPos p) (G.deck.atPos p) x :=
  (m.free_atPos ..).mpr hx

theorem Free.add (hx : F.Free G x) (hy : F.Free G y) :
    F.Free G (x+y) :=
  (Hub.band_local F.near G.near).free_add hx hy

theorem Free.neg (hx : F.Free G x) : F.Free G (-x) := hx.raw.neg

theorem Free.sub (hx : F.Free G x) (hy : F.Free G y) : F.Free G (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg


theorem Free.tr (hx : F.Free G x) : G.Free F x.tr := hx.raw.tr

theorem Free.smul (hx : F.Free G x) {r} (hr : m.Small r) :
    F.Free G (r • x) := hx.raw.smul hr

theorem Free.cash (hx : F.Free G x) {v} (hv : v ≤ 0) :
    F.Free G (m.cash v • x) := hx.smul (m.small_cash hv)

theorem Free.mm (hx : F.Free G x) {z} (hz : G.Free H z) :
    F.Free H (x ◆ z) := hx.raw.mm hz

theorem of_inlay {g} (h : F.deck.Inlay G.deck g) :
    G.Free F (graph K g) := F.plain.inlay h

/-- Reindex. -/
def reix (F : Col m A) (e : Reindex A B) : Col m B where
  deck := F.deck.subset (fun j => e.symm j) (fun _ => Equiv.injective _)
  inhabited_env := F.inhabited_env
  near := F.near
  plain := F.plain.of_reindex e
    (Deck.Inlay.symm (e:=e.symm) (F.deck.inlay_subset _ _))

variable (F G H)

theorem inlay_reix (e : Reindex A B) :
    F.deck.Inlay (F.reix e).deck (fun j => e j) :=
  Deck.Inlay.symm (e:=e.symm) (F.deck.inlay_subset _ (fun _ => Equiv.injective _))

theorem free_reix (e : Reindex A B) : (F.reix e).Free F (e.mat K) :=
  of_inlay (F.inlay_reix e)

def prod : Col m (A*B) where
  deck := F.deck.prod G.deck
  inhabited_env j := ⟨(Classical.choice (F.inhabited_env j),Classical.choice (G.inhabited_env j))⟩
  near := F.near.prod G.near
  plain := F.plain.prod G.plain


@[simp] theorem deck_prod : (F.prod G).deck = F.deck.prod G.deck := rfl

variable {F G H} in
theorem Free.kron (hx : F.Free G x) {z} (hz : H.Free I z) :
    (F.prod H).Free (G.prod I) (x ⍟ z) := hx.raw.kron hz

theorem free_assoc :
    (F.prod (G.prod H)).Free ((F.prod G).prod H) ((Reindex.assoc A B C).mat K) :=
  of_inlay (F.deck.inlay_assoc _ _)

theorem free_swap :
    (G.prod F).Free (F.prod G) ((Reindex.swap A B).mat K) :=
  of_inlay (F.deck.inlay_swap _)

theorem free_unitL (E : Col m 1) :
    F.Free (E.prod F) ((Reindex.unitL A).mat K) :=
  of_inlay (F.deck.inlay_unitL _)

theorem free_unitR (E : Col m 1) :
    F.Free (F.prod E) ((Reindex.unitR A).mat K) :=
  of_inlay (F.deck.inlay_unitR _)

-- Column at literal leg (enlarged by a dummy tuple).
abbrev pointDeck (A : Shape J) : Deck Base A :=
  (Deck.leg 0 (A+1)).subset (fun _ => Sum.inl) (fun _ => Sum.inl_injective)

theorem pointOn (A : Shape J) (j) : (pointDeck A).On j {0} :=
  Deck.on_leg (Set.mem_singleton _) _ _


end Col

open Col

namespace Hub

def here (m : Hub J K) (A : Shape J) : Col m A where
  deck := pointDeck A
  inhabited_env _ := ⟨Sum.inr ()⟩
  near := (near_leg (A:=A+1) (Set.mem_singleton 0))
  plain := Market.free_local (pointOn _) (pointOn _) (.of_forall (by
    intro j a b
    rw [one_apply,Matrix.one_apply]; split <;> simp))

theorem here_on (m : Hub J K) (A : Shape J) (j) :
    (m.here A).deck.On j {0} := pointOn _ _

@[simp] theorem agrees_here (m : Hub J K) (j p) (a a' : A j) :
    (m.here A).deck.agrees j p a a' ↔ (0 = p → a = a') :=
  imp_congr_right (fun _ => Sum.inl.inj_iff)

theorem stack_here (m : Hub J K) (A B : Shape J) :
    (m.here A).deck.Stack (m.here B).deck (m.here (A+B)).deck 0 := by
  constructor
  · intro j p a a'; simp; exact imp_congr_right (fun _ => Sum.inl.inj_iff)
  · intro j p a a'; simp; exact imp_congr_right (fun _ => Sum.inr.inj_iff)
  · intro j a b; simp

theorem here_inlay_prod (m : Hub J K) (A B : Shape J) :
    (m.here (A*B)).deck.Inlay ((m.here A).prod (m.here B)).deck (fun _ x => x) := by
  intro j p a b
  simp [← imp_and]
  exact imp_congr_right (fun _ => Prod.ext_iff.symm)


theorem free_prod_here (m : Hub J K) (A B : Shape J) :
    ((m.here A).prod (m.here B)).Free (m.here (A*B)) 1 := by
  simpa using of_inlay (m.here_inlay_prod A B)

end Hub

namespace Col

variable (F : Col m A) (G : Col m B) (H : Col m C) (I : Col m D)
  {S : Col m (A+B)} {T : Col m (C+D)}

/-- Tagged column sum. -/
def Stack (S : Col m (A+B)) : Prop := F.deck.Stack G.deck S.deck 0

private theorem stack_raw :
    ∃ S : Deck Base (A+B), (∀ j, Nonempty (S.env j)) ∧ m.Near {0} S ∧
      F.deck.Stack G.deck S 0 := by
  let f j := Classical.choice (F.inhabited_env j)
  let g j := Classical.choice (G.inhabited_env j)
  let D : Deck Base (Shape.const Bool * (F.deck.env * G.deck.env)) :=
    (Deck.leg 0 _).prod ((Deck.full F.deck.fmt).prod (.full G.deck.fmt))
  let c (j) : (A+B) j → Bool × (F.deck.env j × G.deck.env j) :=
    Sum.elim (fun a => (false,F.deck.code j a,g j)) (fun b => (true,f j,G.deck.code j b))
  have hc j : Function.Injective (c j) := by
    rintro (a|b) (a'|b') h
    · exact congrArg Sum.inl (F.deck.inj j (congrArg (·.2.1) h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (G.deck.inj j (congrArg (·.2.2) h))


  refine ⟨D.subset c hc, fun j => ⟨(false,f j,g j)⟩, ?_, ⟨?_,?_,?_⟩⟩
  · show m.Near {0} D
    exact (Hub.near_leg (Set.mem_singleton 0)).prod
      (Hub.Near.prod (F:=.full _) (G:=.full _) F.near G.near)
  · intro j p a a'
    exact ⟨fun e => e.2.1,fun e => ⟨fun _ => rfl,e,(G.deck.fmt j).refl ..⟩⟩
  · intro j p b b'
    exact ⟨fun e => e.2.2,fun e => ⟨fun _ => rfl,(F.deck.fmt j).refl ..,e⟩⟩
  · intro j a b e
    cases e.1 rfl

theorem exists_stack : ∃ S, F.Stack G S := by
  obtain ⟨S,h0,hn,hs⟩ := F.stack_raw G
  have l := F.plain.inlay hs.inl
  have r := G.plain.inlay hs.inr
  have h : m.Plain S := by
    rw [Market.Plain,← sum_proj]
    exact (Hub.band_local hn hn).free_add (l.mm l.tr) (r.mm r.tr)
  exact ⟨⟨S,h0,hn,h⟩,hs⟩

/-- Fixed choice. -/
def sum : Col m (A+B) := (F.exists_stack G).choose

theorem stack : F.Stack G (F.sum G) := (F.exists_stack G).choose_spec


variable {F G H I}

namespace Stack

theorem raw (s : F.Stack G S) : F.deck.Stack G.deck S.deck 0 := s

theorem place (s : F.Stack G S) (p) :
    (F.deck.atPos p).Stack (G.deck.atPos p) (S.deck.atPos p) p := by
  simpa only [zero_add] using! s.raw.map (· + p)

theorem left (s : F.Stack G S) : S.Free F (inl A B K) := of_inlay s.raw.inl

theorem right (s : F.Stack G S) : S.Free G (inr A B K) := of_inlay s.raw.inr

theorem first (s : F.Stack G S) : F.Free S (fst A B K) := s.left.tr

theorem second (s : F.Stack G S) : G.Free S (snd A B K) := s.right.tr

theorem rows (s : F.Stack G S) {a b} (ha : F.Free H a) (hb : G.Free H b) :
    S.Free H (Mat.rows a b) := by
  rw [rows_eq]
  exact (s.left.mm ha).add (s.right.mm hb)

theorem cols (s : F.Stack G S) {a b} (ha : H.Free F a) (hb : H.Free G b) :
    H.Free S (Mat.cols a b) := (s.rows ha.tr hb.tr).tr

theorem block (s : F.Stack G S) (t : H.Stack I T)
    {a b c d} (ha : F.Free H a) (hb : F.Free I b)
    (hc : G.Free H c) (hd : G.Free I d) :
    S.Free T (Mat.block a b c d) :=
  s.rows (t.cols ha hb) (t.cols hc hd)

theorem bidi (s : F.Stack G S) (t : H.Stack I T)
    {a b} (ha : F.Free H a) (hb : G.Free I b) :
    S.Free T (Mat.bidi a b) := s.block t ha (free_zero ..) (free_zero ..) hb

end Stack


variable (F G)

theorem free_inl : (F.sum G).Free F (inl A B K) := (F.stack G).left

theorem free_inr : (F.sum G).Free G (inr A B K) := (F.stack G).right

theorem free_fst : F.Free (F.sum G) (fst A B K) := (F.stack G).first

theorem free_snd : G.Free (F.sum G) (snd A B K) := (F.stack G).second

variable {F G}

theorem Free.rows {a b} (ha : F.Free H a) (hb : G.Free H b) :
    (F.sum G).Free H (Mat.rows a b) := (F.stack G).rows ha hb

theorem Free.cols {a b} (ha : H.Free F a) (hb : H.Free G b) :
    H.Free (F.sum G) (Mat.cols a b) := (F.stack G).cols ha hb

theorem Free.block {a b c d} (ha : F.Free H a) (hb : F.Free I b)
    (hc : G.Free H c) (hd : G.Free I d) :
    (F.sum G).Free (H.sum I) (Mat.block a b c d) :=
  (F.stack G).block (H.stack I) ha hb hc hd

theorem Free.bidi {a b} (ha : F.Free H a) (hb : G.Free I b) :
    (F.sum G).Free (H.sum I) (Mat.bidi a b) :=
  (F.stack G).bidi (H.stack I) ha hb

end Col

namespace Hub

variable (m)

theorem here_stack (A B : Shape J) :
    (m.here A).Stack (m.here B) (m.here (A+B)) := m.stack_here ..

/-- Integral row map. -/
def OK (a : Mat A B K) : Prop := (m.here A).Free (m.here B) a


theorem ok_zero (A B : Shape J) : m.OK (0 : Mat A B K) := free_zero ..

theorem ok_one (A : Shape J) : m.OK (1 : Mat A A K) := free_one ..

theorem ok_inl (A B : Shape J) : m.OK (inl A B K) := (m.here_stack A B).left
theorem ok_inr (A B : Shape J) : m.OK (inr A B K) := (m.here_stack A B).right
theorem ok_fst (A B : Shape J) : m.OK (fst A B K) := (m.here_stack A B).first
theorem ok_snd (A B : Shape J) : m.OK (snd A B K) := (m.here_stack A B).second

variable {m} {x y : Mat A B K}

theorem ok_of_ev (h : ∀ᶠ j in m.u, ∀ a b, (m.p j).logVal (x j a b) ≤ 0) :
    m.OK x := Market.free_local (m.here_on _) (m.here_on _) h

theorem ok_graph (m : Hub J K) (g : ∀ j, B j → A j) :
    m.OK (graph K g) :=
  ok_of_ev (.of_forall (by intro j a b; simp only [graph,Matrix.of_apply]; split <;> simp))

theorem ok_mat (m : Hub J K) (e : Reindex B A) : m.OK (e.mat K) := m.ok_graph _

namespace OK

theorem free (hx : m.OK x) : (m.here A).Free (m.here B) x := hx

theorem mm (hx : m.OK x) {z : Mat B C K} (hz : m.OK z) :
    m.OK (x ◆ z) := hx.free.mm hz

theorem add (hx : m.OK x) (hy : m.OK y) : m.OK (x+y) := hx.free.add hy

theorem neg (hx : m.OK x) : m.OK (-x) := hx.free.neg


theorem sub (hx : m.OK x) (hy : m.OK y) : m.OK (x-y) := hx.free.sub hy

theorem tr (hx : m.OK x) : m.OK x.tr := hx.free.tr

theorem smul (hx : m.OK x) {r} (hr : m.Small r) : m.OK (r • x) := hx.free.smul hr

theorem cash (hx : m.OK x) {v} (hv : v ≤ 0) : m.OK (m.cash v • x) := hx.free.cash hv

theorem kron (hx : m.OK x) {y : Mat C D K} (hy : m.OK y) : m.OK (x ⍟ y) := by
  simpa [OK] using (m.free_prod_here A C).tr.mm ((hx.free.kron hy.free).mm (m.free_prod_here B D))

theorem rows (hx : m.OK x) {y : Mat C B K} (hy : m.OK y) : m.OK (Mat.rows x y) :=
  (m.here_stack A C).rows hx hy

theorem cols (hx : m.OK x) {y : Mat A D K} (hy : m.OK y) : m.OK (Mat.cols x y) :=
  (m.here_stack B D).cols hx hy

theorem block (hx : m.OK x) {y : Mat A D K} {z : Mat C B K} {w : Mat C D K}
    (hy : m.OK y) (hz : m.OK z) (hw : m.OK w) : m.OK (Mat.block x y z w) :=
  (m.here_stack A C).block (m.here_stack B D) hx hy hz hw

theorem bidi (hx : m.OK x) {w : Mat C D K} (hw : m.OK w) : m.OK (Mat.bidi x w) :=
  (m.here_stack A C).bidi (m.here_stack B D) hx hw

end OK
end Hub
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
