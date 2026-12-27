module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Ctx
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LatTerm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.WiresDefs


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
variable {I K : Type} {z : Ribbon} {D : Finset (Coord I K)}

abbrev Quartet := Pole × Pole → LatTerm (Pole × Pole) → ℝ

def Quad (c v : Pole × Pole) := (c-v) ⊓ c

lemma quad_le (c v) : Quad c v ≤ c := inf_le_right

open CategoryTheory SharedCat in
def Quartet.of {C : Type*} [Category* C] [Abelian C] [Length C]
    (S : PairSheet C) : Quartet :=
  fun c t => size (t.eval fun v => S.cut (quad_le c v))

def Ctx.duet (i j : I) (p : Pole × Pole) (B : Box (Coord I K)) : Ctx z I K :=
  ((box B).put (i,none) (.ordinary p.1)).put (j,none) (.ordinary p.2)

variable {A L : Type*} [Lattice L]

def Quartet.Snapshot (q : Quartet) (w : Ctx z I K → L) (size : L → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ c t,
    size (LatTerm.eval (fun v => w (.duet i j (Quad c v) (.cube 1))) t) = q c t

namespace Dial
variable [Ring A] [OrderBot L] (m : Dial z D A L)

def Displays (q : Quartet) : Prop :=
  ∀ [DecidableEq (Coord I K)] {i j}, (i,none) ∈ D → (j,none) ∈ D → i ≠ j →
    ∀ B c t,
      m.size (LatTerm.eval (fun v => m.read (.duet i j (Quad c v) B)) t) =
        m.density * B.volOn (D \ {(i,none), (j,none)}) * q c t

variable {s : Finset (Coord I K)} {B C : Box (Coord I K)} {j : Coord I K}

def showing (s : Finset (Coord I K)) (B : Box (Coord I K)) (t : LatTerm (Ctx z I K)) : L :=
  t.eval fun x => m.read (.mix s x (.box B))

lemma showing_compare (h : ∀ j ∈ D, j ∉ s → B j ≤ C j) (t) :
    m.showing s B t ≤ m.showing s C t := by
  induction t with
  | atom x =>
    refine m.read_compare fun j hj => ?_
    by_cases hjs : j ∈ s
    · simp [hjs]
    · simpa [hjs] using h j hj hjs
  | inf _ _ p q => exact inf_le_inf p q
  | sup _ _ p q => exact sup_le_sup p q

lemma showing_bdd (s B t) : ∃ F, m.showing s B t ≤ m.W (Box.mix s F B) := by
  induction t with
  | atom x =>
    refine ⟨x.cap,?_⟩
    rw [← read_box]
    refine m.read_mono fun j => ?_
    by_cases hj : j ∈ s
    · simpa [hj] using x.le_box_cap j
    · simp [hj]
  | inf _ _ p _ =>
    obtain ⟨F,p⟩ := p
    exact ⟨_,inf_le_of_left_le p⟩
  | sup _ _ p q =>
    obtain ⟨F,p⟩ := p
    obtain ⟨G,q⟩ := q
    exact ⟨F⊔G,sup_le (p.trans (m.W_mono (Box.mix_mono le_sup_left le_rfl)))
      (q.trans (m.W_mono (Box.mix_mono le_sup_right le_rfl)))⟩

lemma fin_showing (s B t) : m.fin (m.showing s B t) :=
  let ⟨_,h⟩ := m.showing_bdd s B t
  m.fin_down h (m.fin_W _)

lemma showing_separate (hj : j ∈ D) (hs : j ∉ s)
    (h : (B j).snd ≤ (C j).fst) (t u) :
    m.showing s B t ⊓ m.showing s C u = ⊥ :=
  let ⟨_,hb⟩ := m.showing_bdd s B t
  let ⟨_,hc⟩ := m.showing_bdd s C u
  le_bot_iff.mp ((inf_le_inf hb hc).trans_eq (m.W_separate hj (by simpa [hs])))

lemma showing_translate (hj : j ∈ D) (hs : j ∉ s) (B t r) :
    m.showing s (B + Box.only j (NonemptyInterval.pure r)) t =
      m.push (m.tick j (.bar r r)) (m.showing s B t) := by
  rw [showing,showing,LatTerm.map_eval _ (fun _ _ => m.push_inf (m.unit_tick hj _)) (m.push_sup _)]
  congr 1
  funext x
  rw [m.push_tick_read hj,Extent.center_bar]
  congr 1
  funext k
  rcases eq_or_ne k j with rfl|ne
  · simp [hs,Extent.interval_add]; rfl
  · by_cases hk : k ∈ s <;> simp [hk,ne]


lemma size_showing_split (hj : j ∈ D) (hs : j ∉ s)
    {l r : NonemptyInterval ℝ} (e : l.snd = r.fst) (B : Box (Coord I K)) (t) :
    m.size (m.showing s (B.put j (l⊔r)) t) =
      m.size (m.showing s (B.put j l) t) + m.size (m.showing s (B.put j r) t) := by
  let f u t := m.size (m.showing s (B.put j u) t)
  let err t := f (l⊔r) t - (f l t + f r t)
  have lb t : 0 ≤ err t := by
    rw [show err t = _ - _ from rfl, sub_nonneg]
    unfold f
    rw [← m.size_disjoint (m.fin_showing ..) (m.fin_showing ..)
        (m.showing_separate hj hs (by simpa using e.le) t t)]
    refine m.size_mono (sup_le ?_ ?_) (m.fin_showing ..)
    · exact m.showing_compare (fun _ _ _ => Box.put_mono le_rfl le_sup_left _) t
    · exact m.showing_compare (fun _ _ _ => Box.put_mono le_rfl le_sup_right _) t
  have val u a b : f u (.inf a b) + f u (.sup a b) = f u a + f u b :=
    m.valuation (m.fin_showing ..) (m.fin_showing ..)
  have add a b : err (.inf a b) + err (.sup a b) = err a + err b := by
    unfold err
    linear_combination val (l ⊔ r) a b - val l a b - val r a b
  suffices err t = 0 from sub_eq_zero.mp this
  induction t with
  | inf a b => linarith [add a b,lb (.inf a b),lb (.sup a b)]
  | sup a b => linarith [add a b,lb (.inf a b),lb (.sup a b)]
  | atom x =>
    have w (u) : f u (.atom x) = m.density * ((Box.mix s x.std B).put j u).volOn D := by
      simp only [f,showing,LatTerm.eval,m.size_read,Ctx.volOn,Box.volOn]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hk : k ∈ s
      · simp [hk,ne_of_mem_of_not_mem hk hs,Ctx.std]
      · rcases eq_or_ne k j with rfl|ne
        · simp [hk,NonemptyInterval.length_nonneg]
        · simp [ne,hk,NonemptyInterval.length_nonneg]
    simp [err,w,Box.volOn_split_put hj e,mul_add]

variable [DecidableEq (Coord I K)]

lemma size_showing (s B t) :
    m.size (m.showing s B t) =
      m.size (m.showing s (.cube 1) t) * B.volOn (D \ s) := by
  refine Box.mass_eq (D\s) (fun C => m.size (m.showing s C t)) ?_
    (fun _ => m.size_nonneg (m.fin_showing ..)) ?_ ?_ B
  · intro B C h
    congr 1
    exact le_antisymm
      (m.showing_compare (fun _ hj hs => (h _ (Finset.mem_sdiff.mpr ⟨hj,hs⟩)).le) t)
      (m.showing_compare (fun _ hj hs => (h _ (Finset.mem_sdiff.mpr ⟨hj,hs⟩)).ge) t)
  · intro C j hj a
    rw [Finset.mem_sdiff] at hj
    rw [m.showing_translate hj.1 hj.2,m.size_push (m.unit_tick hj.1 _) (m.fin_showing ..)]
  · intro C j hj l r e
    rw [Finset.mem_sdiff] at hj
    exact m.size_showing_split hj.1 hj.2 e C t



lemma duet_eval (i j : I) (B c t) :
    LatTerm.eval (fun v => m.read (.duet i j (Quad c v) B)) t =
      m.showing {(i,none),(j,none)} B (t.map fun v => .duet i j (Quad c v) 0) := by
  rw [showing,LatTerm.eval_map]
  congr 1
  funext v
  congr 1
  funext k
  unfold Ctx.duet
  rcases eq_or_ne k (j,none) with rfl|ne
  · simp
  rcases eq_or_ne k (i,none) with rfl|ne'
  · simp [ne]
  · simp [ne,ne']

end Dial

namespace Dial

variable [Fintype I] [Fintype K] [Ring A] [OrderBot L]
variable {R L' : Type*} [Ring R] [Lattice L'] [OrderBot L']

def Mirrors (m : Dial z D A L) (o : Dial (I:=I) (K:=K) z Finset.univ R L') : Prop :=
  ∀ s, s ⊆ D → s.Nonempty → s.card ≤ 2 → ∀ t,
    m.size (m.showing s (.cube 1) t) = m.density * o.size (o.showing s (.cube 1) t)

lemma Mirrors.displays {m : Dial z D A L}
    {o : Dial (I:=I) (K:=K) z Finset.univ R L'} {q : Quartet}
    (h : m.Mirrors o) (u : q.Snapshot o.read o.size) :
    m.Displays q := by
  intro _ i j hi hj ne B c t
  rw [m.duet_eval,m.size_showing,h,← o.duet_eval,u i j ne]
  · ring
  · exact Finset.insert_subset_iff.mpr ⟨hi,Finset.singleton_subset_iff.mpr hj⟩
  · exact Finset.insert_nonempty ..
  · simp [ne]

lemma displays {m : Dial (I:=I) (K:=K) z Finset.univ A L} {q : Quartet}
    (he : m.density = 1) (u : q.Snapshot m.read m.size) :
    m.Displays q :=
  Mirrors.displays (fun _ _ _ _ _ => by rw [he,one_mul]) u

end Dial
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
